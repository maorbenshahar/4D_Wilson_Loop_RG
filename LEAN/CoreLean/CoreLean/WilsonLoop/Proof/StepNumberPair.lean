module

public import CoreLean.WilsonLoop.Core.BoxDenominatorDefs
public import CoreLean.WilsonLoop.Core.StepConstantLocality
public import CoreLean.WilsonLoop.Proof.StoppedConstantCoupling

/-!
# Step numbers and box constants of two runs — Supplement `prop:two-run-stopping`

## Main statements

* `abs_stepConstantAt_sub_le_of_coupling` compares the numbers of a single cube.
* `Label.abs_boxGaussianLog_sub_le` counts only the free bonds of the box.
* `abs_sum_stepConstantAt_sub_le` bounds the difference on any set of cubes at one order.
* `ComparisonScales.exists_eventually_sum_stepConstantAt_le` sums over the late orders at
  the rate of `eq:comparison-scales`.

## Implementation notes

At coupling order `i` the cubes belong to order `i + 1`. Both runs use the same regions,
thresholds and coefficients. We charge each bond to the cube of its first end. Positions
present in only one run and the geometric estimates for the counts remain separate.

## References

Core `eq:step-constant`, `lem:step-constant-locality`, `eq:step-numbers`, `prop:box-denominator`,
`eq:box-denominator`. Supplement `eq:coupling-backward`, `lem:young-constants`,
`prop:two-run-stopping`.
-/

public section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup Blocks Filter Finset
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput)
  {C : CubeSystem} {n : ℕ} (hk : n < C.k)

/-- The coupling difference of a cube in Core `eq:step-numbers` at fixed regions and
threshold. The two terms involving `Λ` cancel. The coupling bounds of Core `def:admissible`(i)
are assumed here for a common reference `gh`. -/
theorem abs_stepConstantAt_sub_le_of_coupling [NeZero N] {gA gB gh ε : ℝ}
    (hA : 0 < gA) (hB : 0 < gB) (hA' : gA ^ 2 ≤ 3 / 2 * gh ^ 2)
    (hB' : gB ^ 2 ≤ 3 / 2 * gh ^ 2) (a b : ℝ) (q : (C.s (n + 1) hk).Idx)
    (Ω Λ : Finset (Site C.size)) :
    |stepConstantAt hG hk gB ε a b q Ω Λ - stepConstantAt hG hk gA ε a b q Ω Λ| ≤
      (#((C.stepStarBonds n hk Ω).filter fun e ↦ C.pointCube n hk.le (C.s (n + 1) hk) e.2 = q) *
          (Module.finrank ℝ (LieSpace hG) * gh ^ 2) +
        (C.L ^ 4 - 1 : ℕ) * #(((C.cells (n + 1) hk).pointsIn Ω).filter fun y ↦
          C.pointCube (n + 1) hk (C.s (n + 1) hk) y = q) * (ε ^ 2 / 2)) *
        |1 / gB ^ 2 - 1 / gA ^ 2| := by
  rw [stepConstantAt, stepConstantAt, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
    neg_sub_neg, abs_sub_comm, sub_sub_sub_comm, ← mul_sub, ← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, Nat.abs_cast, abs_mul _ (Real.log _ - _),
    abs_of_nonneg (a := _ * _) (by positivity)]
  have hbond := abs_haarBondConstant_sub_le hG hA hB hA' hB'
  have hpoint := abs_log_gaugeNormalisation_sub_le' G gA gB ε
  refine (add_le_add (mul_le_mul_of_nonneg_left hbond (by positivity))
    (mul_le_mul_of_nonneg_left hpoint (by positivity))).trans_eq ?_
  ring

/-- In Core `eq:box-denominator` the Gaussian constant changes by the Haar cost on the bonds
off the tree. Both runs use the same box and tree, with the coupling bounds of
`def:admissible`(i) assumed here at order `n`. -/
theorem Label.abs_boxGaussianLog_sub_le (ℓ : Label C n) (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫A 𝔫B : StageNumbers C G) (R : SignedPerm (Fin 4))
    {gh : ℝ} (hA : 0 < 𝔫A.g n) (hB : 0 < 𝔫B.g n) (hA' : 𝔫A.g n ^ 2 ≤ 3 / 2 * gh ^ 2)
    (hB' : 𝔫B.g n ^ 2 ≤ 3 / 2 * gh ^ 2) :
    |ℓ.boxGaussianLog P X 𝔫B R hG - ℓ.boxGaussianLog P X 𝔫A R hG| ≤
      #(ℓ.boxFreeBonds P X R) * (Module.finrank ℝ (LieSpace hG) *
        (gh ^ 2 * |1 / 𝔫B.g n ^ 2 - 1 / 𝔫A.g n ^ 2|)) := by
  rw [Label.boxGaussianLog, Label.boxGaussianLog, neg_sub_neg, abs_sub_comm, ← mul_sub,
    abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (abs_haarBondConstant_sub_le hG hA hB hA' hB')
    (Nat.cast_nonneg _)

/-! ### A set of cubes -/

section Cubes

variable [NeZero N] {gA gB gh ε m : ℝ} (hA : 0 < gA) (hB : 0 < gB)
  (hA' : gA ^ 2 ≤ 3 / 2 * gh ^ 2) (hB' : gB ^ 2 ≤ 3 / 2 * gh ^ 2)
  (a b : ℝ) (T : Finset (C.s (n + 1) hk).Idx) (Ω Λ : Finset (Site C.size))
  (hbonds : (#((C.stepStarBonds n hk Ω).filter fun e ↦
    C.pointCube n hk.le (C.s (n + 1) hk) e.2 ∈ T) : ℝ) ≤ m)
  (hpoints : (#(((C.cells (n + 1) hk).pointsIn Ω).filter fun y ↦
    C.pointCube (n + 1) hk (C.s (n + 1) hk) y ∈ T) : ℝ) ≤ m)

include hA hB hA' hB' hbonds hpoints

/-- Sum Core `eq:step-numbers` on `T` with separate costs for the bonds and points, assuming
the coupling bounds of Core `def:admissible`(i) and a common upper bound `m` on the two counts
(expected from the geometry in Supplement `prop:two-run-stopping`). -/
theorem abs_sum_stepConstantAt_sub_le_of_coupling :
    |∑ q ∈ T, (stepConstantAt hG hk gB ε a b q Ω Λ - stepConstantAt hG hk gA ε a b q Ω Λ)| ≤
      (Module.finrank ℝ (LieSpace hG) * (gh ^ 2 * |1 / gB ^ 2 - 1 / gA ^ 2|) +
        (C.L : ℝ) ^ 4 * (ε ^ 2 * |1 / gB ^ 2 - 1 / gA ^ 2|)) * m := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q _ ↦
    abs_stepConstantAt_sub_le_of_coupling hG hk hA hB hA' hB' a b q Ω Λ).trans ?_)
  rw [← sum_mul, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← Nat.cast_sum,
    ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, sum_card_fiberwise_eq_card_filter]
  have hL : ((C.L ^ 4 - 1 : ℕ) : ℝ) ≤ (C.L : ℝ) ^ 4 := by exact_mod_cast Nat.sub_le _ _
  have hm := (Nat.cast_nonneg _).trans hbonds
  calc
    _ ≤ (m * (Module.finrank ℝ (LieSpace hG) * gh ^ 2) + (C.L : ℝ) ^ 4 * m * ε ^ 2) *
          |1 / gB ^ 2 - 1 / gA ^ 2| := by
        gcongr
        exact half_le_self (sq_nonneg _)
    _ = _ := by ring

/-- The cost per position in Supplement `prop:two-run-stopping` at a single order, for common
regions and threshold. The bounds of Core `def:admissible`(i) and the counts of at most `m` bonds
and at most `m` points in the selected cubes are assumed here. -/
theorem abs_sum_stepConstantAt_sub_le :
    |∑ q ∈ T, (stepConstantAt hG hk gB ε a b q Ω Λ - stepConstantAt hG hk gA ε a b q Ω Λ)| ≤
      (Module.finrank ℝ (LieSpace hG) + (C.L : ℝ) ^ 4) * (gh ^ 2 + ε ^ 2) *
        |1 / gB ^ 2 - 1 / gA ^ 2| * m := by
  refine (abs_sum_stepConstantAt_sub_le_of_coupling hG hk hA hB hA' hB' a b T Ω Λ
    hbonds hpoints).trans ?_
  have hm := (Nat.cast_nonneg _).trans hbonds
  apply mul_le_mul_of_nonneg_right _ hm
  rw [mul_assoc (_ + _), add_mul]
  gcongr
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

end Cubes

/-! ### The late orders -/

/-- Sum over the late orders of the absolute change of each order's sum of step numbers
(Supplement `prop:two-run-stopping`). Both runs use the same regions and thresholds. The
constant is uniform over cube systems with blocking factor `L`. Coupling order `i` contributes
the numbers of cubes at order `i + 1`.

Assumed here are the backward and second-family bounds as in
`ComparisonScales.exists_eventually_sum_log_gaugeNormalisation_le` (expected from
`eq:coupling-backward`, `lem:young-constants` and `sec:family-comparison`), positivity and
the common reference bound (Core `def:admissible`(i)), and the counts and total volume bound
(expected from the geometry in `prop:two-run-stopping`). -/
theorem ComparisonScales.exists_eventually_sum_stepConstantAt_le [NeZero N]
    (S : ComparisonScales) (L : ℕ) (hS : 0 ≤ S.logPower)
    {c p t Cu Cz Cδ E₀ : ℝ} (hc : 0 < c) (A₀ : ℝ) (hp : 0 ≤ p) (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ Cu) (hz : 0 ≤ Cz) (hd : 0 ≤ Cδ) (h₀ : 0 ≤ E₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop, ∀ {E Z : ℝ}, 0 ≤ E → 0 ≤ Z →
      ∀ {J l n : ℕ} {g gA gB u z e m vol : ℕ → ℝ} {gbar A V : ℝ},
      IsCouplingSlope g K c gbar → 2 * J ≤ K →
      HasSecondComparisonBounds g J K S.aStar Cu Cz u z →
      (∀ i, 0 < i → i ≤ K →
        e i ≤ E * comparisonWeight (S.logFactor K) t (S.comparisonRate K) g i) →
      (∀ j ∈ Icc J K, z j ≤ Z * S.comparisonRate K) →
      (∀ i ≤ K, |1 / gB i ^ 2 - 1 / gA i ^ 2| ≤
        Cδ * ∑ j ∈ Ioc i K, (E₀ * e j + u j * z j)) →
      K ≤ 4 * l → n ≤ K + 1 →
      0 ≤ A → (∀ i ∈ Ico l n, 0 ≤ m i) → (∀ i ∈ Ico l n, m i ≤ A * vol i) →
      ∑ i ∈ Ico l n, vol i ≤ V →
      (∀ i ∈ Ico l n, 0 < gA i ∧ 0 < gB i ∧
        gA i ^ 2 ≤ 3 / 2 * g i ^ 2 ∧ gB i ^ 2 ≤ 3 / 2 * g i ^ 2) →
      ∀ {C : CubeSystem}, C.L = L → ∀ (hk : ∀ i : Ico l n, i.val < C.k)
        (a b : ℕ → ℝ) (T : ∀ i : Ico l n, Finset (C.s (i.val + 1) (hk i)).Idx)
        (Ω Λ : ℕ → Finset (Site C.size)),
      (∀ i : Ico l n, (#((C.stepStarBonds i (hk i) (Ω i)).filter fun e ↦
        C.pointCube i (hk i).le (C.s (i.val + 1) (hk i)) e.2 ∈ T i) : ℝ) ≤ m i) →
      (∀ i : Ico l n, (#(((C.cells (i.val + 1) (hk i)).pointsIn (Ω i)).filter fun y ↦
        C.pointCube (i.val + 1) (hk i) (C.s (i.val + 1) (hk i)) y ∈ T i) : ℝ) ≤ m i) →
      ∑ i : Ico l n, |∑ q ∈ T i,
        (stepConstantAt hG (hk i) (gB i) (couplingThreshold A₀ p (g i))
            (a i) (b i) q (Ω i) (Λ i) -
          stepConstantAt hG (hk i) (gA i) (couplingThreshold A₀ p (g i))
            (a i) (b i) q (Ω i) (Λ i))| ≤
        B * (1 + E + Z) * A * V * S.comparisonRate K := by
  obtain ⟨B, hB, hcost⟩ :=
    S.exists_eventually_sq_add_sq_mul_abs_le hS hc A₀ hp ht ht' hu hz hd h₀
  refine ⟨(Module.finrank ℝ (LieSpace hG) + (L : ℝ) ^ 4) * B, by positivity, ?_⟩
  filter_upwards [hcost] with K hK
  intro E Z hE hZ J l n g gA gB u z e m vol gbar A V h hJ hX he hlate hδ hl hn hA hm
    hvol hV hg C hL hk a b T Ω Λ hbonds hpoints
  have hw := S.comparisonRate_nonneg K
  let D := B * (1 + E + Z) * S.comparisonRate K
  have hD : 0 ≤ D := by unfold D; positivity
  refine (sum_le_of_le_mul_volume (m := fun i : Ico l n ↦ m i) (vol := fun i ↦ vol i)
    (D := (Module.finrank ℝ (LieSpace hG) + (L : ℝ) ^ 4) * D) (by positivity) hA
    (fun i _ ↦ hvol i i.2) ((sum_coe_sort _ vol).trans_le hV) ?_).trans_eq (by unfold D; ring)
  intro i _
  obtain ⟨ha, hb, ha', hb'⟩ := hg i i.2
  refine (abs_sum_stepConstantAt_sub_le_of_coupling hG (hk i) ha hb ha' hb' (a i) (b i) (T i)
    (Ω i) (Λ i) (hbonds i) (hpoints i)).trans ?_
  obtain ⟨hli, hin⟩ := mem_Ico.1 i.2
  have hi : i.val ≤ K := by omega
  obtain ⟨hδi, hcosti⟩ := hK hE hZ h hJ hX he hlate hδ i hi (by omega)
  have hgi := h.pos i hi
  have hbond : g i ^ 2 * |1 / gB i ^ 2 - 1 / gA i ^ 2| ≤ D := by
    calc
      _ ≤ g i ^ 2 * (B * (1 + E + Z) * (S.comparisonRate K / g i)) := by gcongr
      _ = g i * D := by unfold D; field_simp
      _ ≤ D := mul_le_of_le_one_left hD ((h.le_bound i hi).trans h.bound_le_one)
  have hpoint : couplingThreshold A₀ p (g i) ^ 2 * |1 / gB i ^ 2 - 1 / gA i ^ 2| ≤ D := by
    refine le_trans ?_ hcosti
    gcongr
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [hL, add_mul _ _ D]
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hbond (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hpoint (by positivity))) (hm i i.2)

end CoreLean.WilsonLoop
