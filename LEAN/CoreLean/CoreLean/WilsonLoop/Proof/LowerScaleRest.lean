module

public import CoreLean.WilsonLoop.Proof.LowerScaleActualCover
public import CoreLean.WilsonLoop.Core.CollectionDepths
public import CoreLean.WilsonLoop.Core.AdmissibleStepNumbers
public import CoreLean.WilsonLoop.Core.StepLayerIncrement
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpPolynomial

/-!
# The far domains and the uncollected terms in a body

Core `prop:r-local-terms`(iii), as used by `lem:component-cost`. The sum is over
readings, so no enlargement of a domain for a parameter expansion is needed.
`Label.lowerLayerBases` counts by the centre of the layer block containing the
base point. The region selecting these centres need not be a union of top cubes.

For the regular family we spend one unit of the rate to gain five powers of
the ratio of spacings. For an uncollected domain its points are below the
collection layer by `def:collection`. This argument concerns points in the
domain itself, without the additional width of the support.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace CoreLean.WilsonLoop

open CubeGrid

namespace Label

variable {C : CubeSystem} {n i j : ℕ} {ℓ : Label C n} {Ω : Finset (Site C.size)}
  {hi : i ≤ C.k} {hj : j ≤ C.k}

/-- Base points in the blocks of Γᵢ whose centres lie in Ω, Core `eq:layers`. -/
def lowerLayerBases (ℓ : Label C n) (Ω : Finset (Site C.size)) (hi : i ≤ C.k)
    (hj : j ≤ C.k) :=
  (C.cells j hj).pointsIn ((C.cells i hi).unionSites
    (ℓ.toDomainSeq.layer i hi ∩ (C.cells i hi).pointsIn Ω))

theorem mem_lowerLayerBases {z : (C.cells j hj).Idx} :
    z ∈ ℓ.lowerLayerBases Ω hi hj ↔
      i = ℓ.toDomainSeq.toDomSeq.sc ((C.cells j hj).centre z) ∧
      (C.cells i hi).centre ((C.cells i hi).cubeOf ((C.cells j hj).centre z)) ∈ Ω := by
  rw [lowerLayerBases, mem_pointsIn, mem_unionSites, mem_inter,
    DomainSeq.cubeOf_mem_layer_iff, mem_pointsIn]

/-- The count also works for hats at a site of a preceding layer, Core
`prop:lower-scale-chain`. At most one coarser centre lies in each block. -/
theorem card_lowerLayerBases_le :
    #(ℓ.lowerLayerBases Ω hi hj) ≤ ℓ.toDomainSeq.layerCount hi Ω * (C.L ^ (i - j)) ^ 4 := by
  rcases le_total j i with h | h
  · rw [lowerLayerBases, card_pointsIn_unionSites (Scales.cells_side_dvd_cells hj hi h),
      Scales.cells_side, Scales.cells_side, Nat.pow_div h C.L_pos]
    exact le_rfl
  rw [Nat.sub_eq_zero_of_le h, pow_zero, one_pow, mul_one, DomainSeq.layerCount]
  refine card_le_card_of_injOn (fun z ↦ (C.cells i hi).cubeOf ((C.cells j hj).centre z))
    (fun _ hz ↦ mem_unionSites.1 (mem_pointsIn.1 hz)) fun z _ z' _ he ↦ ?_
  apply (C.cells j hj).centre_injective
  simpa only [Scales.centre_cubeOf_centre hi hj h] using congrArg (C.cells i hi).centre he

open Classical in
/-- Sum estimates per base point over a selected part of the layers, Core
`lem:component-cost`. The sets U can overlap, in particular for R-terms. -/
theorem sum_lower_of_base_bounds {I : Finset (TermIndex C)} {f : TermIndex C → ℂ}
    (U : (j : Fin n) → (C.cells j (j.isLt.le.trans ℓ.ord_le)).Idx → Finset (TermIndex C))
    (W : ℕ → ℕ → ℝ) {K : ℝ}
    (cover : ∀ k ∈ I, f k ≠ 0 → ∃ (i : Fin (n + 1)) (j : Fin n),
      ∃ z ∈ ℓ.lowerLayerBases Ω ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
        (j.isLt.le.trans ℓ.ord_le), k ∈ U j z)
    (bound : ∀ i (hin : i ≤ n) (j : Fin n),
      ∀ z ∈ ℓ.lowerLayerBases Ω (hin.trans ℓ.ord_le) (j.isLt.le.trans ℓ.ord_le),
      (∑ k ∈ I ∩ U j z, ‖f k‖) * ((C.L : ℝ) ^ (i - j.val)) ^ 4 ≤ W i j)
    (hw : ∀ i j, 0 ≤ W i j) (hs : ∀ i, ∑ j : Fin n, W i j ≤ K) :
    ∑ k ∈ I, ‖f k‖ ≤ K * ℓ.lowerScaleCount Ω := by
  let Z (i : Fin (n + 1)) (j : Fin n) := ℓ.lowerLayerBases Ω
    ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) (j.isLt.le.trans ℓ.ord_le)
  let V (i : Fin (n + 1)) (j : Fin n) := (Z i j).biUnion fun z ↦ I ∩ U j z
  rw [← sum_filter_of_ne (p := fun k ↦ f k ≠ 0) (by simp), lowerScaleCount, mul_sum]
  refine (sum_le_sum_sum_of_forall_exists_mem
    (t := univ) (u := fun i ↦ univ.biUnion (V i)) ?_ (fun _ _ _ _ ↦ norm_nonneg _)).trans
      (sum_le_sum fun i _ ↦ ?_)
  · intro k hk
    obtain ⟨hk, hn⟩ := mem_filter.1 hk
    obtain ⟨i, j, z, hz, hu⟩ := cover k hk hn
    exact ⟨i, mem_univ _, mem_biUnion.2 ⟨j, mem_univ _, mem_biUnion.2
      ⟨z, hz, mem_inter.2 ⟨hk, hu⟩⟩⟩⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs i) (Nat.cast_nonneg _))
  rw [sum_mul]
  refine (sum_le_sum_sum_of_forall_exists_mem (u := V i) (fun _ h ↦ mem_biUnion.1 h)
    (fun _ _ _ _ ↦ norm_nonneg _)).trans (sum_le_sum fun j _ ↦ ?_)
  refine (sum_le_sum_sum_of_forall_exists_mem (t := Z i j) (u := fun z ↦ I ∩ U j z)
    (fun _ h ↦ mem_biUnion.1 h) (fun _ _ _ _ ↦ norm_nonneg _)).trans ?_
  have hL : 0 < (C.L : ℝ) := by exact_mod_cast C.L_pos
  have hp : 0 < ((C.L : ℝ) ^ (i.val - j.val)) ^ 4 := by positivity
  refine (sum_le_card_nsmul _ _ (W i j / _) (fun z hz ↦
    (le_div_iff₀ hp).2 (bound i (Nat.lt_succ_iff.1 i.2) j z hz))).trans ?_
  rw [nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hp, mul_comm _ (W i j), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_lowerLayerBases_le) (hw i j)


/-- Five powers of the spacing ratio from a single unit of the domain rate,
Core `prop:r-local-terms`(iii). -/
def farFactor (L : ℕ) : ℝ := (8 * (L : ℝ)) ^ 5 * (Nat.factorial 5 / (1 : ℝ) ^ 5 * exp 1)

theorem farFactor_nonneg (L : ℕ) : 0 ≤ farFactor L := by unfold farFactor; positivity

private theorem far_gain {Q : (C.pi j hj).Idx} {d : ℝ}
    (hd : (ℓ.cellReach hj Q : ℝ) < d) (h : j + 2 ≤ ℓ.cellLayer hj Q) :
    exp (-d) * ((C.L : ℝ) ^ (ℓ.cellLayer hj Q - j)) ^ 5 ≤ farFactor C.L := by
  have hd₀ := (Nat.cast_nonneg _).trans hd.le
  have hl : C.L ^ (ℓ.cellLayer hj Q - j - 1) ≤ 8 * (1 + ℓ.cellReach hj Q) := by
    rw [cellReach, ite_eq_left h]
    omega
  have hr : (C.L : ℝ) ^ (ℓ.cellLayer hj Q - j) ≤ 8 * C.L * (1 + d) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ ℓ.cellLayer hj Q - j by omega), pow_succ]
    have hl' : (C.L : ℝ) ^ (ℓ.cellLayer hj Q - j - 1) ≤
        8 * (1 + (ℓ.cellReach hj Q : ℝ)) := by exact_mod_cast hl
    nlinarith [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α := ℝ) C.L),
      mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg (α := ℝ) C.L)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 5)
    (exp_pos _).le).trans ?_
  rw [mul_pow, mul_comm, mul_assoc, farFactor]
  exact mul_le_mul_of_nonneg_left (by
    simpa using one_add_pow_mul_exp_neg_le 5 zero_lt_one hd₀) (by positivity)

private theorem far_weight {Q : (C.pi j hj).Idx} {d : ℝ}
    (hd : (ℓ.cellReach hj Q : ℝ) < d) (hji : j ≤ i) (he : ℓ.cellLayer hj Q = i) :
    exp (-d) * ((C.L : ℝ) ^ (i - j)) ^ 4 ≤ cellTermWeight C.L (farFactor C.L) 1 1 i j := by
  refine CellTermBound.le_weight (T := exp (-d)) ⟨fun h ↦ ?_, fun _ ↦ ?_, fun h ↦ ?_⟩ he
  · have hl : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
    rw [show (4 : ℝ) + 1 = 5 by norm_num, Real.rpow_ofNat, inv_pow, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    exact far_gain hd h
  · exact exp_le_one_iff.2 (neg_nonpos.2 ((Nat.cast_nonneg _).trans hd.le))
  · omega

/-- In the count of Core `prop:r-local-terms`(iii), the base point and its
cell centre are in the same layer if the point belongs to Ωⱼ. -/
theorem cellLayer_pointCube {z : (C.cells j hj).Idx}
    (hz : (C.cells j hj).centre z ∈ ℓ.Ω j) :
    ℓ.cellLayer hj (C.pointCube j hj (C.pi j hj) z) =
      ℓ.toDomainSeq.toDomSeq.sc ((C.cells j hj).centre z) := by
  have hin := ℓ.sc_le ((C.cells j hj).centre z)
  have hu := ℓ.isUnion_layerOf hin isUnion_univ
  rw [ℓ.layerOf_eq hin, univ_inter] at hu
  exact cellLayer_eq_iff.2 (((hu.of_dvd (C.pi_side_dvd_pi_of_le
    (ℓ.le_sc_iff.2 hz) (hin.trans ℓ.ord_le))).mem_iff_centre _).1
      (ℓ.toDomainSeq.mem_sdiff_iff_eq_sc.2 rfl))

/-- At a point of the domain itself the collection test in Core `def:collection`
already excludes all layers at or above the collection scale. -/
theorem sc_lt_collectScale {R : CollectionRadii} {X : Finset (C.pi j hj).Idx}
    (hu : ¬ ℓ.IsCollected R j hj X) {x : Site C.size} (hx : x ∈ (C.pi j hj).unionSites X) :
    ℓ.toDomainSeq.toDomSeq.sc x < R.collectScale C j := by
  refine lt_of_not_ge fun he ↦ hu ⟨he.trans (ℓ.sc_le x), not_disjoint_iff.2
    ⟨x, ?_, ℓ.le_sc_iff.1 he⟩⟩
  exact C.unionSites_subset_contractTo (R.self_le_collectScale C j)
    ((he.trans (ℓ.sc_le x)).trans ℓ.ord_le) X hx

open Classical in
/-- The two families remaining at a base point, Core `def:lower-cells`(ii).
An R-term may be charged to any base point of its domain. -/
def lowerTailTerms (ℓ : Label C n) (R : CollectionRadii) (hj : j ≤ C.k)
    (z : (C.cells j hj).Idx) : Finset (TermIndex C) :=
  (ℓ.farDomains hj (C.pointCube j hj (C.pi j hj) z) z).image (.regular j hj z) ∪
  ((ℓ.baseDomains hj z).filter fun X ↦ ¬ ℓ.IsCollected R j hj X).image (.rTerm j hj)

variable {I : Finset (TermIndex C)} {f : TermIndex C → ℂ} {R : CollectionRadii}
  {E κ : ℝ} {r : ℕ → ℝ}

/-- Pointwise decay of the differences from the trivial pair in Core
`def:lower-cells`(ii), on the selected list only. -/
structure LowerTailDecay (I : Finset (TermIndex C)) (f : TermIndex C → ℂ)
    (E κ : ℝ) (r : ℕ → ℝ) : Prop where
  regular : ∀ j hj z X, TermIndex.regular j hj z X ∈ I →
    ‖f (.regular j hj z X)‖ ≤ 2 * E * exp (-κ * (C.pi j hj).linSize X)
  remainder : ∀ j hj X, TermIndex.rTerm j hj X ∈ I →
    ‖f (.rTerm j hj X)‖ ≤ 2 * r j * exp (-κ * (C.pi j hj).linSize X)

open Classical in
private theorem sum_domains {z : (C.cells j hj).Idx} {U : Finset (Finset (C.pi j hj).Idx)}
    (hu : U ⊆ ℓ.baseDomains hj z) (g : Finset (C.pi j hj).Idx → TermIndex C)
    {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ X ∈ U, g X ∈ I →
      ‖f (g X)‖ * a ≤ b * exp (-(kappaC * (C.pi j hj).linSize X))) :
    (∑ k ∈ I ∩ U.image g, ‖f k‖) * a ≤ b * PolymerGrid.D7 := by
  rw [sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((C.pi j hj).sum_exp_neg_linSize_le_D7
    le_rfl (C.pointCube j hj (C.pi j hj) z)) hb)
  rw [mul_sum]
  have hex : ∀ k ∈ I ∩ U.image g, ∃ X ∈ U, g X = k :=
    fun _ hk ↦ mem_image.1 (mem_inter.1 hk).2
  choose! X hx he using hex
  refine sum_le_sum_of_injOn X (fun k hk l hl e ↦
    (he k hk).symm.trans ((congrArg g e).trans (he l hl))) (image_subset_iff.2 ?_)
    (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
  · intro k hk
    obtain ⟨hX, hz, -⟩ := mem_filter.1 (hu (hx k hk))
    exact mem_filter.2 ⟨hX, mem_unionSites.1 (mem_pointsIn.1 hz)⟩
  · exact (congrArg (fun l ↦ ‖f l‖ * a) (he k hk).symm).le.trans
      (h _ (hx k hk) ((he k hk).symm ▸ (mem_inter.1 hk).1))


private theorem split_rate {d a b w : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hκ : kappaC + 1 ≤ κ) (h : exp (-d) * a ≤ w) {x : ℝ}
    (hx : x ≤ b * exp (-κ * d)) :
    x * a ≤ b * w * exp (-(kappaC * d)) := by
  have h₁ : exp (-κ * d) ≤ exp (-d) * exp (-(kappaC * d)) := by
    rw [← exp_add, exp_le_exp]
    nlinarith
  calc
    _ ≤ b * (exp (-d) * exp (-(kappaC * d))) * a :=
      mul_le_mul_of_nonneg_right (hx.trans (mul_le_mul_of_nonneg_left h₁ hb)) ha
    _ = b * (exp (-d) * a) * exp (-(kappaC * d)) := by ring
    _ ≤ _ := by gcongr

open Classical in
/-- Both sums through a base point in Core `prop:r-local-terms`(iii).
The fourth power on the left pays for the points in the layer block. -/
theorem LowerTailDecay.sum_base_le (h : LowerTailDecay I f E κ r)
    (hE : 0 ≤ E) (hr : 0 ≤ r j) (hκ : kappaC + 1 ≤ κ)
    {z : (C.cells j hj).Idx} (hz : z ∈ ℓ.lowerLayerBases Ω hi hj) :
    (∑ k ∈ I ∩ ℓ.lowerTailTerms R hj z, ‖f k‖) * ((C.L : ℝ) ^ (i - j)) ^ 4 ≤
      (2 * E * cellTermWeight C.L (farFactor C.L) 1 1 i j +
        2 * r j * ((C.L : ℝ) ^ R.depth C j) ^ 4) * PolymerGrid.D7 := by
  have hi' := (mem_lowerLayerBases.1 hz).1
  have hL : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
  rw [lowerTailTerms, inter_union_distrib_left, add_mul]
  refine (mul_le_mul_of_nonneg_right (Contracted.Grid.sum_union_le' _ _
    (fun _ ↦ norm_nonneg _)) (by positivity)).trans ?_
  rw [add_mul]
  refine add_le_add (sum_domains (ℓ := ℓ) (z := z) (filter_subset _ _) _
    (mul_nonneg (by positivity) (cellTermWeight_nonneg (farFactor_nonneg _) zero_le_one i j)) ?_)
    (sum_domains (ℓ := ℓ) (z := z) (filter_subset _ _) _ (by positivity) ?_)
  · intro X hX hk
    obtain ⟨hx, hd⟩ := mem_filter.1 hX
    obtain ⟨-, hzX, hΛ⟩ := mem_filter.1 hx
    have ho := ℓ.Λ_subset_Ω j (hΛ (mem_pointsIn.1 hzX))
    exact split_rate (linSize_nonneg _) (by positivity) (by positivity) hκ
      (far_weight (lt_of_not_ge hd) ((ℓ.le_sc_iff.2 ho).trans_eq hi'.symm)
        ((cellLayer_pointCube (z := z) ho).trans hi'.symm)) (h.regular _ _ _ _ hk)
  · intro X hX hk
    obtain ⟨hx, hu⟩ := mem_filter.1 hX
    have hd := hi'.trans_lt (sc_lt_collectScale hu (mem_pointsIn.1 (mem_filter.1 hx).2.1))
    rw [CollectionRadii.collectScale] at hd
    refine split_rate (linSize_nonneg _) (by positivity) (by positivity) hκ ?_
      (h.remainder _ _ _ hk)
    exact (mul_le_of_le_one_left (by positivity)
      (exp_le_one_iff.2 (neg_nonpos.2 (linSize_nonneg _)))).trans
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hL (by omega)) _)


/-- The part of the constant of Core `lem:component-cost` for the two remaining
families. K bounds the series of R-terms after counting the fine base points. -/
def lowerTailConst (L : ℕ) (E K : ℝ) : ℝ :=
  (2 * E * cellTermConst L (farFactor L) 1 1 + 2 * K) * PolymerGrid.D7

theorem lowerTailConst_nonneg {K : ℝ} (hL : 1 ≤ j) (he : 0 ≤ E) (hk : 0 ≤ K) :
    0 ≤ lowerTailConst j E K := by
  have := cellTermConst_nonneg hL (farFactor_nonneg j) zero_le_one zero_le_one
  have := PolymerGrid.D7_pos
  unfold lowerTailConst
  positivity

/-- Core `prop:r-local-terms`(iii) on a body or part of a body. The base
points may be chosen separately for each reading. -/
theorem LowerTailDecay.sum_le (h : LowerTailDecay I f E κ r)
    (hE : 0 ≤ E) (hr : ∀ j, 0 ≤ r j) (hκ : kappaC + 1 ≤ κ)
    {K : ℝ} (hk : ∑ j : Fin n, r j * ((C.L : ℝ) ^ R.depth C j) ^ 4 ≤ K)
    (cover : ∀ k ∈ I, f k ≠ 0 → ∃ (i : Fin (n + 1)) (j : Fin n),
      ∃ z ∈ ℓ.lowerLayerBases Ω ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
        (j.isLt.le.trans ℓ.ord_le), k ∈ ℓ.lowerTailTerms R (j.isLt.le.trans ℓ.ord_le) z) :
    ∑ k ∈ I, ‖f k‖ ≤ lowerTailConst C.L E K * ℓ.lowerScaleCount Ω := by
  have hd := PolymerGrid.D7_pos
  refine sum_lower_of_base_bounds (fun j ↦ ℓ.lowerTailTerms R (j.isLt.le.trans ℓ.ord_le))
    (fun i j ↦ (2 * E * cellTermWeight C.L (farFactor C.L) 1 1 i j +
      2 * r j * ((C.L : ℝ) ^ R.depth C j) ^ 4) * PolymerGrid.D7)
    cover (fun _ _ _ _ hz ↦ h.sum_base_le hE (hr _) hκ hz) ?_ ?_
  · intro i j
    have := hr j
    have hw := cellTermWeight_nonneg (L := C.L) (β' := 1) (farFactor_nonneg C.L)
      zero_le_one i j
    positivity
  intro i
  rw [← sum_mul, sum_add_distrib, ← mul_sum, lowerTailConst]
  refine mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left
    (sum_cellTermWeight_le (by have := C.three_le_L; omega) (farFactor_nonneg _)
      zero_le_one zero_lt_one _ _) (by positivity)) ?_) hd.le
  simpa only [mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left hk zero_le_two

end Label

/-- The R-series in Core `prop:r-local-terms`(iii) at admissible couplings.
The right side depends only on the fixed data in `lem:collection-depth`, the
radii coefficients, the exponent and the growth constant, before choosing γ. -/
theorem ParameterSystem.IsAdmissible.sum_remainder_depth_le
    {a : AdmissibleConstants} {P : ParameterSystem} {ĝ : ℕ → ℝ} {n : ℕ}
    (h : P.IsAdmissible a ĝ) (hn : n ≤ P.k)
    (hγ : a.γ ≤ exp (-(1 / 2))) (hq₀ : 0 ≤ a.q₀) (hq₁ : 0 ≤ a.q₁)
    {R : CollectionRadii} {f c κ₀ : ℝ} (hf : 0 < f) (hc : 0 < c) (hκ : 6 < κ₀)
    (hρ₀ : ∀ j < n, R.ρ₀ j = P.α₀ j / f) (hρ₁ : ∀ j < n, R.ρ₁ j = P.α₁ j / f)
    (hρ₂ : ∀ j < n, R.ρ₂ j = c * R.ρ₀ j) :
    ∑ j : Fin n, ĝ j ^ κ₀ * ((P.L : ℝ) ^ R.depth P.toCubeSystem j) ^ 4 ≤
      R.depthConstant a.thresholdData P.toCubeSystem f c ^ 4 *
        ∑' m : ℕ, (a.cg * m) ^ (-(κ₀ - 4) / 2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h.sum_ref_rpow_le hn (p := κ₀ - 4) (by linarith)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have hj := j.isLt.le.trans hn
  have hg := h.ref_pos hj
  have hb := CollectionRadii.pow_depth_le h.stepNumbers hγ hq₀ hq₁ hf hc hj
    (hρ₀ _ j.isLt) (hρ₁ _ j.isLt) (hρ₂ _ j.isLt)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 4)
    (rpow_nonneg hg.le κ₀)).trans_eq ?_
  rw [div_pow, rpow_sub hg, rpow_ofNat, ParameterSystem.stepNumbers_ĝ]
  ring

end CoreLean.WilsonLoop

end
