module

public import CoreLean.WilsonLoop.Proof.CollarOccurrences
public import CoreLean.WilsonLoop.Proof.StepGroupSize
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Polymer vertices without members

## Main statements

`rootedSumLE_polymer` counts vertices whose polymer contains a given cube.
`rootedSumLE_collar` applies the root reduction and adds the two totals.

## Implementation notes

Use any vertex type and restrict to the set `U` of interest. Its vertices are determined
by the polymer, the nonempty subset of fine cubes and the two sets of clusters. The count
allows dependencies between all these choices. No change to the step group is needed.

## References

[WL] `eq:vertex-constants`, `eq:polymer-activity`, `eq:count-conditions`, `eq:root-reduction`,
`prop:rooted-sums`(iv), `eq:collar-total`, `prop:collar-count`.
-/

@[expose] public section

open Finset Real SimpleGraph

noncomputable section

namespace CoreLean.WilsonLoop.Cubes

open _root_.CoreLean.PolymerGrid

variable {ι V : Type*} {m L : ℕ} {r c κ' ν Λ : ℝ}

/-- The nonempty subsets of fine cubes in [WL] `prop:rooted-sums`(iv). -/
theorem sum_exp_powerset_erase_empty [DecidableEq ι] (s : Finset ι) (κ' : ℝ) :
    ∑ Y ∈ s.powerset.erase ∅, exp (-κ' * #Y) = (1 + exp (-κ')) ^ #s - 1 := by
  rw [sum_erase_eq_sub (mem_powerset.mpr (empty_subset _))]
  have h := prod_one_add (f := fun _ : ι ↦ exp (-κ')) s
  simp only [prod_const] at h
  rw [h]
  simp [← exp_nat_mul, mul_comm (-κ')]

/-- The component factor in [WL] `prop:rooted-sums`(iv), for at most `L⁴ n` fine cubes. -/
theorem sum_exp_powerset_erase_empty_le [DecidableEq ι] (s : Finset ι) {n : ℕ}
    (hs : #s ≤ L ^ 4 * n) (hκ : (L : ℝ) ^ 4 * exp (-κ') ≤ 1) :
    ∑ Y ∈ s.powerset.erase ∅, exp (-κ' * #Y) ≤ (L : ℝ) ^ 4 * exp (-κ') * exp (2 * n) := by
  rw [sum_exp_powerset_erase_empty]
  let a := (L : ℝ) ^ 4 * exp (-κ')
  have ha : 0 ≤ a := by unfold a; positivity
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hp : (1 + exp (-κ')) ^ #s ≤ exp (a * n) := by
    have hp := prod_one_add_le_exp_sum s (f := fun _ ↦ exp (-κ')) (fun _ ↦ (exp_pos _).le)
    rw [prod_const, sum_const, nsmul_eq_mul] at hp
    refine hp.trans (exp_le_exp.mpr ?_)
    have h : (#s : ℝ) ≤ (L : ℝ) ^ 4 * n := by exact_mod_cast hs
    exact (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq (by unfold a; ring)
  refine (sub_le_sub_right hp 1).trans ((exp_sub_one_le_mul_exp _).trans ?_)
  calc
    a * n * exp (a * n) ≤ a * exp n * exp n := by
      have hne : (n : ℝ) ≤ exp n :=
        (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hne ha)
        (exp_le_exp.mpr (mul_le_of_le_one_left hn hκ)) (exp_pos _).le (by positivity)
    _ = _ := by rw [mul_assoc, ← exp_add, two_mul]

/-- The absorption condition in [WL] `prop:collar-count` for the constant of Core
`lem:fluctuation-kp`. -/
theorem collar_cost_le_one {κ : ℝ} (hκ : 1 ≤ κ) :
    (6 * exp 1 + 1) * cKP κ + 1 / 800 ≤ 1 := by
  have h : exp (-4 * κ) ≤ 1 / 4 := by
    rw [show -4 * κ = -(4 * κ) by ring, exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
    linarith [add_one_le_exp (4 * κ)]
  unfold cKP
  have h' := mul_le_mul (show 6 * exp 1 + 1 ≤ 19 by linarith [exp_one_lt_three])
    h (exp_pos _).le (by norm_num)
  linarith

/-- After paying for both cluster sums and the fine cubes, one component retains
rate `r - 3` ([WL] `prop:collar-count`). -/
theorem component_factor_le (hc : (6 * exp 1 + 1) * c + 1 / 800 ≤ 1) (n : ℕ) :
    exp (-(r - c - 1 / 800) * n) * exp (2 * n) *
      exp (2 * exp 1 * c * n) * exp (4 * exp 1 * c * n) ≤ exp (-(r - 3) * n) := by
  rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n)]

/-- The spare two units of decay in [WL] `prop:rooted-sums`(iv). The sharper
`PolymerGrid.sum_animal_weights` already counts the same wall-connected sets. -/
theorem sum_exp_connected_le [NeZero m] (hr : 10 ≤ r) (x : Cube m) (s : Finset (Finset (Cube m)))
    (hs : ∀ M ∈ s, x ∈ M ∧ IsConn M) :
    ∑ M ∈ s, exp (-(r - 5) * #M) ≤ 1 := by
  have h := sum_animal_weights s (fun M hM ↦ (isConn_iff M).mp (hs M hM).2)
    x (x := r - 5) (by linarith [log_two_lt_d9])
  rw [filter_true_of_mem (fun M _ ↦ (hs M.val M.property).1), univ_eq_attach] at h
  exact (sum_attach s (fun M ↦ exp (-(r - 5) * #M))).symm.trans_le
    (h.trans (by norm_num))

/-- The prefactor for a vertex without members under [WL] `eq:count-conditions`. -/
theorem exp_reserve_le_two (hΛ : 1 ≤ Λ) (hν : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) :
    exp (198 * ν) ≤ 2 := by
  have hν' : ν ≤ 1 / (1.2 * 10 ^ 6) := hν.trans
    (one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num) hΛ))
  rw [← exp_log (by norm_num : (0 : ℝ) < 2), exp_le_exp]
  linarith [log_two_gt_d9]

variable {B B₀ : Multiset (Finset (Cube m)) → ℝ}
  {Y : V → Finset ι} {T T' : V → Finset (Multiset (Finset (Cube m)))}

/-- The display after [WL] `eq:root-reduction` with no members and the extra
collar factor of `prop:collar-count`. Here `Y` records the union of the fine cubes. -/
def polymerMajorant (B B₀ : Multiset (Finset (Cube m)) → ℝ) (ν a r c κ' : ℝ)
    (M : Finset (Cube m)) (Y : Finset ι) (T T' : Finset (Multiset (Finset (Cube m)))) : ℝ :=
  exp (198 * ν) * a * exp (-(r - c - 1 / 800) * #M) * exp (-κ' * #Y) *
    (∏ Γ ∈ T, weightedCharge (linkArgument B Γ) Γ) *
    ∏ Γ ∈ T', weightedCharge (2 * (B Γ + B₀ Γ)) Γ

/-- Sum the three independent upper bounds at fixed polymer, as in the proof of
[WL] `prop:collar-count`. Injectivity prevents counting the same data twice. -/
theorem sum_polymerMajorant_le {a : ℝ} (ha : 0 ≤ a) (M : Finset (Cube m)) (F : Finset ι)
    (hF : #F ≤ L ^ 4 * #M) (hκ : (L : ℝ) ^ 4 * exp (-κ') ≤ 1)
    (hc : (6 * exp 1 + 1) * c + 1 / 800 ≤ 1)
    (hB : WeightedClusterBound M B (c * #M)) (hB₀ : WeightedClusterBound M B₀ (c * #M))
    (hx : ∀ Γ, ClusterNotSim Γ M → linkArgument B Γ ≤ 1)
    (he : ∀ Γ, ClusterNotSim Γ M → exp (2 * (B Γ + B₀ Γ)) ≤ exp 1)
    (s : Finset V) (hi : Set.InjOn (fun v ↦ (Y v, T v, T' v)) s)
    (hy : ∀ v ∈ s, (Y v).Nonempty ∧ Y v ⊆ F)
    (ht : ∀ v ∈ s, ∀ Γ ∈ T v, ClusterNotSim Γ M)
    (ht' : ∀ v ∈ s, ∀ Γ ∈ T' v, ClusterNotSim Γ M) :
    ∑ v ∈ s, polymerMajorant B B₀ ν a r c κ' M (Y v) (T v) (T' v) ≤
      exp (198 * ν) * a * ((L : ℝ) ^ 4 * exp (-κ')) * exp (-(r - 3) * #M) := by
  classical
  let D := exp (198 * ν) * a * exp (-(r - c - 1 / 800) * #M)
  let f := fun y : Finset ι ↦ exp (-κ' * #y)
  let l := fun t : Finset (Multiset (Finset (Cube m))) ↦
    ∏ Γ ∈ t, weightedCharge (linkArgument B Γ) Γ
  let j := fun t : Finset (Multiset (Finset (Cube m))) ↦
    ∏ Γ ∈ t, weightedCharge (2 * (B Γ + B₀ Γ)) Γ
  have hl (t) : 0 ≤ l t := by
    refine prod_nonneg fun Γ _ ↦ ?_
    have := hB.nonneg Γ
    unfold weightedCharge linkArgument
    positivity
  have hj (t) : 0 ≤ j t := by
    refine prod_nonneg fun Γ _ ↦ ?_
    have := hB.nonneg Γ
    have := hB₀.nonneg Γ
    unfold weightedCharge
    positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hf (y) : 0 ≤ f y := (exp_pos _).le
  have hlink := hB.sum_link_le hx (s.image T) (by
    rintro _ h
    obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    exact ht v hv)
  have hcol := hB.sum_collar_le hB₀ he (s.image T') (by
    rintro _ h
    obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    exact ht' v hv)
  let P := F.powerset.erase ∅
  calc
    _ ≤ ∑ z ∈ P ×ˢ (s.image T ×ˢ s.image T'), D * f z.1 * l z.2.1 * j z.2.2 := by
      refine sum_le_sum_of_injOn _ hi ?_ (fun _ _ ↦ le_rfl) ?_
      · intro z hz
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
        exact mem_product.mpr ⟨mem_erase.mpr ⟨(hy v hv).1.ne_empty,
          mem_powerset.mpr (hy v hv).2⟩,
          mem_product.mpr ⟨mem_image_of_mem T hv, mem_image_of_mem T' hv⟩⟩
      · exact fun _ _ _ ↦ mul_nonneg (mul_nonneg (mul_nonneg hD (hf _)) (hl _)) (hj _)
    _ = D * (∑ y ∈ P, f y) * (∑ t ∈ s.image T, l t) * (∑ t ∈ s.image T', j t) := by
      simp only [sum_product, ← mul_sum, ← sum_mul]
    _ ≤ D * ((L : ℝ) ^ 4 * exp (-κ') * exp (2 * #M)) *
        exp (2 * exp 1 * c * #M) * exp (4 * exp 1 * c * #M) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
        (sum_exp_powerset_erase_empty_le F hF hκ) hD) hlink
        (sum_nonneg fun t _ ↦ hl t) (by positivity)) hcol
          (sum_nonneg fun t _ ↦ hj t) (by positivity)
    _ ≤ _ := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (component_factor_le (r := r) hc #M) (by positivity))
      unfold D
      ring

variable [NeZero m] {U : Set V} {M : V → Finset (Cube m)} {F : Finset (Cube m) → Finset ι}
  {K : V → Finset (Cube m)} {w b g : V → ℝ}
  (hΛ : 1 ≤ Λ) (hν : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hr : 10 ≤ r)
  (hκ : (L : ℝ) ^ 4 * exp (-κ') ≤ 1) (hc : (6 * exp 1 + 1) * c + 1 / 800 ≤ 1)
  (hi : Set.InjOn (fun v ↦ (M v, Y v, T v, T' v)) U)
  (hm : ∀ v ∈ U, IsConn (M v))
  (hF : ∀ v ∈ U, #(F (M v)) ≤ L ^ 4 * #(M v))
  (hy : ∀ v ∈ U, (Y v).Nonempty ∧ Y v ⊆ F (M v))
  (ht : ∀ v ∈ U, ∀ Γ ∈ T v, ClusterNotSim Γ (M v))
  (ht' : ∀ v ∈ U, ∀ Γ ∈ T' v, ClusterNotSim Γ (M v))
  (hB : ∀ v ∈ U, WeightedClusterBound (M v) B (c * #(M v)))
  (hB₀ : ∀ v ∈ U, WeightedClusterBound (M v) B₀ (c * #(M v)))
  (hx : ∀ v ∈ U, ∀ Γ, ClusterNotSim Γ (M v) → linkArgument B Γ ≤ 1)
  (he : ∀ v ∈ U, ∀ Γ, ClusterNotSim Γ (M v) → exp (2 * (B Γ + B₀ Γ)) ≤ exp 1)

include hΛ hν hr hκ hc hi hm hF hy ht ht' hB hB₀ hx he

/-- [WL] `prop:rooted-sums`(iv) at a cube of the polymer, for any amplitude and
any subclass of the vertices without members. -/
theorem rootedSumLE_polymer {a : ℝ} (ha : 0 ≤ a) {p : V → Prop}
    (hw : ∀ v ∈ U, p v → w v * exp (2 * b v + g v) ≤
      polymerMajorant B B₀ ν a r c κ' (M v) (Y v) (T v) (T' v)) :
    RootedSumLE M (fun v ↦ v ∈ U ∧ p v) (fun v ↦ w v * exp (2 * b v + g v))
      (2 * a * (L : ℝ) ^ 4 * exp (-κ')) := by
  classical
  intro x s hs
  let A := exp (198 * ν) * a * ((L : ℝ) ^ 4 * exp (-κ'))
  have hA : 0 ≤ A := by unfold A; positivity
  have hu (v) (hv : v ∈ s) := (hs v hv).2.1
  have hconn : ∀ P ∈ s.image M, x ∈ P ∧ IsConn P := by
    intro P hP
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hP
    exact ⟨(hs v hv).1, hm v (hu v hv)⟩
  rw [← sum_fiberwise_of_maps_to (g := M) (t := s.image M)
    (fun v hv ↦ mem_image_of_mem M hv)]
  calc
    _ ≤ ∑ P ∈ s.image M, A * exp (-(r - 5) * #P) := by
      refine sum_le_sum fun P hP ↦ ?_
      obtain ⟨u, hu', rfl⟩ := mem_image.mp hP
      have huU := hu u hu'
      have hv (v) (h : v ∈ s.filter fun i ↦ M i = M u) : v ∈ U ∧ M v = M u :=
        ⟨hu v (mem_filter.mp h).1, (mem_filter.mp h).2⟩
      refine le_trans (sum_le_sum fun v h ↦ ?_) (le_trans
        (sum_polymerMajorant_le (ν := ν) (r := r) (Y := Y) (T := T) (T' := T')
          ha (M u) _ (hF u huU) hκ hc (hB u huU) (hB₀ u huU) (hx u huU) (he u huU)
          _ ?_ ?_ ?_ ?_) ?_)
      · have hv' := (hs v (mem_filter.mp h).1).2
        simpa only [(hv v h).2] using hw v hv'.1 hv'.2
      · intro v hv' v' hv'' heq
        exact hi (hv v hv').1 (hv v' hv'').1
          (Prod.ext ((hv v hv').2.trans (hv v' hv'').2.symm) heq)
      · intro v h
        simpa only [(hv v h).2] using hy v (hv v h).1
      · intro v h
        simpa only [(hv v h).2] using ht v (hv v h).1
      · intro v h
        simpa only [(hv v h).2] using ht' v (hv v h).1
      · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) hA
    _ ≤ A := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right hA (sum_exp_connected_le hr x _ hconn)
    _ ≤ _ := by
      rw [mul_assoc (2 * a)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (exp_reserve_le_two hΛ hν) ha) (by positivity)

/-- The ordinary and collar totals for the vertices without members in [WL]
`prop:rooted-sums`(iv) and `eq:collar-total`. The input `hred` is `eq:root-reduction`
in the form that transports any uniform bound on the sums at polymer cubes.
With the other two classes the condition is `Eα + E'α + Eβ + Eo ≤ ν / 2`. -/
theorem rootedSumLE_collar {Croot ca ρ ϖ : ℝ} (ha : 0 ≤ ca * ρ) (hϖ : 0 ≤ ϖ)
    (N : Finset (Cube m))
    (hred : ∀ (p : V → Prop) (E : ℝ),
      RootedSumLE M (fun v ↦ v ∈ U ∧ p v) (fun v ↦ w v * exp (2 * b v + g v)) E →
      RootedSumLE K (fun v ↦ v ∈ U ∧ p v) (fun v ↦ w v * exp (2 * b v)) (Croot * E))
    (hplain : ∀ v ∈ U, ¬(∃ x ∈ M v, x ∈ N) → w v * exp (2 * b v + g v) ≤
      polymerMajorant B B₀ ν (ca * ρ) r c κ' (M v) (Y v) (T v) (T' v))
    (hcollar : ∀ v ∈ U, (∃ x ∈ M v, x ∈ N) → w v * exp (2 * b v + g v) ≤
      polymerMajorant B B₀ ν ϖ r c κ' (M v) (Y v) (T v) (T' v)) :
    RootedSumLE K (fun v ↦ v ∈ U ∧ ¬(∃ x ∈ M v, x ∈ N)) (fun v ↦ w v * exp (2 * b v))
        (2 * Croot * ca * (L : ℝ) ^ 4 * exp (-κ') * ρ) ∧
    RootedSumLE K (fun v ↦ v ∈ U ∧ ∃ x ∈ M v, x ∈ N) (fun v ↦ w v * exp (2 * b v))
        (2 * Croot * (L : ℝ) ^ 4 * exp (-κ') * ϖ) ∧
    RootedSumLE K (· ∈ U) (fun v ↦ w v * exp (2 * b v))
      (2 * Croot * ca * (L : ℝ) ^ 4 * exp (-κ') * ρ +
        2 * Croot * (L : ℝ) ^ 4 * exp (-κ') * ϖ) := by
  let d := fun v ↦ ∃ x ∈ M v, x ∈ N
  have h (p : V → Prop) (a : ℝ) (ha : 0 ≤ a)
      (hw : ∀ v ∈ U, p v → w v * exp (2 * b v + g v) ≤
        polymerMajorant B B₀ ν a r c κ' (M v) (Y v) (T v) (T' v)) :=
    hred p _ (rootedSumLE_polymer hΛ hν hr hκ hc hi hm hF hy ht ht' hB hB₀ hx he ha hw)
  have h₁ := h (¬d ·) _ ha hplain
  have h₂ := h d _ hϖ hcollar
  rw [show Croot * (2 * (ca * ρ) * (L : ℝ) ^ 4 * exp (-κ')) =
    2 * Croot * ca * L ^ 4 * exp (-κ') * ρ by ring] at h₁
  rw [show Croot * (2 * ϖ * (L : ℝ) ^ 4 * exp (-κ')) =
    2 * Croot * L ^ 4 * exp (-κ') * ϖ by ring] at h₂
  refine ⟨h₁, h₂, fun x s hs ↦ ?_⟩
  refine le_trans (le_of_eq (sum_congr rfl ?_))
    ((h₁.indicator_mul.add h₂.indicator_mul) x s fun v hv ↦ ⟨(hs v hv).1, trivial⟩)
  intro v hv
  simp only [Set.indicator_of_mem (hs v hv).2]

end CoreLean.WilsonLoop.Cubes
