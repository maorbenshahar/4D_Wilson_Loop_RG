module

public import CoreLean.ULPG
public import CoreLean.WilsonLoop.Core.SummationNumbers

/-!
# The test of Schur for the bonds of one layer

An operator on the data of a sequence of domains (functions on the bonds of the layers) whose
entries decay exponentially in the distance `d` of `def:distance` is bounded in the norm
`‖μ‖₂² = Σ_c |μ(c)|²` between the bonds of one layer, uniformly in the sequence.  This is how the
Core passes from the entries of an operator to its norm `‖·‖₂` in the proofs of
`lem:unit-localised-positivity` and `lem:unit-second-entry`(ii).

## Main statements

* `sum_exp_neg_dF_le`: `Σ_{c' ∈ A} e^{-δd(c₋, c'₋)} ≤ 4c₁(½, 2δ)` for a set `A` of bonds of the
  layer of `c` (upstream's `WalkFamilies.row_sum_dF` and `WalkFamilies.sbond_row`, for a bond `c`
  which need not be in `A`).
* `sum_hs2_apply_le`: `Σ_{c ∈ A'} |(Xμ)(c)|² ≤ N (4C c₁(½, 2δ))² Σ_c |μ(c)|²` for `μ` supported on
  `A`, if the entries of `X` from `A` to `A'` are at most `C e^{-δd(c₋, c'₋)}` and `A`, `A'` are
  sets of bonds of one layer.

## References

* Core, `lem:summation`, `lem:unit-localised-positivity`, `lem:unit-second-entry`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceIndex WalkLocal WalkFamilies

variable {T : SeqDom} {A A' : Set (LBond T)} {n : ℕ} {δ : ℝ}

open Classical in
/-- **The sum of `e^{-δd}` over the bonds of one layer** (`lem:summation`): for a bond `c` of the
layer `n` and a set `A` of bonds of this layer, `Σ_{c' ∈ A} e^{-δd(c₋, c'₋)} ≤ 4c₁(½, 2δ)`, if
`RM ≥ r₁(½, 2δ)`. -/
theorem sum_exp_neg_dF_le (hA : ∀ c ∈ A, c.1.1 = n) (hRM : T.L ≤ T.R * T.L ^ T.mM) (hδ : 0 < δ)
    (hr : summationR1 T.L (1 / 2) (2 * δ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) {c : LBond T}
    (hc : c.1.1 = n) :
    ∑ c' ∈ Finset.univ.filter (· ∈ A), Real.exp (-(δ * T.dF (cm c) (cm c'))) ≤
      4 * summationC1 T.L (1 / 2) (2 * δ) := by
  have h := row_sum_dF (insert c A) n (Set.forall_mem_insert.2 ⟨hc, hA⟩) hRM (by positivity) hr c
    (Set.mem_insert c A)
  rw [mul_div_cancel_left₀ δ two_ne_zero] at h
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun c' hc' ↦ ?_)
    fun _ _ _ ↦ (Real.exp_pos _).le).trans h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
  exact Set.mem_insert_of_mem c hc'

variable {N : ℕ} [NeZero N]
  {X : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)}

open Classical in
/-- **The test of Schur for one layer** (Core, the proof of `lem:unit-second-entry`(ii)): if `A` and
`A'` are sets of bonds of one layer, the entries of the operator `X` from `A` to `A'` satisfy
`‖X[c, c'] Z‖ ≤ C e^{-δd(c₋, c'₋)} ‖Z‖`, and `RM ≥ r₁(½, 2δ)`, then
`Σ_{c ∈ A'} |(Xμ)(c)|² ≤ N (4C c₁(½, 2δ))² Σ_c |μ(c)|²` for every `μ` supported on `A`. -/
theorem sum_hs2_apply_le (hA : ∀ c ∈ A, c.1.1 = n) (hA' : ∀ c ∈ A', c.1.1 = n)
    (hRM : T.L ≤ T.R * T.L ^ T.mM) (hδ : 0 < δ)
    (hr : summationR1 T.L (1 / 2) (2 * δ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (hX : ∀ c ∈ A', ∀ c' ∈ A, ∀ Z,
      ‖entry X c c' Z‖ ≤ C * Real.exp (-(δ * T.dF (cm c) (cm c'))) * ‖Z‖)
    {μ : LBond T → Matrix (Fin N) (Fin N) ℂ} (hμ : ∀ c ∉ A, μ c = 0) :
    ∑ c ∈ Finset.univ.filter (· ∈ A'), hs2 (X μ c) ≤
      N * (4 * C * summationC1 T.L (1 / 2) (2 * δ)) ^ 2 * ∑ c, hs2 (μ c) := by
  have hsum {s : ℝ} (hs : s ≤ 4 * summationC1 T.L (1 / 2) (2 * δ)) :
      C * s ≤ 4 * C * summationC1 T.L (1 / 2) (2 * δ) :=
    (mul_le_mul_of_nonneg_left hs hC).trans_eq (by ring)
  have key := kernel_image_le (Finset.univ.filter (· ∈ A')) (Finset.univ.filter (· ∈ A)) (entry X)
    (fun c c' ↦ C * Real.exp (-(δ * T.dF (cm c) (cm c')))) (fun _ _ ↦ by positivity)
    (fun c hc c' hc' ↦ hX c (Finset.mem_filter.1 hc).2 c' (Finset.mem_filter.1 hc').2)
    (fun c hc ↦ by
      rw [← Finset.mul_sum]
      exact hsum (sum_exp_neg_dF_le hA hRM hδ hr (hA' c (Finset.mem_filter.1 hc).2)))
    (fun c' hc' ↦ by
      simp only [T.dF_comm _ (cm c')]
      rw [← Finset.mul_sum]
      exact hsum (sum_exp_neg_dF_le hA' hRM hδ hr (hA c' (Finset.mem_filter.1 hc').2))) μ
  rw [sum_hs2_filter A μ hμ]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun c _ ↦ ?_) key
  rw [apply_eq_sum_entry_supp X (Finset.univ.filter (· ∈ A)) μ fun c hc ↦
    hμ c fun h ↦ hc (Finset.mem_filter.2 ⟨Finset.mem_univ c, h⟩)]

end CoreLean.WilsonLoop
