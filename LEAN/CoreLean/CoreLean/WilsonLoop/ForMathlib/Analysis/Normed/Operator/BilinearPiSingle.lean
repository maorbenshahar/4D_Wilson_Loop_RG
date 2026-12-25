module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# A bilinear map of a finite product as the double sum of its entries

For a continuous bilinear map `B` of a finite product `Π i, E i` of normed spaces, the entries
are the bilinear maps `(X, Y) ↦ B (δ_i X) (δ_j Y)` of `E i × E j`, `δ_i X = Pi.single i X`, and
`B u v = Σ_{i, j} B (δ_i u(i)) (δ_j v(j))`. If `B` vanishes as soon as one of its arguments
vanishes on a set `s`, the double sum runs over `s`.

In BALABAN_CORE.tex, lem:remainder-local(iii), the operator `𝒬(Y; A)` on the functions on the
bonds is written through its entries `𝒬(Y; A)(b, b')`, `⟨A, 𝒬 A⟩ = Σ_{b, b'} 𝒬(b, b')(A(b), A(b'))`,
and the entries vanish unless `b, b' ∈ Y`.

A Mathlib candidate, for `Mathlib/Analysis/Normed/Operator/Bilinear.lean`.

## Main statements

* `ContinuousLinearMap.apply_apply_eq_sum_sum_single`: `B u v = Σ_{i, j} B (δ_i u(i)) (δ_j v(j))`.
* `ContinuousLinearMap.apply_apply_eq_sum_sum_single_of_eq_zero`: the same sum over `s`.
-/

@[expose] public section

open Finset

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace ContinuousLinearMap

/-- **A bilinear map of a finite product is the double sum of its entries**:
`B u v = Σ_{i, j} B (δ_i u(i)) (δ_j v(j))`. -/
theorem apply_apply_eq_sum_sum_single (B : (Π i, E i) →L[𝕜] (Π i, E i) →L[𝕜] F)
    (u v : Π i, E i) :
    B u v = ∑ i, ∑ j, B (Pi.single i (u i)) (Pi.single j (v j)) := by
  conv_lhs => rw [← univ_sum_single u, ← univ_sum_single v]
  simp only [map_sum, _root_.sum_apply]
  exact sum_comm

-- `Fintype ι` is used: the norm of `Π i, E i` needs it, which the linter does not see.
set_option linter.unusedFintypeInType false in
/-- **A bilinear map of a finite product which vanishes off a set `s` is the double sum of its
entries over `s`**: if `B u = 0` and `B w u = 0` for every `u` which vanishes on `s`, then
`B u v = Σ_{i, j ∈ s} B (δ_i u(i)) (δ_j v(j))`. -/
theorem apply_apply_eq_sum_sum_single_of_eq_zero (B : (Π i, E i) →L[𝕜] (Π i, E i) →L[𝕜] F)
    {s : Finset ι} (hl : ∀ u : Π i, E i, (∀ i ∈ s, u i = 0) → B u = 0)
    (hr : ∀ w u : Π i, E i, (∀ i ∈ s, u i = 0) → B w u = 0) (u v : Π i, E i) :
    B u v = ∑ i ∈ s, ∑ j ∈ s, B (Pi.single i (u i)) (Pi.single j (v j)) := by
  have hsingle : ∀ i ∉ s, ∀ X : E i, ∀ k ∈ s, Pi.single i X k = 0 := fun i hi X k hk ↦
    Pi.single_eq_of_ne (by rintro rfl; exact hi hk) X
  rw [apply_apply_eq_sum_sum_single, ← sum_subset (subset_univ s) fun i _ hi ↦ ?_]
  · refine sum_congr rfl fun i _ ↦ (sum_subset (subset_univ s) fun j _ hj ↦ ?_).symm
    exact hr _ _ (hsingle j hj _)
  · rw [hl _ (hsingle i hi _)]
    simp

end ContinuousLinearMap
