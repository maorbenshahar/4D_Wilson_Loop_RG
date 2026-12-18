import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Weighted permutations of `ℓ^p` functions

For an equivalence `e : ι ≃ ι'` of finite index types and linear isometries `w i' : E ≃ₗᵢ[𝕜] F`,
`LinearIsometryEquiv.piLpCongr p e w` is the linear isometry `f ↦ (i' ↦ w i' (f (e.symm i')))` of
`PiLp p (fun _ : ι ↦ E)` onto `PiLp p (fun _ : ι' ↦ F)`: the permutation of the coordinates
(`LinearIsometryEquiv.piLpCongrLeft`) followed by the weights
(`LinearIsometryEquiv.piLpCongrRight`).  It is the `ℓ^p` form of the weighted permutations
`LinearEquiv.piCongr'` with constant fibres, as the pull-backs of the functions on the bonds of a
lattice along its symmetries are.

## Main definitions

* `LinearIsometryEquiv.piLpCongr p e w`: the weighted permutation `f ↦ w (f ∘ e.symm)`.

## Main statements

* `LinearIsometryEquiv.piLpCongr_apply`: `(piLpCongr p e w f) i' = w i' (f (e.symm i'))`.
* `LinearIsometryEquiv.piLpCongr_symm`: the inverse is the weighted permutation along `e.symm`
  with the inverse weights.
-/

open WithLp

noncomputable section

namespace LinearIsometryEquiv

variable (p : ENNReal) [Fact (1 ≤ p)] {𝕜 ι ι' E F : Type*} [Semiring 𝕜] [Fintype ι] [Fintype ι']
  [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F]

/-- **The weighted permutation of the `ℓ^p` functions** along an equivalence `e : ι ≃ ι'` of the
index types, with the weights `w i' : E ≃ₗᵢ[𝕜] F`: `f ↦ (i' ↦ w i' (f (e.symm i')))`, the
permutation `piLpCongrLeft` followed by the weights `piLpCongrRight`. -/
def piLpCongr (e : ι ≃ ι') (w : ι' → E ≃ₗᵢ[𝕜] F) :
    (PiLp p fun _ : ι ↦ E) ≃ₗᵢ[𝕜] PiLp p fun _ : ι' ↦ F :=
  (piLpCongrLeft p 𝕜 E e).trans (LinearIsometryEquiv.piLpCongrRight p w)

variable {p}

@[simp]
theorem piLpCongr_apply (e : ι ≃ ι') (w : ι' → E ≃ₗᵢ[𝕜] F) (f : PiLp p fun _ : ι ↦ E) (i' : ι') :
    (piLpCongr p e w f).ofLp i' = w i' (f.ofLp (e.symm i')) :=
  rfl

theorem piLpCongr_symm (e : ι ≃ ι') (w : ι' → E ≃ₗᵢ[𝕜] F) :
    (piLpCongr p e w).symm = piLpCongr p e.symm fun i ↦ (w (e i)).symm := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq]
  refine ofLp_injective p (funext fun i' ↦ ?_)
  obtain ⟨i, rfl⟩ := e.surjective i'
  simp

end LinearIsometryEquiv

end
