module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.RCLike.Basic

/-!
# The derivative of a family of linear maps at a zero of its argument

For a family `A` of linear maps on a finite-dimensional space and a family `u` of vectors with
`u x = 0`, the derivative of `y ↦ A y (u y)` at `x` does not see the variation of `A`.

## Main statements

* `LinearMap.fderiv_apply_of_apply_eq_zero`: the derivative is that of `y ↦ A x (u y)`.

## Implementation notes

The family is differentiable as a family of continuous linear maps, which for an analytic family is
`analyticAt_toContinuousLinearMap_iff`.  For second derivatives, at a zero of second order, see
`fderiv_fderiv_bilin_of_right_eq_zero`.
-/

@[expose] public section

namespace LinearMap

variable {𝕜 X V W : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {A : X → V →ₗ[𝕜] W} {u : X → V} {x : X}

/-- **The derivative of `y ↦ A y (u y)` at a zero of `u`** is that of `y ↦ A x (u y)`: the family
of linear maps may be frozen. -/
theorem fderiv_apply_of_apply_eq_zero
    (hA : DifferentiableAt 𝕜 (fun y ↦ LinearMap.toContinuousLinearMap (A y)) x)
    (hu : DifferentiableAt 𝕜 u x) (h0 : u x = 0) :
    fderiv 𝕜 (fun y ↦ A y (u y)) x = fderiv 𝕜 (fun y ↦ A x (u y)) x := by
  have h := fderiv_clm_apply hA hu
  have h' := fderiv_clm_apply (differentiableAt_const (LinearMap.toContinuousLinearMap (A x))) hu
  simp only [h0, map_zero, add_zero, fderiv_fun_const, Pi.zero_apply] at h h'
  exact h.trans h'.symm

end LinearMap
