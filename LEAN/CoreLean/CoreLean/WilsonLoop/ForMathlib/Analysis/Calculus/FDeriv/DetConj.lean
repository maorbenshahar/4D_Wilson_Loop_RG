import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.EquivGerm
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Determinant

/-!
# The Jacobian determinant under a linear change of the coordinates

* `ContinuousLinearEquiv.det_fderiv_of_comp_eventuallyEq_comp`: if a continuous linear equivalence
  `e` intertwines `f` near `x` and `g` near `e x`, their derivatives at these points have the same
  determinant.
-/

open Filter Topology

namespace ContinuousLinearEquiv

variable {𝕜 E E' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']

/-- **The Jacobian determinant is invariant under a linear change of the coordinates**: if
`g ∘ e = e ∘ f` near `x`, for a continuous linear equivalence `e`, the determinant of the derivative
of `g` at `e x` is that of the derivative of `f` at `x`. -/
theorem det_fderiv_of_comp_eventuallyEq_comp (e : E ≃L[𝕜] E') {f : E → E} {g : E' → E'} {x : E}
    (h : g ∘ e =ᶠ[𝓝 x] e ∘ f) : (fderiv 𝕜 g (e x)).det = (fderiv 𝕜 f x).det :=
  LinearMap.det_eq_of_semiconj e.toLinearEquiv fun X ↦
    (fderiv_apply_of_comp_eventuallyEq_comp e e h X).symm

end ContinuousLinearEquiv
