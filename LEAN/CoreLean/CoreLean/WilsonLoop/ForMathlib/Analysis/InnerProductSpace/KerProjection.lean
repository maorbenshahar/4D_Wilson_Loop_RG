import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The orthogonal projection onto the kernel of a map with `T T^*` invertible

For a linear map `T : E → F` of finite-dimensional inner product spaces with `T T^*` invertible
(that is, `T` onto), `1 - T^*(T T^*)⁻¹ T` is the orthogonal projection onto `ker T`
(`LinearMap.id_sub_adjoint_comp_ringInverse_comp_eq_starProjection`): it maps into `ker T`, and
what it removes lies in the range of `T^*`, which is `(ker T)ᗮ`.  So it kills exactly the vectors
of `(ker T)ᗮ`, the vectors orthogonal to every `δ` with `T δ = 0`
(`LinearMap.id_sub_adjoint_comp_ringInverse_comp_apply_eq_zero_iff`).  The inverse is
`Ring.inverse`, total on `Module.End`.

## Main statements

* `LinearMap.id_sub_adjoint_comp_ringInverse_comp_eq_starProjection`:
  `1 - T^*(T T^*)⁻¹ T = P_{ker T}`.
* `LinearMap.id_sub_adjoint_comp_ringInverse_comp_apply_eq_zero_iff`: it kills `x` iff
  `x ∈ (ker T)ᗮ`.
-/

open Submodule
open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
  {T : E →ₗ[𝕜] F}

/-- **`1 - T^*(T T^*)⁻¹ T` is the orthogonal projection onto `ker T`**, for `T T^*` invertible:
`T(x - T^*(T T^*)⁻¹ T x) = 0`, and `T^*(T T^*)⁻¹ T x` lies in the range of `T^*`, which is
`(ker T)ᗮ` (`LinearMap.orthogonal_ker`). -/
theorem id_sub_adjoint_comp_ringInverse_comp_eq_starProjection (hT : IsUnit (T ∘ₗ adjoint T)) :
    LinearMap.id - adjoint T ∘ₗ Ring.inverse (T ∘ₗ adjoint T) ∘ₗ T =
      ((ker T).starProjection : E →ₗ[𝕜] E) := by
  refine LinearMap.ext fun x ↦ (eq_starProjection_of_mem_orthogonal ?_ ?_).symm
  · have h := congrArg (fun S : Module.End 𝕜 F ↦ S (T x)) (Ring.mul_inverse_cancel _ hT)
    simp only [mul_apply_eq_comp, one_apply_eq_self] at h
    rw [mem_ker, LinearMap.sub_apply, id_apply, map_sub, comp_apply, comp_apply,
      ← comp_apply T (adjoint T), h, sub_self]
  · rw [LinearMap.sub_apply, id_apply, sub_sub_cancel, orthogonal_ker]
    exact mem_range_self _ _

/-- **`1 - T^*(T T^*)⁻¹ T` kills exactly `(ker T)ᗮ`**, for `T T^*` invertible: it is the orthogonal
projection onto `ker T` (`id_sub_adjoint_comp_ringInverse_comp_eq_starProjection`). -/
theorem id_sub_adjoint_comp_ringInverse_comp_apply_eq_zero_iff (hT : IsUnit (T ∘ₗ adjoint T))
    {x : E} :
    (LinearMap.id - adjoint T ∘ₗ Ring.inverse (T ∘ₗ adjoint T) ∘ₗ T : E →ₗ[𝕜] E) x = 0 ↔
      x ∈ (ker T)ᗮ := by
  rw [id_sub_adjoint_comp_ringInverse_comp_eq_starProjection hT, ContinuousLinearMap.coe_coe,
    starProjection_apply_eq_zero_iff]

end LinearMap
