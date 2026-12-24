module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The quadratic form `‖x‖²` of a real inner product space

`LinearMap.BilinMap.toQuadraticMap (innerₗ V)` is the quadratic form `x ↦ ⟨x, x⟩ = ‖x‖²` of a real
inner product space `V`.  It is positive definite and its polar form is the inner product.

## Main statements

* `InnerProductSpace.posDef_toQuadraticMap_innerₗ`,
  `InnerProductSpace.associated_toQuadraticMap_innerₗ`.
-/

@[expose] public section

namespace InnerProductSpace

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The quadratic form `‖x‖²` of a real inner product space is positive definite. -/
theorem posDef_toQuadraticMap_innerₗ :
    (LinearMap.BilinMap.toQuadraticMap (innerₗ V)).PosDef := fun x hx ↦ by
  rw [LinearMap.BilinMap.toQuadraticMap_apply, innerₗ_apply_apply]
  exact real_inner_self_pos.2 hx

/-- The polar form of `‖x‖²` is the inner product. -/
@[simp]
theorem associated_toQuadraticMap_innerₗ :
    QuadraticMap.associated (LinearMap.BilinMap.toQuadraticMap (innerₗ V)) = innerₗ V :=
  QuadraticMap.associated_left_inverse _ fun x y ↦ by simp [real_inner_comm]

end InnerProductSpace
