import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The adjoint of the operators of real Hilbert spaces as a real linear equivalence

Over `ℝ` the conjugation is trivial, so the adjoint `ContinuousLinearMap.adjoint`, a conjugate
linear isometric equivalence, is a real continuous linear equivalence
(`ContinuousLinearMap.realAdjoint`).  Read this way, the chain rule applies to it: the derivative
of `x ↦ A(x)^*` is the adjoint of the derivative of `A`
(`ContinuousLinearEquiv.comp_fderiv`).

## Main definitions

* `ContinuousLinearMap.realAdjoint`: the adjoint `(V →L[ℝ] W) ≃L[ℝ] (W →L[ℝ] V)`.
-/

namespace ContinuousLinearMap

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- **The adjoint of the operators of real Hilbert spaces** as a real continuous linear
equivalence (`ContinuousLinearMap.adjoint`, whose conjugation is trivial over `ℝ`). -/
noncomputable def realAdjoint : (V →L[ℝ] W) ≃L[ℝ] (W →L[ℝ] V) where
  toFun := adjoint
  invFun := adjoint
  map_add' := map_add _
  map_smul' r T := by simp
  left_inv := adjoint_adjoint
  right_inv := adjoint_adjoint
  continuous_toFun := adjoint.continuous
  continuous_invFun := adjoint.continuous

@[simp]
theorem realAdjoint_apply (T : V →L[ℝ] W) : realAdjoint T = adjoint T :=
  rfl

@[simp]
theorem realAdjoint_symm_apply (T : W →L[ℝ] V) : realAdjoint.symm T = adjoint T :=
  rfl

end ContinuousLinearMap
