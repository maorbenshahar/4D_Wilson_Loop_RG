import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.FiniteDimension
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSesq

/-!
# Operator bounds for adjoints on real forms

## Main statements

* `RealForm.exists_norm_adjoint_le` uses real linearity of the adjoint on the space of
  continuous maps. This allows the cell norm to differ from the Hilbert norm.
-/

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] (e : RealForm E V)

local notation "op" T:max => LinearMap.toContinuousLinearMap T

/-- The adjoint for an extended inner product is bounded in the given operator norms.
These need not be the norms induced by the extended inner products. -/
theorem RealForm.exists_norm_adjoint_le {F W : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup W]
    [NormedSpace ℂ W] [FiniteDimensional ℂ W] (f : RealForm F W) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : V →ₗ[ℂ] W, ‖op (e.adjoint f T)‖ ≤ A * ‖op T‖ := by
  let u : (V →L[ℂ] W) →ₗ[ℝ] (W →L[ℂ] V) :=
    { toFun := fun T ↦ op (e.adjoint f T.toLinearMap)
      map_add' := fun T S ↦ by simp [RealForm.adjoint_add]
      map_smul' := fun r T ↦ by
        change op (e.adjoint f (r • T.toLinearMap)) = r • op (e.adjoint f T.toLinearMap)
        rw [← Complex.coe_smul, RealForm.adjoint_smul, Complex.conj_ofReal,
          map_smul, Complex.coe_smul] }
  exact ⟨_, norm_nonneg _, fun T ↦ (op u).le_opNorm (op T)⟩
