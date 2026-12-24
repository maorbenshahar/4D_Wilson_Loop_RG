module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.FiniteDimension
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSesq

/-!
# Operator bounds for compositions and adjoints on real forms

## Main statements

* `LinearMap.norm_comp_le_of_bounds` combines operator bounds on two factors.
* `RealForm.exists_norm_adjoint_le` uses real linearity of the adjoint on the space of
  continuous maps. This allows the cell norm to differ from the Hilbert norm in
  Supplement `S-prop:top-level` (d).
-/

@[expose] public section

noncomputable section

/-- Multiply bounds on the operator norms of maps between finite-dimensional cells. -/
theorem LinearMap.norm_comp_le_of_bounds {𝕜 U V W : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] [FiniteDimensional 𝕜 U]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] {S : V →ₗ[𝕜] W} {T : U →ₗ[𝕜] V}
    {a b : ℝ} (hS : ‖LinearMap.toContinuousLinearMap S‖ ≤ a)
    (hT : ‖LinearMap.toContinuousLinearMap T‖ ≤ b) :
    ‖LinearMap.toContinuousLinearMap (S ∘ₗ T)‖ ≤ a * b :=
  (ContinuousLinearMap.opNorm_comp_le (LinearMap.toContinuousLinearMap S)
    (LinearMap.toContinuousLinearMap T)).trans
    (mul_le_mul hS hT (norm_nonneg _) ((norm_nonneg _).trans hS))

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
        rw [← Complex.coe_smul, RealForm.adjoint_smul]
        simp
        rfl }
  exact ⟨_, norm_nonneg _, fun T ↦ (op u).le_opNorm (op T)⟩
