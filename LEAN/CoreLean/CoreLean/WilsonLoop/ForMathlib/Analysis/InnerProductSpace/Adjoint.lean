module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The adjoint of the operators of real Hilbert spaces as a real linear equivalence

Over `ℝ` the conjugation is trivial, so the adjoint `ContinuousLinearMap.adjoint`, a conjugate
linear isometric equivalence, is a real continuous linear equivalence
(`ContinuousLinearMap.realAdjoint`).  Read this way, the chain rule applies to it: the derivative
of `x ↦ A(x)^*` is the adjoint of the derivative of `A`
(`ContinuousLinearEquiv.comp_fderiv`).

The adjoints of scaled composites with a linear isometry are the scaled composites of the
adjoints, the adjoint of the isometry being its inverse (`LinearIsometryEquiv.adjoint_smul_comp`,
`LinearMap.smul_adjoint_comp_comp_smul_symm_comp`).

## Main definitions

* `ContinuousLinearMap.realAdjoint`: the adjoint `(V →L[ℝ] W) ≃L[ℝ] (W →L[ℝ] V)`.

## Main statements

* `ContDiffAt.adjoint`, `ContDiff.adjoint`, …: the adjoint of a `C^n` family of operators is
  `C^n`.
* `LinearIsometryEquiv.adjoint_smul_comp`: `(r • (e ∘ X))ᵀ = r • (Xᵀ ∘ e⁻¹)`.
* `LinearMap.smul_adjoint_comp_comp_smul_symm_comp`: `(r • (Xᵀ ∘ e))(s • (e⁻¹ ∘ X)) = r s XᵀX`.
-/

@[expose] public section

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

section ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → V →L[ℝ] W} {s : Set E}
  {x : E} {n : WithTop ℕ∞}

/-- **The adjoint of a `C^n` family of operators is `C^n`** (`ContinuousLinearMap.realAdjoint`). -/
theorem _root_.ContDiffWithinAt.adjoint (hA : ContDiffWithinAt ℝ n A s x) :
    ContDiffWithinAt ℝ n (fun y ↦ adjoint (A y)) s x :=
  (realAdjoint (V := V) (W := W)).comp_contDiffWithinAt_iff.2 hA

/-- **The adjoint of a `C^n` family of operators is `C^n`** (`ContinuousLinearMap.realAdjoint`). -/
theorem _root_.ContDiffAt.adjoint (hA : ContDiffAt ℝ n A x) :
    ContDiffAt ℝ n (fun y ↦ adjoint (A y)) x :=
  (realAdjoint (V := V) (W := W)).comp_contDiffAt_iff.2 hA

/-- **The adjoint of a `C^n` family of operators is `C^n`** (`ContinuousLinearMap.realAdjoint`). -/
theorem _root_.ContDiffOn.adjoint (hA : ContDiffOn ℝ n A s) :
    ContDiffOn ℝ n (fun y ↦ adjoint (A y)) s :=
  fun x hx ↦ (hA x hx).adjoint

/-- **The adjoint of a `C^n` family of operators is `C^n`** (`ContinuousLinearMap.realAdjoint`). -/
theorem _root_.ContDiff.adjoint (hA : ContDiff ℝ n A) : ContDiff ℝ n (fun y ↦ adjoint (A y)) :=
  (realAdjoint (V := V) (W := W)).comp_contDiff_iff.2 hA

end ContDiff

end ContinuousLinearMap

/-- **`(r • (e ∘ X))ᵀ = r • (Xᵀ ∘ e⁻¹)`** for a linear isometry `e`: the adjoint of `e` is its
inverse (`LinearIsometryEquiv.adjoint_toLinearMap_eq_symm`). -/
theorem LinearIsometryEquiv.adjoint_smul_comp {U V W : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) (X : U →ₗ[ℝ] V) (r : ℝ) :
    (r • (e.toLinearEquiv.toLinearMap ∘ₗ X)).adjoint =
      r • (X.adjoint ∘ₗ e.symm.toLinearEquiv.toLinearMap) := by
  rw [LinearEquiv.map_smulₛₗ, starRingEnd_apply, star_trivial, LinearMap.adjoint_comp,
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]

/-- **`(r • (Xᵀ ∘ e))(s • (e⁻¹ ∘ X)) = r s XᵀX`** for a linear equivalence `e`. -/
theorem LinearMap.smul_adjoint_comp_comp_smul_symm_comp {U V W : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : W ≃ₗ[ℝ] V) (X : U →ₗ[ℝ] V)
    (r s : ℝ) :
    (r • (X.adjoint ∘ₗ e.toLinearMap)) ∘ₗ (s • (e.symm.toLinearMap ∘ₗ X)) =
      (r * s) • (X.adjoint ∘ₗ X) := by
  ext x
  simp [smul_smul]
