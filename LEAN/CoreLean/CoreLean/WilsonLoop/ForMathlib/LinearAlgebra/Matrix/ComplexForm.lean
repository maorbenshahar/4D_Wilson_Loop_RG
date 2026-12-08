import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The matrix of a complex-valued real bilinear form in a basis

A continuous real bilinear form `Q : E →L[ℝ] E →L[ℝ] ℂ` with complex values and a complex-valued
real functional `v : E →L[ℝ] ℂ` have, in a basis `b` of `E`, the matrix `(Q(bᵢ, bⱼ))ᵢⱼ` and the
coordinates `(v(bᵢ))ᵢ`.  These are complex linear in `(Q, v)`, and for a finite basis the matrix
is a continuous complex linear equivalence between the forms and the matrices.  The forms are those
of the complex Gaussian measures of the Core (`lem:complex-gaussian`,
`CoreLean/WilsonLoop/ForMathlib/Probability/ComplexGaussian.lean`), and the matrices those of
upstream's matrix version (`CoreLean.ComplexGauss`).

## Main definitions

* `Module.Basis.complexFormMatrix b Q`: the matrix `(Q(bᵢ, bⱼ))ᵢⱼ`.
* `Module.Basis.complexCoords b v`: the vector `(v(bᵢ))ᵢ`.
* `Module.Basis.complexFormCoordsL b`: `(Q, v) ↦ (Q_b, v_b)`, a continuous complex linear map.
* `Module.Basis.complexFormOfMatrixL b`: the form `(x, y) ↦ Σᵢⱼ Mᵢⱼ xᵢ yⱼ` of a matrix `M`.
* `Module.Basis.complexFormMatrixEquiv b`: for a finite basis, `Q ↦ Q_b` as a continuous complex
  linear equivalence, with inverse `complexFormOfMatrixL b`.
-/

open Complex

noncomputable section

namespace Module.Basis

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Basis ι ℝ E)

/-- The matrix `(Q(bᵢ, bⱼ))ᵢⱼ` of a complex form in a basis `b`. -/
def complexFormMatrix (Q : E →L[ℝ] E →L[ℝ] ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ Q (b i) (b j)

/-- The coordinates `(v(bᵢ))ᵢ` of a complex functional in a basis `b`. -/
def complexCoords (v : E →L[ℝ] ℂ) : ι → ℂ :=
  fun i ↦ v (b i)

/-- The entries of `complexFormMatrix`. -/
@[simp]
theorem complexFormMatrix_apply (Q : E →L[ℝ] E →L[ℝ] ℂ) (i j : ι) :
    b.complexFormMatrix Q i j = Q (b i) (b j) :=
  rfl

/-- The entries of `complexCoords`. -/
@[simp]
theorem complexCoords_apply (v : E →L[ℝ] ℂ) (i : ι) : b.complexCoords v i = v (b i) :=
  rfl

/-- **The coordinates of a form and a functional** in a basis `b`, `(Q, v) ↦ (Q_b, v_b)`, a
continuous `ℂ`-linear map to the parameter space `(ι → ι → ℂ) × (ι → ℂ)`. -/
def complexFormCoordsL :
    (E →L[ℝ] E →L[ℝ] ℂ) × (E →L[ℝ] ℂ) →L[ℂ] (ι → ι → ℂ) × (ι → ℂ) where
  toFun p := (b.complexFormMatrix p.1, b.complexCoords p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    refine .prodMk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) (continuous_pi fun i ↦ ?_)
    · exact (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
        ((ContinuousLinearMap.apply ℝ _ (b i)).continuous.comp continuous_fst)
    · exact (ContinuousLinearMap.apply ℝ ℂ (b i)).continuous.comp continuous_snd

/-- The value of `complexFormCoordsL`. -/
@[simp]
theorem complexFormCoordsL_apply (p : (E →L[ℝ] E →L[ℝ] ℂ) × (E →L[ℝ] ℂ)) :
    b.complexFormCoordsL p = (b.complexFormMatrix p.1, b.complexCoords p.2) :=
  rfl

variable [Fintype ι]

/-- **The form of a matrix** `M` in the basis `b`, `(x, y) ↦ Σᵢⱼ Mᵢⱼ xᵢ yⱼ`, a continuous complex
linear map; the inverse of `complexFormMatrix` (`complexFormMatrixEquiv`). -/
def complexFormOfMatrixL : (ι → ι → ℂ) →L[ℂ] (E →L[ℝ] E →L[ℝ] ℂ) :=
  ∑ i, ∑ j, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j ∘L
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ι → ℂ) i).smulRight
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i ∘L
        b.equivFunL.toContinuousLinearMap).smulRight
        (ofRealCLM ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j ∘L
          b.equivFunL.toContinuousLinearMap))

/-- The values of `complexFormOfMatrixL`: `(x, y) ↦ Σᵢⱼ Mᵢⱼ xᵢ yⱼ`. -/
theorem complexFormOfMatrixL_apply_apply (M : ι → ι → ℂ) (x y : E) :
    b.complexFormOfMatrixL M x y = ∑ i, ∑ j, M i j * (b.equivFun x i * b.equivFun y j : ℝ) := by
  simp [complexFormOfMatrixL]

/-- The values of `complexFormOfMatrixL` on the basis: `Mₖₗ`. -/
theorem complexFormOfMatrixL_apply_basis (M : ι → ι → ℂ) (k l : ι) :
    b.complexFormOfMatrixL M (b k) (b l) = M k l := by
  classical
  simp [complexFormOfMatrixL_apply_apply, apply_ite (fun r : ℝ ↦ (r : ℂ)), mul_ite]

/-- **The matrix of a form in a finite basis is a continuous complex linear equivalence**
between the forms `E →L[ℝ] E →L[ℝ] ℂ` and the matrices; its inverse is
`complexFormOfMatrixL`. -/
def complexFormMatrixEquiv : (E →L[ℝ] E →L[ℝ] ℂ) ≃L[ℂ] (ι → ι → ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.fst ℂ _ _ ∘L b.complexFormCoordsL ∘L ContinuousLinearMap.inl ℂ _ _)
    b.complexFormOfMatrixL
    (fun Q ↦ by
      refine ContinuousLinearMap.coe_injective (b.ext fun k ↦ ?_)
      refine ContinuousLinearMap.coe_injective (b.ext fun l ↦ ?_)
      exact b.complexFormOfMatrixL_apply_basis _ k l)
    (fun M ↦ funext₂ fun k l ↦ b.complexFormOfMatrixL_apply_basis M k l)

/-- The matrix of `complexFormMatrixEquiv`. -/
@[simp]
theorem complexFormMatrixEquiv_apply (Q : E →L[ℝ] E →L[ℝ] ℂ) :
    b.complexFormMatrixEquiv Q = b.complexFormMatrix Q :=
  rfl

/-- The inverse of `complexFormMatrixEquiv`. -/
@[simp]
theorem complexFormMatrixEquiv_symm_apply (M : ι → ι → ℂ) :
    b.complexFormMatrixEquiv.symm M = b.complexFormOfMatrixL M :=
  rfl

end Module.Basis
