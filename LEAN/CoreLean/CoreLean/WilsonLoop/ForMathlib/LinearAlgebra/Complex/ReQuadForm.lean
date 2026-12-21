import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The real quadratic form of a complex bilinear form along a real linear map

For a complex bilinear form `β` on `V` and a real linear map `ι : E → V`, the real quadratic form
`x ↦ Re β(ι x, ι x)` on `E` (`LinearMap.BilinForm.reQuadForm β ι`).  It is the form of the real
parts of the forms of the Core on the real spaces of fields with values in `𝔤`, read as complex
forms.  Along a composition it is the form along the composed map
(`LinearMap.BilinForm.reQuadForm_comp`), so restrictions of these forms are restrictions of the
maps `ι`.

## Main definitions

* `LinearMap.BilinForm.reQuadForm β ι`: the real quadratic form `x ↦ Re β(ι x, ι x)`.

## Main statements

* `LinearMap.BilinForm.reQuadForm_apply`: its values.
* `LinearMap.BilinForm.reQuadForm_comp`: `(reQuadForm β ι) ∘ f = reQuadForm β (ι ∘ f)`.
* `LinearMap.BilinForm.associated_reQuadForm`: its polar form, for a symmetric `β`.
-/

namespace LinearMap.BilinForm

variable {V E E' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup E'] [Module ℝ E']

/-- **The real quadratic form of a complex bilinear form `β` along a real linear map `ι`**:
`x ↦ Re β(ι x, ι x)`. -/
noncomputable def reQuadForm (β : LinearMap.BilinForm ℂ V) (ι : E →ₗ[ℝ] V) : QuadraticForm ℝ E :=
  BilinMap.toQuadraticMap (((β.restrictScalars₁₂ ℝ ℝ).compl₁₂ ι ι).compr₂ Complex.reLm)

@[simp]
theorem reQuadForm_apply (β : LinearMap.BilinForm ℂ V) (ι : E →ₗ[ℝ] V) (x : E) :
    β.reQuadForm ι x = (β (ι x) (ι x)).re :=
  rfl

/-- **The real quadratic form along a composition** is the restriction of the form along the
first map. -/
theorem reQuadForm_comp (β : LinearMap.BilinForm ℂ V) (ι : E →ₗ[ℝ] V) (f : E' →ₗ[ℝ] E) :
    (β.reQuadForm ι).comp f = β.reQuadForm (ι ∘ₗ f) :=
  rfl

/-- **The polar form of the real quadratic form of a symmetric bilinear form**:
`(x, y) ↦ Re β(ι x, ι y)`. -/
theorem associated_reQuadForm {β : LinearMap.BilinForm ℂ V}
    (hβ : LinearMap.BilinForm.IsSymm β) (ι : E →ₗ[ℝ] V) (x y : E) :
    QuadraticMap.associated (β.reQuadForm ι) x y = (β (ι x) (ι y)).re := by
  rw [reQuadForm, QuadraticMap.associated_left_inverse ℝ fun x y ↦ ?_]
  · rfl
  · simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      LinearMap.restrictScalars₁₂_apply_apply]
    rw [← hβ.eq (ι x) (ι y)]

end LinearMap.BilinForm
