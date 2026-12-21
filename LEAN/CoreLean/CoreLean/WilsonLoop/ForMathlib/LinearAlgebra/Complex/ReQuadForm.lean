import Mathlib.LinearAlgebra.BilinearForm.Basic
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
* `LinearMap.BilinForm.reQuadForm_add`, `reQuadForm_sub`, `reQuadForm_neg`,
  `reQuadForm_ofReal_smul`: it is real linear in `β`.
* `LinearMap.BilinForm.reQuadForm_congr`: it depends on the diagonal of `β` only;
  `reQuadForm_flip`: so `β` and its transpose have the same form.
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
theorem associated_reQuadForm {β : LinearMap.BilinForm ℂ V} (hβ : β.IsSymm) (ι : E →ₗ[ℝ] V)
    (x y : E) : QuadraticMap.associated (β.reQuadForm ι) x y = (β (ι x) (ι y)).re := by
  rw [reQuadForm, QuadraticMap.associated_left_inverse ℝ fun x y ↦ ?_]
  · rfl
  · simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      LinearMap.restrictScalars₁₂_apply_apply]
    rw [← hβ.eq (ι x) (ι y), RingHom.id_apply]

/-- **The real quadratic form depends on the diagonal of `β` only.** -/
theorem reQuadForm_congr {β β' : LinearMap.BilinForm ℂ V} (h : ∀ v, β v v = β' v v)
    (ι : E →ₗ[ℝ] V) : β.reQuadForm ι = β'.reQuadForm ι :=
  QuadraticMap.ext fun x ↦ by rw [reQuadForm_apply, reQuadForm_apply, h]

/-- **A bilinear form and its transpose have the same real quadratic form.** -/
@[simp]
theorem reQuadForm_flip (β : LinearMap.BilinForm ℂ V) (ι : E →ₗ[ℝ] V) :
    β.flip.reQuadForm ι = β.reQuadForm ι :=
  reQuadForm_congr (fun _ ↦ rfl) ι

@[simp]
theorem reQuadForm_zero (ι : E →ₗ[ℝ] V) : (0 : LinearMap.BilinForm ℂ V).reQuadForm ι = 0 :=
  QuadraticMap.ext fun _ ↦ by simp

theorem reQuadForm_add (β β' : LinearMap.BilinForm ℂ V) (ι : E →ₗ[ℝ] V) :
    (β + β').reQuadForm ι = β.reQuadForm ι + β'.reQuadForm ι :=
  QuadraticMap.ext fun _ ↦ by simp

theorem reQuadForm_neg (β : LinearMap.BilinForm ℂ V) (ι : E →ₗ[ℝ] V) :
    (-β).reQuadForm ι = -β.reQuadForm ι :=
  QuadraticMap.ext fun _ ↦ by simp

theorem reQuadForm_sub (β β' : LinearMap.BilinForm ℂ V) (ι : E →ₗ[ℝ] V) :
    (β - β').reQuadForm ι = β.reQuadForm ι - β'.reQuadForm ι :=
  QuadraticMap.ext fun _ ↦ by simp

/-- **The real quadratic form of a real multiple** of `β` is the multiple of its form. -/
theorem reQuadForm_ofReal_smul (r : ℝ) (β : LinearMap.BilinForm ℂ V) (ι : E →ₗ[ℝ] V) :
    ((r : ℂ) • β).reQuadForm ι = r • β.reQuadForm ι :=
  QuadraticMap.ext fun _ ↦ by simp

end LinearMap.BilinForm
