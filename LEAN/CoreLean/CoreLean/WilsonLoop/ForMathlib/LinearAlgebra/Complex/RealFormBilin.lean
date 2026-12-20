import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormMap

/-!
# The complex bilinear extension of a real bilinear map between real forms

Let `E` and `E'` be real forms of complex vector spaces `V` and `V'` (`RealForm`).  A real bilinear
map `f : E → E → E'` has a unique complex bilinear extension `f̃ : V → V → V'` with
`f̃ (incl a) (incl b) = incl (f a b)` (`RealForm.extendHom₂`): the complex linear extension
`RealForm.extendHom` in the second variable, then `RealForm.extendLinear` in the first.  The
second derivatives of the maps of the real fields, extended to the complex fields, are of this
kind.

## Main definitions

* `RealForm.extendHom₂ e e' f`: the complex bilinear extension `V →ₗ[ℂ] V →ₗ[ℂ] V'` of
  `f : E →ₗ[ℝ] E →ₗ[ℝ] E'`.

## Main statements

* `RealForm.extendHom₂_incl_incl`: `f̃ (incl a) (incl b) = incl (f a b)`;
  `RealForm.eq_extendHom₂_of_incl_incl`: the extension is unique.
* `RealForm.extendHom₂_incl`: `f̃ (incl a) = (f a)~`.
-/

namespace RealForm

variable {E E' V V' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (e : RealForm E V)
  (e' : RealForm E' V')

/-- **The complex bilinear extension of a real bilinear map between real forms**: the unique
complex bilinear map `f̃` with `f̃ (incl a) (incl b) = incl (f a b)` (`extendHom₂_incl_incl`,
`eq_extendHom₂_of_incl_incl`), the extension `extendHom` of `f a` in the second variable
(`extendHom₂_incl`), extended in the first by `extendLinear`. -/
noncomputable def extendHom₂ (f : E →ₗ[ℝ] E →ₗ[ℝ] E') : V →ₗ[ℂ] V →ₗ[ℂ] V' :=
  e.extendLinear (e.extendHom e' ∘ₗ f)

/-- `f̃ (incl a)` is the complex linear extension of `f a`. -/
@[simp]
theorem extendHom₂_incl (f : E →ₗ[ℝ] E →ₗ[ℝ] E') (a : E) :
    e.extendHom₂ e' f (e.incl a) = e.extendHom e' (f a) :=
  e.extendLinear_incl _ a

/-- **`f̃` extends `f`**: `f̃ (incl a) (incl b) = incl (f a b)`. -/
theorem extendHom₂_incl_incl (f : E →ₗ[ℝ] E →ₗ[ℝ] E') (a b : E) :
    e.extendHom₂ e' f (e.incl a) (e.incl b) = e'.incl (f a b) := by
  rw [extendHom₂_incl, extendHom_incl]

/-- **The complex bilinear extension is unique**: a complex bilinear map `T` with
`T (incl a) (incl b) = incl (f a b)` for all `a`, `b` is `f̃`. -/
theorem eq_extendHom₂_of_incl_incl {f : E →ₗ[ℝ] E →ₗ[ℝ] E'} {T : V →ₗ[ℂ] V →ₗ[ℂ] V'}
    (h : ∀ a b, T (e.incl a) (e.incl b) = e'.incl (f a b)) : T = e.extendHom₂ e' f :=
  e.ext_incl fun a ↦ by
    rw [extendHom₂_incl]
    exact e.eq_extendHom_of_incl e' (h a)

end RealForm
