module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormMap
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPi

/-!
# Real forms of products, and maps applied pointwise

The product of two real forms is a real form of the product (`RealForm.prod`), and the complex
extension of a linear map applied to the values of a function is the extension of that map applied
to the values (`RealForm.pi_extendHom_compLeft`).  Pairs of fields on
the bonds of a lattice are fields with values in a product.
-/

@[expose] public section

open scoped ENNReal

namespace RealForm

section Prod

variable {E E' V V' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- **The product of two real forms** `E` of `V` and `E'` of `V'`: `E × E'` in `V × V'`,
componentwise. -/
def prod (e : RealForm E V) (e' : RealForm E' V') : RealForm (E × E') (V × V') where
  equiv := (LinearEquiv.prodProdProdComm ℝ E E' E E').trans (e.equiv.prodCongr e'.equiv)
  equiv_apply_eq_add_I_smul a b := Prod.ext (e.equiv_apply_eq_add_I_smul a.1 b.1)
    (e'.equiv_apply_eq_add_I_smul a.2 b.2)

@[simp]
theorem prod_incl_apply (e : RealForm E V) (e' : RealForm E' V') (a : E × E') :
    (e.prod e').incl a = (e.incl a.1, e'.incl a.2) :=
  rfl

/-- The inclusion of the first factor extends to the inclusion of the first factor. -/
@[simp]
theorem extendHom_inl (e : RealForm E V) (e' : RealForm E' V') :
    e.extendHom (e.prod e') (LinearMap.inl ℝ E E') = LinearMap.inl ℂ V V' :=
  (e.eq_extendHom_of_incl (e.prod e') fun a ↦ by simp).symm

/-- The inclusion of the second factor extends to the inclusion of the second factor. -/
@[simp]
theorem extendHom_inr (e : RealForm E V) (e' : RealForm E' V') :
    e'.extendHom (e.prod e') (LinearMap.inr ℝ E E') = LinearMap.inr ℂ V V' :=
  (e'.eq_extendHom_of_incl (e.prod e') fun a ↦ by simp).symm

end Prod

section Pointwise

variable {X E E' V V' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (e : RealForm E V)
  (e' : RealForm E' V')

/-- **The extension of a map applied pointwise** is the extension of the map applied pointwise. -/
theorem pi_extendHom_compLeft (φ : E →ₗ[ℝ] E') :
    (pi fun _ : X ↦ e).extendHom (pi fun _ : X ↦ e') (φ.compLeft X) =
      (e.extendHom e' φ).compLeft X :=
  ((pi fun _ : X ↦ e).eq_extendHom_of_incl _ fun a ↦ funext fun x ↦ by simp).symm

end Pointwise

end RealForm
