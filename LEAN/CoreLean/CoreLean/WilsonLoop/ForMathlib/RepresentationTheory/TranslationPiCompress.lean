import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiCompress
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Bloch

/-!
# The translations and the compressions to invariant subsets

Let an additive group `G` act on `X` and on `X'`, and let `f : X' → X` be an equivariant map,
`f (g +ᵥ x) = g +ᵥ f x`: the inclusion of a subset of bonds invariant under the translations, with
the translations it inherits.  The restriction along `f` (`LinearMap.funLeft`) and, for an
injective `f`, the extension by zero along `f` (`Function.ExtendByZero.linearMap`) commute with the
translations (`Representation.translation`).  So the compression
`T ↦ (T (ext_f ·)) ∘ f` (`LinearMap.piCompress`) of an operator which commutes with the
translation by `g` commutes with the translation by `g` (`Commute.piCompress_translation`): the
operators of a step on a set of bonds commute with the translations which fix the set when the
operators on all the bonds do.

## Main statements

* `Representation.funLeft_comp_translation`: `(F ∘ (g +ᵥ ·)) ∘ f = (F ∘ f) ∘ (g +ᵥ ·)`.
* `Representation.extendByZero_comp_translation`: the extension by zero commutes with the
  translations.
* `Commute.piCompress_translation`: the compressions of the operators which commute with a
  translation commute with it.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets").
-/

open Function

namespace Representation

variable {k V G X X' : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V] [AddCommGroup G]
  [AddAction G X] [AddAction G X'] {f : X' → X}

/-- **The restriction along an equivariant map commutes with the translations.** -/
theorem funLeft_comp_translation (hf : ∀ (g : G) x, f (g +ᵥ x) = g +ᵥ f x)
    (g : Multiplicative G) :
    LinearMap.funLeft k V f ∘ₗ translation k V G X g =
      translation k V G X' g ∘ₗ LinearMap.funLeft k V f :=
  LinearMap.ext fun F ↦ funext fun x ↦ by
    simp only [LinearMap.comp_apply, LinearMap.funLeft_apply, translation_apply, hf]

/-- **The extension by zero along an injective equivariant map commutes with the translations**:
`ext_f (F ∘ (g +ᵥ ·)) = (ext_f F) ∘ (g +ᵥ ·)`, the points off the image of `f` being moved off
it. -/
theorem extendByZero_comp_translation (hfi : Injective f)
    (hf : ∀ (g : G) x, f (g +ᵥ x) = g +ᵥ f x) (g : Multiplicative G) :
    ExtendByZero.linearMap k V f ∘ₗ translation k V G X' g =
      translation k V G X g ∘ₗ ExtendByZero.linearMap k V f := by
  refine LinearMap.ext fun F ↦ funext fun x ↦ ?_
  simp only [LinearMap.comp_apply, ExtendByZero.linearMap_apply, translation_apply]
  by_cases hx : ∃ x', f x' = x
  · obtain ⟨x', rfl⟩ := hx
    rw [hfi.extend_apply, ← hf, hfi.extend_apply, translation_apply]
  · have hx' : ¬∃ x', f x' = Multiplicative.toAdd g +ᵥ x := fun ⟨x', h⟩ ↦
      hx ⟨-Multiplicative.toAdd g +ᵥ x', by rw [hf, h, neg_vadd_vadd]⟩
    rw [extend_apply' _ _ _ hx, extend_apply' _ _ _ hx', Pi.zero_apply, Pi.zero_apply]

end Representation

/-- **The compression of an operator which commutes with a translation commutes with it**: for
an injective equivariant `f : X' → X`, if `T` commutes with the translation by `g` of the functions
on `X`, its compression `(T (ext_f ·)) ∘ f` (`LinearMap.piCompress`) commutes with the translation
by `g` of the functions on `X'` (`Representation.funLeft_comp_translation`,
`Representation.extendByZero_comp_translation`). -/
theorem Commute.piCompress_translation {k V G X X' : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] [AddCommGroup G] [AddAction G X] [AddAction G X'] {f : X' → X}
    (hfi : Injective f) (hf : ∀ (g : G) x, f (g +ᵥ x) = g +ᵥ f x) {T : Module.End k (X → V)}
    {g : Multiplicative G} (hT : Commute T (Representation.translation k V G X g)) :
    Commute (LinearMap.piCompress k V V f f T) (Representation.translation k V G X' g) := by
  refine LinearMap.ext fun F ↦ ?_
  have h1 := LinearMap.congr_fun (Representation.extendByZero_comp_translation (k := k) (V := V)
    hfi hf g) F
  have h2 := LinearMap.congr_fun hT.eq (ExtendByZero.linearMap k V f F)
  have h3 := LinearMap.congr_fun (Representation.funLeft_comp_translation (k := k) (V := V) hf g)
    (T (ExtendByZero.linearMap k V f F))
  simp only [LinearMap.comp_apply, mul_apply_eq_comp] at h1 h2 h3
  simp only [mul_apply_eq_comp, LinearMap.piCompress_apply, LinearMap.comp_apply, h1, h2, h3]
