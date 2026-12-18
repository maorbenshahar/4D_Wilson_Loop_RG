import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Complexification
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Unitary

/-!
# Complex extensions of maps commuting with the translations

A real linear map `f` between the `ℓ²` functions `X → E₀` and `Y → E₁` on two sets acted on by a
group of translations `H`, valued in real inner product spaces, which commutes with the
translations (`Representation.translationL2`) has a complex linear extension along real forms
`E₀ ⊆ V₀`, `E₁ ⊆ V₁` which commutes with the translations of the complex functions
(`Representation.translation`), and so does the extension of its transpose `fᵀ`
(`LinearMap.adjoint`), the translations being unitary (`Representation.isUnitary_translationL2`).
On the fields of a lattice with values in `𝔤` and `𝔤^c` these are the operators at `U = 1` and
their transposes, whose Bloch fibres are their symbols (Supplement `S-sec:symbols`, "Symbols").

## Main statements

* `Representation.IsIntertwiningMap.extendHom_translationL2`: the extension of `f` commutes with
  the complex translations.
* `Representation.IsIntertwiningMap.extendHom_adjoint_translationL2`: so does the extension of
  `fᵀ`.
-/

namespace Representation.IsIntertwiningMap

open RealForm

variable {H X Y E₀ E₁ V₀ V₁ : Type*} [AddCommGroup H] [AddAction H X] [AddAction H Y]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [NormedAddCommGroup E₁]
  [InnerProductSpace ℝ E₁] [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  (e₀ : RealForm E₀ V₀) (e₁ : RealForm E₁ V₁)
  {f : PiLp 2 (fun _ : X ↦ E₀) →ₗ[ℝ] PiLp 2 (fun _ : Y ↦ E₁)}

/-- **The complex extension of a map commuting with the translations commutes with the complex
translations** (`RealForm.isComplexification_translationL2`,
`RealForm.IsComplexification.isIntertwiningMap_extendHom`). -/
theorem extendHom_translationL2
    (hf : (translationL2 ℝ E₀ H X).IsIntertwiningMap (translationL2 ℝ E₁ H Y) f) :
    (translation ℂ V₀ H X).IsIntertwiningMap (translation ℂ V₁ H Y)
      ((piLp (fun _ : X ↦ e₀) 2).extendHom (piLp (fun _ : Y ↦ e₁) 2) f) :=
  (isComplexification_translationL2 H X e₀).isIntertwiningMap_extendHom
    (isComplexification_translationL2 H Y e₁) hf

/-- **The complex extension of the transpose of a map commuting with the translations commutes
with the complex translations**: the translations are unitary (`isUnitary_translationL2`), so the
transpose commutes with them (`Representation.IsIntertwiningMap.adjoint`). -/
theorem extendHom_adjoint_translationL2 [Fintype X] [Fintype Y] [FiniteDimensional ℝ E₀]
    [FiniteDimensional ℝ E₁]
    (hf : (translationL2 ℝ E₀ H X).IsIntertwiningMap (translationL2 ℝ E₁ H Y) f) :
    (translation ℂ V₁ H Y).IsIntertwiningMap (translation ℂ V₀ H X)
      ((piLp (fun _ : Y ↦ e₁) 2).extendHom (piLp (fun _ : X ↦ e₀) 2) f.adjoint) :=
  extendHom_translationL2 e₁ e₀ (hf.adjoint isUnitary_translationL2 isUnitary_translationL2)

end Representation.IsIntertwiningMap
