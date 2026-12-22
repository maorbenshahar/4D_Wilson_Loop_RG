import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSesq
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

More generally, a complexification of a unitary representation is unitary for the extended inner
product: `(σ g)^* = σ g⁻¹` (`RealForm.IsComplexification.adjoint_eq`), so that the adjoint
`RealForm.adjoint` of any complex linear map intertwining such complexifications intertwines them
in the other direction (`Representation.IsIntertwiningMap.realFormAdjoint`); for the translations,
`Representation.IsIntertwiningMap.realFormAdjoint_translation`.

## Main statements

* `RealForm.IsComplexification.adjoint_eq`: the complexification of a unitary representation is
  unitary for the extended inner product.
* `Representation.IsIntertwiningMap.realFormAdjoint`,
  `Representation.IsIntertwiningMap.realFormAdjoint_translation`: the adjoint of a complex map
  intertwining complexifications of unitary representations, or the complex translations, is
  intertwining.

* `Representation.IsIntertwiningMap.extendHom_translationL2`: the extension of `f` commutes with
  the complex translations.
* `Representation.IsIntertwiningMap.extendHom_adjoint_translationL2`: so does the extension of
  `fᵀ`.
-/

namespace RealForm.IsComplexification

variable {G E V : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℂ V] {e : RealForm E V}
  {ρ : Representation ℝ G E} {σ : Representation ℂ G V}

/-- **The complexification of a unitary representation is unitary for the extended inner
product**: `σ g` is the extension of `ρ g` (`RealForm.isComplexification_iff_extend`), whose
adjoint is the extension of `(ρ g)ᵀ = ρ g⁻¹` (`RealForm.adjoint_extendHom`,
`Representation.IsUnitary.adjoint_eq`). -/
theorem adjoint_eq (h : e.IsComplexification ρ σ) (hρ : ρ.IsUnitary) (g : G) :
    e.adjoint e (σ g) = σ g⁻¹ := by
  rw [← isComplexification_iff_extend.1 h, ← isComplexification_iff_extend.1 h, ← extendHom_self,
    adjoint_extendHom, hρ.adjoint_eq, extendHom_self]

end RealForm.IsComplexification

namespace Representation.IsIntertwiningMap

open RealForm

section Complexification

variable {G E E' V V' : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {e : RealForm E V}
  {e' : RealForm E' V'} {ρ : Representation ℝ G E} {ρ' : Representation ℝ G E'}
  {σ : Representation ℂ G V} {σ' : Representation ℂ G V'} {T : V →ₗ[ℂ] V'}

/-- **The adjoint of a complex map intertwining complexifications of unitary representations is
intertwining**: `T σ g⁻¹ = σ' g⁻¹ T` gives `σ g T^* = T^* σ' g` by taking adjoints
(`RealForm.adjoint_comp`, `RealForm.IsComplexification.adjoint_eq`). -/
theorem realFormAdjoint (hT : σ.IsIntertwiningMap σ' T) (h : e.IsComplexification ρ σ)
    (h' : e'.IsComplexification ρ' σ') (hρ : ρ.IsUnitary) (hρ' : ρ'.IsUnitary) :
    σ'.IsIntertwiningMap σ (e.adjoint e' T) := by
  refine isIntertwiningMap_iff_comp.2 fun g ↦ ?_
  have := congrArg (e.adjoint e') (hT.comp_eq g⁻¹)
  rwa [adjoint_comp e e e', adjoint_comp e e' e', h.adjoint_eq hρ, h'.adjoint_eq hρ', inv_inv,
    eq_comm] at this

end Complexification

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

/-- **The adjoint of a complex map commuting with the translations commutes with them**, for the
extended `ℓ²` inner products of the fields (`IsIntertwiningMap.realFormAdjoint`): the
translations of the real `ℓ²` fields are unitary (`isUnitary_translationL2`). -/
theorem realFormAdjoint_translation [Fintype X] [Fintype Y] [FiniteDimensional ℝ E₀]
    [FiniteDimensional ℝ E₁] {T : (X → V₀) →ₗ[ℂ] (Y → V₁)}
    (hT : (translation ℂ V₀ H X).IsIntertwiningMap (translation ℂ V₁ H Y) T) :
    (translation ℂ V₁ H Y).IsIntertwiningMap (translation ℂ V₀ H X)
      ((piLp (fun _ : X ↦ e₀) 2).adjoint (piLp (fun _ : Y ↦ e₁) 2) T) :=
  hT.realFormAdjoint (isComplexification_translationL2 H X e₀)
    (isComplexification_translationL2 H Y e₁) isUnitary_translationL2 isUnitary_translationL2

end Representation.IsIntertwiningMap
