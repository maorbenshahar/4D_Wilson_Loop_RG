import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibre

/-!
# The Bloch fibres of the terms of the Leibniz rule and of the expansion of the inverse

The vertices of a composite `b ↦ Γ(b) F(b)` of two families of maps are given by the Leibniz rule,
`(ΓF)₁ = Γ₁ F₀ + Γ₀ F₁` and `(ΓF)₂ = Γ₂ F₀ + Γ₁' F₁ + Γ₁ F₁' + Γ₀ F₂`, and those of the inverse
`b ↦ B(b) = A(b)⁻¹` by the expansion of the inverse, `B₁ = -B₀ A₁ B₀` and
`B₂ = B₀ A₁' B₀ A₁ B₀ + B₀ A₁ B₀ A₁' B₀ - B₀ A₂ B₀`, where the maps of order `0` commute with the
translations and those of higher order shift the quasi-momenta by characters `ψ`, `ψ'`, `ψ₂`
(Supplement `S-sec:symbols`, "Symbols": the internal lines are at the shifted quasi-momenta).
This file computes the Bloch fibres of these terms at a character `χ` from those of their factors,
each factor read at its quasi-momentum
(`Representation.IsTwistedIntertwiningMap.blochFibre_comp`).

## Main statements

* `Representation.IsIntertwiningMap.blochFibre_leibniz`:
  `(Γ₁ F₀ + Γ₀ F₁)^(χ) = Γ̂₁(χ) F̂₀(χ) + Γ̂₀(ψ + χ) F̂₁(χ)`.
* `Representation.IsIntertwiningMap.blochFibre_leibniz₂`: the terms of second order.
* `Representation.IsIntertwiningMap.blochFibre_neg_comp_comp`:
  `(-B₀ T B₀)^(χ) = -B̂₀(ψ + χ) T̂(χ) B̂₀(χ)`.
* `Representation.IsIntertwiningMap.blochFibre_inverseTerm₂`: the terms of second order.

## References

* Supplement `S-eq:vertex-symbols`, `S-sec:symbols` ("Symbols"), `S-prop:bare-polarisation`.
-/

namespace Representation

open AddAction

variable {k H D D' D'' X Y Z V W U : Type*} [CommRing k] [AddCommGroup H] [AddAction H X]
  [AddAction H Y] [AddAction H Z] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U] {c : FundamentalChart H D X} {c' : FundamentalChart H D' Y}
  {c'' : FundamentalChart H D'' Z} {χ ψ ψ' ψ₂ : AddChar H k}

/-- **The fibre of the terms of first order of the Leibniz rule** (Supplement `S-sec:symbols`,
"Symbols"): if `F₀` commutes with the translations and `F₁` shifts the quasi-momenta by `ψ`, then
`(Γ₁ F₀ + Γ₀ F₁)^(χ) = Γ̂₁(χ) F̂₀(χ) + Γ̂₀(ψ + χ) F̂₁(χ)`. -/
theorem IsIntertwiningMap.blochFibre_leibniz {F₀ F₁ : (X → V) →ₗ[k] (Y → W)}
    (hF₀ : (translation k V H X).IsIntertwiningMap (translation k W H Y) F₀)
    (hF₁ : (translation k V H X).IsTwistedIntertwiningMap (translation k W H Y) ψ F₁)
    (Γ₀ Γ₁ : (Y → W) →ₗ[k] (Z → U)) :
    blochFibre c c'' χ (Γ₁ ∘ₗ F₀ + Γ₀ ∘ₗ F₁) =
      blochFibre c' c'' χ Γ₁ ∘ₗ blochFibre c c' χ F₀ +
        blochFibre c' c'' (ψ + χ) Γ₀ ∘ₗ blochFibre c c' χ F₁ := by
  rw [blochFibre_add, hF₀.blochFibre_comp (c' := c'), hF₁.blochFibre_comp (c' := c')]

/-- **The fibre of the terms of second order of the Leibniz rule** (Supplement `S-sec:symbols`,
"Symbols"): if `F₀` commutes with the translations and `F₁`, `F₁'`, `F₂` shift the quasi-momenta
by `ψ`, `ψ'`, `ψ₂`, then the fibre at `χ` of `Γ₂ F₀ + Γ₁' F₁ + Γ₁ F₁' + Γ₀ F₂` is
`Γ̂₂(χ) F̂₀(χ) + Γ̂₁'(ψ + χ) F̂₁(χ) + Γ̂₁(ψ' + χ) F̂₁'(χ) + Γ̂₀(ψ₂ + χ) F̂₂(χ)`. -/
theorem IsIntertwiningMap.blochFibre_leibniz₂ {F₀ F₁ F₁' F₂ : (X → V) →ₗ[k] (Y → W)}
    (hF₀ : (translation k V H X).IsIntertwiningMap (translation k W H Y) F₀)
    (hF₁ : (translation k V H X).IsTwistedIntertwiningMap (translation k W H Y) ψ F₁)
    (hF₁' : (translation k V H X).IsTwistedIntertwiningMap (translation k W H Y) ψ' F₁')
    (hF₂ : (translation k V H X).IsTwistedIntertwiningMap (translation k W H Y) ψ₂ F₂)
    (Γ₀ Γ₁ Γ₁' Γ₂ : (Y → W) →ₗ[k] (Z → U)) :
    blochFibre c c'' χ (Γ₂ ∘ₗ F₀ + Γ₁' ∘ₗ F₁ + Γ₁ ∘ₗ F₁' + Γ₀ ∘ₗ F₂) =
      blochFibre c' c'' χ Γ₂ ∘ₗ blochFibre c c' χ F₀ +
        blochFibre c' c'' (ψ + χ) Γ₁' ∘ₗ blochFibre c c' χ F₁ +
        blochFibre c' c'' (ψ' + χ) Γ₁ ∘ₗ blochFibre c c' χ F₁' +
        blochFibre c' c'' (ψ₂ + χ) Γ₀ ∘ₗ blochFibre c c' χ F₂ := by
  rw [blochFibre_add, blochFibre_add, blochFibre_add, hF₀.blochFibre_comp (c' := c'),
    hF₁.blochFibre_comp (c' := c'), hF₁'.blochFibre_comp (c' := c'),
    hF₂.blochFibre_comp (c' := c')]

/-- **The fibre of the term of first order of the expansion of the inverse**
(Supplement `S-prop:bare-polarisation`, Step 2; `S-sec:symbols`, "Symbols"): if `B₀` commutes
with the translations and `T` shifts the quasi-momenta by `ψ`, then
`(-B₀ T B₀)^(χ) = -B̂₀(ψ + χ) T̂(χ) B̂₀(χ)`. -/
theorem IsIntertwiningMap.blochFibre_neg_comp_comp {B₀ : (Y → W) →ₗ[k] (X → V)}
    {T : (X → V) →ₗ[k] (Y → W)}
    (hB₀ : (translation k W H Y).IsIntertwiningMap (translation k V H X) B₀)
    (hT : (translation k V H X).IsTwistedIntertwiningMap (translation k W H Y) ψ T) :
    blochFibre c' c χ (-(B₀ ∘ₗ T ∘ₗ B₀)) =
      -(blochFibre c' c (ψ + χ) B₀ ∘ₗ blochFibre c c' χ T ∘ₗ blochFibre c' c χ B₀) := by
  rw [blochFibre_neg, ← LinearMap.comp_assoc, hB₀.blochFibre_comp (c' := c),
    hT.blochFibre_comp (c' := c'), LinearMap.comp_assoc]

/-- **The fibre of the terms of second order of the expansion of the inverse**
(Supplement `S-prop:bare-polarisation`, Step 2; `S-sec:symbols`, "Symbols"): if `B₀` commutes
with the translations and `T₁`, `T₁'`, `T₂` shift the quasi-momenta by `ψ`, `ψ'`, `ψ₂`, then the
fibre at `χ` of `B₀ T₁' B₀ T₁ B₀ + B₀ T₁ B₀ T₁' B₀ - B₀ T₂ B₀` is
`B̂₀(ψ' + (ψ + χ)) T̂₁'(ψ + χ) B̂₀(ψ + χ) T̂₁(χ) B̂₀(χ) +
B̂₀(ψ + (ψ' + χ)) T̂₁(ψ' + χ) B̂₀(ψ' + χ) T̂₁'(χ) B̂₀(χ) -
B̂₀(ψ₂ + χ) T̂₂(χ) B̂₀(χ)`, each factor at its quasi-momentum. -/
theorem IsIntertwiningMap.blochFibre_inverseTerm₂ {B₀ : (Y → W) →ₗ[k] (X → V)}
    {T₁ T₁' T₂ : (X → V) →ₗ[k] (Y → W)}
    (hB₀ : (translation k W H Y).IsIntertwiningMap (translation k V H X) B₀)
    (hT₁ : (translation k V H X).IsTwistedIntertwiningMap (translation k W H Y) ψ T₁)
    (hT₁' : (translation k V H X).IsTwistedIntertwiningMap (translation k W H Y) ψ' T₁')
    (hT₂ : (translation k V H X).IsTwistedIntertwiningMap (translation k W H Y) ψ₂ T₂) :
    blochFibre c' c χ
      (B₀ ∘ₗ T₁' ∘ₗ B₀ ∘ₗ T₁ ∘ₗ B₀ + B₀ ∘ₗ T₁ ∘ₗ B₀ ∘ₗ T₁' ∘ₗ B₀ - B₀ ∘ₗ T₂ ∘ₗ B₀) =
      blochFibre c' c (ψ' + (ψ + χ)) B₀ ∘ₗ blochFibre c c' (ψ + χ) T₁' ∘ₗ
          blochFibre c' c (ψ + χ) B₀ ∘ₗ blochFibre c c' χ T₁ ∘ₗ blochFibre c' c χ B₀ +
        blochFibre c' c (ψ + (ψ' + χ)) B₀ ∘ₗ blochFibre c c' (ψ' + χ) T₁ ∘ₗ
          blochFibre c' c (ψ' + χ) B₀ ∘ₗ blochFibre c c' χ T₁' ∘ₗ blochFibre c' c χ B₀ -
        blochFibre c' c (ψ₂ + χ) B₀ ∘ₗ blochFibre c c' χ T₂ ∘ₗ blochFibre c' c χ B₀ := by
  simp only [← LinearMap.comp_assoc, blochFibre_add, blochFibre_sub,
    hB₀.blochFibre_comp (c' := c), hT₁.blochFibre_comp (c' := c'),
    hT₁'.blochFibre_comp (c' := c'), hT₂.blochFibre_comp (c' := c')]

end Representation
