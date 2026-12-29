module

public import CoreLean.WilsonLoop.Core.ChainFirstHolomorphic
public import CoreLean.WilsonLoop.Core.LinkFamily

/-!
# The data of `lem:chain-link` as a family of data of `lem:collar-flow`

The configuration of a link of a chain is that of `lem:collar-flow` for the base `W₀`, the form `𝒜`
and the function `E` which `lem:chain-link` forms from the data `(W₀, 𝔄, 𝒜°, 𝐇, E°)` of the link.
For a holomorphic family of data of `lem:chain-link` with real points these are a holomorphic family
of data of `lem:collar-flow` with real points (`LocalisedSetting.IsFlowFamily`), so that
`lem:frame-base` applies to the configurations of the link.

## Main definitions

* `LocalisedSetting.IsChainLinkFamily`: a holomorphic family of data of `lem:chain-link` with real
  points.

## Main statements

* **`LocalisedSetting.IsChainLinkMap.isFlowFamily`**: the data `(W₀, 𝒜, E)` of `lem:chain-link` are
  a holomorphic family of data of `lem:collar-flow` with real points, with
  `n_𝒜 + e_E ≤ (2 + 2C_l)s`.

## References

* Core `lem:chain-link`, `eq:link-bounds`, `lem:collar-flow`(i), `lem:frame-base`.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {r : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace LocalisedSetting

variable {S : Scales} {e e' R R' : ℕ} [NeZero R] [NeZero R'] {he : e ≤ S.mT} {he' : e' ≤ S.mT}

/-- **A holomorphic family of data of `lem:chain-link` with real points** (Core `lem:chain-link`),
on an open set `P` of parameters with the real points `sℝ`: the data
`J(p) = (W₀, 𝐒₀, g₀, 𝔄, 𝒜°, 𝐇, E°)` satisfy the hypotheses of `lem:chain-link` with the constant
`τ₀` of the base and the bound `s` of the sources, `‖g₀ - 1‖ ≤ γ₀`, and they are holomorphic in `p`.
At the real points `W₀` and `g₀` have values in `G`, and the forms and `E°` in `𝔤`.  The first
condition on the base is asked at the sites of `Y'^+` (MathePhysics#84). -/
structure IsChainLinkFamily (𝔖 : LocalisedSetting he R he' R') (n : ℕ) (Y₀ : Finset (Site S.size))
    (hG : G.LieInput) (ν : FlowNumbers) (U : SupportField G 𝔖.X) (Z : MinimiserCentre G S)
    (τ₀ γ₀ s : ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (P sℝ : Set E)
    (J : E → LinkArgument N S) : Prop extends HasRealPoints N P sℝ where
  isLinkArgument : ∀ p ∈ P, 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ s (J p)
  unitNorm_form_le : ∀ p ∈ P, ∀ x ∈ 𝔖.plusSites,
    unitNorm (U.extend 1).toConfig (J p).form (𝔖.D.spacingAt x) x ≤ τ₀
  norm_gauge_sub_one_le : ∀ p ∈ P, ∀ x ∈ 𝔖.Y, ‖((J p).gauge x : Mat) - 1‖ ≤ γ₀
  isHolomorphicLinkAt : ∀ p ∈ P, 𝔖.IsHolomorphicLinkAt J p
  config_mem : ∀ p ∈ sℝ, ∀ b ∈ bondsIn 𝔖.X, (J p).config b.1 b.2 ∈ G.carrier
  gauge_mem : ∀ p ∈ sℝ, ∀ x ∈ 𝔖.Y, (J p).gauge x ∈ G.carrier
  form_mem : ∀ p ∈ sℝ, ∀ b ∈ bondsIn 𝔖.X, (J p).fluctuation b.1 b.2 ∈ G.lie ∧
    (J p).inner b.1 b.2 ∈ G.lie ∧ (J p).outer b.1 b.2 ∈ G.lie
  exponent_mem : ∀ p ∈ sℝ, ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
    (J p).exponent i b.1 b.2 ∈ G.lie
variable {𝔖 : LocalisedSetting he R he' R'} {n : ℕ} {Y₀ : Finset (Site S.size)} {hG : G.LieInput}
  {ν : FlowNumbers} {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S}

/-- **The sources of `lem:chain-link`** (Core `eq:link-bounds`): `n_𝒜(x) + e_E(x) ≤ (2 + 2C_l)s`. -/
theorem IsChainLink.source_le_of_isLinkArgument {hr : G.IsLogRadius r}
    {ϑcol ϑf ϑ Cl τ₀ s : ℝ} {χ : Site S.size → ℝ} {J : LinkArgument N S}
    {A : Form1 N S.size} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S}
    {υ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : 𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J A E υ)
    (hJ : 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ s J) (hν : 0 ≤ ν.rate) (hCl : 0 ≤ Cl)
    {x : Site S.size} (hx : x ∈ 𝔖.Y) :
    𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig A x + 𝔖.dataNorm ν.rate E x ≤
      (2 + 2 * Cl) * s := by
  obtain ⟨s₁, s₂, hs, h₁, hs₂, h₂⟩ := hJ.exists_le
  have hE : 𝔖.dataNorm ν.rate J.exponent x ≤ s₂ := (dataNorm_le_iff hs₂).2 fun i hi b hb hbY ↦
    (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by
      rw [neg_mul]; exact neg_nonpos.2 (mul_nonneg hν (𝔖.D'.siteDist_nonneg _ _))))).trans
      (h₂ i hi b hb hbY)
  have h₃ := h₁ x hx
  have h₄ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.fluctuation x :=
    weightedUnitNorm_nonneg
  have h₅ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.inner x :=
    weightedUnitNorm_nonneg
  have h₆ : 0 ≤ 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x :=
    unitNormOn_nonneg
  have h₇ := h.weightedUnitNorm_le x hx
  have h₈ := h.dataNorm_le x hx
  have h₉ : Cl * 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x ≤
      Cl * s := by gcongr; linarith
  linarith

/-- **The data `(W₀, 𝒜, E)` of `lem:chain-link` are a family of data of `lem:collar-flow`** (Core
`lem:chain-link`, `eq:link-bounds`): for the maps `𝒜` and `E` of `lem:chain-link` and a holomorphic
family of its data with real points, with `τ₀, s ≤ ϑ`, the data `(W₀, 𝐒₀, g₀, 𝒜, E)` are a
holomorphic family of data of `lem:collar-flow` with the same real points, with the same constants
of the base and with `n_𝒜 + e_E ≤ (2 + 2C_l)s`. -/
theorem IsChainLinkMap.isFlowFamily {hr : G.IsLogRadius r} {ϑcol ϑf ϑ Cl : ℝ}
    {χ : Site S.size → ℝ} {A : LinkArgument N S → Form1 N S.size}
    {E : LinkArgument N S → LayerValues (Matrix (Fin N) (Fin N) ℂ) S}
    {υ : LinkArgument N S → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : 𝔖.IsChainLinkMap n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ A E υ) (hν : 0 ≤ ν.rate) (hCl : 0 ≤ Cl)
    {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {P sℝ : Set 𝓔} {J : 𝓔 → LinkArgument N S}
    {τ₀ γ₀ s : ℝ} (hJ : 𝔖.IsChainLinkFamily n Y₀ hG ν U Z τ₀ γ₀ s P sℝ J) (hτ₀ : τ₀ ≤ ϑ)
    (hs : s ≤ ϑ) :
    𝔖.IsFlowFamily hG ν ϑcol U Z τ₀ γ₀ ((2 + 2 * Cl) * s) P sℝ
      fun p ↦ ⟨(J p).toFlowBase, A (J p), E (J p)⟩ := by
  have hlink (p) (hp : p ∈ P) := h.isChainLink τ₀ hτ₀ s hs (J p) (hJ.isLinkArgument p hp)
  have hreal (p) (hp : p ∈ sℝ) := h.real τ₀ hτ₀ s hs (J p)
    (hJ.isLinkArgument p (hJ.real_subset hp)) (hJ.config_mem p hp) (hJ.form_mem p hp)
    (hJ.exponent_mem p hp)
  exact { hJ.toHasRealPoints with
    isFlowArgument := fun p hp ↦ (hlink p hp).isFlowArgument
    unitNorm_form_le := hJ.unitNorm_form_le
    norm_gauge_sub_one_le := hJ.norm_gauge_sub_one_le
    source_le := fun p hp _ hx ↦
      (hlink p hp).source_le_of_isLinkArgument (hJ.isLinkArgument p hp) hν hCl hx
    isHolomorphicAt := fun p hp ↦
      have hh := h.holomorphic 𝓔 J p ((hJ.isOpen.eventually_mem hp).mono fun q hq ↦
        ⟨τ₀, hτ₀, (hJ.isLinkArgument q hq).mono hs⟩) (hJ.isHolomorphicLinkAt p hp)
      ⟨(hJ.isHolomorphicLinkAt p hp).config, hh.1, hh.2.1⟩
    config_mem := hJ.config_mem
    gauge_mem := hJ.gauge_mem
    move_mem := fun p hp ↦ (hreal p hp).1
    exponent_mem := fun p hp ↦ (hreal p hp).2.1 }

end LocalisedSetting

end CoreLean.WilsonLoop
