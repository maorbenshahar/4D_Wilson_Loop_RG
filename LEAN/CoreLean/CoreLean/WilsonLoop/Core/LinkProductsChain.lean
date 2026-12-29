module

public import CoreLean.WilsonLoop.Core.LinkChain
public import CoreLean.WilsonLoop.Core.LinkProducts

/-!
# Chains whose moves are the logarithms of their products

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:chain-entries` and `lem:chain-link`: three
links of a chain with the fields `𝒜 = a₀⁻¹Ψ(Ψ(a₀χ𝐇, a₀𝒜°), a₀𝔄)`.  They satisfy
`LocalisedSetting.IsLogMove`, which the results on the sources of `prop:chain-excess` assume of the
second and of the third link.

## Main definitions

* `FlowArgument.IsSmallOn`: the move and the form of the base are small at the bonds of a set.
* `LocalisedSetting.IsSmallFlowMap`: the conclusions of `lem:collar-flow` at the data which are
  small on `Y'^∼`.
* `LocalisedSetting.AreProductLinkMaps`: the maps of the two lemmata in this form.

## Main statements

* `LocalisedSetting.AreLinkMaps.areProductLinkMaps`: they come from `LocalisedSetting.AreLinkMaps`.
* `LocalisedSetting.AreProductLinkMaps.isLogMove`: the field of the link is the logarithm.
* `LocalisedSetting.IsCollarFlow.spacing_mul_norm_field_le`: the field `𝔶` is small on `Y'^∼`, so
  that it can be the form `𝔄` of the next link.
* `Label.AreSmallOld.isBasedLinkChain_eval_product`: the links at small admissible data form a chain
  whose three moves satisfy `IsLogMove`.

## Implementation notes

* **The smallness in `lem:collar-flow`.**  As in `lem:chain-link`, the hypotheses bound `𝒜` and the
  form `𝐒₀` of the base at the sites of `Y'^+` and of `Y'` only, and the conclusion that
  `e^{ia₀𝔶}W₀` is a base asks for a logarithm of `e^{ia₀𝒜}e^{ia₀𝐒₀}` on all bonds of `Y'^∼`
  (`LocalisedSetting.IsCollarFlow.exists_expU_eq_mul`).

## References

* Core `def:chain-base`, `def:chain-entries`, `lem:chain-link`, `lem:collar-flow`, `lem:product`,
  `prop:chain-excess`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid

variable {N : ℕ}

/-- **The move `𝒜` and the form `𝐒₀` of the base are small at the bonds of `X`** (Core,
`lem:collar-flow`).  The number for `𝒜` is the bound of the product of three moves which are small
in the sense of `LinkArgument.IsSmallOn`. -/
structure FlowArgument.IsSmallOn {S : Scales} (X : Finset (Site S.size)) (I : FlowArgument N S) :
    Prop where
  move_le : ∀ b ∈ bondsIn X, S.spacing 0 * ‖I.move b.1 b.2‖ ≤ 1 / 200
  form_le : ∀ b ∈ bondsIn X, S.spacing 0 * ‖I.form b.1 b.2‖ ≤ 1 / 2048

namespace LocalisedSetting

variable [NeZero N] {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  [NeZero R] [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {G : GaugeGroup N}
  [CompactSpace G.carrier] (n : ℕ) (Y₀ : Finset (Site S.size)) {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) (ν : FlowNumbers) (ϑcol ϑf ϑ Cl Cfl cg : ℝ) (Cβ : ℝ → ℝ)
  (U : SupportField G 𝔖.X)

/-- **The field and the transformation of `lem:collar-flow` at small data** (Core): the conclusions
of `LocalisedSetting.IsCollarFlowMap` at the admissible data which are small on `Y'^∼`. -/
structure IsSmallFlowMap (Z : MinimiserCentre G S) (t : ℝ) (y : FlowArgument N S → Form1 N S.size)
    (g : FlowArgument N S → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  isCollarFlow : ∀ τ₀ I, 𝔖.IsFlowArgument hG ν ϑcol U Z τ₀ I → I.IsSmallOn 𝔖.X →
    𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I (y I) (g I)
  /-- `𝔶` and `g` are holomorphic in the parameters on which `W₀`, `𝒜` and `E` depend
  holomorphically. -/
  holomorphic : ∀ (𝓔 : Type) [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]
    (I : 𝓔 → FlowArgument N S) (p : 𝓔),
    (∀ᶠ q in nhds p, (∃ τ₀, 𝔖.IsFlowArgument hG ν ϑcol U Z τ₀ (I q)) ∧ (I q).IsSmallOn 𝔖.X) →
    𝔖.IsHolomorphicAt I p →
    (∀ b ∈ bondsIn 𝔖.X, AnalyticAt ℂ (fun q ↦ y (I q) b.1 b.2) p) ∧
      ∀ x ∈ 𝔖.Y, AnalyticAt ℂ (fun q ↦ (g (I q) x : Matrix (Fin N) (Fin N) ℂ)) p
  /-- For a gauge field `W₀`, `g₀` with values in `G` and `𝒜`, `E` with values in `𝔤`, the values
  of `g` are in `G` and those of `𝔶` in `𝔤`. -/
  real : ∀ τ₀ I, 𝔖.IsFlowArgument hG ν ϑcol U Z τ₀ I → I.IsSmallOn 𝔖.X →
    (∀ b ∈ bondsIn 𝔖.X, I.config b.1 b.2 ∈ G.carrier) → (∀ x ∈ 𝔖.Y, I.gauge x ∈ G.carrier) →
    (∀ b ∈ bondsIn 𝔖.X, I.move b.1 b.2 ∈ G.lie) →
    (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      I.exponent i b.1 b.2 ∈ G.lie) →
    (∀ x ∈ 𝔖.Y, g I x ∈ G.carrier) ∧ ∀ b ∈ bondsIn 𝔖.X, y I b.1 b.2 ∈ G.lie

/-- **The maps have the conclusions of `lem:chain-link` and `lem:collar-flow` at small data, with
the logarithm of the product** (Core); see `LocalisedSetting.AreLinkMaps`. -/
structure AreProductLinkMaps (M : LinkMaps N S G) : Prop where
  isProductLinkMap : 𝔖.IsProductLinkMap n Y₀ hr hG ν ϑcol ϑf ϑ Cl U M.centre M.cutoff M.move
    M.exponent M.factor
  isSmallFlowMap : 𝔖.IsSmallFlowMap hG ν ϑcol Cfl cg Cβ U M.centre M.refConst M.field M.gauge

variable {𝔖 n Y₀ hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U} {M : LinkMaps N S G} {τ₀ s ϑ' : ℝ}
  {J : LinkArgument N S}

omit [NeZero R] [CompactSpace G.carrier] in
/-- The maps of `lem:collar-flow` are maps at small data. -/
theorem IsCollarFlowMap.isSmallFlowMap {Z : MinimiserCentre G S} {t : ℝ}
    {y : FlowArgument N S → Form1 N S.size}
    {g : FlowArgument N S → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : 𝔖.IsCollarFlowMap hG ν ϑcol Cfl cg Cβ U Z t y g) :
    𝔖.IsSmallFlowMap hG ν ϑcol Cfl cg Cβ U Z t y g where
  isCollarFlow τ₀ I hI _ := h.isCollarFlow τ₀ I hI
  holomorphic 𝓔 _ _ I p hI hp := h.holomorphic 𝓔 I p (hI.mono fun _ hq ↦ hq.1) hp
  real τ₀ I hI _ := h.real τ₀ I hI

/-- **The maps of the two lemmata give maps with the logarithm of the product** (Core,
`lem:chain-link`, `lem:collar-flow`), with the same functions `E`, `υ`, `𝔶` and `g`. -/
theorem AreLinkMaps.areProductLinkMaps
    (h : 𝔖.AreLinkMaps n Y₀ hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U M) (hδ : 0 ≤ ν.rate) (hCl : 0 ≤ Cl)
    (hY : 𝔖.D'.HasCollar 𝔖.Y) (hR : 2 * S.L ≤ R' * S.L ^ e') (hϑ : ϑ' ≤ ϑ)
    (hs : Real.exp (4 * S.L * ν.rate) * ((2 + 2 * Cl) * ϑ') ≤ 1 / 2) :
    𝔖.AreProductLinkMaps n Y₀ hr hG ν ϑcol ϑf ϑ' Cl Cfl cg Cβ U
      { M with move := fun J ↦ J.productFieldOn 𝔖.X M.cutoff (M.move J) } where
  isProductLinkMap := h.isChainLinkMap.isProductLinkMap hδ hCl hY hR hϑ hs
  isSmallFlowMap := h.isCollarFlowMap.isSmallFlowMap

namespace AreProductLinkMaps

variable (h : 𝔖.AreProductLinkMaps n Y₀ hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U M)
include h

/-- **The conclusions of the two lemmata for the objects of a link at small admissible data** (Core,
`lem:chain-link`, `lem:collar-flow`). -/
theorem eval (hτ₀ : τ₀ ≤ ϑ) (hs : s ≤ ϑ) (hJ : 𝔖.IsLinkArgument n Y₀ hG ν U M.centre τ₀ s J)
    (hsm : J.IsSmallOn 𝔖.X M.cutoff)
    (hform : ∀ b ∈ bondsIn 𝔖.X, S.spacing 0 * ‖J.form b.1 b.2‖ ≤ 1 / 2048) :
    𝔖.HasLinkAt n Y₀ hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U M τ₀ s J :=
  have hl := h.isProductLinkMap.isChainLink τ₀ hτ₀ s hs J hJ hsm
  ⟨hl, h.isSmallFlowMap.isCollarFlow τ₀ _ hl.isFlowArgument ⟨fun b hb ↦ by
    change S.spacing 0 * ‖M.move J b.1 b.2‖ ≤ _
    rw [h.isProductLinkMap.move_eq J b hb]
    exact hsm.norm_productField_le hb, hform⟩⟩

/-- **The field of the link is the logarithm of its product** (Core, `lem:chain-link`,
`lem:product`), at all data. -/
theorem isLogMove (J : LinkArgument N S) : 𝔖.IsLogMove M.cutoff J (M.move J) :=
  fun b hb h₁ h₂ h₃ ↦ by
    rw [h.isProductLinkMap.move_eq J b hb]
    exact isLogMove_movedForm b hb h₁ h₂ h₃

end AreProductLinkMaps

omit [NeZero R] [CompactSpace G.carrier] in
/-- **The field `𝔶` of a link is small on `Y'^∼`** (Core, `lem:collar-flow`): by `eq:flow` at the
bonds which start in `Y'`, and by `𝔶 = 𝒜` at the others.  So it can be the form `𝔄` of the next
link. -/
theorem IsCollarFlow.spacing_mul_norm_field_le {Z : MinimiserCentre G S} {t m κ : ℝ}
    {I : FlowArgument N S} {y : Form1 N S.size}
    {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I y g) (hCfl : 0 ≤ Cfl)
    (hm : ∀ x ∈ 𝔖.Y, 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x +
      𝔖.dataNorm ν.rate I.exponent x ≤ m)
    (hκ : ∀ b ∈ bondsIn 𝔖.X, b.2 ∉ 𝔖.Y → S.spacing 0 * ‖I.move b.1 b.2‖ ≤ κ)
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn 𝔖.X) :
    S.spacing 0 * ‖y b.1 b.2‖ ≤ max (Cfl * m) κ := by
  by_cases hY : b.2 ∈ 𝔖.Y
  · refine le_max_of_le_left ?_
    calc _ ≤ 𝔖.D.spacingAt b.2 * ‖y b.1 b.2‖ :=
          mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)
      _ ≤ _ := mul_norm_le_unitNorm (𝔖.D.spacingAt_pos _).le _
      _ ≤ _ := (h.isFormBoundAt b.2 hY).1
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm b.2 hY) hCfl
  · rw [h.form_eq b hb fun hbY ↦ absurd (mem_bondsIn.1 hbY).1 hY]
    exact le_max_of_le_right (hκ b hb hY)

end LocalisedSetting

namespace Label.AreSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers} {ϑcol ϑf ϑ Cl Cfl cg : ℝ}
  {Cβ : ℝ → ℝ} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- The setting of the third link. -/
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)

/-- The restriction of the reference field to `Y₃^∼`. -/
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)

/-- The restriction of the reference field to `Y₂^∼`. -/
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)

/-- The restriction of the reference field to `Y₁^∼`. -/
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)

/-- **The links at small admissible data form a chain whose moves are the logarithms of their
products** (Core, `def:chain-entries`, `lem:chain-link`): `isBasedLinkChain_eval` for the maps of
`LocalisedSetting.AreProductLinkMaps`, with the hypotheses `IsLogMove` of the results on the sources
of `prop:chain-excess`.  The form `𝔄` of the second and of the third link is the field of the link
before it, which is small by `LocalisedSetting.IsCollarFlow.spacing_mul_norm_field_le`. -/
theorem isBasedLinkChain_eval_product {M₁ M₂ M₃ : LinkMaps N C.toScales G}
    {J₁ J₂ J₃ : LinkArgument N C.toScales} {t τ₁ τ₂ τ₃ s₁ s₂ s₃ : ℝ} (h1 : 1 ≤ P.oldOrder n)
    (hn : P.oldOrder n < n) (hYc : Cubes.IsConn Y₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hM₁ : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hY₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₂)
    (hY₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl)
    (h₃ : (𝔖₃).AreProductLinkMaps n ((C.pi n ℓ.ord_le).unionSites Y₃) hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
      U₃ M₃)
    (h₂ : (𝔖₂).AreProductLinkMaps n ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
      U₂ M₂)
    (h₁ : (𝔖₁).AreProductLinkMaps n ((C.pi n ℓ.ord_le).unionSites Y₁) hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
      U₁ M₁)
    (hJ₃ : (𝔖₃).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₃) hG ν U₃ M₃.centre τ₃ s₃ J₃)
    (hJ₂ : (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂) hG ν U₂ M₂.centre τ₂ s₂ J₂)
    (hJ₁ : (𝔖₁).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₁) hG ν U₁ M₁.centre τ₁ s₁ J₁)
    (hs₃' : J₃.IsSmallOn (𝔖₃).X M₃.cutoff) (hs₂' : J₂.IsSmallOn (𝔖₂).X M₂.cutoff)
    (hs₁' : J₁.IsSmallOn (𝔖₁).X M₁.cutoff)
    (hf₃ : ∀ b ∈ bondsIn (𝔖₃).X, C.spacing 0 * ‖J₃.form b.1 b.2‖ ≤ 1 / 2048)
    (hf₂ : ∀ b ∈ bondsIn (𝔖₂).X, C.spacing 0 * ‖J₂.form b.1 b.2‖ ≤ 1 / 2048)
    (hf₁ : ∀ b ∈ bondsIn (𝔖₁).X, C.spacing 0 * ‖J₁.form b.1 b.2‖ ≤ 1 / 2048)
    (hτ₃ : τ₃ ≤ ϑ) (hs₃ : s₃ ≤ ϑ) (hτ₂ : τ₂ ≤ ϑ) (hs₂ : s₂ ≤ ϑ) (hτ₁ : τ₁ ≤ ϑ) (hs₁ : s₁ ≤ ϑ)
    (hinner : J₃.inner = 0) (hfield₃ : J₂.fluctuation = (M₃.eval τ₃ s₃ J₃).field)
    (hfield₂ : J₁.fluctuation = (M₂.eval τ₂ s₂ J₂).field)
    (hW : EqOnBondsIn (𝔖₁).X J₁.config J₃.config) (ht : 0 ≤ t)
    (hU : IsReferenceField 𝔖₁ hG t U₁) :
    h𝒳.IsBasedLinkChain hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z (M₁.eval τ₁ s₁ J₁)
        (M₂.eval τ₂ s₂ J₂) (M₃.eval τ₃ s₃ J₃) t ∧
      (𝔖₃).IsLogMove M₃.cutoff J₃ (M₃.eval τ₃ s₃ J₃).move ∧
      (𝔖₂).IsLogMove M₂.cutoff J₂ (M₂.eval τ₂ s₂ J₂).move ∧
      (𝔖₁).IsLogMove M₁.cutoff J₁ (M₁.eval τ₁ s₁ J₁).move :=
  ⟨isBasedLinkChain_of_links h1 hn hYc hY hM₁ hY₁₂ hY₂₃ hδ hCfl hCl
    (h₃.eval hτ₃ hs₃ hJ₃ hs₃' hf₃) (h₂.eval hτ₂ hs₂ hJ₂ hs₂' hf₂) (h₁.eval hτ₁ hs₁ hJ₁ hs₁' hf₁)
    hJ₂ hinner hfield₃ hfield₂ hW ht hU, h₃.isLogMove J₃, h₂.isLogMove J₂, h₁.isLogMove J₁⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop
