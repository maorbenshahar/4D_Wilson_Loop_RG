module

public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.ChainSecondSetting
public import CoreLean.WilsonLoop.Core.CollarFlow

/-!
# Three links of one chain

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:chain-pair`, `def:chain-entries` and
`prop:third-configuration`: the three configurations `c₃`, `c₂`, `c₁` of a chain are links in the
sense of `lem:chain-link`, each with the field of `lem:collar-flow`, over one base
`W₀ = e^{ia₀𝐒₀}U`.  The configuration of a link is the configuration before the next one: the field
`𝔶₃` of the first link is the form `𝔄` of the second one, and `𝔶₂` is that of the third one.  The
estimates which follow (`prop:chain-excess`, `lem:kept-anchors`, `lem:anchor-reaction`) all have
these hypotheses.

## Main definitions

* `LinkObjects`: the data and the objects of one link, with its constants.
* `LinkMaps`, `LinkMaps.eval`: the maps of the two lemmata in one setting, and the objects of the
  link at one argument.
* `LocalisedSetting.AreLinkMaps`: the maps have the conclusions of `lem:chain-link` and
  `lem:collar-flow`.
* `LocalisedSetting.IsLogMove`: the field `𝒜` of a link is the logarithm of its product.
* `Label.AreSmallOld.AreChainLinks`: three links of one chain, up to the field of the last one.
* `Label.AreSmallOld.IsLinkChain`: the same with the field `𝔶₁` of the third link.
* `Label.AreSmallOld.IsBasedLinkChain`: a chain of links over one base and one reference field.

## Main statements

* `Label.AreSmallOld.isBasedLinkChain_of_links`, `Label.AreSmallOld.isBasedLinkChain_eval`: the
  links with the conclusions of the two lemmata, and those at admissible data, form a chain.
* `LocalisedSetting.IsChainLink.isLogMove`: the field of a link satisfies `IsLogMove`, since it is
  the logarithm of the product (`IsChainLink.move_eq`).

## Implementation notes

* **Three structures.**  The sources of the links do not depend on the field of the third one, and
  the bound of `k₁` does not use that the bases agree.  Each theorem takes the structure with what
  it uses.
* **The constants.**  In `def:chain-base` the three settings have the same constants `t` and `τ₀`.
  Here each link has its own ones, `refConst` and `baseConst`.
* **The logarithm.**  `lem:chain-link` takes "the field `𝒜` with
  `e^{ia₀𝒜} = e^{ia₀χ𝐇}e^{ia₀𝒜°}e^{ia₀𝔄}`", which in its proof is the logarithm of the product
  (`lem:product`).  So `IsChainLink.move_eq` says it, and the statements with moduli, which read `𝒜`
  on bonds of `Y'^∼` next to the boundary of `Y'`, use it as `LocalisedSetting.IsLogMove`.

## References

* Core `def:chain-pair`, `def:chain-base`, `def:chain-entries`, `prop:first-configuration`,
  `prop:second-configuration`, `prop:third-configuration`, `prop:chain-excess`, `lem:chain-link`,
  `lem:collar-flow`, `lem:product`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid

variable {N : ℕ}

/-! ### The objects of a link -/

/-- **The data and the objects of a link of a chain** (Core, `lem:chain-link`, `lem:collar-flow`):
the data, the centre of the reference field, the cut-off, the objects `𝒜`, `E`, `υ` of the first
lemma, the field `𝔶` and the transformation `g` of the second one, and the constants `t` of the
reference field, `τ₀` of the base and `s` of `eq:link-smallness`. -/
structure LinkObjects (N : ℕ) (S : Scales) (G : GaugeGroup N) where
  /-- The data `W₀`, `𝐒₀`, `g₀`, `𝔄`, `𝒜°`, `𝐇` and `E°`. -/
  argument : LinkArgument N S
  /-- The centre of the reference field. -/
  centre : MinimiserCentre G S
  /-- The cut-off `χ`. -/
  cutoff : Site S.size → ℝ
  /-- The form `𝒜`. -/
  move : Form1 N S.size
  /-- The function `E`. -/
  exponent : LayerValues (Matrix (Fin N) (Fin N) ℂ) S
  /-- The function `υ`. -/
  factor : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  /-- The field `𝔶`. -/
  field : Form1 N S.size
  /-- The transformation `g`. -/
  gauge : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  /-- The constant `t` of the reference field. -/
  refConst : ℝ
  /-- The constant `τ₀` of the base. -/
  baseConst : ℝ
  /-- The number `s` of `eq:link-smallness`. -/
  size : ℝ

/-- **The maps of `lem:chain-link` and `lem:collar-flow` in one setting** (Core), with the centre of
the reference field, its constant and the cut-off for which they are formed. -/
structure LinkMaps (N : ℕ) (S : Scales) (G : GaugeGroup N) where
  /-- The centre of the reference field. -/
  centre : MinimiserCentre G S
  /-- The constant `t` of the reference field. -/
  refConst : ℝ
  /-- The cut-off `χ`. -/
  cutoff : Site S.size → ℝ
  /-- The form `𝒜`. -/
  move : LinkArgument N S → Form1 N S.size
  /-- The function `E`. -/
  exponent : LinkArgument N S → LayerValues (Matrix (Fin N) (Fin N) ℂ) S
  /-- The function `υ`. -/
  factor : LinkArgument N S → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  /-- The field `𝔶`. -/
  field : FlowArgument N S → Form1 N S.size
  /-- The transformation `g`. -/
  gauge : FlowArgument N S → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The objects of a link at the data `J`**, for given maps of the two lemmata: `𝔶` and `g` are
taken at the base of `J`, the form `𝒜(J)` and the function `E(J)`. -/
@[simps]
def LinkMaps.eval {S : Scales} {G : GaugeGroup N} (M : LinkMaps N S G) (τ₀ s : ℝ)
    (J : LinkArgument N S) : LinkObjects N S G where
  argument := J
  centre := M.centre
  cutoff := M.cutoff
  move := M.move J
  exponent := M.exponent J
  factor := M.factor J
  field := M.field ⟨J.toFlowBase, M.move J, M.exponent J⟩
  gauge := M.gauge ⟨J.toFlowBase, M.move J, M.exponent J⟩
  refConst := M.refConst
  baseConst := τ₀
  size := s

/-- The maps are formed for the centre `Z` of the reference field, its constant `t` and the cut-off
`χ`. -/
structure LinkMaps.IsFor {S : Scales} {G : GaugeGroup N} (M : LinkMaps N S G)
    (Z : MinimiserCentre G S) (t : ℝ) (χ : Site S.size → ℝ) : Prop where
  centre_eq : M.centre = Z
  refConst_eq : M.refConst = t
  cutoff_eq : M.cutoff = χ

namespace LocalisedSetting

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  (𝔖 : LocalisedSetting he R he' R')

/-- **The maps have the conclusions of `lem:chain-link` and `lem:collar-flow`** (Core), in one
setting and over one reference field. -/
structure AreLinkMaps [NeZero N] [NeZero R] [NeZero R'] {G : GaugeGroup N} [CompactSpace G.carrier]
    (n : ℕ) (Y₀ : Finset (Site S.size)) {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (ν : FlowNumbers) (ϑcol ϑf ϑ Cl Cfl cg : ℝ) (Cβ : ℝ → ℝ) (U : SupportField G 𝔖.X)
    (M : LinkMaps N S G) : Prop where
  isChainLinkMap : 𝔖.IsChainLinkMap n Y₀ hr hG ν ϑcol ϑf ϑ Cl U M.centre M.cutoff M.move M.exponent
    M.factor
  isCollarFlowMap : 𝔖.IsCollarFlowMap hG ν ϑcol Cfl cg Cβ U M.centre M.refConst M.field M.gauge

/-- **The conclusions of `lem:chain-link` and `lem:collar-flow` at the data `J`** (Core), for the
objects which the maps `M` give there. -/
def HasLinkAt [NeZero N] [NeZero R] [NeZero R'] {G : GaugeGroup N} [CompactSpace G.carrier]
    (n : ℕ) (Y₀ : Finset (Site S.size)) {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (ν : FlowNumbers) (ϑcol ϑf ϑ Cl Cfl cg : ℝ) (Cβ : ℝ → ℝ) (U : SupportField G 𝔖.X)
    (M : LinkMaps N S G) (τ₀ s : ℝ) (J : LinkArgument N S) : Prop :=
  𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U M.centre M.cutoff τ₀ s J (M.eval τ₀ s J).move
      (M.eval τ₀ s J).exponent (M.eval τ₀ s J).factor ∧
    𝔖.IsCollarFlow hG ν Cfl cg Cβ U M.centre M.refConst τ₀
      ⟨J.toFlowBase, (M.eval τ₀ s J).move, (M.eval τ₀ s J).exponent⟩ (M.eval τ₀ s J).field
        (M.eval τ₀ s J).gauge

/-- **The conclusions of the two lemmata for the objects of a link at admissible data** (Core,
`lem:chain-link`, `lem:collar-flow`). -/
theorem AreLinkMaps.eval [NeZero N] [NeZero R] [NeZero R'] {G : GaugeGroup N}
    [CompactSpace G.carrier] {𝔖 : LocalisedSetting he R he' R'} {n : ℕ} {Y₀ : Finset (Site S.size)}
    {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}
    {ϑcol ϑf ϑ Cl Cfl cg τ₀ s : ℝ} {Cβ : ℝ → ℝ} {U : SupportField G 𝔖.X} {M : LinkMaps N S G}
    (h : 𝔖.AreLinkMaps n Y₀ hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U M) (hτ₀ : τ₀ ≤ ϑ) (hs : s ≤ ϑ)
    {J : LinkArgument N S} (hJ : 𝔖.IsLinkArgument n Y₀ hG ν U M.centre τ₀ s J) :
    𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U M.centre M.cutoff τ₀ s J (M.eval τ₀ s J).move
        (M.eval τ₀ s J).exponent (M.eval τ₀ s J).factor ∧
      𝔖.IsCollarFlow hG ν Cfl cg Cβ U M.centre M.refConst τ₀
        ⟨J.toFlowBase, (M.eval τ₀ s J).move, (M.eval τ₀ s J).exponent⟩ (M.eval τ₀ s J).field
          (M.eval τ₀ s J).gauge :=
  have hl := h.isChainLinkMap.isChainLink τ₀ hτ₀ s hs J hJ
  ⟨hl, h.isCollarFlowMap.isCollarFlow τ₀ _ hl.isFlowArgument⟩

/-- **The field `𝒜` of a link is the logarithm of its product** (Core, `lem:chain-link` with
`lem:product`): on the bonds of `Y'^∼` where the three factors of
`e^{ia₀𝒜} = e^{ia₀χ𝐇}e^{ia₀𝒜°}e^{ia₀𝔄}` are near the identity, `a₀‖𝒜‖ ≤ 1/2`.  With the identity
this determines `𝒜` there.  See the implementation notes. -/
def IsLogMove (χ : Site S.size → ℝ) (J : LinkArgument N S) (A : Form1 N S.size) : Prop :=
  ∀ b ∈ bondsIn 𝔖.X, S.spacing 0 * ‖(χ b.2 : ℂ) • J.outer b.1 b.2‖ ≤ 1 / 2048 →
    S.spacing 0 * ‖J.inner b.1 b.2‖ ≤ 1 / 2048 → S.spacing 0 * ‖J.fluctuation b.1 b.2‖ ≤ 1 / 2048 →
      S.spacing 0 * ‖A b.1 b.2‖ ≤ 1 / 2

variable {𝔖} {χ : Site S.size → ℝ} {J : LinkArgument N S} {A : Form1 N S.size}

/-- A field with `a₀‖𝒜‖ ≤ 1/2` on all bonds of `Y'^∼` is the logarithm. -/
theorem isLogMove_of_le (h : ∀ b ∈ bondsIn 𝔖.X, S.spacing 0 * ‖A b.1 b.2‖ ≤ 1 / 2) :
    𝔖.IsLogMove χ J A := fun b hb _ _ _ ↦ h b hb

/-- **The logarithm of the product is a logarithm in the sense of `IsLogMove`** (Core,
`lem:product`): the form `a₀⁻¹Ψ(Ψ(a₀χ𝐇, a₀𝒜°), a₀𝔄)`. -/
theorem isLogMove_movedForm : 𝔖.IsLogMove χ J (movedForm (S.spacing 0)
    (movedForm (S.spacing 0) (scaleForm (fun z ↦ (χ z : ℂ)) J.outer) J.inner) J.fluctuation) := by
  intro b _ h₁ h₂ h₃
  have h₁₂ := mul_norm_movedForm_le le_rfl
    (A := scaleForm (fun z ↦ (χ z : ℂ)) J.outer) h₁ h₂ (by norm_num) (by norm_num)
  exact (mul_norm_movedForm_le le_rfl h₁₂ h₃ (by norm_num) (by norm_num)).trans (by norm_num)

/-- **The field of a link is the logarithm of its product** (Core, `lem:chain-link`, `lem:product`),
by the clause `IsChainLink.move_eq`. -/
theorem IsChainLink.isLogMove [NeZero N] [NeZero R] [NeZero R'] {G : GaugeGroup N}
    [CompactSpace G.carrier] {n : ℕ} {Y₀ : Finset (Site S.size)} {r : ℝ} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {ν : FlowNumbers} {ϑcol ϑf ϑ Cl : ℝ}
    {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S} {υ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {τ₀ s : ℝ}
    (h : 𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J A E υ) : 𝔖.IsLogMove χ J A :=
  fun b hb h₁ h₂ h₃ ↦ by
    rw [h.move_eq b hb]
    exact isLogMove_movedForm (𝔖 := 𝔖) b hb h₁ h₂ h₃

end LocalisedSetting

/-! ### The links of a chain -/

namespace Label.AreSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {r : ℝ}
  (hr : G.IsLogRadius r) (hG : G.LieInput) (ν : FlowNumbers) (ϑcol ϑf ϑ Cl Cfl cg : ℝ) (Cβ : ℝ → ℝ)
  (Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx) (Z : ℓ.ChainCentre G)
  (Λ₁ Λ₂ Λ₃ : LinkObjects N C.toScales G)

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

/-- **Three links of one chain, up to the field of the last one** (Core, `def:chain-entries`,
`prop:first-configuration`, `prop:second-configuration`, `prop:third-configuration`), over the
reference field `U` of the centre `Z`: the domains `Y₁^∼ ⊆ Y₂`, `Y₂^∼ ⊆ Y₃` of a chain with
`1 ≤ h < n`, where `Y₂` is connected and contains the components which it meets; for the three
settings of `def:chain-base`, the conclusions of `lem:chain-link` for each link and of
`lem:collar-flow` for the first two; the form `𝒜°` of the first link vanishes; and the fields `𝔶₃`
and `𝔶₂` are the forms `𝔄` of the second and of the third link.

The hypotheses of `lem:chain-link` on the data are asked for the second link only, since the others
are not used. -/
structure AreChainLinks : Prop where
  one_le_oldOrder : 1 ≤ P.oldOrder n
  oldOrder_lt : P.oldOrder n < n
  isConn₂ : Cubes.IsConn Y₂
  isUnionOfComponents₂ : Cubes.IsUnionOfComponents 𝒳 Y₂
  two_le_M₁ : 2 ≤ 𝔫.toBoundaryParams.M₁
  /-- `Y₁^∼ ⊆ Y₂`. -/
  enlarge₁_subset : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁) ⊆
    (C.pi n ℓ.ord_le).unionSites Y₂
  /-- `Y₂^∼ ⊆ Y₃`. -/
  enlarge₂_subset : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
    (C.pi n ℓ.ord_le).unionSites Y₃
  rate_nonneg : 0 ≤ ν.rate
  flowConst_nonneg : 0 ≤ Cfl
  linkConst_nonneg : 0 ≤ Cl
  /-- `𝒜° = 0` for the first link (`prop:first-configuration`). -/
  inner₃ : Λ₃.argument.inner = 0
  link₃ : (𝔖₃).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₃) hr hG ν ϑcol ϑf ϑ Cl U₃ Λ₃.centre
    Λ₃.cutoff Λ₃.baseConst Λ₃.size Λ₃.argument Λ₃.move Λ₃.exponent Λ₃.factor
  flow₃ : (𝔖₃).IsCollarFlow hG ν Cfl cg Cβ U₃ Λ₃.centre Λ₃.refConst Λ₃.baseConst
    ⟨Λ₃.argument.toFlowBase, Λ₃.move, Λ₃.exponent⟩ Λ₃.field Λ₃.gauge
  /-- The configuration `W₃ = e^{ia₀𝔶₃}W₀` is the one before the second link. -/
  field₃_eq : Λ₃.field = Λ₂.argument.fluctuation
  argument₂ : (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂) hG ν U₂ Λ₂.centre Λ₂.baseConst
    Λ₂.size Λ₂.argument
  link₂ : (𝔖₂).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl U₂ Λ₂.centre
    Λ₂.cutoff Λ₂.baseConst Λ₂.size Λ₂.argument Λ₂.move Λ₂.exponent Λ₂.factor
  flow₂ : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U₂ Λ₂.centre Λ₂.refConst Λ₂.baseConst
    ⟨Λ₂.argument.toFlowBase, Λ₂.move, Λ₂.exponent⟩ Λ₂.field Λ₂.gauge
  /-- The configuration `W₂ = e^{ia₀𝔶₂}W₀` is the one before the third link. -/
  field₂_eq : Λ₂.field = Λ₁.argument.fluctuation
  link₁ : (𝔖₁).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₁) hr hG ν ϑcol ϑf ϑ Cl U₁ Λ₁.centre
    Λ₁.cutoff Λ₁.baseConst Λ₁.size Λ₁.argument Λ₁.move Λ₁.exponent Λ₁.factor

/-- **Three links of one chain** (Core, `def:chain-entries`, `prop:third-configuration`), with the
field `𝔶₁` of the third configuration `W₁ = e^{ia₀𝔶₁}W₀`. -/
structure IsLinkChain : Prop extends
    h𝒳.AreChainLinks hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ where
  flow₁ : (𝔖₁).IsCollarFlow hG ν Cfl cg Cβ U₁ Λ₁.centre Λ₁.refConst Λ₁.baseConst
    ⟨Λ₁.argument.toFlowBase, Λ₁.move, Λ₁.exponent⟩ Λ₁.field Λ₁.gauge

/-- **Three links of one chain over one base** (Core, `def:chain-base`): the first and the third
link have the same configuration `W₀` on `Y₁^∼`, and the restriction of `U` to `Y₁^∼` is a reference
field with the constant `t`. -/
structure IsBasedLinkChain (t : ℝ) : Prop extends
    h𝒳.IsLinkChain hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ where
  config_eq : EqOnBondsIn (𝔖₁).X Λ₁.argument.config Λ₃.argument.config
  const_nonneg : 0 ≤ t
  isReferenceField : IsReferenceField 𝔖₁ hG t U₁

variable {h𝒳 hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃}

namespace AreChainLinks

variable (H : h𝒳.AreChainLinks hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃)
include H

theorem one_le : 1 ≤ n := H.one_le_oldOrder.trans H.oldOrder_lt.le

theorem subset₁₂ : (C.pi n ℓ.ord_le).unionSites Y₁ ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ :=
  ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans H.enlarge₁_subset

theorem subset₂₃ : (C.pi n ℓ.ord_le).unionSites Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites Y₃ :=
  ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans H.enlarge₂_subset

theorem enlarge₁_subset₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁) ⊆
    (C.pi n ℓ.ord_le).unionSites Y₃ :=
  H.enlarge₁_subset.trans H.subset₂₃

/-- The conclusions of `lem:collar-flow` for the first link, with the form `𝔄` of the second. -/
theorem flow₃' : (𝔖₃).IsCollarFlow hG ν Cfl cg Cβ U₃ Λ₃.centre Λ₃.refConst Λ₃.baseConst
    ⟨Λ₃.argument.toFlowBase, Λ₃.move, Λ₃.exponent⟩ Λ₂.argument.fluctuation Λ₃.gauge :=
  H.field₃_eq ▸ H.flow₃

/-- The conclusions of `lem:collar-flow` for the second link, with the form `𝔄` of the third. -/
theorem flow₂' : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U₂ Λ₂.centre Λ₂.refConst Λ₂.baseConst
    ⟨Λ₂.argument.toFlowBase, Λ₂.move, Λ₂.exponent⟩ Λ₁.argument.fluctuation Λ₂.gauge :=
  H.field₂_eq ▸ H.flow₂

end AreChainLinks

/-- **Links with the conclusions of the two lemmata form a chain** (Core, `def:chain-entries`): for
the objects of three maps at data `J₃`, `J₂`, `J₁`, such that the field of each link is the form `𝔄`
of the next one, the form `𝒜°` of the first link vanishes and the first and the third link have one
base. -/
theorem isBasedLinkChain_of_links {M₁ M₂ M₃ : LinkMaps N C.toScales G}
    {J₁ J₂ J₃ : LinkArgument N C.toScales} {t τ₁ τ₂ τ₃ s₁ s₂ s₃ : ℝ} (h1 : 1 ≤ P.oldOrder n)
    (hn : P.oldOrder n < n) (hYc : Cubes.IsConn Y₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hM₁ : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hY₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₂)
    (hY₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl)
    (h₃ : (𝔖₃).HasLinkAt n ((C.pi n ℓ.ord_le).unionSites Y₃) hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₃ M₃ τ₃
      s₃ J₃)
    (h₂ : (𝔖₂).HasLinkAt n ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₂ M₂ τ₂
      s₂ J₂)
    (h₁ : (𝔖₁).HasLinkAt n ((C.pi n ℓ.ord_le).unionSites Y₁) hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₁ M₁ τ₁
      s₁ J₁)
    (hJ₂ : (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂) hG ν U₂ M₂.centre τ₂ s₂ J₂)
    (hinner : J₃.inner = 0) (hfield₃ : J₂.fluctuation = (M₃.eval τ₃ s₃ J₃).field)
    (hfield₂ : J₁.fluctuation = (M₂.eval τ₂ s₂ J₂).field)
    (hW : EqOnBondsIn (𝔖₁).X J₁.config J₃.config) (ht : 0 ≤ t)
    (hU : IsReferenceField 𝔖₁ hG t U₁) :
    h𝒳.IsBasedLinkChain hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z (M₁.eval τ₁ s₁ J₁)
      (M₂.eval τ₂ s₂ J₂) (M₃.eval τ₃ s₃ J₃) t where
  one_le_oldOrder := h1
  oldOrder_lt := hn
  isConn₂ := hYc
  isUnionOfComponents₂ := hY
  two_le_M₁ := hM₁
  enlarge₁_subset := hY₁₂
  enlarge₂_subset := hY₂₃
  rate_nonneg := hδ
  flowConst_nonneg := hCfl
  linkConst_nonneg := hCl
  inner₃ := hinner
  link₃ := h₃.1
  flow₃ := h₃.2
  field₃_eq := hfield₃.symm
  argument₂ := hJ₂
  link₂ := h₂.1
  flow₂ := h₂.2
  field₂_eq := hfield₂.symm
  link₁ := h₁.1
  flow₁ := h₁.2
  config_eq := hW
  const_nonneg := ht
  isReferenceField := hU

/-- **The links at admissible data form a chain** (Core, `def:chain-entries`): for maps of the two
lemmata in the three settings and data `J₃`, `J₂`, `J₁` which satisfy the hypotheses of
`lem:chain-link` (`eq:link-smallness`), such that the field of each link is the form `𝔄` of the next
one, the form `𝒜°` of the first link vanishes and the first and the third link have one base. -/
theorem isBasedLinkChain_eval {M₁ M₂ M₃ : LinkMaps N C.toScales G}
    {J₁ J₂ J₃ : LinkArgument N C.toScales} {t τ₁ τ₂ τ₃ s₁ s₂ s₃ : ℝ} (h1 : 1 ≤ P.oldOrder n)
    (hn : P.oldOrder n < n) (hYc : Cubes.IsConn Y₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hM₁ : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hY₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₂)
    (hY₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl)
    (h₃ : (𝔖₃).AreLinkMaps n ((C.pi n ℓ.ord_le).unionSites Y₃) hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₃ M₃)
    (h₂ : (𝔖₂).AreLinkMaps n ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₂ M₂)
    (h₁ : (𝔖₁).AreLinkMaps n ((C.pi n ℓ.ord_le).unionSites Y₁) hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₁ M₁)
    (hJ₃ : (𝔖₃).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₃) hG ν U₃ M₃.centre τ₃ s₃ J₃)
    (hJ₂ : (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂) hG ν U₂ M₂.centre τ₂ s₂ J₂)
    (hJ₁ : (𝔖₁).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₁) hG ν U₁ M₁.centre τ₁ s₁ J₁)
    (hτ₃ : τ₃ ≤ ϑ) (hs₃ : s₃ ≤ ϑ) (hτ₂ : τ₂ ≤ ϑ) (hs₂ : s₂ ≤ ϑ) (hτ₁ : τ₁ ≤ ϑ) (hs₁ : s₁ ≤ ϑ)
    (hinner : J₃.inner = 0) (hfield₃ : J₂.fluctuation = (M₃.eval τ₃ s₃ J₃).field)
    (hfield₂ : J₁.fluctuation = (M₂.eval τ₂ s₂ J₂).field)
    (hW : EqOnBondsIn (𝔖₁).X J₁.config J₃.config) (ht : 0 ≤ t)
    (hU : IsReferenceField 𝔖₁ hG t U₁) :
    h𝒳.IsBasedLinkChain hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z (M₁.eval τ₁ s₁ J₁)
      (M₂.eval τ₂ s₂ J₂) (M₃.eval τ₃ s₃ J₃) t :=
  isBasedLinkChain_of_links h1 hn hYc hY hM₁ hY₁₂ hY₂₃ hδ hCfl hCl (h₃.eval hτ₃ hs₃ hJ₃)
    (h₂.eval hτ₂ hs₂ hJ₂) (h₁.eval hτ₁ hs₁ hJ₁) hJ₂ hinner hfield₃ hfield₂ hW ht hU

end Label.AreSmallOld

end CoreLean.WilsonLoop
