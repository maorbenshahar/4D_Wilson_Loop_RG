module

public import CoreLean.WilsonLoop.Core.ConstructionMembershipLinks

/-!
# The three frames in the class of a chain

Core `def:chain-entries`(i), `lem:chain-link`, `def:evaluation-pairs`(ii).
`Fields.AtCentres` specifies which link maps are being read at the operation.
`AtCentres.isOver` uses a based chain on cubes. Its version `isOver_of_links`
also accepts the last link on a finer domain. The minimiser on the full
domain and its restriction off the hole are distinguished throughout.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ConstructionChain

open Label SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {A : ConstructionNumbers C G} {n : ℕ} {ℓ : Label C n}
  {d : ConstructionChain A ℓ} {Y : Finset (Site C.size)}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Y₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) d.regions.third
local notation "Y₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) d.regions.second
local notation "Y₁" => d.regions.first
local notation "𝔟" => d.stages.toBoundaryParams
local notation "𝔖₃" => d.small.firstSetting 𝔟 d.hL Y₃
local notation "𝔖₂" => d.small.secondSetting 𝔟 d.hL Y₂
local notation "𝔖₁" => d.small.thirdSetting 𝔟 d.hL Y₁

variable (d) in
/-- Core `def:chain-pair`(iv). Off the hole the whole domain of the second
link is supported, including the sites in treated components. -/
theorem second_support :
    Y₂ ∩ (ℓ.chainOuterRegion d.P.toOperationParams d.components ∩ ℓ.supportPlus) =
      (𝔖₂).Y := by
  apply AreSmallOld.inter_chainOuterRegion_inter_eq
  intro x hx
  obtain ⟨hy, hn⟩ := mem_sdiff.1 hx
  rcases mem_union.1 (d.middle.subset_union_treatedRegion (d.domains.subset₂₃ hy)) with h | h
  · exact h
  exact ℓ.support_subset_supportPlus (ℓ.Ω_one_subset_support
    (d.positive.trans d.lower.le) (d.small.treatedRegion_inter_chainOuterRegion_subset
      (mem_inter.2 ⟨h, mem_compl.2 hn⟩)))

namespace Fields

/-- Identifications of the regular data of `def:chain-pair` with the input
to `lem:chain-link`. The link formula is used on the refined domain of the
last link. Its full chart and restriction are the inputs from
`lem:third-exists` and `prop:third-configuration`. -/
structure AtCentres (f : d.Fields) (q : PairOn N Y) (B : Form1 N C.size)
    (ν : FlowNumbers) (ϑf ϑ : ℝ) (L₁ L₂ L₃ : LinkObjects N C.toScales G)
    (k₁ : Site C.size → GLN) : Prop where
  a₀ : ν.a₀v = A.K.a₀v
  a₁ : ν.a₁v = A.K.a₁v
  argument : q.EqOnInterior (PairOn.ofConfig Y f.F.pairConfig (f.F.pairEntry (C.spacing 0)))
  base : EqOnBondsIn Y₃ L₃.argument.config (q.base (C.spacing 0) B)
  common : EqOnBondsIn (𝔖₂).Y L₂.argument.config L₃.argument.config
  inner : ∃ V₀ : Data G C.toScales,
    (∀ T ∈ d.components, ∀ b ∈ ℓ.treatedBoxBonds d.P T,
      V₀ n b.1 b.2 = d.referenceData T n b.1 b.2) ∧
    EqOnBondsIn (ℓ.chainNbhd d.P.toOperationParams d.components 2) f.frames.inner
      (d.small.chainCutField 𝔟 d.hL
        (ℓ.chainOldData d.P.toOperationParams d.components d.stages.cubeTest.hr d.V) V₀).toConfig
  /-- The frame supplied to the second field is the output of the first flow. -/
  config : EqOnBondsIn Y₃ f.frames.first.config L₃.representative
  first : (𝔖₃).IsLinkReading n Y₃ A.boundary.hr A.boundary.hG ν ϑf ϑ
    (restrict (𝔖₃).X f.centre.chain.base) L₃ (d.small.firstLink 𝔟 d.hL f.centre.chain)
    ((d.small.chainNewSeq d.hL).linkData
      (ℓ.pairBoxData d.P.toOperationParams d.components f.arguments.boxField f.F.pairConfig)
      f.arguments.form₃ f.F.pairConfig) f.frames.first.gauge
  second : (𝔖₂).IsLinkReading n Y₂ A.boundary.hr A.boundary.hG ν ϑf ϑ
    (restrict (𝔖₂).X f.centre.chain.base) L₂ (d.small.secondLink 𝔟 d.hL f.centre.chain)
    (outerSeq[d.small, d.hL, 𝔟].linkData
      (ℓ.pairCutData d.P.toOperationParams d.components f.arguments.cutReference f.F.pairConfig)
      f.arguments.form₂ f.c₃) f.frames.second.gauge
  full : (ℓ.labelSeqOn 𝔟 Y₁).IsConstructionLink A.boundary.hr A.boundary.hG
    (Y₁ ∩ ℓ.chainNewSupport d.components) A.K.a₀v A.K.a₁v
    (ℓ.thirdLink d.P.toOperationParams d.components 𝔟 Y₁
      (f.centre.chainOn d.components Y₁ f.fields))
    (ℓ.toDomainSeq.linkData (d.small.regionLabelData d.hL d.stages d.rotation d.s f.centre
      f.F f.fields d.regions) f.arguments.form₁ f.c₂)
  third : ∃ Z V, (𝔖₁).IsLinkReading n Y₁ A.boundary.hr A.boundary.hG ν ϑf ϑ
      (restrict (𝔖₁).X f.centre.chain.base) L₁ Z V k₁ ∧
    EqOnBondsIn (𝔖₁).Y f.c₁ ((𝔖₁).D'.minimiserAt A.boundary.hG (𝔖₁).Y Z V)

variable {f : d.Fields} {q : PairOn N Y} {B : Form1 N C.size}
  {ν : FlowNumbers} {ϑcol ϑf ϑ Cl Cfl cg t : ℝ} {Cβ : ℝ → ℝ}
  {L₁ L₂ L₃ : LinkObjects N C.toScales G} {k₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "U₃" => restrict (LocalisedSetting.X 𝔖₃) f.centre.chain.base
local notation "U₂" => restrict (LocalisedSetting.X 𝔖₂) f.centre.chain.base
local notation "U₁" => restrict (LocalisedSetting.X 𝔖₁) f.centre.chain.base

/-- Core `def:chain-entries` on either grid. Each application of `eq:link`
uses the corresponding data of the operation. The first two charts are
proved defined here, the third is read through its restriction. -/
theorem AtCentres.isOver_of_links (h : f.AtCentres q B ν ϑf ϑ L₁ L₂ L₃ k₁)
    (hc : G.carrier ≤ G.complexified) (hn : 0 ≤ Cfl) (hs : Cfl * ϑcol < 1 / 4)
    (hl₃ : (𝔖₃).IsChainLink n Y₃ A.boundary.hr A.boundary.hG ν ϑcol ϑf ϑ Cl U₃
      L₃.centre L₃.cutoff L₃.baseConst L₃.size L₃.argument L₃.move L₃.exponent L₃.factor)
    (hf₃ : (𝔖₃).IsCollarFlow A.boundary.hG ν Cfl cg Cβ U₃ L₃.centre L₃.refConst
      L₃.baseConst ⟨L₃.argument.toFlowBase, L₃.move, L₃.exponent⟩ L₃.field L₃.gauge)
    (hl₂ : (𝔖₂).IsChainLink n Y₂ A.boundary.hr A.boundary.hG ν ϑcol ϑf ϑ Cl U₂
      L₂.centre L₂.cutoff L₂.baseConst L₂.size L₂.argument L₂.move L₂.exponent L₂.factor)
    (hf₂ : (𝔖₂).IsCollarFlow A.boundary.hG ν Cfl cg Cβ U₂ L₂.centre L₂.refConst
      L₂.baseConst ⟨L₂.argument.toFlowBase, L₂.move, L₂.exponent⟩ L₂.field L₂.gauge)
    (hl₁ : (𝔖₁).IsChainLink n Y₁ A.boundary.hr A.boundary.hG ν ϑcol ϑf ϑ Cl U₁
      L₁.centre L₁.cutoff L₁.baseConst L₁.size L₁.argument L₁.move L₁.exponent L₁.factor)
    (hf₁ : (𝔖₁).IsCollarFlow A.boundary.hG ν Cfl cg Cβ U₁ L₁.centre L₁.refConst
      L₁.baseConst ⟨L₁.argument.toFlowBase, L₁.move, L₁.exponent⟩ L₁.field L₁.gauge)
    (hb : EqOnBondsIn (𝔖₁).Y L₁.argument.config L₃.argument.config) :
    f.IsOver q (restrict Y f.centre.chain.base) B L₂.representative L₁.representative k₁ := by
  obtain ⟨hd₃, hs₃, h₃⟩ := h.first.frame hl₃ hf₃ hc hn hs
  obtain ⟨hd₂, hs₂, h₂⟩ := h.second.frame hl₂ hf₂ hc hn hs
  obtain ⟨Z, V, hV, hr⟩ := h.third
  obtain ⟨-, hs₁, h₁⟩ := hV.frame hl₁ hf₁ hc hn hs
  have he₃ : Y₃ ∩ ℓ.chainNewSupport d.components = Y₃ :=
    inter_eq_left.2 d.middle.subset_union_treatedRegion
  have he₂ := d.second_support
  have h₂₃ : (𝔖₂).Y ⊆ Y₃ := sdiff_subset.trans d.domains.subset₂₃
  have h₁₂ : (𝔖₁).Y ⊆ (𝔖₂).Y := sdiff_subset_sdiff d.domains.subset₁₂ subset_rfl
  have hr₂ := h₂.over_move A.boundary.hG hs₂ hs₃ h₂₃ h.common (h.config.mono h₂₃)
  have hr₁ := h₁.over_move A.boundary.hG hs₁ hs₂ h₁₂
    (hb.trans (h.common.mono h₁₂).symm) (.refl _ _)
  refine { argument := h.argument, gaugeField := rfl, inner := h.inner
           first := ?_, second := ?_, third := h.full
           frame₃ := ?_, frame₂ := ?_
           frame₁ := ⟨hr₁.exists_form, hr₁.mem_complexified, hr.trans hr₁.eq_gauge⟩ }
  · rw [he₃, ← h.a₀, ← h.a₁]
    exact hd₃
  · rw [he₂, ← h.a₀, ← h.a₁]
    exact hd₂
  · refine ⟨⟨L₃.field, fun b hb ↦ (hs₃ b hb).1, ?_⟩, h₃.mem_complexified, ?_⟩
    · intro b hb
      rw [h.config b hb, LinkObjects.representative, expMul, expMul, h.base b hb]
    · change EqOnBondsIn Y₃ (d.small.firstConfig 𝔟 d.hL ℓ.supportPlus Y₃ f.centre.chain
        f.arguments) _
      unfold AreSmallOld.firstConfig
      rw [show Y₃ ∩ (ℓ.supportPlus ∪ ℓ.treatedRegion d.components) = Y₃ from he₃]
      intro b hb
      refine (h₃.eq_gauge b hb).trans ?_
      rw [Config.gauge, Config.gauge, h.config b hb]
  · change IsFrame _ _ _ _ (d.small.secondConfig 𝔟 d.hL ℓ.supportPlus Y₂ Y₃ f.centre.chain
      f.arguments) _ _
    unfold AreSmallOld.secondConfig
    rw [he₂, chainOuterRegion, ← sdiff_eq_inter_compl]
    exact hr₂

/-- The based chain of Core `lem:chain-link` supplies all three frames
of `def:evaluation-pairs`(ii) when the last domain is a union of cubes. -/
theorem AtCentres.isOver (h : f.AtCentres q B ν ϑf ϑ L₁ L₂ L₃ k₁)
    (hc : G.carrier ≤ G.complexified) (hs : Cfl * ϑcol < 1 / 4)
    {T : Finset (C.pi n ℓ.ord_le).Idx} (hT : Y₁ = (C.pi n ℓ.ord_le).unionSites T)
    (H : d.small.IsBasedLinkChain d.hL d.stages A.boundary.hr A.boundary.hG ν
      ϑcol ϑf ϑ Cl Cfl cg Cβ T d.regions.second d.regions.third f.centre.chain L₁ L₂ L₃ t) :
    f.IsOver q (restrict Y f.centre.chain.base) B L₂.representative L₁.representative k₁ := by
  refine h.isOver_of_links hc H.flowConst_nonneg hs H.link₃ H.flow₃ H.link₂ H.flow₂ ?_ ?_ ?_
  · rw [hT]
    exact H.link₁
  · rw [hT]
    exact H.flow₁
  · rw [hT]
    exact H.config_eq.mono (LocalisedSetting.Y_subset_X _)

end Fields

end CoreLean.WilsonLoop.ConstructionChain
