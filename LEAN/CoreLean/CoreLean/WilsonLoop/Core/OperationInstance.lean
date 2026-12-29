module

public import CoreLean.WilsonLoop.Core.MinimiserRestriction

public import CoreLean.WilsonLoop.Core.ConstructionMembershipFrames
public import CoreLean.WilsonLoop.Core.ChainSecondHolomorphic
public import CoreLean.WilsonLoop.Core.ChainCentreArgument
public import CoreLean.WilsonLoop.Core.GluedBoxes

/-!
# Reading an operation at the centres of its links

Core `def:chain-pair`, `lem:chain-link`, `prop:first-configuration`,
`prop:second-configuration` and `def:evaluation-pairs`(ii).
Choose the collar radius before applying the link lemma. Read the transformed
rows at the block centres, then cancel the actual first gauge to identify
the frame used in the second field. The last domain can use either grid.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label SmallFieldBlocks SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace LocalisedSetting

variable {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}
  {a b Cfl cg : ℝ} {Cβ : ℝ → ℝ}

omit [NeZero R] in
/-- Restrict the argument of the maps in Core `lem:collar-flow`, including
the neighbourhood on which they are holomorphic. -/
theorem HasCollarFlow.mono (H : 𝔖.HasCollarFlow hr hG ν b Cfl cg Cβ) (hab : a ≤ b) :
    𝔖.HasCollarFlow hr hG ν a Cfl cg Cβ := by
  intro t ht U hu Z hz
  obtain ⟨y, g, h⟩ := H t (ht.trans hab) U hu Z hz
  have lift {τ I} (hi : 𝔖.IsFlowArgument hG ν a U Z τ I) :
      𝔖.IsFlowArgument hG ν b U Z τ I :=
    ⟨hi.isFlowBase, { hi.isFlowSource with
      norm_le := fun x hx ↦ (hi.isFlowSource.norm_le x hx).trans hab }, hi.le.trans hab, hi.isSmall⟩
  refine ⟨y, g, fun τ I hi ↦ h.isCollarFlow τ I (lift hi), ?_,
    fun τ I hi ↦ h.real τ I (lift hi)⟩
  intro E _ _ I p hp
  exact h.holomorphic E I p (hp.mono fun _ hq ↦ hq.imp fun _ ↦ lift)

/-- The transformation in Core `eq:link` in terms of the total gauge `h`.
Only the quotient by the central gauge must be close to the identity. -/
theorem isLinkReading_of_transform {n : ℕ} {Y : Finset (Site S.size)}
    {U : SupportField G 𝔖.X} {L : LinkObjects N S G} {Z : MinimiserCentre G S}
    {V : ComplexData N S} {ϑf ϑ η : ℝ}
    {h h₀ k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hz : 𝔖.IsLinkCentre hr hG ν ϑf U h₀ Z)
    (hw : ∀ x ∈ 𝔖.Y, (h * h₀⁻¹) (bc 𝔖.D'.toDomSeq x) ∈ G.complexified ∧
      ‖((h * h₀⁻¹) (bc 𝔖.D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η)
    (hs : L.size + η ≤ ϑ)
    (hv : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      V i b.1 b.2 = (𝔖.linkData n Y L.argument).transform h i b.1 b.2)
    (hk : ∀ x ∈ 𝔖.Y, k x = h (bc 𝔖.D'.toDomSeq x) *
      L.factor (bc 𝔖.D'.toDomSeq x) * (L.gauge x)⁻¹) :
    𝔖.IsLinkReading n Y hr hG ν ϑf ϑ U L Z V k := by
  refine ⟨h₀, h * h₀⁻¹, η, hz, hw, hs, ?_, ?_⟩
  · simpa only [Pi.mul_apply, Pi.inv_apply, inv_mul_cancel_right] using hv
  · simpa only [Pi.mul_apply, Pi.inv_apply, inv_mul_cancel_right] using hk

end LocalisedSetting

/-- Choose `ϑcol` in Core `lem:collar-flow` small enough for the logarithm
of two frames before choosing the constants of `lem:chain-link`. -/
theorem MinimiserConstants.CollarFlow.exists_log_radius {r : ℝ} {L e : ℕ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r L} {ν : FlowNumbers}
    (H : K.CollarFlow hr hG e ν) :
    ∃ a Cfl cg Cβ, K.IsCollarFlowConstants hr hG e ν a Cfl cg Cβ ∧ Cfl * a < 1 / 4 := by
  obtain ⟨b, Cfl, cg, Cβ, h⟩ := H
  obtain ⟨a, ha, hab, hc⟩ : ∃ a > (0 : ℝ), a ≤ b ∧ Cfl * a ≤ 1 / 8 := by
    simpa using exists_pos_forall_mul_le [(1, b), (Cfl, 1 / 8)] (by simp [h.pos])
  refine ⟨a, Cfl, cg, Cβ, ⟨ha, ?_, ?_, ?_⟩, by linarith⟩
  · exact h.nonneg
  · intro S hS f R hf D he hef hR n hn hn' hD eg heg he' hg Y hY
    exact (h.localised hS D he hef hR n hn hn' hD eg heg he' hg Y hY).mono hab
  · intro S hS f R hf he 𝔖 hef hR n hn hn' eg heg he' Y hy hw
    exact (h.refinement hS 𝔖 hef hR n hn hn' eg heg he' Y hy hw).mono hab

namespace ConstructionChain

variable {C : CubeSystem} {A : ConstructionNumbers C G} {n : ℕ} {ℓ : Label C n}
  {d : ConstructionChain A ℓ} {f : d.Fields} {Y : Finset (Site C.size)}
  {q : PairOn N Y} {B : Form1 N C.size} {ν : FlowNumbers} {ϑf ϑ : ℝ}
  {L₁ L₂ L₃ : LinkObjects N C.toScales G}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Y₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) d.regions.third
local notation "Y₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) d.regions.second
local notation "Y₁" => d.regions.first
local notation "𝔟" => d.stages.toBoundaryParams
local notation "𝔖₃" => d.small.firstSetting 𝔟 d.hL Y₃
local notation "𝔖₂" => d.small.secondSetting 𝔟 d.hL Y₂
local notation "𝔖₁" => d.small.thirdSetting 𝔟 d.hL Y₁
local notation "U₃" => restrict (LocalisedSetting.X 𝔖₃) f.centre.chain.base
local notation "U₂" => restrict (LocalisedSetting.X 𝔖₂) f.centre.chain.base
local notation "U₁" => restrict (LocalisedSetting.X 𝔖₁) f.centre.chain.base

/-- The box data `V₀` of Core `def:chain-members`, glued on the bonds
meeting the boxes. Only layer `n` enters the cut there. -/
def cutData (d : ConstructionChain A ℓ) : Data G C.toScales :=
  Data.ofLayer n (ℓ.glueBoxes d.P d.components (fun T ↦ d.referenceData T n) 1)

/-- Core `eq:chain-box-field` at a bond with an end in a treated box. -/
theorem cutData_eq (d : ConstructionChain A ℓ) {T} (ht : T ∈ d.components)
    {b} (hb : b ∈ ℓ.treatedBoxBonds d.P T) :
    d.cutData n b.1 b.2 = d.referenceData T n b.1 b.2 := by
  rw [cutData, Data.ofLayer_same]
  exact d.small.glueBoxes_of_mem ht hb

namespace Fields

/-- The argument of Core `def:chain-fields` in its given frame. Boundary
currents are immaterial, as in `def:chain-entries`. -/
structure Presents (f : d.Fields) (q : PairOn N Y) : Prop where
  config : EqOnBondsIn Y q.toConfig f.F.pairConfig
  entry : ∀ b ∈ innerBondsIn Y, q.toForm b.1 b.2 = f.F.pairEntry (C.spacing 0) b.1 b.2

/-- Restriction of the pair in the frame is a presentation on every domain. -/
theorem presents_ofConfig (f : d.Fields) (Y : Finset (Site C.size)) :
    f.Presents (PairOn.ofConfig Y f.F.pairConfig (f.F.pairEntry (C.spacing 0))) := by
  refine ⟨PairOn.toConfig_ofConfig _ _, fun b hb ↦ ?_⟩
  rw [PairOn.toForm_of_mem _ (innerBondsIn_subset_bondsIn Y hb)]
  rfl

/-- The frame of the argument gives the same reading on the interior. -/
theorem Presents.interior (h : f.Presents q) :
    q.EqOnInterior (PairOn.ofConfig Y f.F.pairConfig (f.F.pairEntry (C.spacing 0))) := by
  constructor
  · funext b
    rw [← q.toConfig_of_mem b.2]
    exact h.config _ b.2
  · intro b hb
    rw [← q.toForm_apply b]
    exact h.entry _ hb

/-- Recover the base from the move on `Y₃`, without imposing an extension
of the pair away from its domain (Core `prop:first-configuration`). -/
theorem Presents.base (h : f.Presents q) (hy : Y₃ ⊆ Y)
    {W : Config N C.size} (hw : f.F.pairConfig = expMul (C.spacing 0) B W) :
    EqOnBondsIn Y₃ W (q.base (C.spacing 0) B) := by
  intro b hb
  have he := h.config b (bondsIn_mono hy hb)
  rw [hw] at he
  exact (congrArg (fun U : Config N C.size ↦ U b.1 b.2)
    (expMul_neg_expMul (C.spacing 0) B W)).symm.trans
      (congrArg (expU ((Complex.I * (C.spacing 0 : ℂ)) • (-B) b.1 b.2) * ·) he.symm)

local notation "b₃" => bc (DomainSeq.toDomSeq (LocalisedSetting.D' 𝔖₃))
local notation "b₂" => bc (DomainSeq.toDomSeq (LocalisedSetting.D' 𝔖₂))
local notation "b₁" => bc (DomainSeq.toDomSeq (LocalisedSetting.D' 𝔖₁))
local notation "h₃" => ℓ.boxTransform d.P d.components d.stages d.rotation d.s
  f.centre.box f.F.pairConfig
local notation "V₃" => DomainSeq.linkData (d.small.chainNewSeq d.hL)
  (ℓ.pairBoxData d.P.toOperationParams d.components f.arguments.boxField f.F.pairConfig)
  f.arguments.form₃ f.F.pairConfig
local notation "V₂" => DomainSeq.linkData outerSeq[d.small, d.hL, 𝔟]
  (ℓ.pairCutData d.P.toOperationParams d.components f.arguments.cutReference f.F.pairConfig)
  f.arguments.form₂ f.c₃
local notation "Z₁" => Label.thirdLink d.P.toOperationParams d.components 𝔟 Y₁
  (f.centre.chainOn d.components Y₁ f.fields)
local notation "V₁" => ℓ.toDomainSeq.linkData (d.small.regionLabelData d.hL d.stages
  d.rotation d.s f.centre f.F f.fields d.regions) f.arguments.form₁ f.c₂
local notation "loc" => ℓ.labelSeqOn 𝔟 Y₁

variable (f) in
/-- The data used in `prop:first-configuration` and `prop:second-configuration`.
The second transformation is specified before splitting off its small factor.
The common base has independent transformations for the two settings. -/
structure InitialLinks (B : Form1 N C.size) (ν : FlowNumbers)
    (ϑf ϑ : ℝ) (L₂ L₃ : LinkObjects N C.toScales G) where
  a₀ : ν.a₀v = A.K.a₀v
  a₁ : ν.a₁v = A.K.a₁v
  /-- The inner configuration of `def:chain-members`. -/
  inner : EqOnBondsIn (ℓ.chainNbhd d.P.toOperationParams d.components 2) f.frames.inner
    (d.small.chainCutField 𝔟 d.hL
      (ℓ.chainOldData d.P.toOperationParams d.components d.stages.cubeTest.hr d.V)
      d.cutData).toConfig
  base : FlowBase N C.toScales
  first : L₃.argument = ℓ.firstLinkArgument d.P d.components d.stages d.rotation d.s
    f.centre.box base B f.arguments.form₃
  input : ∃ Zr c₉ B₈ ρ B₆ C₃ t τ ε a A',
    d.small.IsFirstCentre d.hL d.stages d.rotation d.s ν d.regions.third f.centre.box Zr
      f.centre.chain t ∧
    d.small.IsFirstArgument d.hL d.stages d.rotation d.s ν d.regions.third f.centre.box Zr
      f.centre.chain A.boundary.hr c₉ B₈ ρ B₆ C₃ t τ ε a base B A' f.arguments
  boxes : ∃ e s₃ h₀, 0 ≤ ϑf ∧ e ≤ ϑf ∧ 0 ≤ s₃ ∧ s₃ ≤ 1 ∧ L₃.size + 2 * s₃ ≤ ϑ ∧
    ℓ.IsFirstBoxes d.P d.components d.stages d.rotation d.s d.regions.third f.centre.box
      f.centre.chain f.F.pairConfig e s₃ h₀
  gauge₃ : ∀ x ∈ Y₃, f.frames.first.gauge x =
    h₃ (b₃ x) * L₃.factor (b₃ x) * (L₃.gauge x)⁻¹
  /-- `eq:first-configuration` for the field supplied to the next link. -/
  flow : EqOnBondsIn Y₃ f.c₃
    ((expMul (C.spacing 0) L₃.field base.config).gauge f.frames.first.gauge)
  second : ∃ g₂ a θ u v, L₂.argument =
    ℓ.secondLinkArgument d.P.toOperationParams d.components ⟨base.config, base.form, g₂⟩
      L₃.field f.arguments.form₂ a θ u f.frames.first.gauge v f.arguments.cutReference
      f.F.pairConfig
  h₂ : Site C.size → GLN
  centre₂ : ∃ h₀ K s, (𝔖₂).IsLinkCentre A.boundary.hr A.boundary.hG ν ϑf U₂ h₀
      (d.small.secondLink 𝔟 d.hL f.centre.chain) ∧
    d.small.IsSecondSource d.hL d.stages ν d.regions.second f.centre.chain K s
      L₂.argument h₂ h₀ ∧ L₂.size + K * s ≤ ϑ
  rows₂ : ∀ i hi, ∀ b ∈ (𝔖₂).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₂).Y →
    V₂ i b.1 b.2 = ((𝔖₂).linkData n Y₂ L₂.argument).transform h₂ i b.1 b.2
  gauge₂ : ∀ x ∈ (𝔖₂).Y, f.frames.second.gauge x =
    h₂ (b₂ x) * L₂.factor (b₂ x) * (L₂.gauge x)⁻¹

namespace InitialLinks

variable (H : f.InitialLinks B ν ϑf ϑ L₂ L₃)
include H

/-- The first link at the actual box transformation (`prop:first-configuration`). -/
theorem first_reading :
    (𝔖₃).IsLinkReading n Y₃ A.boundary.hr A.boundary.hG ν ϑf ϑ U₃ L₃
      (d.small.firstLink 𝔟 d.hL f.centre.chain) V₃ f.frames.first.gauge := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hz, ha⟩ := H.input
  obtain ⟨e, s₃, h₀, hf, he, hs, hs', hb, hbox⟩ := H.boxes
  have hy := d.middle.first.subset_of_nonempty_inter
  choose! F hF using hbox.centre
  have hc := d.small.isLinkCentre_firstLink hy hf hz.isRegularCentre hz.radius_le
    hz.bound_eq (Y₀ := F) (h₀ := h₀) (fun T ht hty ↦ (hF T ht hty).1.mono subset_rfl he)
    hbox.eq_one (fun T ht hty ↦ (hF T ht hty).2)
  have changeRadius {r r' : ℝ} (hr : G.IsLogRadius r) (hr' : G.IsLogRadius r')
      (e : r = r') {u Z} (h : (𝔖₃).IsLinkCentre hr A.boundary.hG ν ϑf U₃ u Z) :
      (𝔖₃).IsLinkCentre hr' A.boundary.hG ν ϑf U₃ u Z := by
    subst r'
    exact h
  have hc := changeRadius _ A.boundary.hr
    (congrArg (fun z : BoundaryParams C G ↦ z.r) d.boundary_eq) hc
  refine LocalisedSetting.isLinkReading_of_transform (h := h₃) hc ?_ hb ?_ H.gauge₃
  · intro x hx
    exact d.small.boxTransform_mul_inv_mem hy hs hs' hbox.transform
      ((AreSmallOld.bc_firstSetting_mem_iff (h𝒳 := d.small) (hL := d.hL) («𝔟» := 𝔟)
        («Y₃» := Y₃) (isUnion_cells_unionSites ℓ d.regions.third)).2 hx)
  · intro i hi b hl hyb
    rw [H.first]
    exact d.small.linkData_eq_transform hy ha.config_eq ha.boxField_eq
      (fun T ht hty b hbt ↦ by
        obtain ⟨E, _, _, hE, h⟩ := hbox.exponent T ht hty b hbt
        exact ⟨E, hE, h⟩) hl hyb

/-- The middle transformation at each centre of the refinement
(`prop:second-configuration`(iii)). -/
theorem second_reading :
    (𝔖₂).IsLinkReading n Y₂ A.boundary.hr A.boundary.hG ν ϑf ϑ U₂ L₂
      (d.small.secondLink 𝔟 d.hL f.centre.chain) V₂ f.frames.second.gauge := by
  obtain ⟨h₀, K, s, hz, hs, hb⟩ := H.centre₂
  refine LocalisedSetting.isLinkReading_of_transform hz ?_ hb H.rows₂ H.gauge₂
  intro x hx
  have hy : b₂ x ∈ Y₂ := AreSmallOld.bc_secondSetting_mem (mem_sdiff.1 hx).1
  obtain ⟨w, hw, hn, he⟩ := hs.transform _ hy
  rw [Pi.mul_apply, Pi.inv_apply, he, mul_inv_cancel_right]
  exact ⟨hw, hn⟩

/-- The representative is determined once the gauge in `eq:link` has been chosen. -/
theorem first_config : EqOnBondsIn Y₃ f.frames.first.config L₃.representative := by
  have h := f.entries.first_config.trans H.flow
  intro b hb
  have he := h b hb
  rw [PairFrame.pairConfig, Config.gauge, Config.gauge] at he
  rw [LinkObjects.representative, H.first]
  exact mul_left_cancel (mul_right_cancel he)

end InitialLinks

variable (f) in
/-- The two charts in `prop:third-configuration`(b). The averages in the
second chart belong to the configuration on the full domain. -/
structure ThirdCharts (Z : MinimiserCentre G C.toScales) : Prop where
  full : (loc).IsConstructionLink A.boundary.hr A.boundary.hG
    (Y₁ ∩ ℓ.chainNewSupport d.components) A.K.a₀v A.K.a₁v Z₁ V₁
  regular : (𝔖₁).D'.IsRegularCentre A.boundary.hr A.boundary.hG (𝔖₁).Y A.K.a₀v A.K.a₁v Z
  restriction : EqOnBondsIn (𝔖₁).Y f.c₁
    ((𝔖₁).D'.minimiserAt A.boundary.hG (𝔖₁).Y Z (C.complexAverages f.c₁))

variable (f) in
/-- The rows and transformation of the last link from `prop:third-configuration`.
The comparison of real data is stated for the regular centre furnished by restriction. -/
structure LastLink (ν : FlowNumbers) (ϑf ϑ : ℝ)
    (L₁ : LinkObjects N C.toScales G) (k₁ : Site C.size → GLN)
    (Z : MinimiserCentre G C.toScales) where
  h : Site C.size → GLN
  h₀ : Site C.size → GLN
  η : ℝ
  centre : (𝔖₁).D'.IsRegularCentre A.boundary.hr A.boundary.hG (𝔖₁).Y ν.a₀v ν.a₁v Z →
    (𝔖₁).IsLinkCentre A.boundary.hr A.boundary.hG ν ϑf U₁ h₀ Z
  small : ∀ x ∈ (𝔖₁).Y, (h * h₀⁻¹) (b₁ x) ∈ G.complexified ∧
    ‖((h * h₀⁻¹) (b₁ x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η
  size : L₁.size + η ≤ ϑ
  rows : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
    C.complexAverages f.c₁ i b.1 b.2 = ((𝔖₁).linkData n Y₁ L₁.argument).transform h i b.1 b.2
  gauge : ∀ x ∈ (𝔖₁).Y, k₁ x = h (b₁ x) * L₁.factor (b₁ x) * (L₁.gauge x)⁻¹

/-- Core `def:evaluation-pairs`(ii). The witness uses the actual data at all three links. -/
theorem InitialLinks.atCentres (H : f.InitialLinks B ν ϑf ϑ L₂ L₃)
    (hq : f.Presents q) (hy : Y₃ ⊆ Y)
    {Z : MinimiserCentre G C.toScales} {k₁ : Site C.size → GLN}
    (hc : f.ThirdCharts Z) (hl : f.LastLink ν ϑf ϑ L₁ k₁ Z) :
    f.AtCentres q B ν ϑf ϑ L₁ L₂ L₃ k₁ := by
  refine { a₀ := H.a₀, a₁ := H.a₁, argument := hq.interior
           base := ?_, common := ?_
           inner := ⟨d.cutData, fun _ ht _ hb ↦ d.cutData_eq ht hb, H.inner⟩
           config := H.first_config, first := H.first_reading, second := H.second_reading
           full := hc.full, third := ?_ }
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ha⟩ := H.input
    rw [H.first]
    exact hq.base hy ha.config_eq
  · obtain ⟨_, _, _, _, _, he⟩ := H.second
    rw [he, H.first]
    exact .refl _ _
  · have hz := hc.regular
    rw [← H.a₀, ← H.a₁] at hz
    exact ⟨_, _, LocalisedSetting.isLinkReading_of_transform
      (hl.centre hz) hl.small hl.size hl.rows hl.gauge, hc.restriction⟩

end Fields

end ConstructionChain

end CoreLean.WilsonLoop
