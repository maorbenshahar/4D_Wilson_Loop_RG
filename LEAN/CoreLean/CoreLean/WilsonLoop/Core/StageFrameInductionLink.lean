module

public import CoreLean.WilsonLoop.Core.LinkFamilyChainLink
public import CoreLean.WilsonLoop.Core.StageFrameBaseStep
public import CoreLean.WilsonLoop.Core.StageFrameStep

/-!
# The link of the stage induction

## Main definitions

`IsStageLinkData` records the three kinds of rows and the centre for the restriction of
the axial minimiser. `IsStageFrameState` records the family, configuration, gauge and
pointwise estimates after a step.

## Main statements

`AreLinkMaps.exists_stageFrameState` applies the chain link to a family and obtains the
new base on the full field domain, including the hole.

## Implementation notes

The bound of the flow sources is `(2 + 2 C_l)s` for arguments of size `s`.
The first and third base estimates have the affine recurrence of the paper.
The current has its own bound and requires the old unit norm on the one-step enlargement.

## References

Core `lem:stage-frame` (d), `eq:link-smallness`, `eq:link-data`, `lem:collar-flow` (i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open AverageHolo SupportField SmallFieldBlocks SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' R R' : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
  {𝔖 : LocalisedSetting he R he' R'} {n : ℕ} {Y : Finset (Site S.size)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The boundary rows, rows meeting the inner field and unchanged cells of
`eq:link-data` in `lem:stage-frame`. The exponent can be nonzero on either kind of
nonboundary row. -/
def IsStageLinkData (𝔖 : LocalisedSetting he R he' R') (n : ℕ) (Y : Finset (Site S.size))
    (J : LinkArgument N S) (k : Site S.size → GLN) (V : ComplexData N S) : Prop :=
  ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
    V i b.1 b.2 = k ((S.cells i hi).centre b.2) *
      (if b ∈ 𝔖.boundaryBonds n Y i hi then
        S.complexAverage i hi (𝔖.D.gaugedMove J.outer J.config) b.1 b.2
      else expU (Complex.I • J.exponent i b.1 b.2) *
        S.complexAverage i hi (expMul (S.spacing 0 : ℂ) J.inner J.config) b.1 b.2) *
      (k ((S.cells i hi).centre (b.2 + unit _ b.1)))⁻¹

omit [NeZero R'] in
/-- Assemble the rows of `lem:stage-frame` (b),(c). On cells disjoint from the inner
move the hypothesis is exactly the identity of `stageFrame_move`. -/
theorem isStageLinkData_of_cells {J : LinkArgument N S} {k : Site S.size → GLN}
    {V : ComplexData N S}
    (hout : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      b ∈ 𝔖.boundaryBonds n Y i hi → V i b.1 b.2 = S.complexAverage i hi
        ((𝔖.D.gaugedMove J.outer J.config).gauge k) b.1 b.2)
    (hin : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      b ∉ 𝔖.boundaryBonds n Y i hi →
      (∃ c ∈ bondsIn (S.bondCells hi b), J.inner c.1 c.2 ≠ 0) →
      V i b.1 b.2 = k ((S.cells i hi).centre b.2) * (expU (Complex.I • J.exponent i b.1 b.2) *
        S.complexAverage i hi (expMul (S.spacing 0 : ℂ) J.inner J.config) b.1 b.2) *
        (k ((S.cells i hi).centre (b.2 + unit _ b.1)))⁻¹)
    (hcommon : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      b ∉ 𝔖.boundaryBonds n Y i hi →
      (∀ c ∈ bondsIn (S.bondCells hi b), J.inner c.1 c.2 = 0) →
      V i b.1 b.2 = k ((S.cells i hi).centre b.2) * (expU (Complex.I • J.exponent i b.1 b.2) *
        S.complexAverage i hi J.config b.1 b.2) *
        (k ((S.cells i hi).centre (b.2 + unit _ b.1)))⁻¹) :
    𝔖.IsStageLinkData n Y J k V := by
  intro i hi b hb hy
  split_ifs with h
  · rw [hout i hi b hb hy h, Scales.complexAverage_gauge, Config.gauge]
    rfl
  by_cases hz : ∀ c ∈ bondsIn (S.bondCells hi b), J.inner c.1 c.2 = 0
  · have he : EqOnBondsIn (S.bondCells hi b)
        (expMul (S.spacing 0 : ℂ) J.inner J.config) J.config :=
      fun c hc ↦ by rw [expMul, hz c hc, smul_zero, expU_zero, one_mul]
    rw [Scales.complexAverage_congr he]
    exact hcommon i hi b hb hy h hz
  push Not at hz
  exact hin i hi b hb hy h hz

omit [NeZero R'] in
/-- The transformed data for the link assertion of `lem:stage-frame` (d). -/
theorem IsStageLinkData.eq_transform {J : LinkArgument N S} {k : Site S.size → GLN}
    {V : ComplexData N S} (h : 𝔖.IsStageLinkData n Y J k V) (hz : J.fluctuation = 0)
    (i) (hi : i ≤ S.k) (b) (hb : b ∈ 𝔖.D'.layerBonds i hi) (hy : b ∈ S.bondsWithin i hi 𝔖.Y) :
    V i b.1 b.2 = (𝔖.linkData n Y J).transform k i b.1 b.2 := by
  rw [h i hi b hb hy, ComplexData.transform, dite_eq_left hi, linkData, LinkArgument.before,
    hz, expMul_zero_left]
  split_ifs with h
  · rw [ComplexData.piecewise_apply_of_mem hi h, Scales.complexAverages_of_le _ hi]
  · rw [ComplexData.piecewise_apply_of_notMem hi h, Scales.complexAverages_of_le _ hi]

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {ν : FlowNumbers} {U : GField G S.size}
  {ϑcol ϑf ϑ Cl Cfl cg τ γ s : ℝ} {Cβ : ℝ → ℝ} {M : LinkMaps N S G}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {P Pℝ : Set E}
  {J : E → LinkArgument N S} {c : E → Config N S.size}

local notation "U₀" => restrict 𝔖.X U

/-- Restriction to the new sequence and factorisation of the gauge admitted by
`lem:minimiser-function` (ii),(iv) in `lem:stage-frame` (b)–(d). -/
structure HasStageRestriction (𝔖 : LocalisedSetting he R he' R') (n : ℕ)
    (Y : Finset (Site S.size)) (hr : G.IsLogRadius r) (hG : G.LieInput) (ν : FlowNumbers)
    (ϑf ϑ s : ℝ) (U : GField G S.size) (J : LinkArgument N S) (c : Config N S.size)
    (k : Site S.size → GLN) : Prop where
  /-- Restriction with a real centre and a small complex factor. -/
  exists_centre : ∃ (Z : MinimiserCentre G S) (h₀ w : Site S.size → GLN)
      (V : ComplexData N S) (η : ℝ), k = (fun y ↦ w y * h₀ y) ∧
    𝔖.IsLinkCentre hr hG ν ϑf (restrict 𝔖.X U) h₀ Z ∧
    (∀ x ∈ 𝔖.Y, w (bc 𝔖.D'.toDomSeq x) ∈ G.complexified ∧
      ‖(w (bc 𝔖.D'.toDomSeq x) : Mat) - 1‖ ≤ η) ∧
    0 ≤ η ∧ s + η ≤ ϑ ∧ 𝔖.IsStageLinkData n Y J k V ∧
    EqOnBondsIn 𝔖.Y c (𝔖.D'.minimiserAt hG 𝔖.Y Z V)

/-- Inputs of `lem:stage-frame` (a)–(c) as a family. The fields are defined on the
full enlarged domain. The outer field is charged only in the boundary seminorm.
The scalar bounds can be chosen separately for the box and the ordinary stages. -/
structure StageLinkInputs (𝔖 : LocalisedSetting he R he' R') (n : ℕ)
    (Y : Finset (Site S.size)) (hG : G.LieInput) (ν : FlowNumbers) (U : GField G S.size)
    (Z : MinimiserCentre G S) (τ γ a b : ℝ) (P Pℝ : Set E)
    (B : E → FlowBase N S) (A H : E → Form1 N S.size) (F : E → LayerValues Mat S) :
    Prop extends HasRealPoints N P Pℝ where
  base : ∀ p ∈ P, 𝔖.IsFlowBase hG ν (restrict 𝔖.X U) Z τ (B p)
  plus : ∀ p ∈ P, ∀ x ∈ 𝔖.plusSites,
    unitNorm U.toConfig (B p).form (𝔖.D.spacingAt x) x ≤ τ
  gauge : ∀ p ∈ P, ∀ x ∈ 𝔖.Y, ‖((B p).gauge x : Mat) - 1‖ ≤ γ
  inner : ∀ p ∈ P, ∀ d ∈ bondsIn 𝔖.X, A p d.1 d.2 ∈ G.lieC
  outer : ∀ p ∈ P, ∀ d ∈ bondsIn 𝔖.X, H p d.1 d.2 ∈ G.lieC
  cutoff : ∀ p ∈ P, ∀ d ∈ bondsIn 𝔖.X, (d.2 ∈ 𝔖.boundarySites n Y ∨
    d.2 + unit _ d.1 ∈ 𝔖.boundarySites n Y) → A p d.1 d.2 = 0
  rows : ∀ p ∈ P, 𝔖.IsLinkExponent G (F p) b
  nonneg : 0 ≤ b
  fields : ∀ p ∈ P, ∀ x ∈ 𝔖.Y, 𝔖.weightedUnitNorm ν.rate
    ((restrict 𝔖.X U).extend 1).toConfig (A p) x + 𝔖.unitNormOn (𝔖.boundarySites n Y)
      ν.rate ((restrict 𝔖.X U).extend 1).toConfig (H p) x ≤ a
  /-- The forms are small on all bonds of the enlarged domain, as `lem:chain-link` needs. -/
  isSmall : ∀ p ∈ P, 𝔖.IsSmallLinkArgument n Y (stageLinkArgument (B p) (A p) (H p) (F p))
  analytic : ∀ p ∈ P, 𝔖.IsHolomorphicLinkAt
    (fun q ↦ stageLinkArgument (B q) (A q) (H q) (F q)) p
  real_config : ∀ p ∈ Pℝ, ∀ d ∈ bondsIn 𝔖.X, (B p).config d.1 d.2 ∈ G.carrier
  real_gauge : ∀ p ∈ Pℝ, ∀ x ∈ 𝔖.Y, (B p).gauge x ∈ G.carrier
  real_fields : ∀ p ∈ Pℝ, ∀ d ∈ bondsIn 𝔖.X, A p d.1 d.2 ∈ G.lie ∧ H p d.1 d.2 ∈ G.lie
  real_rows : ∀ p ∈ Pℝ, ∀ i hi, ∀ d ∈ 𝔖.D'.layerBonds i hi, d ∈ S.bondsWithin i hi 𝔖.Y →
    F p i d.1 d.2 ∈ G.lie

omit [NeZero R] [CompactSpace G.carrier] in
/-- Assemble the input to the chain link. The remaining summand in `eq:link-smallness`
is the complex factor of the data transformation in `HasStageRestriction`. -/
theorem StageLinkInputs.isChainLinkFamily {Z : MinimiserCentre G S} {a b : ℝ}
    {B : E → FlowBase N S} {A H : E → Form1 N S.size} {F : E → LayerValues Mat S}
    (h : 𝔖.StageLinkInputs n Y hG ν U Z τ γ a b P Pℝ B A H F) (hs : a + b ≤ s) :
    𝔖.IsChainLinkFamily n Y hG ν U₀ Z τ γ s P Pℝ
      fun p ↦ stageLinkArgument (B p) (A p) (H p) (F p) :=
  { h.toHasRealPoints with
    isLinkArgument := fun p hp ↦ isLinkArgument_stageLinkArgument (h.base p hp)
      (h.inner p hp) (h.outer p hp) (h.cutoff p hp) (h.rows p hp) h.nonneg (h.fields p hp) hs
      (h.isSmall p hp)
    unitNorm_form_le := fun p hp x hx ↦ by
      rw [𝔖.unitNorm_congr_of_mem_plusSites (eqOnBondsIn_toConfig_extend_restrict _ U 1) _ _ hx]
      exact h.plus p hp x hx
    norm_gauge_sub_one_le := h.gauge
    isHolomorphicLinkAt := h.analytic
    config_mem := h.real_config
    gauge_mem := h.real_gauge
    form_mem := fun p hp d hd ↦ ⟨G.zero_mem_lie, h.real_fields p hp d hd⟩
    exponent_mem := h.real_rows }

/-- The collar-flow source budget of a link of size `s` in `eq:link-smallness`. -/
def stageFlowSize (Cl s : ℝ) : ℝ := (2 + 2 * Cl) * s

/-- The new constant for the first and third conditions of `eq:base`, with `b` the
flow source budget (`lem:stage-frame` (d)). -/
def stageFormBound (Cfl b τ : ℝ) : ℝ := (1 + Cfl * b) * τ + Cfl * b

/-- The radius used to build the next link family in `lem:stage-frame` (d). -/
def stageLinkRadius (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) : ℝ :=
  (IsCollarFlowMap.exists_isLinkFamily hr hG L).choose

/-- The radius for `lem:stage-frame` (d) is positive independently of the lattice. -/
theorem stageLinkRadius_pos (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    0 < stageLinkRadius hr hG L :=
  (IsCollarFlowMap.exists_isLinkFamily hr hG L).choose_spec.1

/-- Output of a stage in `lem:stage-frame`. The gauged identity is on `Y'`. The
family of bases represents the very same configuration throughout `X`, the enlarged
unpunctured field domain. Its gauge is the collar-flow gauge, distinct from `κ`. -/
structure IsStageFrameState (𝔖 : LocalisedSetting he R he' R') (n : ℕ)
    (Y : Finset (Site S.size)) (hr : G.IsLogRadius r) (hG : G.LieInput) (ν : FlowNumbers)
    (Cl Cfl τ γ s : ℝ) (U : GField G S.size) (M : LinkMaps N S G)
    (P Pℝ : Set E) (J : E → LinkArgument N S) (c W : E → Config N S.size)
    (κ : E → Site S.size → GLN) (y : E → Form1 N S.size) (cg : ℝ) (Cβ : ℝ → ℝ) : Prop where
  /-- The same configuration, including its continuation across the hole. -/
  step : ∀ p ∈ P, W p = expMul (S.spacing 0 : ℂ) (y p) (J p).config
  /-- The stage in the frame. -/
  config : ∀ p ∈ P, EqOnBondsIn 𝔖.Y (c p) ((W p).gauge (κ p))
  /-- The family used for the next restriction by `lem:frame-base`. -/
  family : ∃ A : E → Form1 N S.size, 𝔖.IsLinkFamily hr hG ν U M.centre
    (max (stageFormBound Cfl (stageFlowSize Cl s) τ)
      (Cfl * (M.refConst + τ + stageFlowSize Cl s))) (2 * (|cg| * stageFlowSize Cl s) + γ)
    (2 * ((S.L : ℝ) ^ 2 * (M.refConst + 20 * (τ + Cfl * stageFlowSize Cl s)))) P Pℝ
    (fun p ↦ (FlowArgument.mk (J p).toFlowBase (M.move (J p)) (M.exponent (J p))).data)
    W A (fun p ↦ (M.eval τ s (J p)).gauge)
  /-- The uncombined base constants of `lem:collar-flow` (i). -/
  base : ∀ p ∈ P, ∃ A : Form1 N S.size, (∀ b ∈ bondsIn 𝔖.X, A b.1 b.2 ∈ G.lieC) ∧
    EqOnBondsIn 𝔖.X (W p) (expMul (S.spacing 0 : ℂ) A ((restrict 𝔖.X U).extend 1).toConfig) ∧
    ∀ x ∈ 𝔖.Y, 𝔖.IsBaseBoundAt hG ν.βd ((restrict 𝔖.X U).extend 1).toConfig A (W p) x x
      (stageFormBound Cfl (stageFlowSize Cl s) τ) (Cfl * (M.refConst + τ + stageFlowSize Cl s))
      (stageFormBound Cfl (stageFlowSize Cl s) τ)
  /-- In particular the gauge used for continuation satisfies the third estimate of `eq:flow`. -/
  flow : ∀ p ∈ P, 𝔖.IsCollarFlow hG ν Cfl cg Cβ (restrict 𝔖.X U) M.centre M.refConst τ
    ⟨(J p).toFlowBase, M.move (J p), M.exponent (J p)⟩ (y p) (M.eval τ s (J p)).gauge
  /-- The bound at every site, before estimating the supported rows. -/
  field : ∀ p ∈ P, ∀ x ∈ 𝔖.Y,
    unitNorm ((restrict 𝔖.X U).extend 1).toConfig (y p) (𝔖.D.spacingAt x) x ≤
      2 * Cfl * (𝔖.weightedUnitNorm ν.rate ((restrict 𝔖.X U).extend 1).toConfig (J p).inner x +
        Cl * 𝔖.unitNormOn (𝔖.boundarySites n Y) ν.rate
          ((restrict 𝔖.X U).extend 1).toConfig (J p).outer x + 𝔖.dataNorm ν.rate (J p).exponent x)

/-- Step (d) of `lem:stage-frame` on a holomorphic family with real points. The map
`k` is the transformation of the data from (b),(c). The application works at the box
stage too. The width, chart and smallness hypotheses are those of the link family. -/
theorem AreLinkMaps.exists_stageFrameState
    (h : 𝔖.AreLinkMaps n Y hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₀ M)
    (hJ : 𝔖.IsChainLinkFamily n Y hG ν U₀ M.centre τ γ s P Pℝ J)
    (hz : ∀ p ∈ P, (J p).fluctuation = 0) {k : E → Site S.size → GLN}
    (hd : ∀ p ∈ P, 𝔖.HasStageRestriction n Y hr hG ν ϑf ϑ s U (J p) (c p) (k p))
    (hτ : τ ≤ ϑ) (hs : s ≤ ϑ) (hτ₀ : 0 ≤ τ) (hs₀ : 0 ≤ s) (hγ : γ ≤ 1)
    (hδ : 0 ≤ ν.rate) (hCl : 0 ≤ Cl) (hCfl : 0 ≤ Cfl) (hmT : 2 ≤ S.mT)
    (hRM : 2 * S.L ≤ R' * S.L ^ e') (hcol : 𝔖.D'.HasCollar 𝔖.Y)
    (hU : IsReferenceField 𝔖 hG M.refConst U₀) (ht : 0 ≤ M.refConst)
    (ha : 0 ≤ ν.a₀v) (ha' : ν.a₀v ≤ stageLinkRadius hr hG S.L)
    (hb : 0 ≤ M.centre.bound) (hr' : M.centre.radius ≤ stageLinkRadius hr hG S.L)
    (hbr : M.centre.bound * M.centre.radius ≤ stageLinkRadius hr hG S.L)
    (hsmall : M.refConst + 20 * (τ + Cfl * stageFlowSize Cl s) ≤ stageLinkRadius hr hG S.L) :
    𝔖.IsStageFrameState n Y hr hG ν Cl Cfl τ γ s U M P Pℝ J c
      (fun p ↦ expMul (S.spacing 0 : ℂ) (M.eval τ s (J p)).field (J p).config)
      (fun p ↦ 𝔖.linkGauge M.move M.exponent M.factor M.gauge (J p) (k p))
      (fun p ↦ (M.eval τ s (J p)).field) cg Cβ := by
  have hF := h.isChainLinkMap.isFlowFamily hδ hCl hJ hτ hs
  have he (p) (hp : p ∈ P) := h.eval hτ hs (hJ.isLinkArgument p hp)
  refine { step := fun _ _ ↦ rfl
           config := ?_
           family := ?_
           base := fun p hp ↦ (he p hp).2.exists_isBaseBoundAt
             (hF.unitNorm_form_le p hp) (hF.source_le p hp)
           flow := fun p hp ↦ (he p hp).2
           field := ?_ }
  · intro p hp
    obtain ⟨Z, h₀, w, V, η, hk, hc, hw, hη, hηs, hV, hres⟩ := (hd p hp).exists_centre
    rw [hk] at hV ⊢
    exact (h.stageFrame_link hτ hη hηs (hJ.isLinkArgument p hp) hc hw
      (hV.eq_transform (hz p hp)) hres).2.1
  · have hs' : 0 ≤ (2 + 2 * Cl) * s := by positivity
    exact (IsCollarFlowMap.exists_isLinkFamily hr hG S.L).choose_spec.2 rfl hmT hRM hcol
      ha ha' hU ht hb hr' hbr h.isCollarFlowMap hCfl hF hτ₀ hs' hγ hsmall
  · intro p hp x hx
    have hbound := (he p hp).1.unitNorm_le hCfl (he p hp).2 hx
    rw [hz p hp, ← unitNormOn_plusSites, unitNormOn_zero, zero_add] at hbound
    exact hbound

variable {W : E → Config N S.size} {κ : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {y : E → Form1 N S.size}

omit [NeZero R] in
/-- Part (i) with the Hölder modulus, at each site of the punctured support. The
source is tested at all sites of the one-unit ball as in `eq:flow-holder-sources`. -/
theorem IsStageFrameState.holder_le
    (h : 𝔖.IsStageFrameState n Y hr hG ν Cl Cfl τ γ s U M P Pℝ J c W κ y cg Cβ)
    {p : E} (hp : p ∈ P) (hδ : 0 ≤ ν.rate) (hC : 0 ≤ Cfl)
    {β : ℝ} (hβ : 0 < β) (hβd : β ≤ ν.βd) {x : Site S.size} (hx : x ∈ 𝔖.Y) {a : ℝ}
    (ha : ∀ z ∈ 𝔖.Y, Blocks.d1 z x ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
      𝔖.linkSource ν.rate β ((restrict 𝔖.X U).extend 1).toConfig
        (M.move (J p)) (M.exponent (J p)) z ≤ a) :
    unitNorm ((restrict 𝔖.X U).extend 1).toConfig (y p) (𝔖.D.spacingAt x) x +
      𝔖.unitHolder β ((restrict 𝔖.X U).extend 1).toConfig (y p) x ≤ (Cfl + Cβ β) * a :=
  (h.flow p hp).unitNorm_add_unitHolder_le hδ hC hβ hβd hx ha

omit [NeZero R] in
/-- The continuation required for the next restriction of `lem:stage-frame` (a).
The family represents the exponential update on the whole smaller field domain,
even on bonds through the common hole. -/
theorem IsStageFrameState.continuation
    (h : 𝔖.IsStageFrameState n Y hr hG ν Cl Cfl τ γ s U M P Pℝ J c W κ y cg Cβ)
    {𝔗 : LocalisedSetting he R he' R'} (hn : 𝔗.IsNested 𝔖) {p : E} (hp : p ∈ P) :
    ∃ A : Form1 N S.size, EqOnBondsIn 𝔗.X
      (expMul (S.spacing 0 : ℂ) (y p) (J p).config) (expMul (S.spacing 0 : ℂ) A U.toConfig) := by
  obtain ⟨A, hA⟩ := h.family
  exact ⟨A p, (h.step p hp) ▸ (hA.isBaseRep p hp).eq.mono hn.X_subset_X⟩

end CoreLean.WilsonLoop.LocalisedSetting
