module

public import CoreLean.WilsonLoop.Core.ChainExcessRefined
public import CoreLean.WilsonLoop.Core.ChainEntry

/-!
# From the pointwise third-link sources to both refined chain estimates

Core `prop:chain-excess`, `eq:chain-excess` and `eq:chain-entry`. The remaining
pointwise input is isolated in `HasRefinedLinkSources`. The change to a
two-unit neighbourhood is proved here, including the change of centre for
the weighted stage supremum. The same constant controls all five entry numbers.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid RetainedSmallField

variable {N : ℕ}

open LatticeKappa LatticePaths SmallFieldBlocks Transports

/-- A common multiplier for the local comparisons of `prop:chain-excess`. -/
def refinedLinkConst (L : ℕ) (δ K : ℝ) : ℝ :=
  max (L : ℝ) (Real.exp (4 * L * δ)) * K

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {Λ₁ Λ₂ Λ₃ : LinkObjects N C.toScales G} {T : ChainStageData ℓ} {p : MoveExcessParams}
  {K : ℝ}

local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "Dₙ" => chainNewSeq h𝒳 hL
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "πₙ" => CubeSystem.pi C n (Label.ord_le ℓ)
local notation "qₗ" => chainUnitRatio h𝒳 hL
local notation "𝔑" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "𝔫₁" => nearChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "𝔑₂" => earlyChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "𝕊" => refinedSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) T p
local notation "𝔅" => stageBoxSource h𝒳 hL 𝔫 ν Y₁ Y₃ T
local notation "𝔏" => lateChainSource h𝒳 hL 𝔫 ν Y₁ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.argument Λ₁) T p
variable (h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p) in
/-- The minimum in Core `eq:excess-hypothesis`, evaluated on the three links. -/
def chainExcessAt (x : Site C.size) : ℝ :=
  (𝕊 x).excess (𝔫₁ x) (qₗ x) p.ω

local notation "𝔢" => chainExcessAt h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p

local notation "S₁" => LocalisedSetting.linkSource 𝔖₁ (FlowNumbers.rate ν) (FlowNumbers.βd ν)
  V₁ (LinkObjects.move Λ₁) (LinkObjects.exponent Λ₁)
local notation "K₁" => refinedLinkConst (Scales.L (CubeSystem.toScales C)) (FlowNumbers.rate ν) K

variable (h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p K) in
/-- The remaining pointwise estimates of the last paragraph of the proof of
Core `prop:chain-excess`, **before** taking either local supremum. The ordinary
estimate already suffices where the corresponding expression exceeds `𝔑`.
These are hypotheses on the link sources, independent of the field and current. -/
structure HasRefinedLinkSources : Prop where
  size : 0 ≤ T.ς
  tail : 0 ≤ p.ω
  stage : ∀ y, 0 ≤ h𝒳.stageSourceAt hL 𝔫 ν Y₁ T p y
  rest : ∀ y ∈ (𝔖₁).Y, 0 ≤ 𝔏 y
  global : ∀ y ∈ (𝔖₁).Y, qₗ y * (𝕊 y).Q + (p.ω + (𝕊 y).D) < 𝔑 y →
    S₁ y ≤ K * (qₗ y * (𝕊 y).Q + (p.ω + (𝕊 y).D))
  local_bound : ∀ y ∈ (𝔖₁).Y, qₗ y * (𝔑₂ y + 𝔅 y) + 𝔏 y < 𝔑 y →
    S₁ y ≤ K * (qₗ y * (𝔑₂ y + 𝔅 y) + 𝔏 y)

local notation "Rows" => HasRefinedLinkSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p K

private theorem stage_near (H : Rows) (hδ : 0 ≤ ν.rate)
    (hY : (πₙ).enlargeSites 1 ((πₙ).unionSites Y₁) ⊆ (πₙ).unionSites Y₃)
    {x y : Site C.size} (hx : x ∈ (𝔖₁).Y) (hy : d1 y x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) :
    (𝕊 y).D ≤ Real.exp (4 * C.L * ν.rate) * (𝕊 x).D := by
  have hfar := four_mul_lt_dinf_of_mem_outerSetting_plusSites hY ((𝔖₁).Y_subset_plusSites hx)
  have hd := DomainSeq.siteDist_le_of_dinf_le (𝔖₃).D' (c := 2)
    (C.mul_L_le_mul_pow (by decide) 𝔫.one_le_eMc) (x := x) (y := y) (by
      rw [sc_firstSetting_eq_of_lt_dinf hfar, dinf_comm]
      refine ((dinf_le_d1 y x).trans hy).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right C.L_pos ?_))
      exact ((Dₙ).toDomSeq.mem_iff x _).1 ((chainOldΩ_subset_chainNewΩ _)
        (h𝒳.Ω_subset_chainOldΩ _ (ℓ.le_sc_iff.1 le_rfl))))
  rw [← div_le_iff₀' (Real.exp_pos _), div_eq_inv_mul, ← Real.exp_neg]
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
    (DomainSeq.decaySup_nonneg H.stage)).trans
      (DomainSeq.exp_mul_decaySup_le (D := (𝔖₃).D') (δ := ν.rate / 2) (by positivity) H.stage x y)
  push_cast at hd
  nlinarith

/-- Transfer both pointwise comparisons to the centre of the neighbourhood
in Core `prop:chain-excess`. This also handles the original local bound. -/
theorem HasRefinedLinkSources.near (H : Rows) (hδ : 0 ≤ ν.rate)
    (hY : (πₙ).enlargeSites 1 ((πₙ).unionSites Y₁) ⊆ (πₙ).unionSites Y₃)
    (hK : 1 ≤ K) (hs : ∀ y, S₁ y ≤ K * 𝔑 y)
    {x y : Site C.size} (hx : x ∈ (𝔖₁).Y) (hy : y ∈ (𝔖₁).Y)
    (hd : d1 y x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) :
    S₁ y ≤ K₁ * 𝔢 x ∧
      unitNorm V₁ Λ₃.argument.fluctuation ((𝔖₁).D.spacingAt y) y ≤ K₁ * 𝔢 x := by
  let a := max (C.L : ℝ) (Real.exp (4 * C.L * ν.rate))
  have hL' : (C.L : ℝ) ≤ a := le_max_left ..
  have ha : 1 ≤ a := le_trans (by exact_mod_cast C.L_pos) hL'
  have hK₀ := zero_le_one.trans hK
  have ha₀ := zero_le_one.trans ha
  have hq₀ := (chainUnitRatio_mem (h𝒳 := h𝒳) (hL := hL) x).1.le
  have hq : qₗ y ≤ a * qₗ x := (chainUnitRatio_le_of_near hd).trans
    (mul_le_mul_of_nonneg_right hL' hq₀)
  have hz : 0 ≤ 𝔑₂ y + 𝔅 y := add_nonneg (chainSource_nonneg y)
    (DomainSeq.decaySup_nonneg fun _ ↦ supOn_nonneg fun _ ↦ supOn_nonneg fun _ ↦
      mul_nonneg (Real.exp_nonneg _) H.size)
  have he : 𝔑₂ y + 𝔅 y ≤ (𝕊 x).early := le_supOn (f := fun z ↦ 𝔑₂ z + 𝔅 z) ⟨hy, hd⟩
  have hl : 𝔏 y ≤ (𝕊 x).late := le_supOn (f := 𝔏) ⟨hy, hd⟩
  have hQ : 0 ≤ (𝕊 x).Q := add_nonneg (mul_nonneg (by positivity) H.size)
    (supOn_nonneg chainSource_nonneg)
  have hD : 0 ≤ (𝕊 x).D := DomainSeq.decaySup_nonneg H.stage
  have h₂ : qₗ y * (𝕊 y).Q + (p.ω + (𝕊 y).D) ≤ a * (qₗ x * (𝕊 x).Q + (p.ω + (𝕊 x).D)) := by
    rw [mul_add, mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hq hQ) (add_le_add
      (le_mul_of_one_le_left H.tail ha) ((stage_near H hδ hY hx hd).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) hD)))
  have h₃ : qₗ y * (𝔑₂ y + 𝔅 y) + 𝔏 y ≤ a * (qₗ x * (𝕊 x).early + (𝕊 x).late) := by
    rw [mul_add a, ← mul_assoc]
    exact add_le_add (mul_le_mul hq he hz (mul_nonneg ha₀ hq₀))
      (hl.trans (le_mul_of_one_le_left ((H.rest y hy).trans hl) ha))
  have h₁ := chainSource_le_nearChainSource (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν)
    (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (χ₁ := Λ₁.cutoff) (χ₂ := Λ₂.cutoff) (χ₃ := Λ₃.cutoff)
    (J₁ := Λ₁.argument) (J₂ := Λ₂.argument) (J₃ := Λ₃.argument) hy hd
  have key {b c : ℝ} (h : b ≤ a * c) (hr : b < 𝔑 y → S₁ y ≤ K * b) : S₁ y ≤ K₁ * c := by
    have hb : S₁ y ≤ K * b := (lt_or_ge b (𝔑 y)).elim hr
      fun h' ↦ (hs y).trans (mul_le_mul_of_nonneg_left h' hK₀)
    exact (hb.trans (mul_le_mul_of_nonneg_left h hK₀)).trans_eq (by
      change _ = a * K * c
      ring)
  unfold chainExcessAt RefinedSources.excess
  rw [mul_min_of_nonneg _ _ (show 0 ≤ K₁ from mul_nonneg ha₀ hK₀),
    mul_min_of_nonneg _ _ (show 0 ≤ K₁ from mul_nonneg ha₀ hK₀)]
  have hs₁ := h₁.trans (le_mul_of_one_le_left ((chainSource_nonneg y).trans h₁) ha)
  refine ⟨le_min (key hs₁ fun _ ↦ hs y)
    (le_min (key h₂ (H.global y hy)) (key h₃ (H.local_bound y hy))), ?_⟩
  have ha' : a ≤ K₁ := le_mul_of_one_le_right ha₀ hK
  have sharpen {b c : ℝ} (hb : 0 ≤ b) (h : b ≤ a * c) : b ≤ K₁ * c := by
    have hc := nonneg_of_mul_nonneg_right (hb.trans h) (zero_lt_one.trans_le ha)
    exact h.trans (mul_le_mul_of_nonneg_right ha' hc)
  have hA := unitNorm_fluctuation_le_chainSource (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν)
    (Y₂ := Y₂) (Z := Z) (χ₁ := Λ₁.cutoff) (χ₂ := Λ₂.cutoff) (χ₃ := Λ₃.cutoff)
    (J₁ := Λ₁.argument) (J₂ := Λ₂.argument) (J₃ := Λ₃.argument) hY hy
  have hB := unitNorm_fluctuation_le_refined (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν)
    (Y₂ := Y₂) (Z := Z) (χ₁ := Λ₁.cutoff) (χ₂ := Λ₂.cutoff) (χ₃ := Λ₃.cutoff)
    (J₁ := Λ₁.argument) (J₂ := Λ₂.argument) (J₃ := Λ₃.argument) (p := p) H.size hY hy hd
  have hb := (chainUnitRatio_mem (h𝒳 := h𝒳) (hL := hL) y).1.le
  refine le_min (hA.trans (sharpen (chainSource_nonneg y) hs₁)) (le_min ?_ ?_)
  · have hD' : 0 ≤ (𝕊 y).D := DomainSeq.decaySup_nonneg H.stage
    exact hB.trans ((mul_le_mul_of_nonneg_left (min_le_left ..) hb).trans
      ((le_add_of_nonneg_right (add_nonneg H.tail hD')).trans
        (sharpen (add_nonneg (mul_nonneg hb hQ) (add_nonneg H.tail hD')) h₂)))
  · refine (hB.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hb)).trans ?_
    refine (le_add_of_nonneg_right ((H.rest y hy).trans hl)).trans ?_
    apply sharpen (add_nonneg (mul_nonneg hb (hz.trans he)) ((H.rest y hy).trans hl))
    rw [mul_add a, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hq (hz.trans he))
      (le_mul_of_one_le_left ((H.rest y hy).trans hl) ha)

/-- When the third link is plain and both sequences have the same unit on its
domain, neither extra pointwise estimate is needed. In particular this covers
the chain with no treated components in Core `def:plain-chain`. -/
theorem hasRefinedLinkSources_of_plain
    (hY : (πₙ).enlargeSites 1 ((πₙ).unionSites Y₁) ⊆ (πₙ).unionSites Y₃)
    (hplain : Λ₁.argument.IsPlain) (hunit : ∀ y ∈ (𝔖₁).Y, qₗ y = 1)
    (hς : 0 ≤ T.ς) (hω : 0 ≤ p.ω)
    (hd : ∀ y, 0 ≤ h𝒳.stageSourceAt hL 𝔫 ν Y₁ T p y)
    (hr : ∀ y ∈ (𝔖₁).Y, 0 ≤ 𝔏 y) : Rows where
  size := hς
  tail := hω
  stage := hd
  rest := hr
  global y hy hlt := by
    rw [hunit y hy, one_mul] at hlt
    have h₃ : y ∈ (𝔖₃).Y := hY ((𝔖₁).Y_subset_X hy)
    have hQ : 𝔑 y ≤ (𝕊 y).Q := (le_supOn (f := 𝔑) h₃).trans
      (le_add_of_nonneg_left (by positivity))
    exact (hlt.not_ge (hQ.trans
      (le_add_of_nonneg_right (add_nonneg hω (DomainSeq.decaySup_nonneg hd))))).elim
  local_bound y hy hlt := by
    have he : 𝔑₂ y = 𝔑 y := by
      unfold earlyChainSource chainSource
      simp only [hplain.inner_eq, hplain.outer_eq, hplain.exponent_eq]
    rw [hunit y hy, one_mul, he] at hlt
    have hb : 0 ≤ 𝔅 y := DomainSeq.decaySup_nonneg fun _ ↦ supOn_nonneg fun _ ↦
      supOn_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) hς
    exact (hlt.not_ge ((le_add_of_nonneg_right hb).trans
      (le_add_of_nonneg_right (hr y hy)))).elim

variable [NeZero N] [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ϑcol ϑf ϑ Cl Cfl cg t ϑ₆ : ℝ}
  {Cβ : ℝ → ℝ}

local notation "based" => IsBasedLinkChain h𝒳 hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
  Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ t
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "W₁" => expMul (Scales.spacing (CubeSystem.toScales C) 0 : ℂ)
  (LinkObjects.field Λ₁) (FlowBase.config (LinkArgument.toFlowBase (LinkObjects.argument Λ₁)))
local notation "Δ" => movedForm (Scales.spacing (CubeSystem.toScales C) 0)
  (LinkObjects.field Λ₁) (-(LinkArgument.fluctuation (LinkObjects.argument Λ₃)))

/-- The two replacements in Core `eq:chain-excess`, simultaneously with the
ordinary bound. `hs` is the fourth conclusion of `chain_linkSource_le` with
a common multiplier. -/
theorem chain_excess_refined (H : based) (h : Rows) (hK : 1 ≤ K)
    (hs : ∀ y, S₁ y ≤ K * 𝔑 y)
    (h𝔑 : ∀ y ∈ (𝔖₃).Y, 𝔑 y ≤ ϑ₆)
    (hsmall : 10240 * Real.sqrt N * ((C.L : ℝ) ^ 2 * t + Λ₁.baseConst +
      chainExcessConst C.L ν.rate Cfl Cl * ϑ₆) ≤ 1)
    {x : Site C.size} (hx : x ∈ (𝔖₁).Y) :
    (∀ μ, W₁ μ x = expMul (C.spacing 0 : ℂ) Δ Λ₃.argument.before μ x) ∧
    unitNorm V₁ Δ (ℓ.toDomainSeq.spacingAt x) x ≤
      20 * (C.L : ℝ) ^ 2 * ((Cfl + 1) * K₁) * 𝔢 x ∧
    ∀ (z : Site C.size) (μ κ : Fin 4), μ ≠ κ → plaqCorners z μ κ ⊆ (𝔖₁).Y →
      x ∈ plaqCorners z μ κ →
      ‖(plaq W₁ μ κ z : Mat) - (plaq Λ₃.argument.before μ κ z : Mat)‖ ≤
        20 * (C.L : ℝ) ^ 2 * ((Cfl + 1) * K₁) * 𝔢 x *
          (C.spacing 0 / ℓ.toDomainSeq.spacingAt x) ^ 2 := by
  rw [mul_assoc (20 * _)]
  apply chain_excess_of_unitNorm_le H h𝔑 hsmall hx
  intro z hz hd
  obtain ⟨hs', ha⟩ := h.near H.rate_nonneg H.enlarge₁_subset₃ hK hs hx hz hd
  have hy := H.flow₁.unitNorm_le_linkSource (β := ν.βd) H.rate_nonneg H.flowConst_nonneg hz
  rw [mul_assoc, add_one_mul]
  exact add_le_add (hy.trans (mul_le_mul_of_nonneg_left hs' H.flowConst_nonneg)) ha

/-- Core `eq:chain-entry` for the very same minimum. The three estimates
give the five numbers of `eq:entry-bounds` for `(K₁,0,p₁)`. -/
theorem chain_entry_refined (hGc : G.carrier ≤ G.complexified)
    (H : based) (h : Rows) (hK : 1 ≤ K) (hs : ∀ y, S₁ y ≤ K * 𝔑 y)
    (hCβ : 0 ≤ Cβ ν.βd) (hβ₀ : 0 < ν.βd) (hβ₁ : ν.βd ≤ 1)
    (h𝔑 : ∀ y ∈ (𝔖₃).Y, 𝔑 y ≤ ϑ₆)
    (hsmall : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N *
      (t + Λ₃.baseConst + (Cfl + Cβ ν.βd) * K₁ * ϑ₆) ≤ 1) :
    (SecondEntryForms.ofMove (C.spacing 0 : ℂ) hG V₁ Λ₁.argument.config Λ₁.field).IsFormOf G
      (C.spacing 0 : ℂ) V₁ (𝔖₁).Y (fun b ↦ current (C.spacing 0) hG W₁ b.1.1 b.1.2 -
        current (C.spacing 0) hG Λ₁.argument.config b.1.1 b.1.2) ∧
    ∀ x ∈ (𝔖₁).Y, (SecondEntryForms.ofMove (C.spacing 0) hG V₁ Λ₁.argument.config
      Λ₁.field).IsOfSizeOn V₁ (𝔖₁).Y {x} (ℓ.toDomainSeq.toDomSeq.sc x) ν.βd
        (5125 * N * ((Cfl + Cβ ν.βd) * K₁) * 𝔢 x) := by
  let B := fun x ↦ (Cfl + Cβ ν.βd) * K₁ * 𝔢 x
  have hb (x) (hx : x ∈ (𝔖₁).Y) : unitNorm V₁ Λ₁.field ((𝔖₁).D.spacingAt x) x +
      (𝔖₁).unitHolder ν.βd V₁ Λ₁.field x ≤ B x := by
    unfold B
    rw [mul_assoc]
    exact H.flow₁.unitNorm_add_unitHolder_le H.rate_nonneg H.flowConst_nonneg hβ₀ le_rfl hx
      fun y hy hd ↦ (h.near H.rate_nonneg H.enlarge₁_subset₃ hK hs hx hy
        (hd.trans (Nat.le_mul_of_pos_left _ two_pos))).1
  have hsmall' (x) (hx : x ∈ (𝔖₁).Y) : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N *
      (t + Λ₃.baseConst + B x) ≤ 1 := by
    have hY : (𝔖₁).Y ⊆ (𝔖₃).Y := (𝔖₁).Y_subset_X.trans H.enlarge₁_subset₃
    have h₀ := (chainSource_nonneg x).trans (h𝔑 x (hY hx))
    have hn : 𝔫₁ x ≤ ϑ₆ := nearChainSource_le h₀ (fun y hy ↦ h𝔑 y (hY hy)) x
    have he : 𝔢 x ≤ ϑ₆ := (min_le_left ..).trans hn
    have hk : 0 ≤ K₁ := mul_nonneg (le_max_of_le_right (Real.exp_nonneg _))
      (zero_le_one.trans hK)
    have := H.flowConst_nonneg
    unfold B
    exact le_trans (by gcongr) hsmall
  obtain ⟨hf, hsize⟩ := chain_entry_of_holder_le hGc H hβ₀.le hβ₁ hb hsmall'
  refine ⟨hf, fun x hx ↦ ?_⟩
  obtain ⟨hp, hc, hd⟩ := hsize x hx
  have hB : 0 ≤ B x := (LocalisedSetting.unitNorm_add_unitHolder_nonneg x).trans (hb x hx)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  rw [mul_assoc (5125 * _)]
  refine SecondEntryForms.isOfSizeOn_ofMove hp
    (hc.trans (mul_le_mul_of_nonneg_right (by linarith) hB)) fun z hz γ hγ ↦ ?_
  refine (hd z hz γ hγ).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hB)
    (by positivity)

/-- Last assertion of Core `prop:chain-excess` from the pointwise inputs.
The ordinary estimate for `S₁` comes from all three links. The first bound uses
`𝔑(x)` itself, without taking its local supremum. -/
theorem chain_flowSources_refined (H : based) (h : Rows)
    (hK : 1 ≤ K) (hK' : thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) ≤ K)
    (hCβ : 0 ≤ Cβ ν.βd) (hβ₀ : 0 < ν.βd) (hβ₁ : ν.βd ≤ 1)
    (hlog₂ : (𝔖₂).IsLogMove Λ₂.cutoff Λ₂.argument Λ₂.move)
    (hlog₁ : (𝔖₁).IsLogMove Λ₁.cutoff Λ₁.argument Λ₁.move)
    (h𝔑 : ∀ y ∈ (𝔖₃).Y, 𝔑 y ≤ ϑ₆)
    (hϑ₆ : 5 * thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * ϑ₆ ≤ 1) :
    (∀ y, S₁ y ≤ K * 𝔑 y) ∧
    ∀ x ∈ (𝔖₁).Y, (𝔖₁).weightedUnitNorm ν.rate V₁ Λ₁.move x +
      (𝔖₁).dataNorm ν.rate Λ₁.exponent x ≤
        K₁ * (𝕊 x).excess (𝔑 x) (qₗ x) p.ω := by
  have hs (y) : S₁ y ≤ K * 𝔑 y :=
    ((chain_linkSource_le H.toIsLinkChain hCβ hβ₀ hβ₁ hlog₂ hlog₁ h𝔑 hϑ₆).2.2.2.1 y).trans
      (mul_le_mul_of_nonneg_right hK' (chainSource_nonneg y))
  refine ⟨hs, fun x hx ↦ ?_⟩
  have h' := (h.near H.rate_nonneg H.enlarge₁_subset₃ hK hs hx hx (by simp [d1_self])).1
  have hk : K ≤ K₁ := le_mul_of_one_le_left (zero_le_one.trans hK)
    (le_max_of_le_left (by exact_mod_cast C.L_pos))
  have hk₀ := zero_le_one.trans (hK.trans hk)
  refine (LocalisedSetting.weightedUnitNorm_add_dataNorm_le_linkSource
    (β := ν.βd) H.rate_nonneg).trans ?_
  unfold chainExcessAt RefinedSources.excess at h'
  unfold RefinedSources.excess
  rw [mul_min_of_nonneg _ _ hk₀] at h' ⊢
  exact le_min ((hs x).trans (mul_le_mul_of_nonneg_right hk (chainSource_nonneg x)))
    (le_min_iff.mp h').2

end Label.AreSmallOld

end CoreLean.WilsonLoop
