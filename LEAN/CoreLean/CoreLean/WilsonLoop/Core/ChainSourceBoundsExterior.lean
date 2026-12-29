module

public import CoreLean.WilsonLoop.Core.ChainSourceBoundsBox
public import CoreLean.WilsonLoop.Core.MembershipMovesPartExterior

/-!
# Exterior membership from local source data

For Core `prop:membership-moves`(i), the estimates of `prop:chain-excess`
and the raw box bounds can be supplied before forming the exterior data.
The far estimate and the representation of the pair remain independent
of these local estimates.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid RetainedSmallField

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {Λ₁ Λ₂ Λ₃ : LinkObjects N C.toScales G} {T : ChainStageData ℓ} {p : MoveExcessParams}

local notation "πₙ" => CubeSystem.pi C n (Label.ord_le ℓ)
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₃)
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₁)
local notation "Dₙ" => chainNewSeq h𝒳 hL
local notation "qₗ" => chainUnitRatio h𝒳 hL
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "M₁" => LocalisedSetting.holderSize 𝔖₁ U₁ ν
local notation "𝔑₂" => earlyChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃)
  (LinkObjects.argument Λ₁) (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "𝔇₀" => stageSourceAt h𝒳 hL 𝔫 ν Y₁ T p
local notation "𝔇" => DomainSeq.decaySup (LocalisedSetting.D' 𝔖₃) (FlowNumbers.rate ν / 2)
  (fun _ ↦ True) id 𝔇₀
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "rad" => Scales.L (CubeSystem.toScales C) ^
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)) *
  Scales.L (CubeSystem.toScales C) ^
    OperationParams.oldOrder (ROperationParams.toOperationParams P) n

variable {a K r ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}

local notation "stages" => StageSourceData (P := P) 𝒳 ν Y₁ T p
local notation "𝔔" => chainGlobalSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) (ChainStageData.ς T)
local notation "globalTerm" => fun y ↦ qₗ y * 𝔔 + (MoveExcessParams.ω p + 𝔇 y)
local notation "coef" => a + 5 * MoveExcessParams.C₃₁ p * a
local notation "split₁" => ThirdSourceSplit h𝒳 hL 𝔫 ν Y₁ Y₃ Z Λ₁ T p a

local notation "𝔑" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "previous" => HasLocalSecondField h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ a
local notation "factor" => (6210 + linkSourceConst Cl 1) *
  ((coef) * Scales.L (CubeSystem.toScales C))

/-- **The hypotheses on the sources of the third link can be met** (Core, `prop:chain-excess`): for
vanishing stage data and a plain third argument they hold, also with treated components. -/
theorem exists_thirdSourceSplit_of_isPlain (hν : 0 ≤ ν.rate) (hc : 0 ≤ p.C₃₁) (hw : 0 ≤ p.ω)
    (hd : 0 ≤ p.δ') (hq : 0 ≤ p.q) (ha : 0 ≤ a) (h : Λ₁.argument.IsPlain)
    (hz : Λ₁.argument.fluctuation = 0) :
    ∃ U : ChainStageData ℓ, StageSourceData (P := P) 𝒳 ν Y₁ U p ∧
      ThirdSourceSplit h𝒳 hL 𝔫 ν Y₁ Y₃ Z Λ₁ U p a ∧ previous := by
  let U : ChainStageData ℓ := {
    χ := fun _ _ ↦ 0
    d := fun _ _ _ ↦ 0
    ω := fun _ ↦ 0
    KE := 0
    δ := fun _ ↦ 0
    δmax := 0
    ς := 0
    r' := 0 }
  have hu : StageSourceData (P := P) 𝒳 ν Y₁ U p := by
    constructor <;> simp [U, hν, hc, hw, hd, hq]
  have hl := hu.late_nonneg (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫)
  have hs (y) := (stageBoxSource_mem (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫)
    (Y₁ := Y₁) (Y₃ := Y₃) hν hu.size y).1
  have hq' (y) := (chainUnitRatio_mem (h𝒳 := h𝒳) (hL := hL) y).1.le
  refine ⟨U, hu, ⟨fun y _ ↦ ?_, fun c ↦ ?_⟩, fun y _ ↦ ?_⟩
  · simp only [LocalisedSetting.holderSize, h.inner_eq, unitNorm_zero,
      LocalisedSetting.unitHolder_zero, add_zero]
    exact add_nonneg (hl.1 y) (mul_nonneg ha (mul_nonneg (hq' y) (hs y)))
  · simp only [LocalisedSetting.exponentSource, h.exponent_eq, norm_zero, ite_self]
    exact add_nonneg (hl.2 c) (mul_nonneg ha (mul_nonneg (hq' _) (hs _)))
  · simp only [LocalisedSetting.holderSize, hz, unitNorm_zero, LocalisedSetting.unitHolder_zero,
      add_zero]
    exact mul_nonneg ha (mul_nonneg (hq' y) (show 0 ≤ 𝔑₂ y from chainSource_nonneg y))

variable [NeZero N] [CompactSpace G.carrier] {hr : G.IsLogRadius r} {hG : G.LieInput}

section Refined

variable {f : ℕ → ℝ} {ν₁ b : ℝ}
local notation "moves" => HasMoveSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) f ν₁
local notation "boxes" => MoveBoxBounds h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) f T p b

/-- In `prop:membership-moves`, the cutoff, global estimate of the previous
field, and smallness of the product follow from the move and box bounds
and the local estimate of that field. -/
theorem ThirdSourceSplit.refined_of_moves (S : split₁) (D : stages) (I : previous)
    (H : h𝒳.AreChainLinks hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃)
    (h : moves) (hb : boxes) (hv : ν₁ ≤ 6) (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hδ : 4 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ C.eM))
    (hlog : (𝔖₁).IsLogMove Λ₁.cutoff Λ₁.argument Λ₁.move)
    (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1) (hK : factor ≤ K)
    (he : Real.exp (8 * C.L * ν.rate) ≤ a) (hc : (2 + a) * (f n + 2 * p.B) ≤ 1 / 10240)
    (hsurf : ∀ y ∈ (𝔖₁).plusSites, y ∈ siteNbhd hole (8 * (rad)) →
      T.r' ≤ a * (globalTerm) y)
    (hbox : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL T.χ i hi b → i < n →
      (∃ X, ∃ hX : X ∈ 𝒳, b ∈ (h𝒳 X hX).boxBonds hL i hi) →
      (if b ∈ C.bondsMeeting i hi (siteNbhd hole (9 * (rad))) then T.r'
        else T.ς * C.spacing i / C.spacing n + p.δ') ≤
          a * (globalTerm) ((C.cells i hi).centre b.2)) :
    h𝒳.HasRefinedLinkSources hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p K := by
  have hrate := D.rate
  have ha := (Real.one_le_exp (show 0 ≤ 8 * C.L * ν.rate by positivity)).trans he
  have ha₀ := zero_le_one.trans ha
  have hs := D.size
  have hn (y) (hy : y ∈ (𝔖₁).plusSites) : 𝔑 y ≤ 𝔔 :=
    (le_supOn (f := 𝔑) (H.enlarge₁_subset₃ (mem_inter.1 hy).1)).trans
      (le_add_of_nonneg_left (by positivity))
  have hp (y) (hy : y ∈ (𝔖₁).plusSites) :
      M₁ Λ₁.argument.fluctuation y ≤ a * (qₗ y * 𝔔) :=
    (I y hy).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((chainSource_split y).1.trans (hn y hy)) (chainUnitRatio_mem y).1.le) ha₀)
  have hMc : 16 ≤ C.L ^ 𝔫.toBoundaryParams.eMc :=
    le_trans (by omega : 16 ≤ C.L) (by
      simpa using Nat.pow_le_pow_right C.L_pos (show 1 ≤ 𝔫.toBoundaryParams.eMc from 𝔫.one_le_eMc))
  refine S.hasRefinedLinkSources D
    ⟨h.third.1.isBoundaryCutoff _ (by omega) 𝔫.toBoundaryParams.M₁_le ℓ.ord_le hMc,
      hp, hsurf, hbox⟩ I H hY hδ hlog hβ ha hK ?_ he
  intro y hy
  have hq : 𝔔 ≤ f n + 2 * p.B := (hb.reduced h hv D.datum D.error y).1
  have hQ : 0 ≤ 𝔔 := (chainSource_nonneg y).trans (hn y hy)
  have h₁ := (hp y hy).trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hQ
    (chainUnitRatio_mem y).2) ha₀)
  have h₂ := (holder_le_chainSource (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν)
    (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (χ₁ := Λ₁.cutoff) (χ₂ := Λ₂.cutoff)
    (χ₃ := Λ₃.cutoff) (J₁ := Λ₁.argument) (J₂ := Λ₂.argument) (J₃ := Λ₃.argument) y).2 hy
  refine (add_le_add (add_le_add (h₂.1.trans (hn y hy)) (h₂.2.trans (hn y hy))) h₁).trans ?_
  rw [show 𝔔 + 𝔔 + a * 𝔔 = (2 + a) * 𝔔 by ring]
  exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans hc

end Refined

open LatticeKappa LatticePaths SmallFieldBlocks Transports

local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)
local notation "K₁" => refinedLinkConst (Scales.L (CubeSystem.toScales C)) (FlowNumbers.rate ν) K

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "W₁" => expMul (Scales.spacing (CubeSystem.toScales C) 0 : ℂ)
  (LinkObjects.field Λ₁) (FlowBase.config (LinkArgument.toFlowBase (LinkObjects.argument Λ₁)))
local notation "Δ" => movedForm (Scales.spacing (CubeSystem.toScales C) 0)
  (LinkObjects.field Λ₁) (-(LinkArgument.fluctuation (LinkObjects.argument Λ₃)))

variable {Q : PairSpaceParams N C G}
  {X D O B J : Finset (Site C.size)}

local notation "inc₁" => SecondEntryForms.ofMove (Scales.spacing (CubeSystem.toScales C) 0)
  (CorePairSetting.hG (PairSpaceParams.setting Q)) V₁
  (FlowBase.config (LinkArgument.toFlowBase (LinkObjects.argument Λ₁))) (LinkObjects.field Λ₁)

variable {ρ : EvaluationRadii} {Cα : ℝ} {j : ℕ} {Ω : ℕ → Finset (Site C.size)}
  {t ϑ₆ C₂₉ C₃₂ eh u C₂₈ : ℝ} {g g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {data : ThirdPairData N C.toScales} {field : Form1 N C.size}
  {base F : SecondEntryForms N C.size} {v : Site C.size → G.carrier}

local notation "mᵢ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "Mc" => Scales.L (CubeSystem.toScales C) ^
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "R₊" => CubeSystem.R C (mᵢ + 1)
local notation "ν₁" => EvaluationRadii.excessRoom ρ (PairSpaceParams.β Q)
  C₂₉ C₃₂ Cα
local notation "moves" => HasMoveSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) (EvaluationRadii.ρ₀ ρ) ν₁
local notation "inner" => chainInnerSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)

local notation "width" => chainWidth C n (ROperationParams.toOperationParams P)
local notation "rawBoxes" => MoveBoxInputs h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₂ Λ₃ T p
  (EvaluationRadii.ρ₀ ρ) a u C₂₈ g g₀

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The inputs of the moves on a box can be met** (Core, `def:plain-chain`): they hold for plain
arguments with vanishing stage data. -/
theorem exists_moveBoxInputs_of_isPlain (hempty : 𝒳 = ∅) (h₂ : Λ₂.argument.IsPlain)
    (h₃ : Λ₃.argument.IsPlain) (hf : Λ₂.argument.fluctuation = 0) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hc : 0 ≤ C₂₈) (hp : p.δ = ν.rate) (hb : 0 ≤ p.B) (hd : p.δ' = 0) (hq : p.q = 0)
    (hl : 5 * p.C₃₁ * (1 + u) ≤ p.K / 2) (hrn : 0 ≤ ρ.ρ₀ n) :
    ∃ U : ChainStageData ℓ, MoveBoxInputs h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₂ Λ₃ U p ρ.ρ₀ a u C₂₈ 1 1 := by
  let U : ChainStageData ℓ := {
    χ := fun _ _ ↦ 0
    d := fun _ _ _ ↦ 0
    ω := fun _ ↦ 0
    KE := 0
    δ := fun _ ↦ 0
    δmax := 0
    ς := 0
    r' := 0 }
  refine ⟨U, {
    rate := hp
    nonneg := hc
    coeff := ha
    first := fun c ↦ ?_
    support := fun i hi c _ ↦ ?_
    second := ?_
    distance := by simp [U]
    empty := by simp [U, hq]
    size := by simp [chainThirdSize, hempty, U]
    allowance := by simpa [U, hd, hq] using hb
    late := hl
    scaled := hu
    tests := ?_ }⟩
  · simp [LocalisedSetting.exponentSource, h₃.exponent_eq, U]
  · simp [h₃.exponent_eq]
  · constructor
    · simp [h₂.inner_eq]
    · simp [h₂.inner_eq, U, unitNorm_zero, LocalisedSetting.unitHolder_zero]
    · simp [h₂.exponent_eq]
    · simp [h₂.exponent_eq, U]
    · simp [h₂.exponent_eq, U]
    · intro x _
      exact ⟨1, G.complexified.one_mem, by simp [U], by simp⟩
    · exact fun _ ↦ G.carrier.one_mem
  · have hn (y) := mul_nonneg (div_nonneg ((𝔖₂).D.spacingAt_pos y).le
      ((Dₙ).spacingAt_pos y).le) (mul_nonneg ha (add_nonneg hrn hb))
    constructor <;> simp [LocalisedSetting.holderSize, h₂.inner_eq, h₂.outer_eq,
      h₂.exponent_eq, hf, unitNorm_zero, LocalisedSetting.unitHolder_zero, hn]

/-- Core `prop:membership-moves`(i) outside the hole. This version takes
the individual third-pair and chart tests of `ExteriorMoveData`, the
pointwise third-source split, and the earlier link data. It constructs
both `HasRefinedLinkSources` and `MoveBoxBounds` internally. -/
theorem membership_moves_outside_of_source_data
    (S : split₁) (D₀ : stages) (I : previous) (I₂ : rawBoxes)
    (hδ : 4 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ C.eM))
    (hK : factor ≤ K) (he : Real.exp (8 * C.L * ν.rate) ≤ a)
    (hu : (6210 + linkSourceConst Cl 1) * (C.L : ℝ) ^ 2 * a ≤ u)
    (hc : (2 + a) * (ρ.ρ₀ n + 2 * p.B) ≤ 1 / 10240)
    (hsurf : ∀ y ∈ (𝔖₁).plusSites, y ∈ siteNbhd hole (8 * (rad)) →
      T.r' ≤ a * (globalTerm) y)
    (hbox : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL T.χ i hi b → i < n →
      (∃ X, ∃ hX : X ∈ 𝒳, b ∈ (h𝒳 X hX).boxBonds hL i hi) →
      (if b ∈ C.bondsMeeting i hi (siteNbhd hole (9 * (rad))) then T.r'
        else T.ς * C.spacing i / C.spacing n + p.δ') ≤
          a * (globalTerm) ((C.cells i hi).centre b.2))
    (h_chain : h𝒳.IsBasedLinkChain hL 𝔫 hr Q.setting.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
      Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ t)
    (h_carrier : G.carrier ≤ G.complexified)
    (h_holder : ν.βd = Q.βd)
    (h_modulus : 0 ≤ Cβ ν.βd)
    (h_one : 1 ≤ K)
    (h_mult : thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) ≤ K)
    (h_log₂ : (𝔖₂).IsLogMove Λ₂.cutoff Λ₂.argument Λ₂.move)
    (h_log₁ : (𝔖₁).IsLogMove Λ₁.cutoff Λ₁.argument Λ₁.move)
    (h_link : 5 * thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * ϑ₆ ≤ 1)
    (h_small : 10240 * Real.sqrt N * ((C.L : ℝ) ^ 2 * t + Λ₁.baseConst +
      chainExcessConst C.L ν.rate Cfl Cl * ϑ₆) ≤ 1)
    (h_small_entry : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N *
      (t + Λ₃.baseConst + (Cfl + Cβ ν.βd) * K₁ * ϑ₆) ≤ 1)
    (h_coeff : 20 * (C.L : ℝ) ^ 2 * ((Cfl + 1) * K₁) ≤ C₂₉)
    (h_coeff_entry : 5125 * N * ((Cfl + Cβ ν.βd) * K₁) ≤ C₂₉)
    (h_domain : X ⊆ (𝔖₁).Y)
    (h_exterior : D ⊆ O)
    (h_outer : O ⊆ X)
    (h_real : IsGField G data.gaugeField)
    (h_rep : EqOnBondsIn X data.config (expMul (C.spacing 0) data.form data.gaugeField))
    (h_complex : ∀ b ∈ bondsIn X, data.form b.1 b.2 ∈ G.lieC)
    (h_entry : ∀ b ∈ bondsIn X, current (C.spacing 0) Q.setting.hG data.config b.1 b.2 ∈ G.lieC)
    (h_outer_real : EqOnBondsIn O data.gaugeField ((V₁).gauge fun z ↦ v z))
    (h_outer_pair : EqOnBondsIn O data.config ((W₁).gauge fun z ↦ v z))
    (h_outer_field : EqOnBondsIn O data.form (AdF1 (fun z ↦ v z) (movedForm (C.spacing 0) Δ field)))
    (h_outer_K : ∀ x ∈ O, ∀ μ κ, F.K μ κ x = ((base + inc₁).gauge fun z ↦ v z).K μ κ x)
    (h_outer_ψ : ∀ x ∈ O, F.ψ x = ((base + inc₁).gauge fun z ↦ v z).ψ x)
    (h_outer_p : ∀ x ∈ D, ∀ μ, F.p μ x = ((base + inc₁).gauge fun z ↦ v z).p μ x)
    (h_box_real : ∀ b ∈ bondsIn J, data.gaugeForm b.1 b.2 ∈ G.lie)
    (h_box_eq : EqOnBondsIn J data.gaugeField (expMul (C.spacing 0) data.gaugeForm 1))
    (h_box_bound : ∀ x ∈ J, unitNorm 1 data.gaugeForm (C.spacing (P.oldOrder n)) x ≤ C₃₂ * eh)
    (h_box_form : ∀ x ∈ B, unitNorm 1 data.form (C.spacing (P.oldOrder n)) x ≤ C₃₂ * eh)
    (h_box_plaq : ∀ x ∈ B, ∀ μ κ, μ ≠ κ → plaqCorners x μ κ ⊆ X →
      hs ((plaq data.gaugeField μ κ x : Mat) - 1) ≤
        C₃₂ * eh * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2)
    (h_box_pair : ∀ x ∈ B, ∀ μ κ, μ ≠ κ → plaqCorners x μ κ ⊆ X →
      hs ((plaq data.config μ κ x : Mat) - 1) ≤
        C₃₂ * eh * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2)
    (h_forms : F.IsFormOf G (C.spacing 0) data.gaugeField X fun b ↦
      current (C.spacing 0) Q.setting.hG data.config b.1.1 b.1.2)
    (h_box_size : F.IsOfSizeOn data.gaugeField X B (P.oldOrder n) Q.βd (C₃₂ * eh))
    (h : moves) (hcap : ρ.ρ₀ n + 2 * p.B ≤ ϑ₆)
    (hp : p.IsSmall C P.toOperationParams n ρ.ρ₀ ν₁)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁) (hj : j ≤ n)
    (hΩ : ∀ i ≤ j, Ω i ⊆ ℓ.Ω i)
    (hfar : ∀ x ∈ D, BoxDistanceGE ℓ P.toOperationParams 𝒳 x (8 * (C.M : ℝ) * C.R n - 2) →
      ∀ y ∈ (𝔖₁).Y, d1 y x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x →
      inner y * ρ.ρ₀ n ≤ (p.farBox C n + 4 * (C.L : ℝ) ^ 4 * p.C₃₁ * p.q) *
        (Dₙ).layerProfile n ρ.ρ₀ y)
    (hβ : Q.β ≤ 1 / 4) (hα : 1 ≤ Cα) (hρ : ∀ i ≤ j, ρ.ρ₀ i ≤ Cα * ρ.ρ₁ i)
    (hg₀ : RadiusGrowth ρ.ρ₀) (hg₁ : RadiusGrowth ρ.ρ₁)
    (hpu : HasLayerPlaquettes C (Dₙ).Ω n (𝔖₁).Y (ρ.scaledBounds Q.β n) V₁)
    (hpa : HasLayerPlaquettes C (Dₙ).Ω n (𝔖₁).Y (ρ.scaledBounds Q.β n) Λ₃.argument.before)
    (hfa : ∀ m ≤ n, IsFieldOfSizeOn C.toScales V₁ (𝔖₁).Y (layerOf (Dₙ).Ω n (𝔖₁).Y m) m
      ((ρ.scaledBounds Q.β n).form m) field)
    (hsa : ∀ m ≤ n, base.IsOfSizeOn V₁ (𝔖₁).Y (layerOf (Dₙ).Ω n (𝔖₁).Y m) m Q.βd
      ((ρ.scaledBounds Q.β n).size m))
    (hg : HasLayerGauges C G Q.Br Ω j X (fun i ↦ ρ.θ * ρ.ρ₀ i) V₁)
    (hd : C₂₉ * ϑ₆ ≤ 1 / 32)
    (ha : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i, x ∈ D → unitNorm V₁ field (C.spacing i) x ≤ 1 / 512)
    (hout : X \ siteNbhd hole (8 * rad) ⊆ O)
    (hdist : X \ siteNbhd hole ((8 * Mc + 1) * C.L ^ mᵢ) ⊆ D)
    (hnear : B = X ∩ siteNbhd hole (9 * rad))
    (hstrip : X ∩ siteNbhd hole (width / 4) ⊆ J)
    (hbound : B.Nonempty → C.L ≤ R₊ ∧ 0 ≤ eh ∧ eh ≤ ν₁ * ρ.ρ₀ mᵢ ∧
      C₃₂ * eh ≤ 1 / 32) :
    ∃ F, IsLayerPairRep C G Q.βd Q.Br Ω j (ρ.chainBounds Q.β n j)
      (data.pair Q.setting.hG X)
      (fun b ↦ ⟨data.gaugeField b.1.1 b.1.2, h_real _ _⟩) data.form F := by
  have hβd : ν.βd ∈ Set.Icc (0 : ℝ) 1 :=
    h_holder.symm ▸ ⟨Q.βd_pos.le, Q.βd_lt_one.le⟩
  have H := h_chain.toAreChainLinks
  have hboxes := I₂.moveBoxBounds S D₀ H hβd h_log₂ hδ (hp.pos n).le hu
  have hv : ν₁ ≤ 6 := by
    have hL' : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
    have hk : 1 ≤ K₁ :=
      one_le_mul_of_one_le_of_one_le (le_max_of_le_left hL') h_one
    have hf : 1 ≤ Cfl + 1 := le_add_of_nonneg_left H.flowConst_nonneg
    have h₂₉ : 1 ≤ C₂₉ := le_trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL'))
      (one_le_mul_of_one_le_of_one_le hf hk)) h_coeff
    exact (ρ.excessRoom_le_one Q.β_lt_one (le_max_of_le_left h₂₉) hα).trans (by norm_num)
  have href := S.refined_of_moves D₀ I H h hboxes hv hY hδ h_log₁ hβd hK he hc hsurf hbox
  let A : ExteriorMoveData h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p K Q X D O B J := {
    radius := r
    logRadius := hr
    ϑcol := ϑcol
    ϑf := ϑf
    ϑ := ϑ
    Cl := Cl
    Cfl := Cfl
    cg := cg
    Cβ := Cβ
    t := t
    ϑ₆ := ϑ₆
    C₂₉ := C₂₉
    C₃₂ := C₃₂
    eh := eh
    chain := h_chain
    rows := href
    carrier := h_carrier
    holder := h_holder
    modulus := h_modulus
    one := h_one
    mult := h_mult
    log₂ := h_log₂
    log₁ := h_log₁
    link := h_link
    small := h_small
    small_entry := h_small_entry
    coeff := h_coeff
    coeff_entry := h_coeff_entry
    domain := h_domain
    exterior := h_exterior
    outer := h_outer
    data := data
    field := field
    base := base
    F := F
    v := v
    real := h_real
    rep := h_rep
    complex := h_complex
    entry := h_entry
    outer_real := h_outer_real
    outer_pair := h_outer_pair
    outer_field := h_outer_field
    outer_K := h_outer_K
    outer_ψ := h_outer_ψ
    outer_p := h_outer_p
    box_real := h_box_real
    box_eq := h_box_eq
    box_bound := h_box_bound
    box_form := h_box_form
    box_plaq := h_box_plaq
    box_pair := h_box_pair
    forms := h_forms
    box_size := h_box_size }
  exact A.membership_moves_outside h hboxes hcap hp hY hj hΩ hfar hβ hα hρ hg₀
    hg₁ hpu hpa hfa hsa hg hd ha hout hdist hnear hstrip hbound

end CoreLean.WilsonLoop.Label.AreSmallOld
