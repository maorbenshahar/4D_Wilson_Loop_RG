module

public import CoreLean.WilsonLoop.Core.MembershipMovesPartExterior
public import CoreLean.WilsonLoop.Core.ThirdPairUnitGain

/-!
# Bounds for the third pair at an operation

Core `prop:membership-moves`(i). Apply the link estimates on the exterior only,
then use the same current forms on the collar. The two errors are those of
`prop:third-pair`(iii),(v). In particular the collar estimate retains the
stage error even though it is absent in the displayed equality in the proof
of (b). The fifth condition of `eq:move-smallness` pays for that term.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid RetainedSmallField LatticeKappa LatticePaths SmallFieldBlocks Transports

namespace MoveExcessParams

variable {C : CubeSystem} {P : OperationParams} {p : MoveExcessParams} {i l n : ℕ}
  {r : ℕ → ℝ} {v : ℝ}

/-- The collar error of Core `prop:third-pair`(iii), including `q_E`. -/
def collarError (p : MoveExcessParams) (C : CubeSystem) (h n : ℕ) (Q r : ℝ) : ℝ :=
  C.spacing h / C.spacing n * (Q + r) + (p.ω + 2 * p.δ' + p.q)

/-- The factor before the old-layer decay in `prop:third-pair`(v). -/
def insideError (p : MoveExcessParams) (C : CubeSystem) (h n : ℕ) (ς : ℝ) : ℝ :=
  ς * (C.spacing h / C.spacing n) + p.ω + 2 * p.δ'

/-- Core `prop:membership-moves`, verification of (b) for every smaller
unit. This includes both the layer of the site and its predecessor. -/
theorem IsSmall.collar_le (hp : p.IsSmall C P n r v) (ha : P.IsActive C n)
    (hi : i ≤ P.oldOrder n) {Q : ℝ} (hQ : Q ≤ r n + 2 * p.B) :
    C.spacing i / C.spacing (P.oldOrder n) * p.collarError C (P.oldOrder n) n Q (r n) ≤
      v * r i := by
  have hb := hi.trans ha.oldOrder_lt_baseOrder.le
  have hn := ha.baseOrder_add_one_lt
  have he := hp.box_le ha (i := i) (by omega) (D := 0) le_rfl (by
    unfold OperationParams.baseOrder at hb
    have := ha.isStartDepth.2.1
    have := ha.depth_lt
    omega)
  rw [mul_zero, neg_zero, Real.exp_zero, one_mul] at he
  have hq : p.q ≤ p.remainder C P n r := by
    have := hp.box
    have := hp.pos n
    exact ((le_add_of_nonneg_right hp.data).trans (le_add_of_nonneg_right hp.tail)).trans
      (le_add_of_nonneg_right (by positivity))
  have h₀ := (mul_le_mul hp.eight hq hp.stages (by linarith [hp.eight])).trans hp.last
  have ht : p.ω + 2 * p.δ' + p.q ≤ v / 2 * r (P.oldOrder n) := by
    linarith only [h₀, hp.omega_le, hp.stages]
  have h₁ := mul_le_mul_of_nonneg_left hQ (div_nonneg (C.spacing_pos i).le (C.spacing_pos n).le)
  have h₂ := mul_le_mul_of_nonneg_left ht
    (div_nonneg (C.spacing_pos i).le (C.spacing_pos (P.oldOrder n)).le)
  have h₃ := mul_le_mul_of_nonneg_left
    (hp.spacing_mul_old_le hi le_rfl (P.oldOrder_le n)) hp.room
  rw [collarError, spacing_mul_refined_excess]
  linarith only [h₁, h₂, h₃, he, mul_nonneg hp.room (hp.pos i).le]

/-- Core `eq:move-inside` pays for the change of unit at each old layer. -/
theorem inside_le {h : ℕ} {a : ℝ} (hl : l ≤ h) (ha : 0 ≤ a) :
    C.spacing i / C.spacing l * (oldLayerDecay C.L h l * a) ≤
      (C.L : ℝ) ^ 2 * (C.spacing i / C.spacing h) * a := by
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (oldLayerDecay_div_spacing_le C.toScales hl)
      (C.spacing_pos i).le) ha
  linear_combination he

end MoveExcessParams

variable {N : ℕ}

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {Λ₁ Λ₂ Λ₃ : LinkObjects N C.toScales G} {T : ChainStageData ℓ} {p : MoveExcessParams}
  {K : ℝ}

local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)
local notation "Dₙ" => chainNewSeq h𝒳 hL
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)
local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "πₙ" => CubeSystem.pi C n (Label.ord_le ℓ)
local notation "𝔑" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "𝕊" => refinedSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) T p
local notation "𝔢" => chainExcessAt h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p

local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace ExteriorMoveData

variable [NeZero N] [CompactSpace G.carrier] {Q : PairSpaceParams N C G}
  {X D O B J W S : Finset (Site C.size)}
  (A : ExteriorMoveData h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p K Q O D O ∅ ∅)

variable {ρ : EvaluationRadii} {Cα b : ℝ} {j : ℕ} {Ω : ℕ → Finset (Site C.size)}

local notation "mᵢ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "Mc" => Scales.L (CubeSystem.toScales C) ^
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "R₊" => CubeSystem.R C (mᵢ + 1)
local notation "ν₁" => EvaluationRadii.excessRoom ρ (PairSpaceParams.β Q)
  (ExteriorMoveData.C₂₉ A) (ExteriorMoveData.C₃₂ A) Cα
local notation "moves" => HasMoveSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) (EvaluationRadii.ρ₀ ρ) ν₁
local notation "boxes" => MoveBoxBounds h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) (EvaluationRadii.ρ₀ ρ) T p b
local notation "inner" => chainInnerSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)

local notation "𝔔" => chainGlobalSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) (ChainStageData.ς T)
local notation "εₕ" => MoveExcessParams.collarError p C mᵢ n 𝔔 (EvaluationRadii.ρ₀ ρ n)
local notation "εᵢ" => MoveExcessParams.insideError p C mᵢ n (ChainStageData.ς T)
local notation "old" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))
local notation "W₂" => chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2

variable (ρ Cα b) in
/-- Inputs to the source calculation. The uniform link bounds come from
`prop:second-configuration`, `prop:third-configuration` and `lem:stage-frame`.
The box data are raw source bounds, with the far estimate of `eq:box-sources-far`
only in the two-unit neighbourhoods used to take the exterior supremum. -/
structure Sources : Prop where
  profile : HasMoveProfile C n ν.rate ρ.ρ₀
  room : ν₁ ≤ 6
  factors : ∃ (σ : ℝ) (ι : Type) (a : ι → Form1 N C.size) (l : List ι),
    0 ≤ σ ∧ 96 * (C.L : ℝ) ^ 4 * σ ≤ ν₁ ∧
    IsFactorField G ((U₃).extend 1).toConfig (𝔖₃).X a l n
      (fun i ↦ σ * (1 / 2) ^ (n - i) * ρ.ρ₀ i) Λ₃.argument.fluctuation
  /-- `eq:boundary-field-condition` in each enlarged domain within seven collar units. -/
  first : h𝒳.BoundaryProfile hL 𝔫 ν ρ.ρ₀ ν₁ Y₃ (𝔖₃) ((U₃).extend 1).toConfig
    Λ₃.cutoff Λ₃.argument.outer
  second : h𝒳.BoundaryProfile hL 𝔫 ν ρ.ρ₀ ν₁ Y₂ (𝔖₂) ((U₂).extend 1).toConfig
    Λ₂.cutoff Λ₂.argument.outer
  third : h𝒳.BoundaryProfile hL 𝔫 ν ρ.ρ₀ ν₁ Y₁ (𝔖₁) V₁ Λ₁.cutoff Λ₁.argument.outer
  /-- The first inequality of `eq:move-smallness`, and the choice of its threshold. -/
  uniform : ∃ (τ r' c θ : ℝ),
    moveSmallness C.M A.t τ (ρ.ρ₀ n) (ρ.ρ₁ n) p.ω p.δ' p.q ≤ θ ∧
    moveSourceConst c * θ ≤ A.ϑ₆ ∧
    MoveSizes C.M A.t τ (ρ.ρ₀ n) (ρ.ρ₁ n) p.ω p.δ' p.q c T.ς r' ∧
    (∀ z, (𝔖₃).exponentSource Λ₃.argument.exponent z ≤ c * C.M * T.ς) ∧
    (𝔖₂).HasInnerBound ((U₂).extend 1).toConfig ν.βd Λ₂.argument (c * C.M * T.ς) ∧
    (𝔖₁).HasInnerBound V₁ ν.βd Λ₁.argument (c * (T.ς + r' + p.q))
  /-- The remaining five inequalities of `eq:move-smallness`. -/
  small : p.IsSmall C P.toOperationParams n ρ.ρ₀ ν₁
  raw : boxes
  components : Cubes.IsUnionOfComponents 𝒳 Y₁
  far : ∀ x ∈ D, BoxDistanceGE ℓ P.toOperationParams 𝒳 x (8 * (C.M : ℝ) * C.R n - 2) →
    ∀ y ∈ (𝔖₁).Y, d1 y x ≤ 2 * C.L ^ old x →
    inner y * ρ.ρ₀ n ≤ (p.farBox C n + 4 * (C.L : ℝ) ^ 4 * p.C₃₁ * p.q) *
      (Dₙ).layerProfile n ρ.ρ₀ y

namespace Sources

variable {A} (h : A.Sources ρ Cα b)
include h

/-- The move and the three boundary fields of `eq:chain-sources`. -/
theorem move_bounds : moves := by
  obtain ⟨σ, ι, a, l, hσ, hm, hf⟩ := h.factors
  exact ⟨h.profile, A.holder.symm ▸ ⟨Q.βd_pos.le, Q.βd_lt_one.le⟩, h.small.room,
    moveSource_le_of_isFactorField h.profile hσ hm hf, h.first, h.second, h.third⟩

/-- The threshold of the link estimates holds on all of `Y₃`. -/
theorem source_le : ∀ y ∈ (𝔖₃).Y, 𝔑 y ≤ A.ϑ₆ := by
  obtain ⟨τ, r', c, θ, hθ, hc, hs, h₃, h₂, h₁⟩ := h.uniform
  have hn : 0 ≤ moveSourceConst c := by
    have := hs.const
    unfold moveSourceConst
    positivity
  exact fun y _ ↦ (h.move_bounds.chainSource_le_moveSmallness h.room hs h₃ h₂ h₁ y).trans
    ((mul_le_mul_of_nonneg_left hθ hn).trans hc)

/-- `eq:excess-hypothesis` on the exterior of the restriction. The layer
of the domain does not change on intersecting with the exterior. -/
theorem exterior {x : Site C.size} {i : ℕ} (hi : i ≤ j) (hx : x ∈ layerOf Ω j X i)
    (hΩ : Ω i ⊆ ℓ.Ω i) (hxD : x ∈ D) :
    ∃ m ≤ n, x ∈ layerOf (Dₙ).Ω n (𝔖₁).Y m ∧ i ≤ old x ∧ old x ≤ m ∧
      C.spacing i / ℓ.toDomainSeq.spacingAt x * 𝔢 x ≤ ν₁ * chainWeight n m i * ρ.ρ₀ i := by
  have ho : x ∈ layerOf Ω j O i := by
    unfold layerOf at hx ⊢
    split <;> split at hx <;> first | exact mem_inter.2 ⟨A.exterior hxD, (mem_inter.1 hx).2⟩
                                    | contradiction
  exact A.exterior_layer h.move_bounds h.raw h.room h.small h.components hi ho hΩ (h.far x hxD)

/-- The bound at the old order and every lower layer in the collar.
The active-component hypothesis is used only if the collar is met. -/
theorem collar (ha : P.IsActive C n) {i : ℕ} (hi : i ≤ mᵢ) :
    C.spacing i / C.spacing mᵢ * εₕ ≤ ν₁ * ρ.ρ₀ i :=
  h.small.collar_le ha hi
    (h.raw.reduced h.move_bounds h.room h.small.data h.small.stages (0 : Site C.size)).1

end Sources

local notation "Vᵣ" => ThirdPairData.gaugeField (ExteriorMoveData.data A)
local notation "Rᵣ" => ThirdPairData.config (ExteriorMoveData.data A)
local notation "Aᵣ" => ThirdPairData.form (ExteriorMoveData.data A)
local notation "Bᵣ" => ThirdPairData.gaugeForm (ExteriorMoveData.data A)
local notation "εⱼ" => fun l ↦ oldLayerDecay (Scales.L (CubeSystem.toScales C)) mᵢ l * εᵢ

variable (ρ) in
/-- Analytic inputs from `prop:third-pair` on the rest of the domain.
`B, W, S, J` denote the parts in `K'₂, 𝒲₂, X'', K₂`. The forms in (iv)
are the very same forms as on the exterior. The last bound is the
remainder after subtracting the linear part in `eq:entry-size`. -/
structure PairBounds (X B W S J : Finset (Site C.size)) : Prop where
  rep : EqOnBondsIn X Rᵣ (expMul (C.spacing 0) Aᵣ Vᵣ)
  complex : ∀ b ∈ bondsIn X, Aᵣ b.1 b.2 ∈ G.lieC
  entry : ∀ b ∈ bondsIn X, current (C.spacing 0) Q.setting.hG Rᵣ b.1 b.2 ∈ G.lieC
  box_real : ∀ b ∈ bondsIn J, Bᵣ b.1 b.2 ∈ G.lie
  box_eq : EqOnBondsIn J Vᵣ (expMul (C.spacing 0) Bᵣ 1)
  box_bound : ∀ x ∈ J, unitNorm 1 Bᵣ (C.spacing mᵢ) x ≤ A.C₃₂ * εₕ
  box_form : ∀ x ∈ B, unitNorm 1 Aᵣ (C.spacing mᵢ) x ≤ A.C₃₂ * εₕ
  box_plaq : ∀ x ∈ B, ∀ μ κ, μ ≠ κ → plaqCorners x μ κ ⊆ X →
    hs ((plaq Vᵣ μ κ x : Mat) - 1) ≤ A.C₃₂ * εₕ * (C.spacing 0 / C.spacing mᵢ) ^ 2
  box_pair : ∀ x ∈ B, ∀ μ κ, μ ≠ κ → plaqCorners x μ κ ⊆ X →
    hs ((plaq Rᵣ μ κ x : Mat) - 1) ≤ A.C₃₂ * εₕ * (C.spacing 0 / C.spacing mᵢ) ^ 2
  forms : A.F.IsFormOf G (C.spacing 0) Vᵣ S fun b ↦
    current (C.spacing 0) Q.setting.hG Rᵣ b.1.1 b.1.2
  box_size : A.F.IsOfSizeOn Vᵣ S B mᵢ Q.βd (A.C₃₂ * εₕ)
  hole : W ⊆ A.data.hole
  surface : ∀ x, A.data.surfaceGauge x ∈ G.carrier
  inner_plaq : ∀ x ∈ W, ∀ μ κ, μ ≠ κ → plaqCorners x μ κ ⊆ W →
    hs ((plaq Rᵣ μ κ x : Mat) - (plaq Vᵣ μ κ x : Mat)) ≤
      A.C₃₂ * (εⱼ) (old x) * (C.spacing 0 / C.spacing (old x)) ^ 2
  inner_bound : ∀ x ∈ W, unitNorm Vᵣ Aᵣ (C.spacing (old x)) x ≤ A.C₃₂ * (εⱼ) (old x)
  modulus : ∀ x ∈ W, ∀ z ∈ W, ∀ π, IsShortest x z π → d1 x z ≤ C.L ^ old x →
    C.spacing (old x) ^ 2 * gradIncrement Vᵣ Aᵣ x z π ≤
      A.C₃₂ * (εⱼ) (old x) * ((d1 x z : ℝ) / (C.L ^ old x : ℕ)) ^ Q.βd
  remainder : ∀ b ∈ innerBondsIn W, C.spacing (old b.2) ^ 3 *
    ‖(SecondEntryForms.ofMove (C.spacing 0) Q.setting.hG Vᵣ Vᵣ Aᵣ).p b.1 b.2‖ ≤
      A.C₃₂ * (εⱼ) (old b.2)

variable {A} in
/-- Assemble the estimates on all of `X`. The exterior chain estimates
use `prop:chain-excess` and `prop:chain-entry` only on `O`. -/
def Sources.estimates (h : A.Sources ρ Cα b) (a : A.PairBounds ρ X B W S J) :
    ChainEstimates Q X D O B W S J where
  R := Rᵣ
  J := current (C.spacing 0) Q.setting.hG Rᵣ
  V := Vᵣ
  A := Aᵣ
  F := A.F
  real := A.real
  rep := a.rep
  complex := a.complex
  entry := a.entry
  h := mᵢ
  «old» := old
  C₂₉ := A.C₂₉
  C₃₂ := A.C₃₂
  e := 𝔢
  eh := εₕ
  ew := εⱼ
  U := V₁
  arg := Λ₃.argument.before
  field := A.field
  base := A.base
  W₁ := expMul (C.spacing 0) Λ₁.field Λ₁.argument.config
  δ := movedForm (C.spacing 0) Λ₁.field (-Λ₃.argument.fluctuation)
  inc := SecondEntryForms.ofMove (C.spacing 0) Q.setting.hG V₁ Λ₁.argument.config Λ₁.field
  v := A.v
  delta := (A.toChainEstimates h.source_le).delta
  deviation := (A.toChainEstimates h.source_le).deviation
  increment := (A.toChainEstimates h.source_le).increment
  outer_real := A.outer_real
  outer_pair := A.outer_pair
  outer_field := A.outer_field
  outer_K := A.outer_K
  outer_ψ := A.outer_ψ
  outer_p := A.outer_p
  boxField := Bᵣ
  box_real := a.box_real
  box_eq := a.box_eq
  box_bound := a.box_bound
  box_form := a.box_form
  box_plaq := a.box_plaq
  box_pair := a.box_pair
  forms := a.forms
  box_size := a.box_size
  last := A.data.half
  w x := ⟨_, inv_mem (ThirdPairData.coreGauge_mem a.surface x)⟩
  inside u hu := by
    obtain ⟨hx, hy⟩ := mem_bondsIn.1 hu
    unfold ThirdPairData.gaugeField
    rw [ite_eq_left (And.intro (a.hole hx) (a.hole hy))]
  inner_plaq := a.inner_plaq
  inner_bound := a.inner_bound
  modulus := a.modulus
  current_eq _ _ := rfl
  remainder := a.remainder

local notation "aₕ" => ((Scales.L (CubeSystem.toScales C) ^ mᵢ : ℕ) : ℝ)
local notation "σ" => (Scales.L (CubeSystem.toScales C) * (CubeSystem.M C : ℝ) *
  R₊ * aₕ)
local notation "Ωₙ" => DomainSeq.Ω Dₙ

variable {θb : ℝ} {H : SecondEntryForms N C.size} {dist : Site C.size → ℝ}

variable (ℓ P 𝒳 𝔫 Y₁) in
/-- Geometric inputs to `prop:membership-chain`. The collar test is local
to `B₀`, the sites used in the layer cube test. The two-unit alternatives
ensure that the cut-off has settled on every cell used in the exterior
and interior estimates. -/
structure Regions (Ω : ℕ → Finset (Site C.size)) (j : ℕ)
    (X D O B W S J B₀ : Finset (Site C.size)) (dist : Site C.size → ℝ) : Prop where
  domain : X ⊆ (C.pi n ℓ.ord_le).unionSites Y₁
  hole : W = X ∩ W₂
  test : B₀ ⊆ B
  collar : B ⊆ J
  surface : J ⊆ ℓ.thirdSurface P 𝒳 Y₁
  ball : ∀ x ∈ B₀, ∀ y ∈ X, 4 * (8 * Mc * C.L ^ mᵢ + d1 x y) ≤
    C.L * C.M * R₊ * C.L ^ mᵢ → y ∈ J
  cases : ∀ m, ∀ U : CoverBox, U.IsLayerCube C Ω j m →
    (∀ z ∈ U.sites, ofs 0 z ∈ X → ofs 0 z ∈ O) ∨
    (∀ z ∈ U.sites, ofs 0 z ∈ X → ofs 0 z ∈ W) ∨
    ∃ z ∈ U.sites, ofs 0 z ∈ X ∧ ofs 0 z ∈ B₀
  lip : ∀ x ∈ X, ∀ y ∈ X, |dist y - dist x| ≤ dinf x y
  pos : ∀ x ∈ X, 0 < dist x → x ∈ W
  overlap : ∀ x ∈ X, dist x ≤ σ / 4 → x ∈ S
  cover : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i,
    (x ∈ B ∧ x ∈ J ∧ ∀ μ, x + unit _ μ ∈ X → x + unit _ μ ∈ J) ∨
    (x ∈ D ∧ ∀ z ∈ X, dinf z x ≤ 2 * C.L ^ i + 2 → z ∈ O ∧ dist z = 0) ∨
    (x ∈ W ∧ ∀ z ∈ X, dinf z x ≤ 2 * C.L ^ i + 2 → z ∈ W ∧ σ / 8 + 2 * aₕ ≤ dist z)

variable (ρ Cα) in
/-- The scaled argument of `prop:membership-moves`, the layer gauges on
`X` and the small chart choices. The full unit norm at exterior sites
includes the forward differences even at the edge of the restriction. -/
structure Argument (Ω : ℕ → Finset (Site C.size)) (j : ℕ) (X : Finset (Site C.size)) : Prop where
  beta : Q.β ≤ 1 / 4
  ratio : 1 ≤ Cα
  compare : ∀ i ≤ j, ρ.ρ₀ i ≤ Cα * ρ.ρ₁ i
  growth₀ : RadiusGrowth ρ.ρ₀
  growth₁ : RadiusGrowth ρ.ρ₁
  plaquettes : HasLayerPlaquettes C Ωₙ n (𝔖₁).Y (ρ.scaledBounds Q.β n) V₁
  before : HasLayerPlaquettes C Ωₙ n (𝔖₁).Y (ρ.scaledBounds Q.β n) Λ₃.argument.before
  field : ∀ m ≤ n, IsFieldOfSizeOn C.toScales V₁ (𝔖₁).Y (layerOf Ωₙ n (𝔖₁).Y m) m
    ((ρ.scaledBounds Q.β n).form m) A.field
  base : ∀ m ≤ n, A.base.IsOfSizeOn V₁ (𝔖₁).Y (layerOf Ωₙ n (𝔖₁).Y m) m Q.βd
    ((ρ.scaledBounds Q.β n).size m)
  gauges : HasLayerGauges C G Q.Br Ω j X (fun i ↦ ρ.θ * ρ.ρ₀ i) V₁
  chart : A.C₂₉ * A.ϑ₆ ≤ 1 / 32
  move : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i, x ∈ D → unitNorm V₁ A.field (C.spacing i) x ≤ 1 / 512
  nonneg : 0 ≤ A.C₃₂
  cut : A.C₃₂ * (ν₁ * ρ.ρ₀ mᵢ) ≤ 1 / 32
  radius : C.L ≤ R₊

variable (ρ Cα) in
/-- The output of `lem:last-test-background` and the two inequalities
of `eq:move-inside`. The latter are tested only if the hole is met. -/
structure Background (Ω : ℕ → Finset (Site C.size)) (j : ℕ) (X W : Finset (Site C.size))
    (θb : ℝ) (H : SecondEntryForms N C.size) : Prop where
  nonneg : 0 ≤ θb
  le : θb ≤ ρ.θ
  gap : W.Nonempty → 192 * C.L * Cα ≤ (ρ.θ - θb) * (1 - Q.β) * C.M * R₊
  plaquettes : HasLayerPlaquettes C Ω j W (ρ.scaledBy Q.β j θb) A.data.half
  gauges : HasLayerGauges C G Q.Br Ω j W (ρ.scaledBy Q.β j θb).box A.data.half
  current : HasLayerCurrent Q Ω j W (ρ.scaledBy Q.β j θb) A.data.half H
  inside : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i, x ∈ W →
    (C.L : ℝ) ^ 2 * (C.spacing i / C.spacing mᵢ) * εᵢ ≤
      (ρ.θ - θb) * ν₁ * ρ.ρ₀ i

namespace Sources

variable {A} {B₀ : Finset (Site C.size)} (h : A.Sources ρ Cα b)
include h

private theorem delta_le (hd : A.C₂₉ * A.ϑ₆ ≤ 1 / 32) {x : Site C.size} (hx : x ∈ D)
    {i : ℕ} (hi : i ≤ old x) :
    unitNorm V₁ (movedForm (C.spacing 0) Λ₁.field (-Λ₃.argument.fluctuation))
      (C.spacing i) x ≤ 1 / 32 := by
  have hY : (𝔖₁).Y ⊆ (𝔖₃).Y := (𝔖₁).Y_subset_X.trans A.chain.enlarge₁_subset₃
  have h₀ := (chainSource_nonneg x).trans (h.source_le x (hY (A.domain (A.exterior hx))))
  have he : 𝔢 x ≤ A.ϑ₆ := (min_le_left ..).trans
    (nearChainSource_le h₀ (fun y hy ↦ h.source_le y (hY hy)) x)
  have hk : 0 ≤ refinedLinkConst C.L ν.rate K :=
    mul_nonneg (le_max_of_le_right (Real.exp_nonneg _)) (zero_le_one.trans A.one)
  have := A.chain.flowConst_nonneg
  have hc : 0 ≤ A.C₂₉ := le_trans (by positivity) A.coeff
  have hz := C.spacing_pos i
  have hl := ℓ.toDomainSeq.spacingAt_pos x
  exact (unitNorm_le_div_mul hz.le hl (C.spacing_monotone hi)).trans
    ((mul_le_of_le_one_left (unitNorm_nonneg hl.le)
      ((div_le_one hl).2 (C.spacing_monotone hi))).trans
        (((A.toChainEstimates h.source_le).delta x hx).trans
          ((mul_le_mul_of_nonneg_left he hc).trans hd)))

private theorem error_nonneg : 0 ≤ εₕ ∧ 0 ≤ εᵢ := by
  have ht := h.raw.size
  have hQ : 0 ≤ 𝔔 := add_nonneg (by positivity) (supOn_nonneg chainSource_nonneg)
  have := h.small.tail
  have := h.small.data
  have := h.small.stages
  have := h.small.pos n
  have := C.spacing_pos mᵢ
  have := C.spacing_pos n
  unfold MoveExcessParams.collarError MoveExcessParams.insideError
  constructor <;> positivity

/-- **Core `prop:membership-moves`(i), the explicit conditions**. The link
data are needed on the exterior only. No disjointness of `X` and the hole
is required. The actual current forms interpolate on the entire domain. -/
theorem explicit (hj : j ≤ n) (hΩ : ∀ i ≤ j, Ω i ⊆ ℓ.Ω i)
    (r : Regions ℓ P 𝒳 𝔫 Y₁ Ω j X D O B W S J B₀ dist)
    (a : A.PairBounds ρ X B W S J) (u : A.Argument ρ Cα Ω j X)
    (l : A.Background ρ Cα Ω j X W θb H)
    {F : GField G C.size} (hF : F.toConfig = Vᵣ) :
    HasExplicitConditions Q Ω (ρ.chainBounds Q.β n j) j (A.data.pair Q.setting.hG X)
      (SupportField.restrict X F) := by
  have hc : Mc ≤ C.M := Nat.pow_le_pow_right C.L_pos 𝔫.toBoundaryParams.eMc_le_eM
  have hc' : 2 ≤ C.M := le_trans (by omega : 2 ≤ C.L)
    (le_trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _) hc)
  have hr : 1 ≤ R₊ := pow_pos C.L_pos _
  have h32 : (32 : ℝ) ≤ C.L * (C.M : ℝ) * R₊ := by
    exact_mod_cast (show 32 ≤ C.L * C.M * R₊ from
      (show 32 ≤ C.L * C.M by nlinarith).trans (Nat.le_mul_of_pos_right _ hr))
  have hW : W ⊆ X := r.hole ▸ inter_subset_left
  have hb {x} (hx : x ∈ B) : P.IsActive C n ∧ old x ≤ mᵢ := by
    have hs := r.surface (r.collar hx)
    have hn := (mem_chainCollar.1 (h𝒳.chainStrip_subset_chainCollar
      (Nat.div_le_self _ 4) (mem_inter.1 hs).2)).1
    obtain ⟨T', hT, _⟩ := mem_chainNbhd.1 hn
    exact ⟨(h𝒳 T' hT).isActive, h𝒳.sc_label_le_oldOrder_of_mem_region (P := P) (Y := Y₁)
      (mem_inter.2 ⟨(mem_inter.1 hs).1, hn⟩)⟩
  have hs : SupportField.restrict X F = (h.estimates a).support := by
    funext z
    exact Subtype.ext (congrFun (congrFun hF z.val.1) z.val.2)
  rw [hs]
  refine ⟨_, _, (h.estimates a).membership_chain (j := j) (θb := θb) («σ» := σ)
    (d := dist) (H := H) A.carrier hj ℓ.ord_le hL hc u.beta u.ratio u.compare u.growth₀ u.growth₁
    A.domain hW ((U₁).extend 1).isGField_toConfig u.plaquettes u.before u.field u.base
    ?_ r.test r.ball ?_ ?_ ?_ l.nonneg l.le l.gap l.plaquettes l.gauges l.current ?_
    (a := aₕ) rfl rfl (mul_le_mul_of_nonneg_right h32 (Nat.cast_nonneg _)) ?_
    r.lip r.pos r.overlap r.cover⟩
  · intro i hi x hx hxD
    obtain ⟨m, hm, hx', hil, hlm, he⟩ := h.exterior hi hx (hΩ i hi) hxD
    exact ⟨u.move i hi x hx hxD, h.delta_le u.chart hxD hil,
      A.excess_nonneg h.source_le (A.exterior hxD), m, hm, hx', hil, hlm, he⟩
  · intro x hx μ
    have he := h.collar (hb hx).1 le_rfl
    rw [div_self (C.spacing_pos _).ne', one_mul] at he
    exact (mul_norm_le_unitNorm (C.spacing_pos _).le μ).trans
      ((a.box_bound x (r.collar hx)).trans ((mul_le_mul_of_nonneg_left he u.nonneg).trans u.cut))
  · intro i hi x hx hxB
    have hil := ℓ.le_sc_iff.2 (hΩ i hi (mem_inter.1 (layerOf_subset_inter Ω X hi hx)).2)
    have ht := hil.trans (hb hxB).2
    exact ⟨u.radius, ht, h.error_nonneg.1, fun _ hm _ ↦ h.collar (hb hxB).1 (hm.trans ht)⟩
  · intro m U hU
    refine (r.cases m U hU).imp_left fun he ↦ ⟨he, ?_⟩
    rcases hU with ⟨hm, hU⟩ | ⟨rfl, hs', ht⟩
    · exact u.gauges.box_class m hm U hU
    · exact u.gauges.box_top U hs' ht
  · intro i hi x hx hxW
    have hn := h𝒳.sc_label_le_oldOrder_of_mem_region (P := P) (Y := Y₁) (x := x)
      (mem_inter.2 ⟨r.domain (hW hxW), chainNbhd_mono (by decide : 2 ≤ 3)
        (mem_inter.1 (r.hole ▸ hxW : x ∈ X ∩ W₂)).2⟩)
    exact ⟨ℓ.le_sc_iff.2 (hΩ i hi (mem_inter.1 (layerOf_subset_inter Ω X hi hx)).2),
      mul_nonneg (oldLayerDecay_nonneg ..) h.error_nonneg.2,
      (MoveExcessParams.inside_le hn h.error_nonneg.2).trans (l.inside i hi x hx hxW)⟩
  · intro _
    exact_mod_cast (show 2 ≤ C.L ^ mᵢ from (show 2 ≤ C.L by omega).trans
      (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 A.chain.one_le_oldOrder) _))

end Sources

end ExteriorMoveData

end Label.AreSmallOld

end CoreLean.WilsonLoop
