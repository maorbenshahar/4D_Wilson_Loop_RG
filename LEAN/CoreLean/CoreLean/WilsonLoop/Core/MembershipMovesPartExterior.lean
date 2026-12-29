module

public import CoreLean.WilsonLoop.Core.MembershipMovesPartSources
public import CoreLean.WilsonLoop.Core.MembershipChain
public import CoreLean.WilsonLoop.Core.ThirdPair
public import CoreLean.WilsonLoop.Core.ThroughLayersRegular
public import CoreLean.WilsonLoop.Core.ChainConditionsSmall
public import CoreLean.WilsonLoop.Core.ConstructionPairs

/-!
# Membership of the third pair on a domain outside the hole

Core `prop:membership-moves`(i). The domain may meet the outer collar.
We use the conclusions of `prop:third-pair` there. The increment, excess
and comparison between the two sequences come from the three links.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid RetainedSmallField

variable {N : ℕ}

open LatticeKappa LatticePaths SmallFieldBlocks Transports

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

local notation "S₁" => LocalisedSetting.linkSource 𝔖₁ (FlowNumbers.rate ν) (FlowNumbers.βd ν)
  V₁ (LinkObjects.move Λ₁) (LinkObjects.exponent Λ₁)
local notation "K₁" => refinedLinkConst (Scales.L (CubeSystem.toScales C)) (FlowNumbers.rate ν) K

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "W₁" => expMul (Scales.spacing (CubeSystem.toScales C) 0 : ℂ)
  (LinkObjects.field Λ₁) (FlowBase.config (LinkArgument.toFlowBase (LinkObjects.argument Λ₁)))
local notation "Δ" => movedForm (Scales.spacing (CubeSystem.toScales C) 0)
  (LinkObjects.field Λ₁) (-(LinkArgument.fluctuation (LinkObjects.argument Λ₃)))

variable [NeZero N] [CompactSpace G.carrier] {Q : PairSpaceParams N C G}
  {X D O B J : Finset (Site C.size)}

local notation "inc₁" => SecondEntryForms.ofMove (Scales.spacing (CubeSystem.toScales C) 0)
  (CorePairSetting.hG (PairSpaceParams.setting Q)) V₁
  (FlowBase.config (LinkArgument.toFlowBase (LinkObjects.argument Λ₁))) (LinkObjects.field Λ₁)

variable (h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p K Q X D O B J) in
/-- Inputs from the based chain and `prop:third-pair` on `X ⊆ Y₁ ∖ 𝒲₂`.
`D, O` are the exterior regions, `B, J` the two box collars. The field and
triple of the argument are taken over the reference configuration. -/
structure ExteriorMoveData where
  radius : ℝ
  logRadius : G.IsLogRadius radius
  ϑcol : ℝ
  ϑf : ℝ
  ϑ : ℝ
  Cl : ℝ
  Cfl : ℝ
  cg : ℝ
  Cβ : ℝ → ℝ
  t : ℝ
  ϑ₆ : ℝ
  C₂₉ : ℝ
  C₃₂ : ℝ
  eh : ℝ
  chain : h𝒳.IsBasedLinkChain hL 𝔫 logRadius Q.setting.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
    Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ t
  rows : h𝒳.HasRefinedLinkSources hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p K
  carrier : G.carrier ≤ G.complexified
  holder : ν.βd = Q.βd
  modulus : 0 ≤ Cβ ν.βd
  one : 1 ≤ K
  mult : thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) ≤ K
  log₂ : (𝔖₂).IsLogMove Λ₂.cutoff Λ₂.argument Λ₂.move
  log₁ : (𝔖₁).IsLogMove Λ₁.cutoff Λ₁.argument Λ₁.move
  link : 5 * thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * ϑ₆ ≤ 1
  small : 10240 * Real.sqrt N * ((C.L : ℝ) ^ 2 * t + Λ₁.baseConst +
    chainExcessConst C.L ν.rate Cfl Cl * ϑ₆) ≤ 1
  small_entry : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N *
    (t + Λ₃.baseConst + (Cfl + Cβ ν.βd) * K₁ * ϑ₆) ≤ 1
  coeff : 20 * (C.L : ℝ) ^ 2 * ((Cfl + 1) * K₁) ≤ C₂₉
  coeff_entry : 5125 * N * ((Cfl + Cβ ν.βd) * K₁) ≤ C₂₉
  domain : X ⊆ (𝔖₁).Y
  exterior : D ⊆ O
  outer : O ⊆ X
  data : ThirdPairData N C.toScales
  field : Form1 N C.size
  base : SecondEntryForms N C.size
  F : SecondEntryForms N C.size
  v : Site C.size → G.carrier
  real : IsGField G data.gaugeField
  rep : EqOnBondsIn X data.config (expMul (C.spacing 0) data.form data.gaugeField)
  complex : ∀ b ∈ bondsIn X, data.form b.1 b.2 ∈ G.lieC
  entry : ∀ b ∈ bondsIn X, current (C.spacing 0) Q.setting.hG data.config b.1 b.2 ∈ G.lieC
  outer_real : EqOnBondsIn O data.gaugeField ((V₁).gauge fun z ↦ v z)
  outer_pair : EqOnBondsIn O data.config ((W₁).gauge fun z ↦ v z)
  outer_field : EqOnBondsIn O data.form (AdF1 (fun z ↦ v z) (movedForm (C.spacing 0) Δ field))
  outer_K : ∀ x ∈ O, ∀ μ κ, F.K μ κ x = ((base + inc₁).gauge fun z ↦ v z).K μ κ x
  outer_ψ : ∀ x ∈ O, F.ψ x = ((base + inc₁).gauge fun z ↦ v z).ψ x
  outer_p : ∀ x ∈ D, ∀ μ, F.p μ x = ((base + inc₁).gauge fun z ↦ v z).p μ x
  box_real : ∀ b ∈ bondsIn J, data.gaugeForm b.1 b.2 ∈ G.lie
  box_eq : EqOnBondsIn J data.gaugeField (expMul (C.spacing 0) data.gaugeForm 1)
  box_bound : ∀ x ∈ J, unitNorm 1 data.gaugeForm (C.spacing (P.oldOrder n)) x ≤ C₃₂ * eh
  box_form : ∀ x ∈ B, unitNorm 1 data.form (C.spacing (P.oldOrder n)) x ≤ C₃₂ * eh
  box_plaq : ∀ x ∈ B, ∀ μ κ, μ ≠ κ → plaqCorners x μ κ ⊆ X →
    hs ((plaq data.gaugeField μ κ x : Mat) - 1) ≤
      C₃₂ * eh * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2
  box_pair : ∀ x ∈ B, ∀ μ κ, μ ≠ κ → plaqCorners x μ κ ⊆ X →
    hs ((plaq data.config μ κ x : Mat) - 1) ≤
      C₃₂ * eh * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2
  forms : F.IsFormOf G (C.spacing 0) data.gaugeField X fun b ↦
    current (C.spacing 0) Q.setting.hG data.config b.1.1 b.1.2
  box_size : F.IsOfSizeOn data.gaugeField X B (P.oldOrder n) Q.βd (C₃₂ * eh)

omit [NeZero N] [CompactSpace G.carrier] in
/-- No treated components. The box inputs of `prop:membership-moves` hold
with zero raw budget for vanishing inner forms and exponent rows. The
boundary fields and the size of the move need not vanish. -/
theorem moveBoxBounds_of_empty {r : ℕ → ℝ} (hempty : 𝒳 = ∅)
    (h₁ : Λ₁.argument.inner = 0) (h₂ : Λ₂.argument.inner = 0)
    (he₁ : Λ₁.argument.exponent = fun _ _ _ ↦ 0)
    (he₂ : Λ₂.argument.exponent = fun _ _ _ ↦ 0)
    (he₃ : Λ₃.argument.exponent = fun _ _ _ ↦ 0)
    (hδ : p.δ = ν.rate) (hs : 0 ≤ T.ς) (hM : C.M * T.ς ≤ p.B)
    (hk : 0 ≤ T.KE) (hdata : ∀ j, T.δ j ∈ Set.Icc (0 : ℝ) T.δmax)
    (herr : T.KE * (P.depth * T.δmax + p.δ') ≤ p.q) (hK : 0 ≤ p.K)
    (hr : 0 ≤ p.remainder C P.toOperationParams n r) :
    h𝒳.MoveBoxBounds hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁.argument Λ₂.argument Λ₃.argument r T p 0 := by
  have hm : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have hb := (le_mul_of_one_le_left hs hm).trans hM
  subst 𝒳
  refine { rate := hδ, size := hs, nonneg := le_rfl, budget := by simpa using hs.trans hb
           decay := by simpa using hb
           block := hM, second := ?_, third := ?_, first := ?_, form := ?_, exponent := ?_
           stage := hk, data := hdata, distance := ?_, error := herr, remainder := hK
           late_form := ?_, late_row := ?_ }
  · constructor <;> simp [h₂, he₂, LocalisedSetting.exponentSource,
      unitNorm_zero, LocalisedSetting.unitHolder_zero]
  · constructor <;> simp [h₁, he₁, LocalisedSetting.exponentSource,
      unitNorm_zero, LocalisedSetting.unitHolder_zero]
  · simp [he₃, LocalisedSetting.exponentSource]
  · simp [h₂, unitNorm_zero, LocalisedSetting.unitHolder_zero]
  · simp [he₂, he₃, LocalisedSetting.exponentSource]
  · simp
  · intro y _
    unfold lateFormBound
    simpa [supOn, chainNbhd, siteNbhd_empty] using
      mul_nonneg (div_nonneg hK zero_le_two) hr
  · intro c
    unfold lateExponentBound
    split
    · simpa [supOn] using mul_nonneg (div_nonneg hK zero_le_two) hr
    · exact mul_nonneg (div_nonneg hK zero_le_two) hr

namespace ExteriorMoveData

variable (A : ExteriorMoveData h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p K Q X D O B J)

/-- The gauge field of the third pair on the domain of the test. -/
def support : SupportField G X := fun b ↦ ⟨A.data.gaugeField b.1.1 b.1.2, A.real _ _⟩

private theorem crude (h𝔑 : ∀ y ∈ (𝔖₃).Y, 𝔑 y ≤ A.ϑ₆)
    : ∀ y, S₁ y ≤ K * 𝔑 y :=
  (chain_flowSources_refined A.chain A.rows A.one A.mult A.modulus
    (A.holder.symm ▸ Q.βd_pos) (A.holder.symm ▸ Q.βd_lt_one.le)
    A.log₂ A.log₁ h𝔑 A.link).1

/-- Nonnegativity on the whole domain, including the collar. -/
theorem excess_nonneg (h𝔑 : ∀ y ∈ (𝔖₃).Y, 𝔑 y ≤ A.ϑ₆)
    {x : Site C.size} (hx : x ∈ X) : 0 ≤ 𝔢 x := by
  have h := A.rows.near A.chain.rate_nonneg A.chain.enlarge₁_subset₃ A.one (A.crude h𝔑)
    (A.domain hx) (A.domain hx) (by simp [d1_self])
  exact nonneg_of_mul_nonneg_right (LocalisedSetting.linkSource_nonneg.trans h.1)
    (mul_pos (lt_max_of_lt_right (Real.exp_pos _)) (zero_lt_one.trans_le A.one))

/-- The actual increment and the minimum of all three excesses in the
hypotheses of `prop:membership-chain`. The region inside the hole is empty. -/
def toChainEstimates (h𝔑 : ∀ y ∈ (𝔖₃).Y, 𝔑 y ≤ A.ϑ₆)
    : ChainEstimates Q X D O B ∅ X J where
  R := A.data.config
  J := current (C.spacing 0) Q.setting.hG A.data.config
  V := A.data.gaugeField
  A := A.data.form
  F := A.F
  real := A.real
  rep := A.rep
  complex := A.complex
  entry := A.entry
  h := P.oldOrder n
  old := ℓ.toDomainSeq.toDomSeq.sc
  C₂₉ := A.C₂₉
  C₃₂ := A.C₃₂
  e := 𝔢
  eh := A.eh
  ew := 0
  U := V₁
  arg := Λ₃.argument.before
  field := A.field
  base := A.base
  «W₁» := W₁
  δ := Δ
  inc := inc₁
  v := A.v
  delta x hx := by
    have hX := A.outer (A.exterior hx)
    exact (chain_excess_refined A.chain A.rows A.one (A.crude h𝔑) h𝔑 A.small
      (A.domain hX)).2.1.trans (mul_le_mul_of_nonneg_right A.coeff (A.excess_nonneg h𝔑 hX))
  deviation x hx μ κ hne hc := by
    have hX := A.outer (A.exterior hx)
    have he := (chain_excess_refined A.chain A.rows A.one (A.crude h𝔑) h𝔑 A.small
      (A.domain hX)).2.2 x μ κ hne (hc.trans (A.outer.trans A.domain)) (by simp [plaqCorners])
    exact (hs_le_opNorm (NeZero.pos N) _).trans (he.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right A.coeff (A.excess_nonneg h𝔑 hX))
        (sq_nonneg _)))
  increment x hx := by
    have hX := A.outer (A.exterior hx)
    have hi := (chain_entry_refined A.carrier A.chain A.rows A.one (A.crude h𝔑) A.modulus
      (A.holder.symm ▸ Q.βd_pos) (A.holder.symm ▸ Q.βd_lt_one.le)
      h𝔑 A.small_entry).2 x (A.domain hX)
    rw [← A.holder]
    exact (hi.mono (A.outer.trans A.domain) subset_rfl).mono_const
      (mul_le_mul_of_nonneg_right A.coeff_entry (A.excess_nonneg h𝔑 hX))
  outer_real := A.outer_real
  outer_pair := A.outer_pair
  outer_field := A.outer_field
  outer_K := A.outer_K
  outer_ψ := A.outer_ψ
  outer_p := A.outer_p
  boxField := A.data.gaugeForm
  box_real := A.box_real
  box_eq := A.box_eq
  box_bound := A.box_bound
  box_form := A.box_form
  box_plaq := A.box_plaq
  box_pair := A.box_pair
  forms := A.forms
  box_size := A.box_size
  last := 1
  w := 1
  inside _ hb := (notMem_empty _ (mem_bondsIn.1 hb).1).elim
  inner_plaq _ hx := (notMem_empty _ hx).elim
  inner_bound _ hx := (notMem_empty _ hx).elim
  modulus _ hx := (notMem_empty _ hx).elim
  current_eq _ _ := rfl
  remainder _ hb := (notMem_empty _
    (mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ hb)).1).elim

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

/-- The exterior layer and weighted excess of `prop:membership-chain`(a)
at every site of `X_i`, even in the box collar. -/
theorem exterior_layer (h : moves) (H : boxes) (hv : ν₁ ≤ 6)
    (hp : p.IsSmall C P.toOperationParams n ρ.ρ₀ ν₁)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    {i : ℕ} {x : Site C.size} (hi : i ≤ j) (hx : x ∈ layerOf Ω j X i)
    (hΩ : Ω i ⊆ ℓ.Ω i)
    (hfar : BoxDistanceGE ℓ P.toOperationParams 𝒳 x (8 * (C.M : ℝ) * C.R n - 2) →
      ∀ y ∈ (𝔖₁).Y, d1 y x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x →
      inner y * ρ.ρ₀ n ≤ (p.farBox C n + 4 * (C.L : ℝ) ^ 4 * p.C₃₁ * p.q) *
        (Dₙ).layerProfile n ρ.ρ₀ y) :
    ∃ m ≤ n, x ∈ layerOf (Dₙ).Ω n (𝔖₁).Y m ∧ i ≤ ℓ.toDomainSeq.toDomSeq.sc x ∧
      ℓ.toDomainSeq.toDomSeq.sc x ≤ m ∧ C.spacing i / ℓ.toDomainSeq.spacingAt x * 𝔢 x ≤
        ν₁ * chainWeight n m i * ρ.ρ₀ i := by
  have hy := A.domain (layerOf_subset Ω j X i hx)
  have hs := H.hasExcessSourcesAt h hv hp hY hy hfar
  obtain ⟨hm, hxm⟩ := (Dₙ).mem_layerOf_sc (n := n) hy
    (by rw [chainNewSeq_Ω_succ]; exact notMem_empty _)
  exact ⟨_, hm, hxm, ℓ.le_sc_iff.2 (hΩ (mem_inter.1 (layerOf_subset_inter Ω X hi hx)).2),
    ((Dₙ).toDomSeq.mem_iff x _).1 ((chainOldΩ_subset_chainNewΩ _)
      (h𝒳.Ω_subset_chainOldΩ _ (ℓ.le_sc_iff.1 le_rfl))),
    (h.excess_hypothesis hp hs hi hx hΩ (mem_sdiff.1 hy).2).1⟩

local notation "W₂" => chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "width" => chainWidth C n (ROperationParams.toOperationParams P)
local notation "rad" => Mc * Scales.L (CubeSystem.toScales C) ^ mᵢ

omit [NeZero N] [CompactSpace G.carrier] in
include h𝒳 hL in
/-- A two-unit neighbourhood at any layer above the old order misses the
nine-unit collar. This is the separation in the proof of
`prop:membership-chain`, with the two extra lattice steps used for cells. -/
theorem le_oldOrder_of_near {i : ℕ} {x z : Site C.size}
    (hi : i ≤ j) (hx : x ∈ layerOf Ω j X i) (hΩ : Ω i ⊆ ℓ.Ω i)
    (hd : dinf z x ≤ 2 * C.L ^ i + 2)
    (hz : z ∈ siteNbhd W₂ (9 * rad)) : i ≤ mᵢ := by
  by_contra! hl
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
  have hd' := h𝒳.distGE_chainNbhd_chainOldΩ_of_lt hL hl w hw x
    (h𝒳.Ω_subset_chainOldΩ _ (hΩ (mem_inter.1 (layerOf_subset_inter Ω X hi hx)).2))
  rw [Nat.add_sub_cancel] at hd'
  have hmc : 1 ≤ Mc := pow_pos C.L_pos _
  have hr : rad ≤ Mc * C.L ^ (k + 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hl.le)
  have hM : 28 * (Mc * C.L ^ (k + 1)) ≤ C.M * C.L ^ k := by
    calc
      _ ≤ C.L * (Mc * C.L ^ (k + 1)) := Nat.mul_le_mul_right _ hL
      _ = C.L ^ (𝔫.toBoundaryParams.eMc + 2) * C.L ^ k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right C.L_pos 𝔫.toBoundaryParams.eMc_add_two_le)
  have := Nat.le_mul_of_pos_left (C.L ^ (k + 1)) hmc
  have := pow_pos C.L_pos (k + 1)
  have ht := dinf_triangle w z x
  rw [dinf_comm w z] at ht
  omega

private theorem delta_small (h𝔑 : ∀ y ∈ (𝔖₃).Y, 𝔑 y ≤ A.ϑ₆)
    (hd : A.C₂₉ * A.ϑ₆ ≤ 1 / 32) {x : Site C.size} (hx : x ∈ D)
    {i : ℕ} (hi : i ≤ ℓ.toDomainSeq.toDomSeq.sc x) :
    unitNorm V₁ Δ (C.spacing i) x ≤ 1 / 32 := by
  have hY : (𝔖₁).Y ⊆ (𝔖₃).Y := (𝔖₁).Y_subset_X.trans A.chain.enlarge₁_subset₃
  have h₀ := (chainSource_nonneg x).trans (h𝔑 x (hY (A.domain (A.outer (A.exterior hx)))))
  have he : 𝔢 x ≤ A.ϑ₆ := (min_le_left ..).trans
    (nearChainSource_le h₀ (fun y hy ↦ h𝔑 y (hY hy)) x)
  have hk : 0 ≤ K₁ := mul_nonneg (le_max_of_le_right (Real.exp_nonneg _)) (zero_le_one.trans A.one)
  have := A.chain.flowConst_nonneg
  have hc : 0 ≤ A.C₂₉ := le_trans (by positivity) A.coeff
  have hz := C.spacing_pos i
  have hl := ℓ.toDomainSeq.spacingAt_pos x
  exact (unitNorm_le_div_mul hz.le hl (C.spacing_monotone hi)).trans
    ((mul_le_of_le_one_left (unitNorm_nonneg hl.le)
      ((div_le_one hl).2 (C.spacing_monotone hi))).trans
        (((A.toChainEstimates h𝔑).delta x hx).trans ((mul_le_mul_of_nonneg_left he hc).trans hd)))

omit [CompactSpace G.carrier] in
private theorem empty_current :
    HasLayerCurrent Q Ω j ∅ (ρ.scaledBy Q.β j ρ.θ) 1 0 := by
  refine ⟨?_, fun i hi ↦ SecondEntryForms.IsOfSizeOn.zero _ _ _ _ _
    (ρ.nonnegUpTo_scaledBy Q.β_lt_one.le ρ.θ_pos.le i hi).2.1⟩
  have hz : (fun a : bondsIn (∅ : Finset (Site C.size)) ↦
      current (C.spacing 0) Q.setting.hG 1 a.1.1 a.1.2) = 0 :=
    funext fun a ↦ (notMem_empty _ (mem_bondsIn.1 a.2).1).elim
  rw [hz]
  exact SecondEntryForms.isFormOf_zero ..

/-- Core `prop:membership-moves`(i), explicit conditions for the third pair on
a domain disjoint from `𝒲₂`, including cubes meeting the outer collar. The
two uniform chart bounds and the box error are numerical inputs. The last
background and `eq:move-inside` are not required. -/
theorem membership_moves_outside (h : moves) (H : boxes) (hcap : ρ.ρ₀ n + 2 * p.B ≤ A.ϑ₆)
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
      ((ρ.scaledBounds Q.β n).form m) A.field)
    (hsa : ∀ m ≤ n, A.base.IsOfSizeOn V₁ (𝔖₁).Y (layerOf (Dₙ).Ω n (𝔖₁).Y m) m Q.βd
      ((ρ.scaledBounds Q.β n).size m))
    (hg : HasLayerGauges C G Q.Br Ω j X (fun i ↦ ρ.θ * ρ.ρ₀ i) V₁)
    (hd : A.C₂₉ * A.ϑ₆ ≤ 1 / 32)
    (ha : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i, x ∈ D → unitNorm V₁ A.field (C.spacing i) x ≤ 1 / 512)
    (hout : X \ siteNbhd W₂ (8 * rad) ⊆ O)
    (hdist : X \ siteNbhd W₂ ((8 * Mc + 1) * C.L ^ mᵢ) ⊆ D)
    (hnear : B = X ∩ siteNbhd W₂ (9 * rad))
    (hstrip : X ∩ siteNbhd W₂ (width / 4) ⊆ J)
    (hbound : B.Nonempty → C.L ≤ R₊ ∧ 0 ≤ A.eh ∧ A.eh ≤ ν₁ * ρ.ρ₀ mᵢ ∧
      A.C₃₂ * A.eh ≤ 1 / 32) :
    ∃ F, IsLayerPairRep C G Q.βd Q.Br Ω j (ρ.chainBounds Q.β n j)
      (A.data.pair Q.setting.hG X) A.support A.data.form F := by
  have hv : ν₁ ≤ 6 := by
    have hL' : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
    have hk : 1 ≤ K₁ :=
      one_le_mul_of_one_le_of_one_le (le_max_of_le_left hL') A.one
    have hf : 1 ≤ A.Cfl + 1 := le_add_of_nonneg_left A.chain.flowConst_nonneg
    have hc : 1 ≤ A.C₂₉ := le_trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL'))
      (one_le_mul_of_one_le_of_one_le hf hk)) A.coeff
    exact (ρ.excessRoom_le_one Q.β_lt_one (le_max_of_le_left hc) hα).trans (by norm_num)
  have h𝔑 (y) (hy : y ∈ (𝔖₃).Y) : 𝔑 y ≤ A.ϑ₆ := by
    have := H.size
    exact (le_supOn (f := 𝔑) hy).trans ((le_add_of_nonneg_left
      (show 0 ≤ (C.M : ℝ) * T.ς by positivity)).trans
        ((H.reduced h hv hp.data hp.stages y).1.trans hcap))
  have hc : Mc ≤ C.M := Nat.pow_le_pow_right C.L_pos 𝔫.toBoundaryParams.eMc_le_eM
  have hc' : 2 ≤ C.M := le_trans (by omega : 2 ≤ C.L)
    (le_trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _) hc)
  have hr : 1 ≤ R₊ := pow_pos C.L_pos _
  have h32 : (32 : ℝ) ≤ C.L * (C.M : ℝ) * R₊ := by
    exact_mod_cast (show 32 ≤ C.L * C.M * R₊ from
      (show 32 ≤ C.L * C.M by nlinarith).trans (Nat.le_mul_of_pos_right _ hr))
  have hw : 10 * rad ≤ width / 4 := by
    have := le_trans (Nat.mul_le_mul_right (rad) (Nat.pow_le_pow_left hL 3))
      (pow_three_mul_le_chainWidth (P := P.toOperationParams) (n := n)
        𝔫.toBoundaryParams.eMc_add_two_le)
    omega
  have hm : 4 * C.L ^ mᵢ ≤ rad :=
    Nat.mul_le_mul_right _ ((by omega : 4 ≤ C.L).trans
      (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _))
  have hh := A.chain.one_le_oldOrder
  have hpos := pow_pos C.L_pos mᵢ
  have hmem {z} (hz : z ∈ X \ O) : z ∈ siteNbhd W₂ (8 * rad) :=
    by_contra fun hn ↦ (mem_sdiff.1 hz).2 (hout (mem_sdiff.2 ⟨(mem_sdiff.1 hz).1, hn⟩))
  have hB : X \ O ⊆ B := by
    rw [hnear]
    exact fun _ hz ↦ mem_inter.2 ⟨(mem_sdiff.1 hz).1,
      siteNbhd_mono subset_rfl (by omega) (hmem hz)⟩
  have hJ : B ⊆ J := by
    rw [hnear]
    exact fun _ hz ↦ hstrip (mem_inter.2 ⟨(mem_inter.1 hz).1,
      siteNbhd_mono subset_rfl (by omega) (mem_inter.1 hz).2⟩)
  have hcollar (x) (hx : x ∈ X \ O) (y) (hy : y ∈ X)
      (hc : 4 * (8 * Mc * C.L ^ mᵢ + d1 x y) ≤ C.L * C.M * R₊ * C.L ^ mᵢ) : y ∈ J := by
    obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 (hmem hx)
    have he : C.L * C.M * R₊ * C.L ^ mᵢ = width := by unfold chainWidth; ring
    rw [he, mul_assoc 8] at hc
    refine hstrip (mem_inter.2 ⟨hy, mem_siteNbhd.2 ⟨w, hw, (dinf_triangle y x w).trans ?_⟩⟩)
    rw [dinf_comm y x]
    have := dinf_le_d1 x y
    omega
  have hbox (i) (hi : i ≤ j) (x) (hx : x ∈ layerOf Ω j X i) (hxB : x ∈ B) :
      i ≤ mᵢ ∧ ∀ μ, x + unit _ μ ∈ X → x + unit _ μ ∈ J := by
    rw [hnear] at hxB
    have hn := (mem_inter.1 hxB).2
    refine ⟨le_oldOrder_of_near (h𝒳 := h𝒳) (hL := hL) hi hx
      (hΩ _ hi) (z := x) (by simp) hn, fun μ hx' ↦ ?_⟩
    obtain ⟨w, hw', hxw⟩ := mem_siteNbhd.1 hn
    refine hstrip (mem_inter.2 ⟨hx', mem_siteNbhd.2 ⟨w, hw', ?_⟩⟩)
    exact (dinf_triangle _ x _).trans ((Nat.add_le_add (dinf_add_unit x μ) hxw).trans (by omega))
  have hcover (i) (hi : i ≤ j) (x) (hx : x ∈ layerOf Ω j X i) (hn : x ∉ B) :
      x ∈ D ∧ ∀ z ∈ X, dinf z x ≤ 2 * C.L ^ i + 2 → z ∈ O := by
    have hxX := layerOf_subset Ω j X i hx
    have hf : x ∉ siteNbhd W₂ (9 * rad) := fun h ↦ hn (hnear.symm ▸ mem_inter.2 ⟨hxX, h⟩)
    refine ⟨hdist (mem_sdiff.2 ⟨hxX, fun h ↦ hf (siteNbhd_mono subset_rfl ?_ h)⟩),
      fun z hz hd' ↦ hout (mem_sdiff.2 ⟨hz, fun h ↦ ?_⟩)⟩
    · rw [add_mul, one_mul, mul_assoc]
      omega
    · have hi' := le_oldOrder_of_near (h𝒳 := h𝒳) (𝔫 := 𝔫) (hL := hL) hi hx (hΩ _ hi)
        hd' (siteNbhd_mono subset_rfl (by omega) h)
      obtain ⟨w, hw', hzw⟩ := mem_siteNbhd.1 h
      refine hf (mem_siteNbhd.2 ⟨w, hw', (dinf_triangle x z w).trans ?_⟩)
      rw [dinf_comm x z]
      have := Nat.pow_le_pow_right C.L_pos hi'
      omega
  let a : ℝ := ↑(C.L ^ mᵢ)
  let σ := C.L * (C.M : ℝ) * R₊ * a
  refine ⟨_, (A.toChainEstimates h𝔑).membership_chain (j := j) (θb := ρ.θ) (σ := σ)
    (d := fun _ ↦ 0) (H := 0) A.carrier hj ℓ.ord_le hL hc hβ hα hρ hg₀ hg₁
    (A.outer.trans A.domain) (empty_subset _) ((U₁).extend 1).isGField_toConfig
    hpu hpa hfa hsa ?_ hB hcollar ?_ ?_ ?_ ρ.θ_pos.le le_rfl
    (fun he ↦ (not_nonempty_empty he).elim) ?_ ?_ empty_current
    (fun _ _ _ _ hx ↦ (notMem_empty _ hx).elim) (a := a) rfl rfl
    (mul_le_mul_of_nonneg_right h32 (Nat.cast_nonneg _)) ?_ ?_
    (fun _ _ hx ↦ (lt_irrefl _ hx).elim) (fun _ hx _ ↦ hx) ?_⟩
  · intro i hi x hx hxD
    obtain ⟨m, hm, hx', hil, hlm, he⟩ :=
      A.exterior_layer h H hv hp hY hi hx (hΩ i hi) (hfar x hxD)
    exact ⟨ha i hi x hx hxD, A.delta_small h𝔑 hd hxD hil,
      A.excess_nonneg h𝔑 (layerOf_subset Ω j X i hx), m, hm, hx', hil, hlm, he⟩
  · intro x hx μ
    exact (mul_norm_le_unitNorm (C.spacing_pos _).le μ).trans
      ((A.box_bound x (hJ hx)).trans (hbound ⟨x, hx⟩).2.2.2)
  · intro i hi x hx hxB
    obtain ⟨hr', h₀, he, _⟩ := hbound ⟨x, hxB⟩
    have hil := (hbox i hi x hx hxB).1
    refine ⟨hr', hil, h₀, fun m hm _ ↦ ?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left he
      (div_nonneg (C.spacing_pos _).le (C.spacing_pos mᵢ).le)) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (hp.spacing_mul_old_le (hm.trans hil) le_rfl (P.oldOrder_le n)) hp.room
  · intro m U hU
    by_cases hO : ∀ z ∈ U.sites, ofs 0 z ∈ X → ofs 0 z ∈ O
    · refine Or.inl ⟨hO, ?_⟩
      rcases hU with ⟨hm, hU⟩ | ⟨rfl, hs, ht⟩
      · exact hg.box_class m hm U hU
      · exact hg.box_top U hs ht
    · push Not at hO
      obtain ⟨z, hz, hx, hn⟩ := hO
      exact .inr (.inr ⟨z, hz, hx, mem_sdiff.2 ⟨hx, hn⟩⟩)
  · exact fun _ _ _ _ _ _ hc _ ↦ (notMem_empty _ (plaqCorners_subset_iff.1 hc).1).elim
  · exact HasLayerGauges.one Q.Br_nonneg
      (fun i hi ↦ (ρ.nonnegUpTo_scaledBy Q.β_lt_one.le ρ.θ_pos.le i hi).2.2.1)
  · intro _
    unfold a
    exact_mod_cast (show 2 ≤ C.L ^ mᵢ from
      (show 2 ≤ C.L by omega).trans (Nat.le_self_pow (by omega) _))
  · intro x _ y _
    simp
  · intro i hi x hx
    by_cases hb : x ∈ B
    · exact .inl ⟨hb, hJ hb, (hbox i hi x hx hb).2⟩
    · obtain ⟨hD, ho⟩ := hcover i hi x hx hb
      exact .inr (.inl ⟨hD, fun z hz hd ↦ ⟨ho z hz hd, rfl⟩⟩)

/-- Core `prop:membership-moves`(i), the formation clause. Given the class
of the operation on `Y₁` and the order restriction on the argument, the
explicit conditions just proved suffice for the constructor of kind (ii). -/
theorem kind_chain {𝒟 : ℕ → Set (Finset (Site C.size))} {𝓚 : ConstructionClasses C G}
    {o : ℕ∞} {κ : ConstructionKind} {Y : Finset (Site C.size)}
    {q : PairOn N Y} {U : SupportField G Y} {A₀ : Form1 N C.size}
    {F : SecondEntryForms N C.size}
    (he : IsLayerPairRep C G Q.βd Q.Br Ω j (ρ.chainBounds Q.β n j)
      (A.data.pair Q.setting.hG X) A.support A.data.form F)
    (hj : j ≤ n) (hΩ : ∀ i ≤ j, Ω i ⊆ ℓ.Ω i) (hX : X ∈ 𝒟 j)
    (h₀ : IsConstructionPair Q 𝒟 ρ 𝓚 o κ (Dₙ).Ω n Y q U A₀)
    (hs : HasScaledConditions Q (Dₙ).Ω ρ κ n q U A₀) (ho : (n : ℕ∞) < o)
    (hc : (A.data.pair Q.setting.hG ((πₙ).unionSites Y₁),
      (fun b ↦ ⟨A.data.gaugeField b.1.1 b.1.2, A.real _ _⟩)) ∈
        𝓚.chain (Dₙ).Ω n Y q U A₀ ((πₙ).unionSites Y₁)) :
    IsConstructionPair Q 𝒟 ρ 𝓚 n .chain Ω j X (A.data.pair Q.setting.hG X)
      A.support 0 := by
  have hXY : X ⊆ (πₙ).unionSites Y₁ := A.domain.trans sdiff_subset
  have hU : SupportField.restrict X (SupportField.extend 1 (fun b ↦ ⟨A.data.gaugeField b.1.1 b.1.2,
      A.real _ _⟩ : SupportField G ((πₙ).unionSites Y₁))) = A.support :=
    funext fun b ↦ SupportField.extend_of_mem _ _ (bondsIn_mono hXY b.2)
  rw [← hU]
  refine .chain h₀ hs ho hc hXY ⟨hj, fun i hi ↦ (hΩ i hi).trans
    ((h𝒳.Ω_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ i)), hX, ?_⟩
  rw [hU]
  refine ⟨A.data.form, F, ?_⟩
  unfold EvaluationRadii.chainBounds at he
  split at he
  · exact he.plusBounds_of_scaledBounds Q.β_pos.le Q.β_lt_one.le Q.Br_nonneg
  · exact he

end ExteriorMoveData

end Label.AreSmallOld

end CoreLean.WilsonLoop
