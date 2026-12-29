module

public import CoreLean.WilsonLoop.Core.ChainSourceBoundsGlobal

/-!
# The third source with the first two links kept local

In `prop:chain-excess` the stage box part goes into the early source.
The unscaled late source retains the actual two boundary terms and the
bounds of `prop:third-configuration`(i),(ii) without the box parts.
All four are envelopes with the same first-link distance.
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
local notation "J₁" => LinkObjects.argument Λ₁
local notation "outer" => scaleForm (fun z ↦ (LinkObjects.cutoff Λ₁ z : ℂ)) (LinkArgument.outer J₁)
local notation "S₁" => LocalisedSetting.linkSource 𝔖₁ (FlowNumbers.rate ν) (FlowNumbers.βd ν)
  V₁ (LinkObjects.move Λ₁) (LinkObjects.exponent Λ₁)
local notation "𝕊" => refinedSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) J₁
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) T p
local notation "𝔑₂" => earlyChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) J₁
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "𝔅" => stageBoxSource h𝒳 hL 𝔫 ν Y₁ Y₃ T
local notation "𝔏" => lateChainSource h𝒳 hL 𝔫 ν Y₁ Y₃ Z (LinkObjects.cutoff Λ₁) J₁ T p
local notation "𝔇₀" => stageSourceAt h𝒳 hL 𝔫 ν Y₁ T p
local notation "𝔇" => DomainSeq.decaySup (LocalisedSetting.D' 𝔖₃) (FlowNumbers.rate ν / 2)
  (fun _ ↦ True) id 𝔇₀
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "rad" => Scales.L (CubeSystem.toScales C) ^
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)) *
  Scales.L (CubeSystem.toScales C) ^
    OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "Row" => (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i))

variable {a K r ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}

local notation "stages" => StageSourceData (P := P) 𝒳 ν Y₁ T p
local notation "lateA" => lateFormBound h𝒳 hL 𝔫 ν Y₁ T p
local notation "lateE" => lateExponentBound h𝒳 hL 𝔫 ν Y₁ T p
local notation "Q" => chainGlobalSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) J₁
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) (ChainStageData.ς T)
local notation "globalTerm" => fun y ↦ qₗ y * Q + (MoveExcessParams.ω p + 𝔇 y)
local notation "localTerm" => fun y ↦ qₗ y * (𝔑₂ y + 𝔅 y) + 𝔏 y
local notation "coef" => a + 5 * MoveExcessParams.C₃₁ p * a
local notation "rows" => ThirdSourceSplit h𝒳 hL 𝔫 ν Y₁ Y₃ Z Λ₁ T p a
local notation "inputs" => ThirdGlobalInputs h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p a

variable (h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ a) in
/-- The unsummed field estimate from the last paragraph of `prop:chain-excess`,
at all sites read by the third link, including sites just inside the hole.
Here `𝔑₂` uses the original units of the first two links. -/
def HasLocalSecondField : Prop :=
  ∀ y ∈ (𝔖₁).plusSites, M₁ (J₁).fluctuation y ≤ a * (qₗ y * 𝔑₂ y)

variable (h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p a) in
/-- What the last paragraph of the proof of `prop:chain-excess` uses of the field of the
second link: its size at the sites read by the third link is within the local
sources of `eq:chain-excess`, all of which may enter, and within the global one. -/
structure HasSecondFieldBound : Prop where
  local_bound : ∀ y ∈ (𝔖₁).plusSites, M₁ (J₁).fluctuation y ≤ a * (localTerm) y
  global : ∀ y ∈ (𝔖₁).plusSites, M₁ (J₁).fluctuation y ≤ a * (qₗ y * Q)

local notation "previous" => HasSecondFieldBound h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p a

namespace StageSourceData

variable (D : StageSourceData (P := P) 𝒳 ν Y₁ T p)
include D

/-- The four individual contributions are bounded by `𝔑'''` at their
respective sites, including the initial ends of all active rows
(`prop:chain-excess`, `eq:chain-sources`). -/
theorem late_terms_le (y : Site C.size) :
    0 ≤ 𝔏 y ∧
    (y ∈ (𝔖₁).plusSites → M₁ outer y ≤ 𝔏 y ∧ lateA y ≤ 𝔏 y) ∧
    (y ∈ (𝔖₁).boundarySites n ((πₙ).unionSites Y₁) →
      unitNorm V₁ (J₁).outer ((𝔖₁).D.spacingAt y) y ≤ 𝔏 y) ∧
    ∀ c : Row, (C.cells c.1 c.1.is_le).centre c.2.2 = y → lateE c ≤ 𝔏 y := by
  obtain ⟨hu, hv⟩ := D.late_nonneg (h𝒳 := h𝒳) (𝔫 := 𝔫) (hL := hL)
  have h₁ : 0 ≤ (𝔖₁).fieldSource (𝔖₃).D' ν.rate ν.βd V₁ outer y :=
    LocalisedSetting.fieldSource_nonneg
  have h₂ : 0 ≤ (𝔖₃).D'.decaySup (ν.rate / 2) (fun _ ↦ True) id
      ((𝔖₁).boundarySource n ((πₙ).unionSites Y₁) V₁ (J₁).outer) y :=
    DomainSeq.decaySup_nonneg LocalisedSetting.boundarySource_nonneg
  have h₃ : 0 ≤ (𝔖₃).D'.decaySup (ν.rate / 2) (· ∈ (𝔖₁).plusSites) id lateA y :=
    DomainSeq.decaySup_nonneg hu
  have h₄ : 0 ≤ (𝔖₃).D'.decaySup (ν.rate / 2) (fun _ ↦ True)
      (fun c : Row ↦ (C.cells c.1 c.1.is_le).centre c.2.2) lateE y :=
    DomainSeq.decaySup_nonneg hv
  unfold lateChainSource thirdChainSource
  refine ⟨by positivity, fun hy ↦ ⟨?_, ?_⟩, fun hy ↦ ?_, fun c hc ↦ ?_⟩
  · exact le_trans ((𝔖₁).add_unitHolder_le_fieldSource (D₁ := (𝔖₃).D') (δ := ν.rate) hy)
      (by linarith only [h₂, h₃, h₄])
  · refine le_trans ?_ (le_trans (le_add_of_nonneg_left (add_nonneg h₁ h₂))
      (le_add_of_nonneg_right h₄))
    exact DomainSeq.le_decaySup_self (p := id) (i := y) hy
  · rw [LocalisedSetting.unitNorm_eq_boundarySource hy]
    refine le_trans ?_ ((le_add_of_nonneg_left h₁).trans
      ((le_add_of_nonneg_right h₃).trans (le_add_of_nonneg_right h₄)))
    exact DomainSeq.le_decaySup_self (p := id) (i := y) trivial
  · refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (add_nonneg h₁ h₂) h₃))
    subst y
    exact DomainSeq.le_decaySup_self (i := c) trivial

/-- The unscaled late terms obey the triangle inequality for envelopes
in the first distance (`prop:chain-excess`). -/
theorem exp_mul_lateChainSource_le (x y : Site C.size) :
    Real.exp (-(ν.rate / 2) * (𝔖₃).D'.siteDist x y) * 𝔏 y ≤ 𝔏 x := by
  have hδ := div_nonneg D.rate zero_le_two
  obtain ⟨ha, he⟩ := D.late_nonneg (h𝒳 := h𝒳) (𝔫 := 𝔫) (hL := hL)
  unfold lateChainSource thirdChainSource LocalisedSetting.fieldSource
  rw [mul_add, mul_add, mul_add]
  exact add_le_add (add_le_add (add_le_add
    (DomainSeq.exp_mul_decaySup_le hδ LocalisedSetting.unitNorm_add_unitHolder_nonneg x y)
    (DomainSeq.exp_mul_decaySup_le hδ LocalisedSetting.boundarySource_nonneg x y))
    (DomainSeq.exp_mul_decaySup_le hδ ha x y)) (DomainSeq.exp_mul_decaySup_le hδ he x y)

end StageSourceData

/-- The estimate by the early source alone is sufficient (Core `prop:chain-excess`). -/
theorem HasLocalSecondField.bound (I : HasLocalSecondField h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ a)
    (D : stages) (ha : 0 ≤ a)
    (h₁₃ : (πₙ).enlargeSites 1 ((πₙ).unionSites Y₁) ⊆ (πₙ).unionSites Y₃) : previous where
  local_bound y hy := (I y hy).trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (stageBoxSource_mem D.rate D.size y).1)
      (chainUnitRatio_mem y).1.le).trans (le_add_of_nonneg_right (D.late_terms_le y).1)) ha)
  global y hy := (I y hy).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((chainSource_split y).1.trans ((le_supOn (h₁₃ (mem_inter.1 hy).1)).trans
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) D.size))))
      (chainUnitRatio_mem y).1.le) ha)

variable [NeZero N] [CompactSpace G.carrier] {hr : G.IsLogRadius r} {hG : G.LieInput}

local notation "links" => AreChainLinks h𝒳 hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
  Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃
local notation "factor" => (6210 + linkSourceConst Cl 1) *
  ((coef) * Scales.L (CubeSystem.toScales C))

/-- The second pointwise estimate of `HasRefinedLinkSources`, before either
of the two-unit suprema, on all of `Y₁ ∖ 𝒲₂` (Core `prop:chain-excess`). -/
theorem ThirdSourceSplit.local_bound (B : rows) (D : stages) (I : previous) (H : links)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hδ : 4 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ C.eM))
    (hlog : (𝔖₁).IsLogMove Λ₁.cutoff J₁ Λ₁.move) (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1)
    (ha : 1 ≤ a) (hK : factor ≤ K)
    (hs : ∀ y ∈ (𝔖₁).plusSites,
      M₁ outer y + M₁ (J₁).inner y + M₁ (J₁).fluctuation y ≤ 1 / 10240)
    {x} (hx : x ∈ (𝔖₁).Y) : S₁ x ≤ K * (localTerm) x := by
  have ha₀ := zero_le_one.trans ha
  have hc := D.coeff
  have hcoef : a ≤ coef := le_add_of_nonneg_right (by positivity)
  have hterm := D.late_terms_le (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫)
    (Y₃ := Y₃) (Z := Z) (Λ₁ := Λ₁)
  have hB (y) : 0 ≤ 𝔅 y := (stageBoxSource_mem D.rate D.size y).1
  have hn (y) : 0 ≤ 𝔑₂ y := chainSource_nonneg y
  have hq (y) := (chainUnitRatio_mem (h𝒳 := h𝒳) (hL := hL) y).1.le
  have h₀ (y) : 0 ≤ (localTerm) y := add_nonneg
    (mul_nonneg (hq y) (add_nonneg (hn y) (hB y))) (hterm y).1
  have h₁ (y) : 𝔏 y + a * (qₗ y * 𝔅 y) ≤ (coef) * (localTerm) y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcoef (h₀ y))
    rw [mul_add a (_ * _), add_comm, mul_add (qₗ y)]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg (hq y) (hn y))) ha₀)
        (le_mul_of_one_le_left (hterm y).1 ha)
  have h₂ (y) := (le_add_of_nonneg_right (mul_nonneg ha₀
    (mul_nonneg (hq y) (hB y)))).trans (h₁ y)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hK (h₀ x))
  refine thirdLinkSource_le_of_pointwise H hY hδ hlog hβ
    (F := fun y ↦ 𝔑₂ y + 𝔅 y) (R := 𝔏) (fun y ↦ add_nonneg (hn y) (hB y))
    (fun y ↦ (hterm y).1) (fun y z ↦ ?_) D.exp_mul_lateChainSource_le
    (ha₀.trans hcoef) ?_ hx
  · rw [mul_add]
    exact add_le_add (exp_mul_chainSource_le D.rate y z)
      (DomainSeq.exp_mul_decaySup_le (div_nonneg D.rate zero_le_two)
        (fun _ ↦ supOn_nonneg fun _ ↦ supOn_nonneg fun _ ↦
          mul_nonneg (Real.exp_nonneg _) D.size) y z)
  refine ⟨fun y ↦ (hterm y).1.trans (h₂ y), hs, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun y hy ↦ ((hterm y).2.1 hy).1.trans (h₂ y)
  · exact fun y hy ↦ (B.form y hy).trans
      ((add_le_add_left ((hterm y).2.1 hy).2 _).trans (h₁ y))
  · intro y hy
    exact (I.local_bound y hy).trans (mul_le_mul_of_nonneg_right hcoef (h₀ y))
  · exact fun y hy ↦ ((hterm y).2.2.1 hy).trans (h₂ y)
  · intro i hi b hb hbY
    rw [LocalisedSetting.norm_eq_exponentSource hb hbY]
    exact (B.row _).trans ((add_le_add_left ((hterm _).2.2.2 _ rfl) _).trans (h₁ _))

/-- Assemble both comparisons for the existing refined field, plaquette,
entry and flow estimates of `prop:chain-excess`. -/
theorem ThirdSourceSplit.hasRefinedLinkSources (B : rows) (D : stages) (I : inputs)
    (J : previous) (H : links)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hδ : 4 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ C.eM))
    (hlog : (𝔖₁).IsLogMove Λ₁.cutoff J₁ Λ₁.move) (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1)
    (ha : 1 ≤ a) (hK : factor ≤ K)
    (hs : ∀ y ∈ (𝔖₁).plusSites,
      M₁ outer y + M₁ (J₁).inner y + M₁ (J₁).fluctuation y ≤ 1 / 10240)
    (he : Real.exp (8 * C.L * ν.rate) ≤ a) :
    h𝒳.HasRefinedLinkSources hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p K where
  size := D.size
  tail := D.tail
  stage := D.stage_nonneg
  rest y _ := (D.late_terms_le y).1
  global _ hy _ := B.global D I H hY hδ hlog hβ ha hK hs he hy
  local_bound _ hy _ := B.local_bound D J H hY hδ hlog hβ ha hK hs hy

end CoreLean.WilsonLoop.Label.AreSmallOld
