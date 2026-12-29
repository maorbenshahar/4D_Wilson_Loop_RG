module

public import CoreLean.WilsonLoop.Core.ThirdConfigPairsInside
public import CoreLean.WilsonLoop.Core.WilsonCentreNewBackground

/-!
# The third maps and half data of a term

The map and gauges of `prop:third-configuration` are chosen on the base before
applying `lem:third-exists` at the evaluation pairs. Read the half data of
`prop:third-inside` from the box test at the term before enlarging the bound
in `prop:chain-regular`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.RChoice.IsChainRegularTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝔫 : StageNumbers C G}
  {hL : 28 ≤ C.L} {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
  {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers} {ε₁ α₀ a : ℝ}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ ϑ εp εb α : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
  {V W₀ : Data G C.toScales} {v : Site C.size → G.carrier}
  {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)}

/-- The data on each half box pass both tests of `def:box-fluctuation`(v).
The estimate at `a_⋆` uses the nonzero gauge product itself. -/
theorem isBoxHalfRegular
    (H : IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd ε₁ α₀ Θ v W₀)
    (hε : 𝔫.ε (P.oldOrder n) ≠ ⊤) (ha : P.aStar ≤ 𝔫.cubeTest.a₁v)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) :
    ℓ.IsBoxHalfRegular P X 𝔫 (V.gauge v) := by
  have HB := H.isInGaugeOfBoxes.isBoxAt X hX
  exact (isBoxHalfRegular_iff_of_aStar_le ha).2
    (IsSmallOld.isRegularData_boxHalfData_stageData_iff.1
      ((hρ X hX).isRegularData_boxHalfData_stageData hL hε HB.isBoxPairCentreAt HB.isBoxGaugeAt
        (fun b hb ↦ (HB.outer_eq hb).trans ((H.field_eq_stageData hX hb).trans
          (H.stageData_gauge_eq hX hb).symm))
        (H.isGaugeOfBoxes.stageData_eq X hX _ fun b hb ↦ congrArg
          ((↑) : G.carrier → (Matrix (Fin N) (Fin N) ℂ)ˣ)
          ((HB.outer_eq hb).trans (H.field_eq_stageData hX hb)))
        (H.labelDataHyp_field hX).operationGaugeProduct_ne_zero))

end CoreLean.WilsonLoop.Label.RChoice.IsChainRegularTerm

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports
open AverageHolo SequenceIndex RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "hr₁" => CubeTestParams.hr
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hG₁" => CubeTestParams.hG
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "maps" 𝒬:arg => LocalisedSetting.AreLinkMaps 𝔖₁ n D₁ hr₁ hG₁ ν
  (ThirdExistsNumbers.flowSmall 𝒬) (ThirdExistsNumbers.linkFlowSmall 𝒬)
  (ThirdExistsNumbers.linkSmall 𝒬) (ThirdExistsNumbers.linkConst 𝒬)
  (ThirdExistsNumbers.flowConst 𝒬) (ThirdExistsNumbers.diffConst 𝒬)
  (ThirdExistsNumbers.holderConst 𝒬) U₁


variable (h𝒳 hL 𝔫 R ν Y₁ Y₂ Y₃ Z) in
/-- The common maps, cut-off and three gauges of `prop:third-configuration`(a),
with the flow base, second gauge estimate and `lem:third-exists` at every pair. -/
def HasThirdPairMaps
    (K : MinimiserConstants G 𝔫.cubeTest.r C.L) (Kd : BackgroundFieldNumbers)
    (𝒬 : ThirdExistsNumbers) (c₉ B₈ ε εs t tΛ : ℝ)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (Zr : MinimiserCentre G C.toScales) (U₀ : GField G C.size)
    (M₃ M₂ : LinkMaps N C.toScales G) (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (A₀ : Form1 N C.size) (θ : Site C.size → ℝ) (α₀ α₁ : ℕ → ℝ) {𝔼 : Type}
    [NormedAddCommGroup 𝔼] [NormedSpace ℂ 𝔼] (s sℝ : Set 𝔼) (F : 𝔼 → Form1 N C.size) (τ₀ : ℝ) :
    Prop :=
    IsReferenceField 𝔖₁ hG₁ t U₁ ∧
    ∃ (M : LinkMaps N C.toScales G)
      (γ₃ γ₂ γ₁ : 𝔼 → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      M.refConst = t ∧ (𝔖₁).IsBoundaryCutoff 𝔫.cubeTest.M₁ n D₁ M.cutoff ∧ (maps 𝒬) M ∧
      (𝔖₃).IsBaseGauge hG₁ ν s sℝ U₀ F τ₀ Zr γ₃ ∧
      (𝔖₂).IsBaseGauge hG₁ ν s sℝ U₀ F τ₀ Zr γ₂ ∧
      (𝔖₁).IsBaseGauge hG₁ ν s sℝ U₀ F τ₀ M.centre γ₁ ∧
    ∀ {Y : Finset (Site C.size)}, D₁ ⊆ Y → ∀ {U : SupportField G Y},
      SupportField.restrict Y U₀ = U →
    ∀ {Ps : PairSpaceParams N C G} {Rρ : EvaluationRadii} {κ : ConstructionKind} {q : PairOn N Y}
      {𝔄₀ : Form1 N C.size}, HasScaledConditions Ps (h𝒳.chainNewSeq hL).Ω Rρ κ n q U 𝔄₀ →
      (∀ m ≤ n, Rρ.ρ₀ m ≤ α₀ m) → (∀ m ≤ n, Rρ.ρ₁ m ≤ α₁ m) →
    ∀ {b : 𝔼}, b ∈ s →
      (𝔖₁).IsFlowBase hG₁ ν U₁ M.centre τ₀
        ⟨expMul (C.spacing 0 : ℂ) (F b) U₀.toConfig, F b, γ₁ b⟩ ∧
      (∀ y ∈ (𝔖₂).Y, ‖(γ₂ b y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ τ₀) ∧
      h𝒳.HasThirdAtPair hL 𝔫 R hr₁ K Kd ν 𝒬 c₉ B₈ ε εs t tΛ D₁ Y₂ Y₃ 𝒵 f Zr Z U₀
        M₃ M₂ v A₀ θ (F b) (γ₃ b) (γ₂ b) τ₀ q

end CoreLean.WilsonLoop.Label.AreSmallOld
