module

public import CoreLean.WilsonLoop.Core.ThirdConfigChainPair
public import CoreLean.WilsonLoop.Core.ThirdConfigPairsNumbers

/-!
# The sources from the two maps of the chain

For (c) of `prop:third-configuration` use the exponent bound of
`prop:first-configuration` and the second output at the same pair.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports
open AverageHolo SequenceIndex RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {K : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
  {𝒬 : ThirdExistsNumbers} {c₉ B₈ ε t tΛ τ₀ : ℝ}
  {Zr : MinimiserCentre G C.toScales}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "hr₁" => CubeTestParams.hr
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hG₁" => CubeTestParams.hG
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
variable {M₃ M₂ : LinkMaps N C.toScales G}
  {v g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A₀ 𝔄 A' : Form1 N C.size} {θ : Site C.size → ℝ} {ς : ℝ}
  {B : FlowBase N C.toScales} {A : ℓ.ChainArguments N}

local notation "s₀" => c₉ * ((CubeSystem.M C : ℝ)⁻¹ ^ 10)
local notation "ϑbox" => ThirdExistsNumbers.boxMove 𝒬 * (CubeSystem.M C : ℝ) ^ 7 * ε
local notation "e₃" => 32000 * B₈ * (CubeSystem.M C : ℝ) ^ 7 * ε
local notation "e" => 6400 * B₈ * (CubeSystem.M C : ℝ) ^ 7 * ε
local notation "ρ" => BackgroundFieldNumbers.trivialRadius Kd (MinimiserConstants.a₁v K)
local notation "in₃" => IsFirstArgument h𝒳 hL 𝔫 R s₀ ν Y₃ z Zr Z hr₁ c₉ B₈ ρ
  (BackgroundFieldNumbers.B₆ Kd) (ThirdExistsNumbers.mapForm 𝒬) t τ₀ ε
  (ThirdExistsNumbers.mapRef 𝒬) B 𝔄 A' A
local notation "y₃" => LinkMaps.firstField M₃ ℓ P 𝒳 𝔫 R s₀ z B 𝔄 (ChainArguments.form₃ A)
local notation "k₃" => LinkMaps.firstGauge M₃ h𝒳 hL 𝔫 R s₀ Y₃ z B 𝔄 (ChainArguments.form₃ A)
local notation "in₂" => IsSecondArgument h𝒳 hL 𝔫 R s₀ ν Y₃ Y₂ z Zr Z t τ₀ tΛ
  ϑbox e₃ ς B g₂ 𝔄 A k₃
local notation "J₂" => secondPairArgument ℓ P 𝒳 𝔫 R s₀ z Y₂ v A₀ θ B g₂ A y₃ k₃
variable {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
local notation "fl" => ThirdExistsNumbers.flowConst 𝒬
local notation "cl" => ThirdExistsNumbers.linkConst 𝒬
local notation "cg" => ThirdExistsNumbers.diffConst 𝒬
local notation "Cβ" => ThirdExistsNumbers.holderConst 𝒬
local notation "C₂₈" => ThirdExistsNumbers.mapConst 𝒬
local notation "ϑcol" => ThirdExistsNumbers.flowSmall 𝒬
local notation "ϑf" => ThirdExistsNumbers.linkFlowSmall 𝒬
local notation "ϑ" => ThirdExistsNumbers.linkSmall 𝒬
local notation "twoMaps" => AreSecondConfigMaps h𝒳 hL 𝔫 R s₀ ν Y₃ Y₂ z Zr Zr Z
  (Label.supportPlus ℓ) hr₁ c₉ B₈ ρ (BackgroundFieldNumbers.B₆ Kd) (ThirdExistsNumbers.mapForm 𝒬)
  t tΛ ε (ThirdExistsNumbers.mapRef 𝒬) ϑbox e₃ (ThirdExistsNumbers.mapSize 𝒬) fl cl e C₂₈
  ϑcol ϑf ϑ cg Cβ M₃ M₂ h₀ v A₀ θ
local notation "J₃" => firstLinkArgument ℓ P 𝒳 𝔫 R s₀ z B 𝔄 (ChainArguments.form₃ A)
local notation "Λ₂" => LinkMaps.eval M₂ τ₀ ϑ J₂
local notation "h₂" => secondPairTransform ℓ P 𝒳 𝔫 R s₀ z v A k₃
local notation "ref₂" => secondReference h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃ h₀ v

/-- Evaluate the maps of `prop:first-configuration` and `prop:second-configuration`
to obtain exactly the three source inputs of `HasMoveSources.third_smallness`.
The exponent estimate uses the boxes at the same pair. Their reference
transformation need not be the one used at the second link. -/
theorem AreSecondConfigMaps.firstTwoLinks (hmaps : twoMaps)
    (hQ : 𝒬.IsFor K hr₁ hG₁ mc ν) (hD : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃)
    (hn : 1 ≤ n) (hδ : 0 ≤ ν.rate) (hB₈ : 0 ≤ B₈) (hε : 0 ≤ ε) (ht : 0 ≤ t) (htΛ : 0 ≤ tΛ)
    (h₃ : in₃) (h₂in : in₂) (hsize : C.M * ς ≤ min 𝒬.mapSize ϑ)
    {u : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)} {s : ℝ}
    (hb : ℓ.IsFirstBoxes P 𝒳 𝔫 R s₀ Y₃ z Z A.config e s u) :
    (∃ m, h𝒳.HasFirstTwoLinks hL 𝔫 ν Y₂ Y₃ Z Λ₂ (M₃.eval τ₀ m J₃)
      hr₁ hG₁ ϑcol ϑf ϑ cl fl cg Cβ) ∧
      h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z C₂₈ ς J₂ h₂ ref₂ ∧
      ∀ b, (𝔖₃).exponentSource (J₃).exponent b ≤ C₂₈ * C.M * ς := by
  have hY := hD.first.subset_of_nonempty_inter
  obtain ⟨m, m', hm, hm', -, hle⟩ := h₂in.exists_le
  have hm₀ := hm.nonneg hD.first.isConn.nonempty
  have hτ := h₃.nonneg hD.first.isConn.nonempty
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have he : 0 ≤ e := by positivity
  have hb₀ := zero_le_one.trans hQ.one_le_boxMove
  have hbox : 0 ≤ ϑbox := by positivity
  have he₃ : e ≤ e₃ := by gcongr; norm_num
  have hς : 0 ≤ ς := by linarith only [hle, ht, hτ, htΛ, hm₀, hm', hbox, he, he₃]
  have hςM := le_mul_of_one_le_left hς hM
  obtain ⟨hmap, hl⟩ := le_min_iff.1 hsize
  have hτ' : τ₀ ≤ ϑ := by
    linarith only [hle, ht, htΛ, hm₀, hm', hbox, he, he₃, hςM, hl]
  have hme : m + e ≤ ϑ := by
    linarith only [hle, ht, hτ, htΛ, hm', hbox, he₃, hςM, hl]
  have hj := isLinkArgument_firstLinkArgument hY h₃ he hb.exponent hm
  rw [← hmaps.isFor₃.centre_eq] at hj
  obtain ⟨hlink, hflow⟩ := hmaps.areLinkMaps₃.eval hτ' hme hj
  have H := hmaps.isSecondOutputMap h₃ h₂in hmap _ _ rfl rfl
  have hlink₂ := H.chainLink
  rw [← hmaps.isFor₂.centre_eq] at hlink₂
  refine ⟨⟨m + e, hn, hD.enlargeSites_subset, hδ, hQ.isCollarFlowConstants.nonneg,
    hQ.isChainLinkConstants.nonneg, rfl, hlink, hflow, hlink₂⟩, H.source, ?_⟩
  rw [h₃.config_eq] at hb
  have heM : e ≤ C.M * ς := by
    linarith only [hle, ht, hτ, htΛ, hm₀, hm', hbox, he₃, hςM]
  exact exponentSource_first_le hY hb he (heM.trans
    (by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hQ.one_le_mapConst))

end CoreLean.WilsonLoop.Label.AreSmallOld
