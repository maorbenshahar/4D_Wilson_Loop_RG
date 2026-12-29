module

public import CoreLean.WilsonLoop.Core.ThirdConfigEndsCentre
public import CoreLean.WilsonLoop.Core.ThirdConfigInputsNumbers
public import CoreLean.WilsonLoop.Core.ChainBaseRunsPairs

/-!
# The three links at a pair of the chain

## Main statements

* `IsChainCentreAt.exists_third_link_maps` chooses the third link and its
  base gauge on the entire parameter set of the base.
* `HasThirdAtPair.restriction` restricts the actual third configuration
  off the hole, at the logarithm bound of the run.
* `HasThirdAtEvaluationPairs.third_link` chooses the three base gauges.
* `HasThirdAtPair.thirdPairInputs` combines the boundary arguments with the
  independent interior fields of `prop:third-inside`.

## Implementation notes

The reference centre of the third flow comes from the base. The regular
centre of the restricted minimiser comes from the averages of the real
third field. These are different centres.

## References

Core `def:chain-base`, `lem:third-exists`, `eq:third-exists`,
`prop:second-configuration`, `prop:third-configuration`.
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
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {K : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
  {𝒬 : ThirdExistsNumbers} {c₉ B₈ ε εs ϑ₁ aᵥ t tΛ τ₀ : ℝ}
  {Zr : MinimiserCentre G C.toScales} {U₀ : GField G C.size}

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
local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "centre" => IsChainCentreAt h𝒳 hL 𝔫 R D₁ Y₂ Y₃ 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs t tΛ
  Zr Zr U₀ Z
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "maps" => LocalisedSetting.AreLinkMaps 𝔖₁ n D₁ hr₁ hG₁ ν
  (ThirdExistsNumbers.flowSmall 𝒬) (ThirdExistsNumbers.linkFlowSmall 𝒬)
  (ThirdExistsNumbers.linkSmall 𝒬) (ThirdExistsNumbers.linkConst 𝒬)
  (ThirdExistsNumbers.flowConst 𝒬) (ThirdExistsNumbers.diffConst 𝒬)
  (ThirdExistsNumbers.holderConst 𝒬) U₁

/-- Choose the maps of the third link simultaneously for the parameters
of a chain base (`prop:third-configuration` (a)). The cut-off is chosen
before the parameter and the pair. In particular the centre used for
the flow base is exactly the one used for the link maps. -/
theorem IsChainCentreAt.exists_third_link_maps
    (hZ : centre) (h𝔫 : 𝔫.MinimiserSetting K hr₁ hG₁ mc) (hQ : 𝒬.IsFor K hr₁ hG₁ mc ν)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂) (h₂₃ : Y₂ ⊆ Y₃)
    (ht : t ≤ min 𝒬.linkSmall 𝒬.flowSmall)
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℂ 𝔼]
    {s sℝ : Set 𝔼} {S₀ : 𝔼 → Form1 N C.size}
    (hB : (𝔖₁).IsChainBaseAt hr₁ hG₁ ν s sℝ U₀ S₀ t τ₀) :
    IsReferenceField 𝔖₁ hG₁ t U₁ ∧
    ∃ (M : LinkMaps N C.toScales G) (g₁ : 𝔼 → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      M.refConst = t ∧ (𝔖₁).IsBoundaryCutoff 𝔫.cubeTest.M₁ n D₁ M.cutoff ∧ maps M ∧
      (𝔖₁).IsBaseGauge hG₁ ν s sℝ U₀ S₀ τ₀ M.centre g₁ := by
  have hbase := hZ.isThirdCentreAt.base_eq
  subst U₀
  obtain ⟨Zb, g, hb, hg⟩ := LocalisedSetting.hasBaseGauges_iff.1 hB.gauges
  obtain ⟨χ, hχ⟩ := (𝔖₁).exists_isBoundaryCutoff (by omega) 𝔫.toBoundaryParams.M₁_le
    𝔫.one_le_eMc ℓ.ord_le D₁
  obtain ⟨M, hM, hm⟩ := hQ.isCollarFlowConstants.exists_areLinkMaps_thirdSetting
    hQ.isChainLinkConstants h𝔫.toUsesMinimiserConstants h𝔫.R₂_mul_M₁_le h𝒳 hL h1 hn hY
    (h₁₂.trans (unionSites_mono h₂₃)) ht hZ.isFirstCentre hB.reference hb hχ
  exact ⟨hB.reference, M, g, hM.refConst_eq, hM.cutoff_eq.symm ▸ hχ, hm,
    hM.centre_eq.symm ▸ hg⟩

variable {M₃ M₂ : LinkMaps N C.toScales G}
  {v g₃ g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A₀ S₀ H₁ H₂ H₃ 𝔄 A' : Form1 N C.size} {θ : Site C.size → ℝ} {ς : ℝ}
  {Y : Finset (Site C.size)} {q : PairOn N Y}
  {B : FlowBase N C.toScales} {A : ℓ.ChainArguments N}

local notation "s₀" => c₉ * ((CubeSystem.M C : ℝ)⁻¹ ^ 10)
local notation "ϑbox" => ThirdExistsNumbers.boxMove 𝒬 * (CubeSystem.M C : ℝ) ^ 7 * ε
local notation "e₃" => 32000 * B₈ * (CubeSystem.M C : ℝ) ^ 7 * ε
local notation "e" => 6400 * B₈ * (CubeSystem.M C : ℝ) ^ 7 * ε
local notation "ρ" => BackgroundFieldNumbers.trivialRadius Kd (MinimiserConstants.a₁v K)
local notation "args" => pairArguments h𝒳 hL 𝔫 R s₀ 𝒵 (PairOn.toConfig q) f H₁ H₂ H₃
local notation "pair" => HasThirdAtPair h𝒳 hL 𝔫 R hr₁ K Kd ν 𝒬 c₉ B₈ ε εs t tΛ D₁ Y₂ Y₃ 𝒵 f
  Zr Z U₀ M₃ M₂ v A₀ θ S₀ g₃ g₂ τ₀ q
local notation "in₃" => IsFirstArgument h𝒳 hL 𝔫 R s₀ ν Y₃ (BodyCentre.box 𝒵) Zr Z hr₁ c₉ B₈ ρ
  (BackgroundFieldNumbers.B₆ Kd) (ThirdExistsNumbers.mapForm 𝒬) t τ₀ ε
  (ThirdExistsNumbers.mapRef 𝒬) B 𝔄 A' A
local notation "y₃" => LinkMaps.firstField M₃ ℓ P 𝒳 𝔫 R s₀ (BodyCentre.box 𝒵) B 𝔄 H₃
local notation "k₃" => LinkMaps.firstGauge M₃ h𝒳 hL 𝔫 R s₀ Y₃ (BodyCentre.box 𝒵) B 𝔄 H₃
local notation "in₂" => IsSecondArgument h𝒳 hL 𝔫 R s₀ ν Y₃ Y₂ (BodyCentre.box 𝒵) Zr Z t τ₀ tΛ
  ϑbox e₃ ς B g₂ 𝔄 A k₃
local notation "J₂" => secondPairArgument ℓ P 𝒳 𝔫 R s₀ (BodyCentre.box 𝒵) Y₂ v A₀ θ B g₂ A y₃ k₃
local notation "h₂" => secondPairTransform ℓ P 𝒳 𝔫 R s₀ (BodyCentre.box 𝒵) v A k₃
local notation "k₂" => secondGauge h𝒳 hL 𝔫 Y₂ (LinkMaps.move M₂) (LinkMaps.exponent M₂)
  (LinkMaps.factor M₂) (LinkMaps.gauge M₂) J₂ h₂
local notation "loc" => Label.labelSeqOn ℓ (StageNumbers.toBoundaryParams 𝔫) D₁
local notation "Z₁" => Label.thirdLink (ROperationParams.toOperationParams P) 𝒳
  (StageNumbers.toBoundaryParams 𝔫) D₁ Z
local notation "Zc" => MinimiserCentre.mk (Data.averages hr₁ (ChainCentre.field₁ Z))
  (ChainCentre.field₁ Z) (BackgroundFieldNumbers.Cd Kd * εs) (BackgroundFieldNumbers.B₆ Kd)
local notation "V" => pairThirdData h𝒳 hL 𝔫 R s₀ 𝒵 f (PairOn.toConfig q) H₁ H₂ H₃ D₁ D₂ D₃ Z
local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (Label.supportPlus ℓ)
  D₁ D₂ D₃ Z A
local notation "supp" => D₁ ⊓ Label.chainNewSupport ℓ 𝒳
local notation "rad" => thirdAverageRadius hr₁ hG₁ C.L
local notation "sizeAt" hK:arg => Exists.choose (exists_third_restriction_size (Kd := Kd) hK)

/-- The collars, definedness and restriction in `prop:third-configuration`
at the pairs of `lem:third-exists`. The component is used only to read
the common rows. Both absolute and relative tests on the logarithm are
explicit, since `HasThirdAtPair` itself has no such size tests. -/
theorem HasThirdAtPair.restriction
    (hp : pair) (hZ : centre) (hK : K.IsMinimalOrbit hr₁ hG₁)
    (hO : 𝔫.toBoundaryParams.IsOfMinimiser K) (hS : HasSupportMovedMinimiser K hr₁ hG₁ Kd)
    (hQ : 𝒬.IsFor K hr₁ hG₁ mc ν) (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hWp : D₁ ⊆ ℓ.chainNewSupport 𝒳) (he : 0 ≤ εs) (hν : ν.a₀v = K.a₀v)
    (hav : aᵥ ≤ rad) (hne : (ℓ.componentsIn 𝒳 D₁).Nonempty)
    (ha : 2 * P.aStar ≤ sizeAt hK) (hη : 𝒬.logBound ≤ sizeAt hK)
    (hηr : 𝒬.logBound ≤ sizeAt hK * εs)
    (hB : B = ⟨expMul (C.spacing 0 : ℂ) S₀ U₀.toConfig, S₀, g₃⟩)
    (hA : A = args) (h₃ : in₃) (h₂in : in₂) (hς : C.M * ς ≤ 𝒬.small)
    (hH : ∀ d ∈ bondsIn (ℓ.boundaryLayer 𝔫.toBoundaryParams D₁), H₁ d.1 d.2 ∈ G.lieC)
    {U : Config N C.size}
    (hstrip : ∀ x ∈ ℓ.boundaryStrip 𝔫.toBoundaryParams D₁,
      unitNorm U (AdF1 (fun x ↦ (k₂ x)⁻¹) H₁) (ℓ.toDomainSeq.spacingAt x) x ≤ 𝒬.small) :
    (𝔖₁).D'.HasCollar (𝔖₁).Y ∧ (loc).HasCollar supp ∧ (𝔖₁).Y ⊆ supp ∧
    0 ≤ Z.bound ∧ Z.HasSmallPolydisc ν.a₀v rad ∧
    (loc).IsMinimiserAtDefined hG₁ supp ν.a₀v Z₁ V ∧
    (𝔖₁).D'.IsRegularCentre hr₁ hG₁ (𝔖₁).Y K.a₀v K.a₁v Zc ∧
    EqOnBondsIn (𝔖₁).Y c₁ ((𝔖₁).D'.minimiserAt hG₁ (𝔖₁).Y Zc (C.complexAverages c₁)) := by
  have h := (hp hB hA h₃ h₂in hς hH («V» := U) rfl hstrip le_rfl).2
  subst A
  exact hZ.third_restriction_of_rows hK hO hS hY h1 hn hWp he hν hav hne h ha
    hQ.logBound_pos.le hη hηr

/-- At the evaluation pairs of `lem:third-exists` choose the three
base gauges before evaluating at any parameter. For the third gauge
we keep the flow base at the centre of the chosen link. The second
gauge estimate holds throughout the second punctured domain. -/
theorem HasThirdAtEvaluationPairs.third_link
    {α₀ α₁ : ℕ → ℝ} {𝔼 : Type} [NormedAddCommGroup 𝔼] [NormedSpace ℂ 𝔼]
    {s sℝ : Set 𝔼} {F : 𝔼 → Form1 N C.size}
    (H : HasThirdAtEvaluationPairs h𝒳 hL 𝔫 R hr₁ K Kd ν 𝒬 c₉ B₈ ε εs t tΛ D₁ Y₂ Y₃ 𝒵 f
      Zr Z U₀ M₃ M₂ v A₀ θ α₀ α₁ s sℝ F τ₀)
    (hZ : centre) (h𝔫 : 𝔫.MinimiserSetting K hr₁ hG₁ mc) (hQ : 𝒬.IsFor K hr₁ hG₁ mc ν)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂) (h₂₃ : Y₂ ⊆ Y₃)
    (ht : t ≤ min 𝒬.linkSmall 𝒬.flowSmall)
    (hB : (𝔖₁).IsChainBaseAt hr₁ hG₁ ν s sℝ U₀ F t τ₀) :
    IsReferenceField 𝔖₁ hG₁ t U₁ ∧
    ∃ (M : LinkMaps N C.toScales G)
      (γ₃ γ₂ γ₁ : 𝔼 → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      M.refConst = t ∧ (𝔖₁).IsBoundaryCutoff 𝔫.cubeTest.M₁ n D₁ M.cutoff ∧ maps M ∧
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
        M₃ M₂ v A₀ θ (F b) (γ₃ b) (γ₂ b) τ₀ q := by
  obtain ⟨γ₃, γ₂, hg₃, hg₂, hp⟩ := H
  obtain ⟨hr, M, γ₁, hM, hχ, hmaps, hg₁⟩ :=
    hZ.exists_third_link_maps h𝔫 hQ h1 hn hY h₁₂ h₂₃ ht hB
  refine ⟨hr, M, γ₃, γ₂, γ₁, hM, hχ, hmaps, hg₃, hg₂, hg₁, ?_⟩
  intro Y hY U hU Ps Rρ κ q 𝔄₀ hq hα₀ hα₁ b hb
  refine ⟨?_, hg₂.norm_sub_one_le b hb, hp hY hU hq hα₀ hα₁ hb⟩
  have h := hg₁.isFlowBase b hb
  rw [hZ.isThirdCentreAt.base_eq]
  exact h

variable {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {M : LinkMaps N C.toScales G} {g₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {D : ThirdPairData N C.toScales} {cr : Config N C.size}
  {Hinner Hreal : Form1 N C.size}
  {β sh δn εI qE ωh κ ϑ₅ Hmax m₂ σ₂ ϑ₂ : ℝ}

local notation "fl" => ThirdExistsNumbers.flowConst 𝒬
local notation "cl" => ThirdExistsNumbers.linkConst 𝒬
local notation "cg" => ThirdExistsNumbers.diffConst 𝒬
local notation "Cβ" => ThirdExistsNumbers.holderConst 𝒬
local notation "C₂₈" => ThirdExistsNumbers.mapConst 𝒬
local notation "ϑcol" => ThirdExistsNumbers.flowSmall 𝒬
local notation "ϑf" => ThirdExistsNumbers.linkFlowSmall 𝒬
local notation "ϑ" => ThirdExistsNumbers.linkSmall 𝒬
local notation "twoMaps" => AreSecondConfigMaps h𝒳 hL 𝔫 R s₀ ν Y₃ Y₂ (BodyCentre.box 𝒵) Zr Zr Z
  (Label.supportPlus ℓ) hr₁ c₉ B₈ ρ (BackgroundFieldNumbers.B₆ Kd) (ThirdExistsNumbers.mapForm 𝒬)
  t tΛ ε (ThirdExistsNumbers.mapRef 𝒬) ϑbox e₃ (ThirdExistsNumbers.mapSize 𝒬) fl cl e C₂₈
  ϑcol ϑf ϑ cg Cβ M₃ M₂ h₀ v A₀ θ
local notation "firstMap" => IsFirstOutputMap h𝒳 hL 𝔫 R s₀ ν Y₃ Y₂ (BodyCentre.box 𝒵) Zr Zr Z
  (Label.supportPlus ℓ) hr₁ c₉ B₈ ρ (BackgroundFieldNumbers.B₆ Kd) (ThirdExistsNumbers.mapForm 𝒬)
  t tΛ ε (ThirdExistsNumbers.mapRef 𝒬) ϑbox e₃ (ThirdExistsNumbers.mapSize 𝒬) fl cl e C₂₈ M₃ h₀
local notation "𝒜" => LinkMaps.move M₂ J₂
local notation "E₂" => LinkMaps.exponent M₂ J₂
local notation "F₂" => FlowArgument.mk (LinkArgument.toFlowBase J₂) 𝒜 E₂
local notation "y₂" => LinkMaps.field M₂ F₂
local notation "u₀" => referenceTransform ℓ P 𝒳 𝔫 R s₀ (BodyCentre.box 𝒵) (ChainArguments.config A)
local notation "out₂" => IsSecondOutput h𝒳 hL 𝔫 ν Y₃ Y₂ Zr Z (Label.supportPlus ℓ) fl cl e C₂₈
  ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ (LinkMaps.cutoff M₂) J₂ h₂ 𝒜 E₂
  (LinkMaps.factor M₂ J₂) y₂ (LinkMaps.gauge M₂ F₂) k₂

/-- Evaluate both outputs at the same pair. The forms here are the three
boundary arguments, with no reality condition on the second one. -/
theorem AreSecondConfigMaps.outputs_at_pair
    (hmaps : twoMaps) (hf : firstMap) (hA : A = args) (h₃ : in₃) (h₂in : in₂)
    (hsize : C.M * ς ≤ 𝒬.mapSize) :
    IsFirstOutput h𝒳 hL 𝔫 R s₀ ν Y₃ Y₂ 𝒵.box Zr Z ℓ.supportPlus fl cl e C₂₈ ϑbox τ₀ ς
      B 𝔄 A h₀ y₃ k₃ ∧ out₂ := by
  subst A
  exact ⟨hf h₃ h₂in hsize, hmaps.isSecondOutputMap h₃ h₂in hsize _ _ rfl rfl⟩

local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "V₂" => GField.toConfig (SupportField.extend 1
  (SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)))
local notation "S₂" => LocalisedSetting.linkSource 𝔖₂ (FlowNumbers.rate ν) β V₂ 𝒜 E₂
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "ref₂" => secondReference h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃ h₀ v
local notation "ref₁" => thirdReference h𝒳 hL ref₂ v
local notation "r₀" => ς * (C.spacing hₛ / C.spacing n) + ωh + δn
local notation "r'" => ς * (C.spacing hₛ / C.spacing n) + sh + ωh + δn
local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z fl cl e 𝔄 (ChainArguments.form₃ A) J₂
local notation "radius" => Exists.choose
  (IsThirdRowComparison.exists_stage_average hr₁ hG₁ (Scales.L (CubeSystem.toScales C)))

/-- Pair inputs of `prop:third-configuration` for any continuation of the second
gauge satisfying the product formula, in particular the continuation by one
through the hole. The strip for `lem:third-exists` uses the original gauge. -/
theorem HasThirdAtPair.thirdPairInputs_of_gauge
    (hp : pair) (hmaps : twoMaps) (hf : firstMap) (hZ : centre)
    (hK : K.IsMinimalOrbit hr₁ hG₁) (hO : 𝔫.toBoundaryParams.IsOfMinimiser K)
    (h𝔫 : 𝔫.MinimiserSetting K hr₁ hG₁ mc) (hS : HasSupportMovedMinimiser K hr₁ hG₁ Kd)
    (hQ : 𝒬.IsFor K hr₁ hG₁ mc ν) (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hdom : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hWp : D₁ ⊆ ℓ.chainNewSupport 𝒳) (he : 0 ≤ εs) (hν : ν.a₀v = K.a₀v)
    (hav : aᵥ ≤ rad) (hne : (ℓ.componentsIn 𝒳 D₁).Nonempty)
    (ha : 2 * P.aStar ≤ sizeAt hK) (hη : 𝒬.logBound ≤ sizeAt hK)
    (hηr : 𝒬.logBound ≤ sizeAt hK * εs)
    (hB : B = ⟨expMul (C.spacing 0 : ℂ) S₀ U₀.toConfig, S₀, g₃⟩)
    (hA : A = args) (h₃ : in₃) (h₂in : in₂) (hς : C.M * ς ≤ 𝒬.small)
    (hsize : C.M * ς ≤ 𝒬.mapSize)
    (hH : ∀ d ∈ bondsIn (ℓ.boundaryLayer 𝔫.toBoundaryParams D₁), H₁ d.1 d.2 ∈ G.lieC)
    {U : Config N C.size}
    (hstrip : ∀ x ∈ ℓ.boundaryStrip 𝔫.toBoundaryParams D₁,
      unitNorm U (AdF1 (fun x ↦ (k₂ x)⁻¹) H₁) (ℓ.toDomainSeq.spacingAt x) x ≤ 𝒬.small)
    (hδ : 0 ≤ ν.rate) (hβ₀ : 0 < β) (hβd : β ≤ ν.βd) (hd' : ν.βd ≤ 1)
    (hB₈ : 0 ≤ B₈) (hε : 0 ≤ ε) (hC : Real.exp (8 * C.L * ν.rate) ≤ fl)
    (hcβ : 0 ≤ Cβ β) (hg : 0 ≤ cg) (hgcol : cg * ϑcol ≤ 1 / 4)
    (hfl : fl * ϑcol ≤ min 1 (radius / 2))
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β εI cr Hinner Hreal D) (hD : D.third = c₁)
    (hsh : ∀ x ∈ (𝔖₁).Y, x ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ x ≤ sh)
    (hω : 0 ≤ ωh) (hδn : 0 ≤ δn) (hsh₀ : 0 ≤ sh) (heps : εI ≤ κ * r₀)
    (hm₂ : 0 ≤ m₂) (hq : 0 ≤ qE) (hH₀ : 0 ≤ Hmax)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅)
    (hbase : (𝔖₁).IsFlowBase hG₁ ν U₁ M.centre τ₀ ⟨B.config, B.form, g₁⟩)
    {g k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hk : ∀ y, k y = h₂ (bc (𝔖₂).D'.toDomSeq y) * M₂.factor J₂ (bc (𝔖₂).D'.toDomSeq y) *
      (g y)⁻¹)
    (hkX : ∀ x ∈ (𝔖₁).X, k x ∈ G.carrier ⊔ G.complexified)
    (hX : ∀ b ∈ bondsIn (𝔖₁).X, H₁ b.1 b.2 ∈ G.lieC)
    (hm : ∀ x ∈ (𝔖₁).plusSites, 𝔪₂ x ≤ m₂)
    (hboundary : ∀ x ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate
      V₁ (AdF1 (fun x ↦ (k x)⁻¹) H₁) x ≤ Hmax)
    (hHs : C.toScales.IsSmallForm ((𝔖₁).collarBonds n D₁) (1 / 2048)
      (AdF1 (fun x ↦ (k x)⁻¹) H₁))
    (hlink : maps M) (hc : (𝔖₁).IsLinkCentre hr₁ hG₁ ν ϑf U₁ ref₁ Zc)
    (hU : IsReferenceField 𝔖₁ hG₁ t U₁)
    (hσ : 0 ≤ σ₂) (hsrc : ∀ x ∈ (𝔖₂).Y, S₂ x ≤ σ₂)
    (hsource : t + τ₀ + σ₂ ≤ ϑ₂)
    (hg₀ : ∀ y ∈ (𝔖₂).Y, ‖(g₂ y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ τ₀)
    (hGc : G.carrier ≤ G.complexified) :
    ThirdPairInputs
      (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (ν := ν) (Z := Z)
      (Cfl := fl) (Cl := cl) («cg» := cg) («e» := e) («C₂₈» := C₂₈) («ϑcol» := ϑcol)
      («ϑf» := ϑf) («ϑ» := ϑ) (t := t) (τ₀ := τ₀) (ς := ς) (β := β) («Cβ» := Cβ)
      (Zr := Zr) (Wp := ℓ.supportPlus) (B := B) (A := A) (h₀ := h₀) (θ := θ)
      (χ₂ := M₂.cutoff) (𝔄 := 𝔄) (A₀ := A₀) («y₃» := y₃) («𝒜» := 𝒜)
      (Hinner := Hinner) (Hreal := Hreal)
      (H₁ := H₁) (H₂ := H₂) (v := v) («k₃» := k₃) (h := h₂) (υ := M₂.factor J₂)
      (g₂ := g) («k₂» := k) (E := E₂) (D := D) (cr := cr) (ε := εI) (g₀ := g₂)
      (R := R) (s := s₀) (z := 𝒵.box) (sh := sh) («ϑbox» := ϑbox) (δn := δn) (qE := qE)
      (ωh := ωh) (M := M) (g₁ := g₁) («Zc» := Zc) (κ := κ) («e₃» := e₃) (tΛ := tΛ)
      (ϑ₅ := ϑ₅) (Hmax := Hmax) (m₂ := m₂) (𝒵 := 𝒵) (f := f) (U := q.toConfig)
      (H₃ := H₃) (Z₃ := Zr) (K₁ := C₂₈) (ς₃ := ς) (σ₂ := σ₂) (ϑ₂ := ϑ₂) := by
  obtain ⟨hcol, hloc, hsupp, hz, hpol, hdef, -, hres⟩ := hp.restriction hZ hK hO hS hQ hY h1 hn
    hWp he hν hav hne ha hη hηr hB hA h₃ h₂in hς hH hstrip
  have hfirst := (hmaps.outputs_at_pair hf hA h₃ h₂in hsize).1
  have hc₂ := (hK.minimiserHyp_secondSetting h𝔫.toUsesMinimiserConstants
    hO.R₂_mul_M₁_le h𝒳 hL h1 hn hdom.second.isConn hdom.second.subset_of_nonempty_inter).hasCollar
  have hc₃ := (hK.minimiserHyp_firstSetting h𝔫.toUsesMinimiserConstants
    hO.R₂_mul_M₁_le h𝒳 hL Y₃).hasCollar
  have hWp₂ : (𝔖₂).Y ⊆ ℓ.supportPlus := h𝒳.sdiff_chainNbhd_subset_supportPlus
    ((unionSites_mono hdom.second_subset_first).trans hdom.subset_union_treatedRegion)
  have hy := Label.AreConfigDomains.mk hY hdom.second h₁₂
    ((unionSites_mono hdom.second_subset_first).trans hdom.subset_union_treatedRegion)
  have hsub := hy.second_subset_first
  have ht := hZ.isFirstCentre.nonneg hdom.first.isConn.nonempty
  have hτ := h₃.nonneg hdom.first.isConn.nonempty
  have hb := zero_le_one.trans hQ.one_le_boxMove
  have htΛ := hZ.tΛ_nonneg
  have he₃ : 0 ≤ e₃ := by positivity
  have hb₀ : 0 ≤ ϑbox := by positivity
  have hs := h₂in.sizes_le hdom.first.isConn.nonempty ht he₃
  have hς₀ : 0 ≤ ς := by linarith only [hs, ht, hτ, htΛ, he₃, hb₀]
  have hg₂ (y) (hy : y ∈ (𝔖₁).Y) : ‖(g₂ y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ς :=
    (hg₀ y (sdiff_subset_sdiff (unionSites_mono hsub) Subset.rfl hy)).trans
      (by linarith only [hs, htΛ, hb₀])
  subst A
  exact ⟨hfl, rfl, hY, hdom.second, h1, hn, hM, hsub, h₁₂, hdom.enlargeSites_subset,
    hδ, hC, hQ.isChainLinkConstants.nonneg, by positivity, hmaps.isBoundaryCutoff₂, hI,
    hD, hsh, h₂in, hdom.second_subset_first, hmaps.isSecondBoxes, h₃.isFlowBase.isBaseRep,
    hβ₀, hβd, hd', ht, he₃, hτ, htΛ, hb₀, hcβ, zero_le_one.trans hQ.one_le_mapConst,
    hω, hδn, hsh₀, heps, hς₀, hm₂, hq, hH₀, hsmall, hcol, hbase, hkX, hX, hm, hboundary,
    hHs, hlink, hc, hU, rfl, hfirst, hloc, hν ▸ K.a₀v_pos.le, hz, hpol, hdef, hsupp, hWp₂, hc₂,
    rfl, hk, hσ, hsrc, hsource, hc₃, hZ.isFirstCentre.isReferenceField,
    hZ.isFirstCentre.chainStep_eq_one, hg₂, hGc, hg, hQ.isCollarFlowConstants.pos.le, hgcol, hres⟩

/-- Assemble the inputs of `third_configuration_inputs` at a nonempty
pair of `lem:third-exists`. The boundary fields `H₁`, `H₂` of `def:chain-fields`
are independent of `Hinner`, `Hreal` in `eq:third-inside`.
The source and smallness hypotheses are (a), (c) and `eq:third-smallness`.
The two membership tests on the enlarged set are separate from the test
on the boundary layer in `eq:third-exists`. -/
theorem HasThirdAtPair.thirdPairInputs
    (hp : pair) (hmaps : twoMaps) (hf : firstMap) (hZ : centre)
    (hK : K.IsMinimalOrbit hr₁ hG₁) (hO : 𝔫.toBoundaryParams.IsOfMinimiser K)
    (h𝔫 : 𝔫.MinimiserSetting K hr₁ hG₁ mc) (hS : HasSupportMovedMinimiser K hr₁ hG₁ Kd)
    (hQ : 𝒬.IsFor K hr₁ hG₁ mc ν) (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hdom : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hWp : D₁ ⊆ ℓ.chainNewSupport 𝒳) (he : 0 ≤ εs) (hν : ν.a₀v = K.a₀v)
    (hav : aᵥ ≤ rad) (hne : (ℓ.componentsIn 𝒳 D₁).Nonempty)
    (ha : 2 * P.aStar ≤ sizeAt hK) (hη : 𝒬.logBound ≤ sizeAt hK)
    (hηr : 𝒬.logBound ≤ sizeAt hK * εs)
    (hB : B = ⟨expMul (C.spacing 0 : ℂ) S₀ U₀.toConfig, S₀, g₃⟩)
    (hA : A = args) (h₃ : in₃) (h₂in : in₂) (hς : C.M * ς ≤ 𝒬.small)
    (hsize : C.M * ς ≤ 𝒬.mapSize)
    (hH : ∀ d ∈ bondsIn (ℓ.boundaryLayer 𝔫.toBoundaryParams D₁), H₁ d.1 d.2 ∈ G.lieC)
    {U : Config N C.size}
    (hstrip : ∀ x ∈ ℓ.boundaryStrip 𝔫.toBoundaryParams D₁,
      unitNorm U (AdF1 (fun x ↦ (k₂ x)⁻¹) H₁) (ℓ.toDomainSeq.spacingAt x) x ≤ 𝒬.small)
    (hδ : 0 ≤ ν.rate) (hβ₀ : 0 < β) (hβd : β ≤ ν.βd) (hd' : ν.βd ≤ 1)
    (hB₈ : 0 ≤ B₈) (hε : 0 ≤ ε) (hC : Real.exp (8 * C.L * ν.rate) ≤ fl)
    (hcβ : 0 ≤ Cβ β) (hg : 0 ≤ cg) (hgcol : cg * ϑcol ≤ 1 / 4)
    (hfl : fl * ϑcol ≤ min 1 (radius / 2))
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β εI cr Hinner Hreal D) (hD : D.third = c₁)
    (hsh : ∀ x ∈ (𝔖₁).Y, x ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ x ≤ sh)
    (hω : 0 ≤ ωh) (hδn : 0 ≤ δn) (hsh₀ : 0 ≤ sh) (heps : εI ≤ κ * r₀)
    (hm₂ : 0 ≤ m₂) (hq : 0 ≤ qE) (hH₀ : 0 ≤ Hmax)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅)
    (hbase : (𝔖₁).IsFlowBase hG₁ ν U₁ M.centre τ₀ ⟨B.config, B.form, g₁⟩)
    (hkX : ∀ x ∈ (𝔖₁).X, k₂ x ∈ G.carrier ⊔ G.complexified)
    (hX : ∀ b ∈ bondsIn (𝔖₁).X, H₁ b.1 b.2 ∈ G.lieC)
    (hm : ∀ x ∈ (𝔖₁).plusSites, 𝔪₂ x ≤ m₂)
    (hboundary : ∀ x ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate
      V₁ (AdF1 (fun x ↦ (k₂ x)⁻¹) H₁) x ≤ Hmax)
    (hHs : C.toScales.IsSmallForm ((𝔖₁).collarBonds n D₁) (1 / 2048)
      (AdF1 (fun x ↦ (k₂ x)⁻¹) H₁))
    (hlink : maps M) (hc : (𝔖₁).IsLinkCentre hr₁ hG₁ ν ϑf U₁ ref₁ Zc)
    (hU : IsReferenceField 𝔖₁ hG₁ t U₁)
    (hσ : 0 ≤ σ₂) (hsrc : ∀ x ∈ (𝔖₂).Y, S₂ x ≤ σ₂)
    (hsource : t + τ₀ + σ₂ ≤ ϑ₂)
    (hg₀ : ∀ y ∈ (𝔖₂).Y, ‖(g₂ y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ τ₀)
    (hGc : G.carrier ≤ G.complexified) :
    out₂ ∧ ThirdPairInputs
      (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (ν := ν) (Z := Z)
      (Cfl := fl) (Cl := cl) («cg» := cg) («e» := e) («C₂₈» := C₂₈) («ϑcol» := ϑcol)
      («ϑf» := ϑf) («ϑ» := ϑ) (t := t) (τ₀ := τ₀) (ς := ς) (β := β) («Cβ» := Cβ)
      (Zr := Zr) (Wp := ℓ.supportPlus) (B := B) (A := A) (h₀ := h₀) (θ := θ)
      (χ₂ := M₂.cutoff) (𝔄 := 𝔄) (A₀ := A₀) («y₃» := y₃) («𝒜» := 𝒜)
      (Hinner := Hinner) (Hreal := Hreal)
      (H₁ := H₁) (H₂ := H₂) (v := v) («k₃» := k₃) (h := h₂) (υ := M₂.factor J₂)
      (g₂ := M₂.gauge F₂) («k₂» := k₂) (E := E₂) (D := D) (cr := cr) (ε := εI) (g₀ := g₂)
      (R := R) (s := s₀) (z := 𝒵.box) (sh := sh) («ϑbox» := ϑbox) (δn := δn) (qE := qE)
      (ωh := ωh) (M := M) (g₁ := g₁) («Zc» := Zc) (κ := κ) («e₃» := e₃) (tΛ := tΛ)
      (ϑ₅ := ϑ₅) (Hmax := Hmax) (m₂ := m₂) (𝒵 := 𝒵) (f := f) (U := q.toConfig)
      (H₃ := H₃) (Z₃ := Zr) (K₁ := C₂₈) (ς₃ := ς) (σ₂ := σ₂) (ϑ₂ := ϑ₂) := by
  have hout := (hmaps.outputs_at_pair hf hA h₃ h₂in hsize).2
  exact ⟨hout, hp.thirdPairInputs_of_gauge (g := M₂.gauge F₂)
    hmaps hf hZ hK hO h𝔫 hS hQ hY h1 hn hdom h₁₂ hM
    hWp he hν hav hne ha hη hηr hB hA h₃ h₂in hς hsize hH hstrip hδ hβ₀ hβd hd' hB₈ hε hC
    hcβ hg hgcol hfl hI hD hsh hω hδn hsh₀ heps hm₂ hq hH₀ hsmall hbase (fun _ ↦ rfl)
    hkX hX hm hboundary hHs hlink hc hU hσ hsrc hsource hg₀ hGc⟩

end CoreLean.WilsonLoop.Label.AreSmallOld
