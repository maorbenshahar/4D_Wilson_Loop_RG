module

public import CoreLean.WilsonLoop.Core.ThirdConfigPairs
public import CoreLean.WilsonLoop.Core.ThirdConfigPairsInside
public import CoreLean.WilsonLoop.Core.ThirdConfigRealCentre

/-!
# The third configuration at the reference and evaluation pairs

`IsThirdEvaluation` collects the hypotheses shared by the two evaluations of
`prop:third-configuration`. The first two maps and the rows of `lem:third-exists`
are those selected for the term. The sources are evaluated on these maps.
The strip test uses the original second gauge. The third link uses its
continuation by one on the hole.

The real evaluation supplies a link centre independent of the evaluation pair.
The complex evaluation uses this centre with the component data of
`lem:stage-frame` (ii). Both evaluations construct the interior fields with
the box estimate of `prop:third-inside`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open RetainedSmallField Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports
open AverageHolo SequenceIndex RetainedGauge RetainedVariational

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
local notation "hr₁" => CubeTestParams.hr
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hG₁" => CubeTestParams.hG
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "centre" => IsChainCentreAt h𝒳 hL 𝔫 R D₁ Y₂ Y₃ 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs t tΛ
  Zr Zr U₀ Z
variable {M₃ M₂ : LinkMaps N C.toScales G}
  {v g₃ g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A₀ S₀ H₁ H₂ H₃ 𝔄 A' : Form1 N C.size} {θ : Site C.size → ℝ} {ς : ℝ}
  {Y : Finset (Site C.size)} {q : PairOn N Y}
  {B : FlowBase N C.toScales} {A : ℓ.ChainArguments N}

local notation "s₀" => c₉ * ((CubeSystem.M C : ℝ)⁻¹ ^ 10)
local notation "ϑbox" => ThirdExistsNumbers.boxMove 𝒬 * (CubeSystem.M C : ℝ) ^ 7 * ε
local notation "e₃" => 32000 * B₈ * (CubeSystem.M C : ℝ) ^ 7 * ε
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
local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (Label.supportPlus ℓ)
  D₁ D₂ D₃ Z A
local notation "supp" => D₁ ⊓ Label.chainNewSupport ℓ 𝒳
local notation "cr" => GField.toConfig (SupportField.extend 1
  (SupportField.restrict supp (ChainCentre.field₁ Z)))
local notation "ratio" => C.spacing hₛ / C.spacing n
local notation "realSize" => 2 * (ThirdExistsNumbers.straight 𝒬 *
  (MinimiserConstants.B₃ K * (2 * ROperationParams.aStar P)) +
  (ϑbox * ratio + ROperationParams.δ' P n))

variable {Q : ComparisonConstants} {c Kh a ρi C₁ C₂ C₃ cR CR κ : ℝ} {m : ℕ}

local notation "distₕ" => (C.L : ℝ) * C.M * C.R (hₛ + 1)
local notation "ω" => Real.exp (-(ComparisonConstants.δ₂ Q * distₕ / 32)) * εs
local notation "cost" => κ * (ς * ratio + ω + ROperationParams.δ' P n)

variable {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {sh m₂ qE σ₂ ϑ₂ ϑ₅ K₀ K' KE : ℝ}
  {D : ThirdPairData N C.toScales}
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "e" => 6400 * B₈ * (CubeSystem.M C : ℝ) ^ 7 * ε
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
local notation "𝒜" => LinkMaps.move M₂ J₂
local notation "E₂" => LinkMaps.exponent M₂ J₂
local notation "F₂" => FlowArgument.mk (LinkArgument.toFlowBase J₂) 𝒜 E₂
local notation "y₂" => LinkMaps.field M₂ F₂
local notation "firstMap" => IsFirstOutputMap h𝒳 hL 𝔫 R s₀ ν Y₃ Y₂ (BodyCentre.box 𝒵) Zr Zr Z
  (Label.supportPlus ℓ) hr₁ c₉ B₈ ρ (BackgroundFieldNumbers.B₆ Kd) (ThirdExistsNumbers.mapForm 𝒬)
  t tΛ ε (ThirdExistsNumbers.mapRef 𝒬) ϑbox e₃ (ThirdExistsNumbers.mapSize 𝒬) fl cl e C₂₈ M₃ h₀
local notation "β" => FlowNumbers.βd ν
local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "V₂" => GField.toConfig (SupportField.extend 1
  (SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)))
local notation "S₂" => LocalisedSetting.linkSource 𝔖₂ (FlowNumbers.rate ν) β V₂ 𝒜 E₂
local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z fl cl e 𝔄 (ChainArguments.form₃ A) J₂
local notation "Zc" => MinimiserCentre.mk (Data.averages hr₁ (ChainCentre.field₁ Z))
  (ChainCentre.field₁ Z) (BackgroundFieldNumbers.Cd Kd * εs) (BackgroundFieldNumbers.B₆ Kd)
local notation "rad" => thirdAverageRadius hr₁ hG₁ C.L
local notation "sizeAt" hK:arg => Exists.choose (exists_third_restriction_size (Kd := Kd) hK)

local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "ref₂" => secondReference h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃ h₀ v
local notation "ref₁" => thirdReference h𝒳 hL ref₂ v
local notation "boxSize" => 2 * ((C.L : ℝ) ^ 2 *
  (MinimiserConstants.B₃ K * (2 * ROperationParams.aStar P)))

local notation "δn" => ROperationParams.δ' P n
local notation "r'" => ς * ratio + sh + ω + δn
local notation "radius" => Exists.choose
  (IsThirdRowComparison.exists_stage_average hr₁ hG₁ (Scales.L (CubeSystem.toScales C)))
local notation "continued" => fun x ↦ ite (x ∈ LocalisedSetting.Y 𝔖₂) (k₂ x) 1
local notation "linkCentre" => LocalisedSetting.IsLinkCentre 𝔖₁ hr₁ hG₁ ν ϑf U₁ ref₁ Zc

variable (h𝒳 hL 𝔫 Y₁ Y₂ Y₃ ν Z R 𝒵 f K Kd 𝒬 c₉ B₈ ε εs ϑ₁
  aᵥ t tΛ τ₀ Zr U₀ M₃ M₂ v g₃ g₂ A₀ S₀ H₁ H₂ H₃ 𝔄 A' θ
  ς q B A Q c Kh a ρi C₁ C₂ C₃ cR CR κ m h₀ sh m₂
  qE σ₂ ϑ₂ ϑ₅ K₀ K' KE D) in
/-- Common tests at one pair of `prop:third-configuration`. The two source
bounds distinguish the global supremum in (c) from the one on the ten-unit
strip. The constants of the interior and of the restriction are tested
against the same logarithm bound, as in `lem:third-exists`. -/
structure IsThirdEvaluation : Prop where
  rows : pair
  centreAt : centre
  secondMaps : twoMaps
  firstOutput : firstMap
  minimal : K.IsMinimalOrbit hr₁ hG₁
  boundary : 𝔫.toBoundaryParams.IsOfMinimiser K
  support : HasSupportMovedMinimiser K hr₁ hG₁ Kd
  numbers : 𝔫.MinimiserSetting K hr₁ hG₁ mc
  mean : 𝔫.UsesMeanTransports
  constants : 𝒬.IsFor K hr₁ hG₁ mc ν
  domain : ℓ.IsConfigDomain 𝒳 Y₁
  domains : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃
  enlarge : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂
  subset : D₁ ⊆ ℓ.chainNewSupport 𝒳
  lower : 1 ≤ hₛ
  upper : hₛ < n
  grid : 2 ≤ 𝔫.toBoundaryParams.M₁
  reference : IsReferenceField 𝔖₁ hG₁ t U₁
  complex : G.carrier ≤ G.complexified
  a₀_eq : ν.a₀v = K.a₀v
  average : aᵥ ≤ rad
  star : 2 * P.aStar ≤ sizeAt minimal
  log : 𝒬.logBound ≤ sizeAt minimal
  relative : 𝒬.logBound ≤ sizeAt minimal * εs
  box : 0 ≤ B₈
  size : 0 ≤ ε
  base : B = ⟨expMul (C.spacing 0 : ℂ) S₀ U₀.toConfig, S₀, g₃⟩
  argument : A = args
  first : in₃
  second : in₂
  gauge : ∀ y ∈ (𝔖₂).Y, ‖(g₂ y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ τ₀
  small : C.M * ς ≤ 𝒬.small
  mapSize : 𝒬.small ≤ 𝒬.mapSize
  outer : ∀ μ x, H₁ μ x ∈ G.lieC
  strip : ∀ x ∈ ℓ.boundaryStrip 𝔫.toBoundaryParams D₁,
    unitNorm V₁ (AdF1 (fun x ↦ (k₂ x)⁻¹) H₁) (ℓ.toDomainSeq.spacingAt x) x ≤ 𝒬.small
  rate : 0 ≤ ν.rate
  positive : 0 < β
  exponent : β < 1
  flow : Real.exp (8 * C.L * ν.rate) ≤ fl
  holder : 0 ≤ Cβ β
  diff : 0 ≤ cg
  gaugeSize : cg * ϑcol ≤ 1 / 4
  flowSize : fl * ϑcol ≤ min 1 (radius / 2)
  half : ∀ X ∈ ℓ.componentsIn 𝒳 D₁, ℓ.IsBoxHalfRegular P X 𝔫 (f X).old
  inside : K.GivesThirdInside Q Kd.B₆ c Kh a ρi C₁ C₂ C₃ m hr₁ hG₁
  block : m ≤ mc
  localRef : K.IsLocalReferenceConstants hG₁ mc cR CR
  star_le : P.aStar ≤ a
  comparison : K.B₃ * (2 * P.aStar) ≤ Q.a₀
  data : 2 * P.aStar ≤ c
  realData : P.aStar ≤ εs
  refSize : K.B₃ * min εs boxSize ≤ cR
  cutoff : CR * (K.B₃ * min εs boxSize) ≤ WalkLocal.retainedVectorSchauderGaugeCutoff N
  interiorLog : 𝒬.logBound ≤ c
  chart : 𝒬.logBound ≤ Kd.Cd * εs
  change : 0 ≤ Kh
  change_le : Kh * 𝒬.logBound ≤ Kd.Cd * εs
  straight : realSize ≤ min ρi (Kd.Cd * εs)
  firstConst : 0 ≤ C₁
  secondConst : 0 ≤ C₂
  thirdConst : 0 ≤ C₃
  factor : insideFactor β * max (max C₁ C₂) C₃ * (6 + Kd.Cd) ≤ κ
  third : D.third = c₁
  near : ∀ x ∈ (𝔖₁).Y, x ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ x ≤ sh
  sh_nonneg : 0 ≤ sh
  m_nonneg : 0 ≤ m₂
  q_nonneg : 0 ≤ qE
  field : ∀ x ∈ (𝔖₁).plusSites, 𝔪₂ x ≤ m₂
  source_nonneg : 0 ≤ σ₂
  source : ∀ x ∈ (𝔖₂).Y, S₂ x ≤ σ₂
  sourceSize : t + τ₀ + σ₂ ≤ ϑ₂
  config : ThirdConfigNumbers hr₁ hG₁ C.L fl (Cβ β) cg C₂₈ κ KE ϑ K₀ K' ϑ₂ ϑ₅

local notation "evaluation" => IsThirdEvaluation h𝒳 hL 𝔫 Y₁ Y₂ Y₃ ν Z R 𝒵 f K Kd 𝒬 c₉ B₈ ε εs ϑ₁
  aᵥ t tΛ τ₀ Zr U₀ M₃ M₂ v g₃ g₂ A₀ S₀ H₁ H₂ H₃ 𝔄 A' θ
  ς q B A Q c Kh a ρi C₁ C₂ C₃ cR CR κ m h₀ sh m₂ qE σ₂ ϑ₂ ϑ₅ K₀ K' KE D

/-- Interior fields at either evaluation of `prop:third-configuration`. The
regularity comparison uses the better of the box bound and the bound on the
whole refinement. -/
theorem IsThirdEvaluation.exists_inside (p : evaluation) :
    ∃ F : ThirdInsideFields G C.toScales,
      (D.withInside F).third = c₁ ∧
      ℓ.IsThirdPairInside P 𝒳 Y₁ G β cost cr F.innerForm F.realForm (D.withInside F) := by
  have he := P.aStar_pos.le.trans p.realData
  obtain ⟨ht, ht'⟩ := le_min_iff.mp p.straight
  exact HasThirdAtPair.inside_of_box_size p.rows p.centreAt p.minimal p.boundary p.support
    p.numbers p.mean p.constants p.domain p.domains.first.isConn.nonempty p.subset p.box p.size
    p.base p.argument p.first p.second p.small (fun _ _ ↦ p.outer _ _) p.strip p.half p.inside
    p.block p.localRef p.star_le p.comparison p.data p.realData
    (Kd.le_of_Cd'_mul_le he p.centreAt.star_le)
    p.refSize p.cutoff p.interiorLog p.chart p.change p.change_le ht ht' p.positive p.exponent
    p.firstConst p.secondConst p.thirdConst Kd.Cd_pos.le p.factor D p.third

local notation "u₀" => referenceTransform ℓ P 𝒳 𝔫 R s₀ (BodyCentre.box 𝒵) (ChainArguments.config A)
local notation "output" g:arg =>
  IsSecondOutput h𝒳 hL 𝔫 ν Y₃ Y₂ Zr Z (Label.supportPlus ℓ) fl cl e C₂₈
  ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ (LinkMaps.cutoff M₂) J₂ h₂ 𝒜 E₂
  (LinkMaps.factor M₂ J₂) y₂ g continued

/-- Continue the second output by one on the complement of its domain.
The gauge in the product changes there as in `prop:third-configuration`. -/
theorem IsThirdEvaluation.continuation (p : evaluation) :
    ∃ g, output g ∧ (∀ x, (continued) x ∈ G.carrier ⊔ G.complexified) ∧
      ∀ y, (continued) y = h₂ (bc (𝔖₂).D'.toDomSeq y) *
        M₂.factor J₂ (bc (𝔖₂).D'.toDomSeq y) * (g y)⁻¹ := by
  have hout := (p.secondMaps.outputs_at_pair p.firstOutput p.argument p.first p.second
    (p.small.trans p.mapSize)).2
  obtain ⟨g, k, h, hy, hny, hm, hk⟩ := hout.extend_gauge (fun _ ↦ rfl)
  have heq : k = continued := by
    funext x
    exact if h : x ∈ (𝔖₂).Y then (hy x h).trans (ite_eq_left h).symm
      else (hny x h).trans (ite_eq_right h).symm
  subst k
  exact ⟨g, h, hm, hk⟩

variable {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}
  {kX eX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {δmax : ℝ} {tail : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {DX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {dj : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}
  {T : Type*} {U Uℝ : Set T} {u : T} {W : T → Config N C.size}
  {Xc : Finset (C.pi n ℓ.ord_le).Idx → T → Config N C.size}
  {Xa : Finset (C.pi n ℓ.ord_le).Idx → T → Form1 N C.size}
  {Xk : Finset (C.pi n ℓ.ord_le).Idx → T → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "Vn" => Data.averages hr₁ (ChainCentre.base Z) n
local notation "stages" => ThirdStageInputs
  (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₁ := Y₁) (ν := ν) (Z := Z) (B := B) («y₂» := y₂)
  («k₂» := continued) (aX := aX) (R := R) (s := s₀) (kX := kX) (KE := KE) («ϑbox» := ϑbox)
  («δn» := δn) (δmax := δmax) (qE := qE) (δ' := ROperationParams.δ' P) («ω» := tail)
  (DX := DX) (dj := dj) (eX := eX) (𝒵 := 𝒵) (f := f) (U := PairOn.toConfig q)
  (eMc := mc) (Km := K) (Kd := Kd) (hr := hr₁) (hG := hG₁) (c₉ := c₉) (B₈ := B₈)
  (ε₀ := ε) (Wn := Vn) (Q := U) (Qℝ := Uℝ) (u := u) (W := W) (c := Xc) (a := Xa) (k := Xk)

local notation "avg" => exists_fieldAverage_extend_eq_complexAverage hr₁
  (Scales.L (CubeSystem.toScales C))
local notation "labSize" => IsSmallOld.exists_pairLabelData_eq K hr₁ hG₁
local notation "baseSize" => exists_firstConfig_secondConfig_base hr₁
  (Scales.L (CubeSystem.toScales C))
local notation "moves" => DomainSeq.exists_complexAverage_eq_of_two_moves hr₁ hG₁
  (Scales.L (CubeSystem.toScales C))
local notation "budget" => (1 + fl * σ₂) * τ₀ + fl * σ₂ + 68 * K' * ϑ₅
local notation "realArgs" => pairArguments h𝒳 hL 𝔫 R s₀ 𝒵
  (GField.toConfig (ChainCentre.base Z)) f 0 0 0

/-- At the reference pair with vanishing boundary fields, the selected first
and second maps and the real instance of `lem:stage-frame` give the centre
needed by `lem:chain-link`. The three tests on `budget` are the simultaneous
chart tests of `exists_third_centre_numbers`. -/
theorem IsThirdEvaluation.link_centre (p : evaluation)
    (hne : (ℓ.componentsIn 𝒳 D₁).Nonempty)
    (hq : q.toConfig = Z.base.toConfig) (hz₁ : H₁ = 0) (hz₂ : H₂ = 0) (hz₃ : H₃ = 0)
    {Y₄ : Finset (Site C.size)} (hchain : ℓ.IsChainDomains 𝔫.toBoundaryParams 𝒳 D₁ D₂ D₃ Y₄)
    (hν : ν.a₁v = K.a₁v) (ht : t ≤ (baseSize).choose) (hav : aᵥ ≤ (baseSize).choose)
    (htavg : ϑ₁ ≤ (avg).choose) (haavg : aᵥ ≤ (avg).choose)
    (hstar : Kd.Cd' * (2 * P.aStar) ≤ K.a₁v) (hsize : 2 * P.aStar ≤ (labSize).choose)
    (hB : ∀ X ∈ ℓ.componentsIn 𝒳 D₁, ∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ (labSize).choose)
    (hsmall : K.B₃ * εs ≤
      (DomainSeq.exists_averagesAgree_of_restrict_eq_axialMinimiser hr₁ C.L).choose)
    (hsum : C.M * ς + m₂ + r' + qE ≤ ϑ₅)
    {d : ℝ} (hd : 68 * K' * ϑ₅ ≤ d) (hsup : 64 * d ≤ G.exists_isMoveOn_of_mem_sup.choose)
    (hf : 128 * d ≤ ϑf) (ht' : t ≤ (moves).choose) (hcost : budget ≤ (moves).choose)
    (hmov : (moves).choose_spec.2.choose * budget ≤ d)
    (j : stages) : linkCentre := by
  have hZ := p.centreAt
  have hz := hZ.isFirstCentre
  have hY := p.domains.first.isConn.nonempty
  have ht₀ := hz.nonneg hY
  have hτ := p.first.nonneg hY
  have he := P.aStar_pos.le.trans p.realData
  have hw := zero_le_one.trans p.constants.one_le_boxMove
  have he₃ : 0 ≤ e₃ := by have := p.box; have := p.size; positivity
  have hθ : 0 ≤ ϑbox := by have := p.size; positivity
  have hsz := p.second.sizes_le hY ht₀ he₃
  have hg (y) (hy : y ∈ (𝔖₁).Y) : ‖(g₂ y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ς := by
    have hsub := ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans p.enlarge
    exact (p.gauge y (sdiff_subset_sdiff hsub Subset.rfl hy)).trans
      (by linarith only [hsz, hZ.tΛ_nonneg, hθ])
  have hA : A = realArgs := by rw [p.argument, hq, hz₁, hz₂, hz₃]
  have hbase : h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus D₂ D₃ Z A =
      Z.field₂.toConfig := by
    rw [hA]
    have hmin := p.minimal.minimiserHyp_firstSetting p.numbers.toUsesMinimiserConstants
      p.boundary.R₂_mul_M₁_le h𝒳 hL Y₃
    rw [← p.a₀_eq, ← hν] at hmin
    have reg := Set.mem_of_eq_of_mem hz.isRegularCentre.restrict_field
      (hmin.toMinimiserUniquenessHyp.isMinimal_axialMinimiser
        (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG)
          hz.isRegularCentre.isRegularData).1.1
    have hsub := (unionSites_mono p.domains.second_subset_first).trans
      p.domains.subset_union_treatedRegion
    exact ((baseSize).choose_spec.2 (𝒵 := 𝒵) (f := f) rfl rfl p.domains ht₀ ht hz 0).2
      hZ.isSecondCentre (h𝒳.sdiff_chainNbhd_subset_supportPlus hsub) (p.a₀_eq ▸ K.a₀v_pos.le)
      (hZ.hasSmallNumbers.a₀v_le.trans hav) reg
  obtain ⟨F, hD, hI⟩ := p.exists_inside
  obtain ⟨g, out, -, hk⟩ := p.continuation
  have hfirst := (p.secondMaps.outputs_at_pair p.firstOutput p.argument p.first p.second
    (p.small.trans p.mapSize)).1
  have H := (p.rows p.base p.argument p.first p.second p.small (fun _ _ ↦ p.outer _ _)
    rfl p.strip p.comparison).2
  rw [hq, hz₁, hz₂, hz₃] at H
  rw [hq] at j
  exact hZ.third_link_centre_of_stages p.minimal p.boundary p.support p.domain p.lower p.upper
    p.grid p.domains p.enlarge hchain p.subset he p.a₀_eq hν p.average hne H p.star
    p.constants.logBound_pos.le p.log p.relative htavg haavg hstar hsize hB hsmall hA hbase
    out hfirst p.second p.secondMaps.isSecondBoxes p.first.isFlowBase.isBaseRep
    p.secondMaps.isBoundaryCutoff₂ rfl hk hg p.complex p.reference p.rate p.flow
    p.constants.isChainLinkConstants.nonneg (by have := p.size; have := p.box; positivity)
    p.positive le_rfl p.exponent.le he₃ hτ hθ p.holder
    (zero_le_one.trans p.constants.one_le_mapConst) p.diff p.constants.isCollarFlowConstants.pos.le
    p.gaugeSize p.flowSize hI hD p.near (mul_nonneg (Real.exp_pos _).le he)
    (P.δ'_pos n).le p.sh_nonneg le_rfl p.m_nonneg p.q_nonneg
    (fun x hx ↦ p.field x ((𝔖₁).Y_subset_plusSites hx)) hsum p.source_nonneg p.source p.sourceSize
    ht' hcost hmov hd hsup hf p.config j

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "χ" => thirdStageCutoffs ℓ P 𝒳 Y₁ hL
local notation "old" => chainOldSeq h𝒳 hL
local notation "near₉" => siteNbhd hole (9 * C.L ^ mc * C.L ^ hₛ)
local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "strip" => Label.chainStrip ℓ (ROperationParams.toOperationParams P) 𝒳
  (6 * C.L ^ mc * C.L ^ hₛ)
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))
local notation "fieldCost" X:arg y:arg => stageFieldBound C n KE (FlowNumbers.rate ν) ϑbox δn
  (ROperationParams.δ' P) (sc y) (DomainSeq.spacingAt old y) (DX X y) (dj X y) (tail X)
local notation "coeff" => Exists.choose (And.right (Exists.choose_spec
  (IsThirdRowComparison.exists_stage_average hr₁ hG₁ (Scales.L (CubeSystem.toScales C)))))
local notation "r₀" => ς * ratio + ω + δn

variable (h𝒳 hL 𝔫 Y₁ Y₂ Y₃ ν Z 𝒬 ε εs Q ς sh m₂ qE KE δmax tail DX dj aX B A h₀ v) in
/-- `eq:third-configuration` and (i)–(iv) of `prop:third-configuration`.
The component estimate retains the modulus of the stage field. At a row
meeting a cut-off it uses majorants over both cells and the uncovered
ends. The frame error is measured at the block centres. -/
def ThirdConfigurationBounds (C₃₁ : ℝ) (bound : Site C.size → ℝ)
    (W₂ : Config N C.size) (surface : ThirdSurfaceFields N C) (J : LinkArgument N C.toScales)
    (w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (y : Form1 N C.size)
    (k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop :=
    EqOnBondsIn (𝔖₁).Y c₁ ((expMul (C.spacing 0 : ℂ) y B.config).gauge k) ∧
    (∀ z ∈ (𝔖₁).Y,
      unitNorm V₁ y ((𝔖₁).D.spacingAt z) z ≤
        2 * fl * (bound z + (𝔖₁).weightedUnitNorm ν.rate V₁ J.inner z +
          cl * (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate V₁ J.outer z +
            (𝔖₁).dataNorm ν.rate J.exponent z)) ∧
    (∀ μ x, x ∉ siteNbhd hole (8 * C.L ^ mc * C.L ^ hₛ) → (∀ X ∈ 𝒳, χ X x = 0) →
      J.inner μ x = 0) ∧
    (∀ x ∈ (𝔖₁).Y, x ∈ near₉ → unitNorm Z.base.toConfig J.inner ((𝔖₁).D.spacingAt x) x +
      (𝔖₁).unitHolder β Z.base.toConfig J.inner x ≤ C₃₁ * r') ∧
    (∀ X ∈ 𝒳, ∀ x ∈ (𝔖₁).Y, χ X x ≠ 0 →
      unitNorm Z.base.toConfig J.inner ((𝔖₁).D.spacingAt x) x +
        (𝔖₁).unitHolder β Z.base.toConfig J.inner x ≤ C₃₁ *
          (fieldCost X x + (𝔖₁).unitHolder β Z.base.toConfig (aX X) x)) ∧
    (∀ i hi b, ¬ h𝒳.IsThirdExponentBond hL χ i hi b → J.exponent i b.1 b.2 = 0) ∧
    (∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → (∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0) →
      ‖J.exponent i b.1 b.2‖ ≤ C₃₁ *
        (if b ∈ C.bondsMeeting i hi near₉ then r' else ς * C.spacing i / C.spacing n + δn)) ∧
    (∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → ∀ X ∈ 𝒳, (∃ z ∈ C.bondCells hi b, χ X z ≠ 0) →
      ∀ r p : ℝ, 0 ≤ r → 0 ≤ p → (∀ x ∈ C.bondCells hi b, fieldCost X x ≤ r) →
      (∀ u ∈ ({b.2, b.2 + unit _ b.1} : Finset (Site (C.cellNum i))),
        (∀ z ∈ (C.cells i hi).sites u, χ X z = 0) →
        KE * (δn + (old).spacingAt ((C.cells i hi).centre u) / C.spacing n *
          Real.exp (-(1 / 2) * ν.rate * DX X ((C.cells i hi).centre u)) * ϑbox +
          P.depth * δmax) + tail X ≤ p) →
      ‖J.exponent i b.1 b.2‖ ≤ 68 * max (coeff * r) p) ∧
    (∀ x, ref₁ x ∈ G.carrier) ∧
    (∀ x ∈ (𝔖₁).Y, (w * ref₁⁻¹) (bc (𝔖₁).D'.toDomSeq x) ∈ G.complexified ∧
      ‖((w * ref₁⁻¹) (bc (𝔖₁).D'.toDomSeq x) : Mat) - 1‖ ≤ C₃₁ * (ς + m₂ + r') + qE) ∧
    (∀ b ∈ bondsIn K₂, surface.field b.1 b.2 ∈ G.lieC ∧
      (c₁) b.1 b.2 = ((expMul (C.spacing 0 : ℂ) surface.field 1).gauge surface.gauge) b.1 b.2) ∧
    (∀ x ∈ K₂, surface.gauge x ∈ G.complexified ∧
      unitNorm 1 surface.field (C.spacing hₛ) x + ‖(surface.gauge x : Mat) - 1‖ ≤ C₃₁ * r₀) ∧
    EqOnBondsIn (D₁ ∩ strip) ((expMul (C.spacing 0 : ℂ) J.inner W₂).gauge v)
      (expMul (C.spacing 0 : ℂ) surface.field 1)

variable {M : LinkMaps N C.toScales G} {g₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "d₂" => movedForm (C.spacing 0) y₂ (-𝒜)
local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ (FlowBase.form B) A₀
local notation "surfaceOf" F:arg => ThirdPairData.surfaceFields (ThirdPairData.withInside D F)
  (ThirdInsideFields.innerForm F) (ThirdInsideFields.realForm F) a₂ θ v
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config B)
local notation "rows₁" => Scales.complexAverages (CubeSystem.toScales C) c₁
local notation "B₁" => FlowBase.mk (FlowBase.config B) (FlowBase.form B) g₁
local notation "frame" F:arg => thirdTransformOn ℓ P 𝒳 mc
  (ThirdSurfaceFields.gauge (surfaceOf F)) v (thirdCellSites ℓ χ) kX continued
local notation "J₁" F:arg => thirdData h𝒳 hL 𝔫 (surfaceOf F) K₂ d₂ χ aX (frame F)
  rows₁ B₁ y₂ (ChainArguments.form₁ A) continued
local notation "size₁" => (1 + 3 * (68 * K')) * ϑ₅
local notation "outer₁" => AdF1 (fun x ↦ ((continued) x)⁻¹) H₁

/-- The nonempty case of `prop:third-configuration`, using the maps of the
term on either base. The centre is supplied by `IsThirdEvaluation.link_centre`
at the reference pair. The field and transformation are evaluations of the
same maps for all pairs. -/
theorem IsThirdEvaluation.third_configuration (p : evaluation)
    (hne : (ℓ.componentsIn 𝒳 D₁).Nonempty)
    {Hmax : ℝ} (hH : 0 ≤ Hmax) (hsum : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅)
    (hB : (𝔖₁).IsFlowBase hG₁ ν U₁ M.centre τ₀ B₁)
    (hboundary : ∀ x ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate
      V₁ outer₁ x ≤ Hmax)
    (hHs : C.toScales.IsSmallForm ((𝔖₁).collarBonds n D₁) (1 / 2048) outer₁)
    (hm : (𝔖₁).AreLinkMaps n D₁ hr₁ hG₁ ν ϑcol ϑf ϑ cl fl cg Cβ U₁ M)
    (hc : linkCentre) (j : stages) :
    1 ≤ 68 * K' ∧
    ∃ F : ThirdInsideFields G C.toScales,
      ℓ.IsThirdPairInside P 𝒳 Y₁ G β cost cr F.innerForm F.realForm (D.withInside F) ∧
      ∃ (w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (J : LinkArgument N C.toScales),
      w = frame F ∧ J = J₁ F ∧
      ThirdConfigurationBounds (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₁ := Y₁) (Y₂ := Y₂)
        (Y₃ := Y₃) (ν := ν) (Z := Z) (𝒬 := 𝒬) (ε := ε) (εs := εs) (Q := Q) (ς := ς)
        (sh := sh) (m₂ := m₂) (qE := qE) (KE := KE) (δmax := δmax) (tail := tail)
        (DX := DX) (dj := dj) (aX := aX) (B := B) (A := A) (h₀ := h₀) (v := v)
        (68 * K') 𝔪₂ W₂ (surfaceOf F) J w
        (M.eval τ₀ size₁ J).field
        (h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge J w) := by
  obtain ⟨F, hD, hI⟩ := p.exists_inside
  obtain ⟨g, out, hmem, hk⟩ := p.continuation
  have he := P.aStar_pos.le.trans p.realData
  have data := HasThirdAtPair.thirdPairInputs_of_gauge p.rows p.secondMaps p.firstOutput
    p.centreAt p.minimal p.boundary p.numbers p.support p.constants p.domain p.lower p.upper
    p.domains p.enlarge p.grid p.subset he p.a₀_eq p.average hne p.star p.log p.relative
    p.base p.argument p.first p.second p.small (p.small.trans p.mapSize) (fun _ _ ↦ p.outer _ _)
    p.strip p.rate p.positive le_rfl p.exponent.le p.box p.size p.flow p.holder p.diff
    p.gaugeSize p.flowSize hI hD p.near (mul_nonneg (Real.exp_pos _).le he) (P.δ'_pos n).le
    p.sh_nonneg le_rfl p.m_nonneg p.q_nonneg hH hsum hB hk (fun x _ ↦ hmem x)
    (fun _ _ ↦ p.outer _ _) p.field hboundary hHs hm hc p.reference p.source_nonneg
    p.source p.sourceSize p.gauge p.complex
  exact ⟨by linarith only [p.config.scale], F, hI, _, _, rfl, rfl,
    out.third_configuration_inputs p.config data j⟩

end CoreLean.WilsonLoop.Label.AreSmallOld
