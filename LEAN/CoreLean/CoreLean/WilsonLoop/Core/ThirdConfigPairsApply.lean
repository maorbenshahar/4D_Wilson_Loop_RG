module

public import CoreLean.WilsonLoop.Core.BoundaryFieldFirst
public import CoreLean.WilsonLoop.Core.ThirdConfigPairs
public import CoreLean.WilsonLoop.Core.ThirdConfigPairsInside
public import CoreLean.WilsonLoop.Core.ThirdConfigPairsLinks

/-!
# From the move bound to the interior fields

Use the first condition of `eq:move-smallness` twice. It first allows
the evaluation of the second map. With the two evaluated links it gives
(c) of `prop:third-configuration`, `eq:third-smallness` and the strip
test of `eq:third-exists`. This last test uses the original second gauge.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open RetainedSmallField Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports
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

variable {Q : ComparisonConstants} {c Kh a ρi C₁ C₂ C₃ Cd cR CR κ : ℝ} {m : ℕ}

local notation "distₕ" => (C.L : ℝ) * C.M * C.R (hₛ + 1)
local notation "ω" => Real.exp (-(ComparisonConstants.δ₂ Q * distₕ / 32)) * εs
local notation "cost" => κ * (ς * ratio + ω + ROperationParams.δ' P n)

variable {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {χ₁ : Site C.size → ℝ} {r : ℕ → ℝ} {ν₁ KΛ ρ₁ qE K₂ s ϑ₂ ϑ₅ : ℝ}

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
local notation "u₀" => referenceTransform ℓ P 𝒳 𝔫 R s₀ (BodyCentre.box 𝒵) (ChainArguments.config A)
local notation "out₂" g:arg k:arg =>
  IsSecondOutput h𝒳 hL 𝔫 ν Y₃ Y₂ Zr Z (Label.supportPlus ℓ) fl cl e C₂₈
  ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ (LinkMaps.cutoff M₂) J₂ h₂ 𝒜 E₂
  (LinkMaps.factor M₂ J₂) y₂ g k
local notation "β" => FlowNumbers.βd ν
local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "V₂" => GField.toConfig (SupportField.extend 1
  (SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)))
local notation "S₂" => LocalisedSetting.linkSource 𝔖₂ (FlowNumbers.rate ν) β V₂ 𝒜 E₂
local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z fl cl e 𝔄 (ChainArguments.form₃ A) J₂
local notation "J₁" => thirdLinkArgument B y₂ k₂ H₁
local notation "J₃" => firstLinkArgument ℓ P 𝒳 𝔫 R s₀ (BodyCentre.box 𝒵) B 𝔄 H₃
local notation "sh" => 2 * K₂ * s
local notation "m₂" => secondBoundConst fl cl C₂₈ * s
local notation "δn" => ROperationParams.δ' P n
local notation "C₃'" => ThirdExistsNumbers.mapForm 𝒬
local notation "C₂₄" => ThirdExistsNumbers.boxMove 𝒬
local notation "ϑ₄" => min (ThirdExistsNumbers.small 𝒬) ϑ
local notation "H'" => LinkArgument.outer J₁

local notation "w" => 6 * C.L ^ mc * C.L ^ n

omit [NeZero N] [CompactSpace G.carrier] in
/-- The collar and the one-step neighbourhood read by the boundary norm
in `prop:third-configuration` lie in the punctured second domain. -/
private theorem collar_mem_second (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    {z x : Site C.size} (hz : z ∈ siteNbhd D₁ w) (hz' : z ∈ siteNbhd D₁ᶜ w)
    (hzx : dinf z x ≤ 1) : x ∈ (𝔖₂).Y := by
  obtain ⟨y₀, hy₀, hzy₀⟩ := mem_siteNbhd.1 hz
  obtain ⟨y₁, hy₁, hzy₁⟩ := mem_siteNbhd.1 hz'
  rw [dinf_comm] at hzx
  refine mem_sdiff.2 ⟨C.siteNbhd_subset_of_enlargeSites_subset hL
    𝔫.toBoundaryParams.eMc_add_two_le h₁₂ (mem_siteNbhd.2 ⟨y₀, hy₀,
      (dinf_triangle x z y₀).trans ?_⟩), fun hw ↦ ?_⟩
  · rw [mul_assoc] at hzy₀
    omega
  refine h𝒳.notMem_chainNbhd_of_forall_notMem (fun X hX hx ↦ ?_) (by norm_num) hw
  have hgap := Nat.mul_le_mul_right (C.L ^ n)
    (CubeSystem.six_mul_pow_add_two_le_M hL 𝔫.toBoundaryParams.eMc_add_two_le)
  have h₃ : C.M * C.L ^ n ≤ C.M * C.R n * C.L ^ n :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
  have h₄ := pow_pos C.L_pos n
  rw [add_mul] at hgap
  have hin (y) (hy : dinf z y ≤ w) : y ∈ (C.pi n ℓ.ord_le).unionSites X :=
    componentInterior_subset X (mem_componentInterior_of_dinf_le (d := 1) hx
      ((dinf_triangle x z y).trans (by omega)))
  exact mem_compl.1 hy₁ (unionSites_mono
    (hY.subset_of_nonempty_inter.subset_of_mem_unionSites hX (hin y₀ hzy₀) hy₀) (hin y₁ hzy₁))

/-- Source bounds, continuation of the gauge and `eq:third-inside` at the
evaluation pair. Only the outer form of the third argument occurs in
`HasMoveSources`. No data of the third link enter the proof. -/
theorem HasThirdAtPair.inside_of_moveSmallness
    (hp : pair) (hZ : centre) (hK : K.IsMinimalOrbit hr₁ hG₁)
    (hO : 𝔫.toBoundaryParams.IsOfMinimiser K) (hS : HasSupportMovedMinimiser K hr₁ hG₁ Kd)
    (h𝔫 : 𝔫.MinimiserSetting K hr₁ hG₁ mc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hQ : 𝒬.IsFor K hr₁ hG₁ mc ν) (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (hWp : D₁ ⊆ ℓ.chainNewSupport 𝒳) (hB₈ : 0 ≤ B₈)
    (hB : B = ⟨expMul (C.spacing 0 : ℂ) S₀ U₀.toConfig, S₀, g₃⟩)
    (hA : A = args) (h₃ : in₃) (h₂in : in₂)
    (hH : ∀ μ x, H₁ μ x ∈ G.lieC)
    (hDoms : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂) (hn : 1 ≤ n)
    (hmaps : twoMaps) (hsize : 𝒬.small ≤ 𝒬.mapSize)
    {u : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)} {s₃ : ℝ}
    (hbox : ℓ.IsFirstBoxes P 𝒳 𝔫 R s₀ Y₃ 𝒵.box Z A.config e s₃ u)
    (hmove : h𝒳.HasMoveSources hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ M₂.cutoff M₃.cutoff J₁ J₂ J₃ r ν₁)
    (hv : ν₁ ≤ 6) (hρ : 0 ≤ ρ₁) (hq : 0 ≤ qE) (hKΛ : 0 ≤ KΛ) (hΛ : tΛ ≤ KΛ * C.M * t)
    (hε : ε = 2 * r n + 2 * C₃' * ρ₁)
    (hσ : ς = h𝒳.chainSecondSize hL 𝔫 ν Y₂ Y₃ Z J₂ J₃ t τ₀ tΛ (ϑbox + e₃))
    (hk : 0 ≤ K₂) (hK₂ : secondLinkConst C.L ν.rate fl cl * max 1 (3 * C₂₈) ≤ K₂)
    (hs : 0 < s) (h₄ : s ≤ moveSecondThreshold 𝒬.mapRef ϑ₄ fl cl C₂₈)
    (h₀' : 5 * secondMoveConst C.L ν.rate fl cl * ((1 + 3 * C₂₈) * s) ≤ 1)
    (h₂' : (2 + 2 * K₂) * s ≤ ϑ₂) (h₅ : (4 + secondBoundConst fl cl C₂₈ + 2 * K₂) * s ≤ ϑ₅)
    (hE : moveSmallness C.M t τ₀ (r n) ρ₁ ω δn qE ≤ s / (1 + moveSecondConst KΛ C₂₄ B₈ C₃'))
    (hhalf : ∀ X ∈ ℓ.componentsIn 𝒳 D₁, ℓ.IsBoxHalfRegular P X 𝔫 (f X).old)
    (hi : K.GivesThirdInside Q Kd.B₆ c Kh a ρi C₁ C₂ C₃ m hr₁ hG₁) (hm : m ≤ mc)
    (href : K.IsLocalReferenceConstants hG₁ mc cR CR) (ha : P.aStar ≤ a)
    (ha₀ : K.B₃ * (2 * P.aStar) ≤ Q.a₀) (ha₁ : 2 * P.aStar ≤ c)
    (haε : P.aStar ≤ εs) (he : εs ≤ K.a₁v)
    (hR : K.B₃ * εs ≤ cR) (hCR : CR * (K.B₃ * εs) ≤ WalkLocal.retainedVectorSchauderGaugeCutoff N)
    (hη : 𝒬.logBound ≤ c) (hηr : 𝒬.logBound ≤ Kd.Cd * εs)
    (hKh : 0 ≤ Kh) (hb : Kh * 𝒬.logBound ≤ Cd * εs)
    (ht : realSize ≤ ρi) (ht' : realSize ≤ Cd * εs)
    (hβ : 0 < β) (hβ' : β < 1) (h₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (h₃' : 0 ≤ C₃) (hCd : 0 ≤ Cd)
    (hκ : insideFactor β * max (max C₁ C₂) C₃ * (6 + Cd) ≤ κ)
    (D : ThirdPairData N C.toScales) (hD : D.third = c₁) :
    C.M * ς ≤ 𝒬.small ∧
    (∀ x ∈ ℓ.boundaryStrip 𝔫.toBoundaryParams D₁,
      unitNorm V₁ H' (ℓ.toDomainSeq.spacingAt x) x ≤ 𝒬.small) ∧
    C.toScales.IsSmallForm ((𝔖₁).collarBonds n D₁) (1 / 2048) H' ∧
    (∀ x, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate V₁ H' x ≤ r n) ∧
    (∀ x ∈ (𝔖₁).plusSites, 𝔪₂ x ≤ m₂) ∧
    (∀ x, S₂ x ≤ sh) ∧ t + τ₀ + sh ≤ ϑ₂ ∧
    C.M * ς + m₂ + r n + (ς * ratio + sh + ω + δn) + qE ≤ ϑ₅ ∧
    (∃ g k, out₂ g k ∧ (∀ x ∈ (𝔖₂).Y, k x = k₂ x) ∧
      (∀ x ∉ (𝔖₂).Y, k x = 1) ∧ (∀ x, k x ∈ G.carrier ⊔ G.complexified) ∧
      C.toScales.IsSmallForm ((𝔖₁).collarBonds n D₁) (1 / 2048)
        (AdF1 (fun x ↦ (k x)⁻¹) H₁) ∧
      (∀ x, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate V₁
        (AdF1 (fun x ↦ (k x)⁻¹) H₁) x ≤ r n) ∧
      ∀ y, k y = h₂ (bc (𝔖₂).D'.toDomSeq y) * M₂.factor J₂ (bc (𝔖₂).D'.toDomSeq y) *
        (g y)⁻¹) ∧
    ∃ F : ThirdInsideFields G C.toScales,
      (D.withInside F).third = c₁ ∧
      ℓ.IsThirdPairInside P 𝒳 Y₁ G β cost cr F.innerForm F.realForm (D.withInside F) := by
  let j := J₁
  subst A
  have hY₃ := hDoms.first.isConn.nonempty
  have ht₀ := hZ.isFirstCentre.nonneg hY₃
  have hτ := h₃.nonneg hY₃
  have htΛ := hZ.tΛ_nonneg
  have hr := hmove.profile.nonneg n
  have hC := zero_le_one.trans hQ.one_le_mapForm
  have hC' := zero_le_one.trans hQ.one_le_mapConst
  have hw := zero_le_one.trans hQ.one_le_boxMove
  have he₀ : 0 ≤ ε := by rw [hε]; positivity
  have hω : 0 ≤ ω := mul_nonneg (Real.exp_pos _).le (P.aStar_pos.le.trans haε)
  have hd := (P.δ'_pos n).le
  have hς := (hmove.second_le_of_moveSmallness hv hKΛ hw hB₈ hC ht₀ hτ htΛ hρ hω hd hq
    hΛ hε hE).2.2.2
  rw [← hσ] at hς
  have hsmall : C.M * ς ≤ ϑ₄ := hς.trans (h₄.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hmap := (hsmall.trans (min_le_left _ _)).trans hsize
  obtain ⟨⟨b, hlinks⟩, hsrc, hexp⟩ :=
    hmaps.firstTwoLinks hQ hDoms hn hmove.profile.rate hB₈ he₀ ht₀ htΛ h₃ h₂in
      (le_min hmap (hsmall.trans (min_le_right _ _))) hbox
  obtain ⟨hM, hstrip, hHs, hbd, hm₂, hS₂, htest, hsum⟩ :=
    hmove.third_smallness (Λ₁ := { M₃.eval τ₀ b J₃ with argument := j, cutoff := χ₁ })
      hlinks hv hsrc hexp h₁₂ hKΛ hw hB₈ hC ht₀ hτ htΛ hρ hω hd hq hΛ hε rfl hσ
      hC' hk hK₂ hs h₄ h₀' h₂' h₅ hE
  have hM' := hM.trans (min_le_left _ _)
  have hstrip' := fun x hx ↦ (hstrip x hx).trans (min_le_left _ _)
  refine ⟨hM', hstrip', hHs, hbd, hm₂, hS₂, htest, hsum, ?_, ?_⟩
  · obtain ⟨g, k, hout, heq, hone, hmem, hk⟩ :=
      (hmaps.isSecondOutputMap h₃ h₂in hmap _ _ rfl rfl).extend_gauge (fun _ ↦ rfl)
    refine ⟨g, k, hout, heq, hone, hmem, ?_, ?_, hk⟩
    · intro b hb
      obtain ⟨-, hz, hz'⟩ := mem_filter.1 hb
      have hx := collar_mem_second (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) hY h₁₂ hz hz'
        ((dinf_self _).trans_le zero_le_one)
      simp only [AdF1, heq _ hx]
      exact hHs b hb
    · intro x
      refine (LocalisedSetting.unitNormOn_le_iff hr).2 fun z hz ↦ ?_
      have h := (LocalisedSetting.unitNormOn_le_iff hr).1 (hbd x) z hz
      obtain ⟨hz, hz'⟩ := mem_inter.1 hz
      have hw₀ : 1 ≤ w := Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos C.L_pos _))
        (pow_pos C.L_pos _)
      rw [unitNorm_congr_form (c' := (j).outer) (fun μ y hy ↦ ?_)]
      · exact h
      have hx := collar_mem_second (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) hY h₁₂
        (siteNbhd_mono subset_rfl hw₀ (mem_inter.1 hz).2) hz' hy
      simp only [AdF1, heq _ hx]
      rfl
  · exact hp.inside hZ hK hO hS h𝔫 h𝔱 hQ hY hY₃ hWp hB₈ he₀ hB rfl h₃ h₂in hM'
      (fun _ _ ↦ hH _ _) hstrip' hhalf hi hm href ha ha₀ ha₁ haε he hR hCR hη hηr hKh hb
      ht ht' hβ hβ' h₁ hC₂ h₃' hCd hκ D hD

end CoreLean.WilsonLoop.Label.AreSmallOld
