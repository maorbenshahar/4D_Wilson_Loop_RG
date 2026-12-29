module

public import CoreLean.WilsonLoop.Core.ThirdConfigChainPair
public import CoreLean.WilsonLoop.Core.ThirdInsideApply
public import CoreLean.WilsonLoop.Core.ThirdInsideGlue

/-!
# Interior fields at the evaluation pair

Apply `prop:third-inside` to the rows in `lem:third-exists` on each
component and glue the results for `prop:third-configuration`.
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
local notation "Z₁" => Label.thirdLink (ROperationParams.toOperationParams P) 𝒳
  (StageNumbers.toBoundaryParams 𝔫) D₁ Z
local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (Label.supportPlus ℓ)
  D₁ D₂ D₃ Z A
local notation "supp" => D₁ ⊓ Label.chainNewSupport ℓ 𝒳
local notation "cr" => GField.toConfig (SupportField.extend 1
  (SupportField.restrict supp (ChainCentre.field₁ Z)))
local notation "ratio" => C.spacing hₛ / C.spacing n
local notation "realSize" => 2 * (ThirdExistsNumbers.straight 𝒬 *
  (MinimiserConstants.B₃ K * (2 * ROperationParams.aStar P)) +
  (ϑbox * ratio + ROperationParams.δ' P n))

variable {Q : ComparisonConstants} {c Kh a ρi C₁ C₂ C₃ Cd cR CR κ β : ℝ} {m : ℕ}

local notation "distₕ" => (C.L : ℝ) * C.M * C.R (hₛ + 1)
local notation "ω" => Real.exp (-(ComparisonConstants.δ₂ Q * distₕ / 32)) * εs
local notation "cost" => κ * (ς * ratio + ω + ROperationParams.δ' P n)

local notation "boxSize" => 2 * ((C.L : ℝ) ^ 2 *
  (MinimiserConstants.B₃ K * (2 * ROperationParams.aStar P)))

/-- Test the local reference on the box averages at the smaller of the
centre size and the bound obtained from the actual regular data of
`lem:third-exists`. The logarithm and decay tests keep the centre size. -/
theorem HasThirdAtPair.inside_of_box_size
    (hp : pair) (hZ : centre) (hK : K.IsMinimalOrbit hr₁ hG₁)
    (hO : 𝔫.toBoundaryParams.IsOfMinimiser K) (hS : HasSupportMovedMinimiser K hr₁ hG₁ Kd)
    (h𝔫 : 𝔫.MinimiserSetting K hr₁ hG₁ mc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hQ : 𝒬.IsFor K hr₁ hG₁ mc ν) (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hY₃ : Y₃.Nonempty)
    (hWp : D₁ ⊆ ℓ.chainNewSupport 𝒳) (hB₈ : 0 ≤ B₈) (hε : 0 ≤ ε)
    (hB : B = ⟨expMul (C.spacing 0 : ℂ) S₀ U₀.toConfig, S₀, g₃⟩)
    (hA : A = args) (h₃ : in₃) (h₂in : in₂) (hς : C.M * ς ≤ 𝒬.small)
    (hH : ∀ d ∈ bondsIn (ℓ.boundaryLayer 𝔫.toBoundaryParams D₁), H₁ d.1 d.2 ∈ G.lieC)
    {U : Config N C.size}
    (hstrip : ∀ x ∈ ℓ.boundaryStrip 𝔫.toBoundaryParams D₁,
      unitNorm U (AdF1 (fun x ↦ (k₂ x)⁻¹) H₁) (ℓ.toDomainSeq.spacingAt x) x ≤ 𝒬.small)
    (hhalf : ∀ X ∈ ℓ.componentsIn 𝒳 D₁, ℓ.IsBoxHalfRegular P X 𝔫 (f X).old)
    (hi : K.GivesThirdInside Q Kd.B₆ c Kh a ρi C₁ C₂ C₃ m hr₁ hG₁) (hm : m ≤ mc)
    (href : K.IsLocalReferenceConstants hG₁ mc cR CR) (ha : P.aStar ≤ a)
    (ha₀ : K.B₃ * (2 * P.aStar) ≤ Q.a₀) (ha₁ : 2 * P.aStar ≤ c)
    (haε : P.aStar ≤ εs) (he : εs ≤ K.a₁v)
    (hR : K.B₃ * min εs boxSize ≤ cR)
    (hCR : CR * (K.B₃ * min εs boxSize) ≤ WalkLocal.retainedVectorSchauderGaugeCutoff N)
    (hη : 𝒬.logBound ≤ c) (hηr : 𝒬.logBound ≤ Kd.Cd * εs)
    (hKh : 0 ≤ Kh) (hb : Kh * 𝒬.logBound ≤ Cd * εs)
    (ht : realSize ≤ ρi) (ht' : realSize ≤ Cd * εs)
    (hβ : 0 < β) (hβ' : β < 1) (h₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (h₃' : 0 ≤ C₃) (hCd : 0 ≤ Cd)
    (hκ : insideFactor β * max (max C₁ C₂) C₃ * (6 + Cd) ≤ κ)
    (D : ThirdPairData N C.toScales) (hD : D.third = c₁) :
    ∃ F : ThirdInsideFields G C.toScales,
      (D.withInside F).third = c₁ ∧
      ℓ.IsThirdPairInside P 𝒳 Y₁ G β cost cr F.innerForm F.realForm (D.withInside F) := by
  have hrows := (hp hB hA h₃ h₂in hς hH («V» := U) rfl hstrip ha₀).2
  have ha' := P.aStar_pos
  have he₀ := ha'.le.trans haε
  have hw := zero_le_one.trans hQ.one_le_boxMove
  have hϑ : 0 ≤ ϑbox := by positivity
  have hδ := (P.δ'_pos n).le
  have hratio := div_nonneg (C.spacing_pos hₛ).le (C.spacing_pos n).le
  have hϑς : ϑbox ≤ ς := by
    have ht₀ := hZ.isFirstCentre.nonneg hY₃
    have hs := h₂in.sizes_le hY₃ ht₀ (by positivity)
    linarith only [hs, h₃.nonneg hY₃, hZ.tΛ_nonneg]
  have hreg := (hZ.isThirdCentreAt.third_minimiserHyp hK hO hS hWp he₀ hZ.star_le).1
  have hg := 𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi
    (isUnion_unionSites (g := C.pi n ℓ.ord_le) Y₁)
  obtain ⟨W, hW⟩ := hO.exists_support_labelSeqOn_chainNewSupport h𝒳 hL hg
  have hreg' : (ℓ.labelSeqOn 𝔫.toBoundaryParams D₁).IsRegularCentre hr₁ hG₁
      supp K.a₀v K.a₁v Z₁ := by
    rw [inter_eq_left.2 hWp]
    exact hreg
  have hsmall : P.aStar ≤ min εs boxSize := by
    have h₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
    have hb' := le_mul_of_one_le_left (show 0 ≤ 2 * P.aStar by positivity) K.one_le_B₃
    have hL' := le_mul_of_one_le_left ((by positivity : 0 ≤ 2 * P.aStar).trans hb') h₁
    exact le_min haε (by linarith only [ha', hb', hL'])
  have hBR := mul_le_mul_of_nonneg_left hsmall K.B₃_nonneg
  have hcent := hZ.isThirdCentreAt.isCentreAt
  have hηz := hηr.trans_eq hcent.radius_eq.symm
  have hdist : 0 ≤ Q.δ₂ * distₕ := by have := Q.δ₂_pos; positivity
  have hall (X : {X // X ∈ 𝒳 ∧ X ⊆ Y₁}) : ∃ F : ThirdInsideFields G C.toScales,
      ℓ.IsThirdInside P X.val cr D.third F β cost (chainWidth C n P.toOperationParams / 4) := by
    have hX := h𝒳 _ X.property.1
    have hmem : X.val ∈ ℓ.componentsIn 𝒳 D₁ :=
      mem_componentsIn.2 ⟨X.property.1, unionSites_mono X.property.2⟩
    have hsub := (hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt
      (show 3 ≤ 10 by decide)).trans (unionSites_mono X.property.2)
    have hh := hrows _ hmem
    have hav : IsRegularData hr₁ (ℓ.boxHalfSeq P X.val 𝔫) (ℓ.oldNbhd X.val hₛ 3)
        (Data.averages hr₁ (Z₁).field) (min εs boxSize) := by
      rcases le_total εs boxSize with h | h
      · rw [min_eq_left h]
        exact hh.averages_box
      rw [min_eq_right h]
      exact (isRegularData_averages_thirdLink h𝔫 hO.L_mul_R₂_mul_M₁_le h𝒳 hL hg
        (by positivity) (h.trans he) hh.isRegularData hreg'.restrict_field).1 _ hmem
    obtain ⟨B', hreal⟩ := hh.exists_isThirdRealConfig
    have hmin := hi hm h𝔫 h𝔱 hL hX ha href (hBR.trans hR)
      ((mul_le_mul_of_nonneg_left hBR href.nonneg).trans hCR) (hhalf _ hmem) hsub W
      (by positivity : 0 ≤ 2 * P.aStar) ha₁ hQ.logBound_pos.le hη
      (ha'.le.trans hsmall) ((min_le_left _ _).trans he) hR hCR
    rw [hW] at hmin
    obtain ⟨F, -, -, -, hF⟩ := hmin hreg' hh.isRegularData hav
      hcent.bound_eq hηz hreal ht (by positivity)
    have hsize := third_inside_bounds hβ hβ' h₁ hC₂ h₃' hCd hϑ hϑς hratio hdist he₀ hδ haε
      ((mul_le_mul_of_nonneg_left hh.rows_mem.2 hKh).trans hb) ht' κ hκ _ le_rfl
    rw [show Q.δ₂ * distₕ / 32 = Q.δ₂ / 32 * distₕ by ring,
      show Q.δ₂ * distₕ / 4 = Q.δ₂ / 4 * distₕ by ring] at hsize
    have hinside := (hF _ hh.rows_mem).2 (by positivity) hh.isInsideDatum hβ hβ'
      hsize.1 hsize.2.1 hsize.2.2
    rw [hh.retainedBackgroundMovedData_eq] at hinside
    rw [hD, show Q.δ₂ * distₕ / 32 = Q.δ₂ / 32 * distₕ by ring]
    subst A
    exact ⟨_, hinside⟩
  choose F hF using hall
  exact ⟨_, hD, h𝒳.isThirdPairInside_glue hY.subset_of_nonempty_inter hL D hF le_rfl
    (by omega)⟩

/-- The interior forms of `eq:third-inside` at the chain pair, with the common
bound from `eq:third-inside-bounds`. The real configuration is the restriction of
the field of the centre, the complex one the third configuration itself. Keep
the remaining frame and base data of `D` when inserting the new fields. -/
theorem HasThirdAtPair.inside
    (hp : pair) (hZ : centre) (hK : K.IsMinimalOrbit hr₁ hG₁)
    (hO : 𝔫.toBoundaryParams.IsOfMinimiser K) (hS : HasSupportMovedMinimiser K hr₁ hG₁ Kd)
    (h𝔫 : 𝔫.MinimiserSetting K hr₁ hG₁ mc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hQ : 𝒬.IsFor K hr₁ hG₁ mc ν) (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hY₃ : Y₃.Nonempty)
    (hWp : D₁ ⊆ ℓ.chainNewSupport 𝒳) (hB₈ : 0 ≤ B₈) (hε : 0 ≤ ε)
    (hB : B = ⟨expMul (C.spacing 0 : ℂ) S₀ U₀.toConfig, S₀, g₃⟩)
    (hA : A = args) (h₃ : in₃) (h₂in : in₂) (hς : C.M * ς ≤ 𝒬.small)
    (hH : ∀ d ∈ bondsIn (ℓ.boundaryLayer 𝔫.toBoundaryParams D₁), H₁ d.1 d.2 ∈ G.lieC)
    {U : Config N C.size}
    (hstrip : ∀ x ∈ ℓ.boundaryStrip 𝔫.toBoundaryParams D₁,
      unitNorm U (AdF1 (fun x ↦ (k₂ x)⁻¹) H₁) (ℓ.toDomainSeq.spacingAt x) x ≤ 𝒬.small)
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
    ∃ F : ThirdInsideFields G C.toScales,
      (D.withInside F).third = c₁ ∧
      ℓ.IsThirdPairInside P 𝒳 Y₁ G β cost cr F.innerForm F.realForm (D.withInside F) := by
  have h := mul_le_mul_of_nonneg_left (min_le_left εs boxSize) K.B₃_nonneg
  exact hp.inside_of_box_size hZ hK hO hS h𝔫 h𝔱 hQ hY hY₃ hWp hB₈ hε hB hA h₃ h₂in hς
    hH hstrip hhalf hi hm href ha ha₀ ha₁ haε he (h.trans hR)
    ((mul_le_mul_of_nonneg_left h href.nonneg).trans hCR) hη hηr hKh hb ht ht'
    hβ hβ' h₁ hC₂ h₃' hCd hκ D hD

end CoreLean.WilsonLoop.Label.AreSmallOld
