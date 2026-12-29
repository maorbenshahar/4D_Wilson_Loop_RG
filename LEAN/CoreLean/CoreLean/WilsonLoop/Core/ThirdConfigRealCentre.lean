module

public import CoreLean.WilsonLoop.Core.ThirdConfigChainPair

/-!
# The real centre of the third link

## Main statement

* `IsChainCentreAt.third_link_centre_of_stages` gives the link centre at the
  averages of the real third field in the nonempty case.

## Implementation notes

On outer bonds the move by zero leaves the second configuration unchanged.
This avoids a regularity test on its extension through the hole. The comparison
with the reference field uses the two moves on the punctured domain.

## References

Core `prop:third-configuration`, “The link”, `lem:third-exists`, `lem:chain-link`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

section Numbers

private theorem exists_chart_size {u v a b f : ℝ} (hu : 0 < u) (hv : 0 < v) (ha : 0 < a)
    (hb : 0 < b) (hf : 0 < f) (M D : ℝ) :
    ∃ s > (0 : ℝ), s ≤ u ∧ s ≤ v ∧ s ≤ 1 ∧ M * s ≤ a ∧ 64 * D * s ≤ b ∧ 128 * D * s ≤ f := by
  simpa using exists_pos_forall_mul_le [(1, u), (1, v), (1, 1), (M, a),
    (64 * D, b), (128 * D, f)] (by simp [hu, hv, ha, hb, hf])

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ)

local notation "two" => DomainSeq.exists_complexAverage_eq_of_two_moves hr hG L
local notation "coef" => Exists.choose (And.right (Exists.choose_spec two))

/-- Choose the two thresholds of `prop:third-configuration` also within the
charts of `lem:minimiser-function` (iv). The same budget works over all
the real pairs, before choosing the lattice, domains or reference field. -/
theorem exists_third_centre_numbers (hL : 0 < L) {Cfl : ℝ} (hc : 0 ≤ Cfl)
    (Cβ : ℝ) {cg : ℝ} (hg : 0 ≤ cg) (C₂₈ κ KE : ℝ) {ϑ ϑf δ₂ : ℝ}
    (hϑ : 0 < ϑ) (hf : 0 < ϑf) (hδ : 0 < δ₂) :
    ∃ K₀ K ϑ₂ ϑ₅ d : ℝ, 1 ≤ 68 * K ∧ 0 < ϑ₂ ∧ ϑ₂ ≤ δ₂ ∧ 0 < ϑ₅ ∧
      ThirdConfigNumbers hr hG L Cfl Cβ cg C₂₈ κ KE ϑ K₀ K ϑ₂ ϑ₅ ∧
      68 * K * ϑ₅ ≤ d ∧ 64 * d ≤ G.exists_isMoveOn_of_mem_sup.choose ∧ 128 * d ≤ ϑf ∧
      ∀ t τ σ : ℝ, 0 ≤ t → 0 ≤ τ → 0 ≤ σ → t + τ + σ ≤ ϑ₂ →
        t ≤ (two).choose ∧ (1 + Cfl * σ) * τ + Cfl * σ + 68 * K * ϑ₅ ≤ (two).choose ∧
        coef * ((1 + Cfl * σ) * τ + Cfl * σ + 68 * K * ϑ₅) ≤ d := by
  obtain ⟨K₀, K, _, u, v, hK, rfl, hu, hu', hv, num⟩ :=
    exists_third_config_numbers hr hG L hL hc Cβ cg C₂₈ κ KE hϑ hδ
  have ha : 0 < (two).choose := (two).choose_spec.1
  have hb := (two).choose_spec.2.choose_spec.1
  have hG₀ := G.exists_isMoveOn_of_mem_sup.choose_spec.1
  let M := 1 + 2 * Cfl + 68 * K
  obtain ⟨s, hs, hsu, hsv, hs₁, hs₂, hs₃, hs₄⟩ :=
    exists_chart_size hu hv ha hG₀ hf M (coef * M)
  have hk := zero_le_one.trans hK
  have hk' : 0 ≤ K := zero_le_two.trans num.scale
  have hv' := mul_le_mul_of_nonneg_left hsv hk
  have hvK := mul_le_mul_of_nonneg_left hsv hk'
  have hMc : 68 * K * s ≤ M * s :=
    mul_le_mul_of_nonneg_right (by unfold M; linarith only [hc]) hs.le
  have hM := le_mul_of_one_le_left ((mul_nonneg hk hs.le).trans hMc) hb
  refine ⟨K₀, K, s, s, coef * (M * s), hK, hs, hsu.trans hu', hs, ?_,
    hMc.trans hM, by simpa only [mul_assoc] using hs₃, by simpa only [mul_assoc] using hs₄, ?_⟩
  · exact { num with
      source := hsu.trans num.source
      boundary := (mul_le_mul_of_nonneg_left hsu (by positivity)).trans num.boundary
      reference := hsu.trans num.reference
      move := hsu.trans num.move
      localSize := (mul_le_mul_of_nonneg_left hsv (hg.trans num.gauge)).trans num.localSize
      small := hvK.trans num.small
      stage_le := hvK.trans num.stage_le
      surfaceRadius := hvK.trans num.surfaceRadius
      box := hsv.trans num.box
      variationRadius := hsv.trans num.variationRadius
      boundaryRadius := hsv.trans num.boundaryRadius
      log := hv'.trans num.log
      form := hv'.trans num.form
      link := (mul_le_mul_of_nonneg_left hsv (by positivity)).trans num.link }
  intro t τ σ ht hτ hσ hsum
  have hτs : τ ≤ s := by linarith
  have hσs := mul_le_mul_of_nonneg_left (show σ ≤ s by linarith) hc
  have hcost : (1 + Cfl * σ) * τ + Cfl * σ + 68 * K * s ≤ M * s := by
    unfold M
    linarith only [hτs, hσs, mul_le_of_le_one_right (mul_nonneg hc hσ) (hτs.trans hs₁)]
  have htM : t ≤ M * s := by
    linarith only [hsum, hτ, hσ, hMc, le_mul_of_one_le_left hs.le hK]
  exact ⟨htM.trans hs₂, hcost.trans hs₂,
    mul_le_mul_of_nonneg_left hcost (zero_le_one.trans hb)⟩

end Numbers

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports
open AverageHolo SequenceIndex RetainedGauge RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {Cfl Cl cg e C₂₈ ϑcol ϑf ϑ t τ₀ ς β : ℝ} {Cβ : ℝ → ℝ}
  {Zr : MinimiserCentre G C.toScales}
  {B : FlowBase N C.toScales} {A : ℓ.ChainArguments N}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {θ χ₂ : Site C.size → ℝ} {𝔄 A₀ y₃ 𝒜 y₂ Hinner Hreal : Form1 N C.size}
  {u₀ v k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {D : ThirdPairData N C.toScales} {cr : Config N C.size} {ε : ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "χ" => thirdStageCutoffs ℓ P 𝒳 Y₁ hL
local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2

variable {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}

variable {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {c₉ B₈ ε₀ εs a₀ η b₀ bᵣ βr ϑ₁ aᵥ d : ℝ} {U₀ : GField G C.size}

local notation "s₀" => c₉ * ((CubeSystem.M C : ℝ)⁻¹ ^ 10)
local notation "J₂" => secondPairArgument ℓ P 𝒳 𝔫 R s₀ (BodyCentre.box 𝒵) Y₂ v A₀ θ B g₀ A y₃ k₃
local notation "output₂" => IsSecondOutput h𝒳 hL 𝔫 ν Y₃ Y₂ Zr Z (Label.supportPlus ℓ) Cfl Cl e C₂₈
  ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J₂ h 𝒜 E υ y₂ g₂ k₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "V₂" => GField.toConfig (SupportField.extend 1 U₂)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (Label.supportPlus ℓ) D₁ D₂ D₃ Z A
local notation "c₂" => secondConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (Label.supportPlus ℓ) D₂ D₃ Z A
local notation "Z₁" => Label.thirdLink (ROperationParams.toOperationParams P) 𝒳
  (StageNumbers.toBoundaryParams 𝔫) D₁ Z
variable {sh : ℝ}
  {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "d₂" => movedForm (C.spacing 0) y₂ (-𝒜)
local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ (FlowBase.form B) A₀
local notation "F₁" => ThirdPairData.surfaceFields D Hinner Hreal a₂ θ v
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F₁ K₂ d₂ χ aX
local notation "S₂" => LocalisedSetting.linkSource 𝔖₂ (FlowNumbers.rate ν) β V₂ 𝒜 E
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config B)
local notation "W₁" => expMul (C.spacing 0 : ℂ) inner₁ W₂

variable {KE ϑbox δn δmax qE ωh K : ℝ} {δ' : ℕ → ℝ}
  {ω : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {DX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {dj : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}
  {eX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "bounds" => IsThirdRowComparison.exists_stage_average
  (CubeTestParams.hr (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  (CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) C.L
local notation "radius" => Exists.choose bounds
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "r'" => ς * (C.spacing hₛ / C.spacing n) + sh + ωh + δn

local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 (ChainArguments.form₃ A) J₂
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "ref₂" => secondReference h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃ h₀ v

variable {K₀ κ e₃ tΛ ϑ₅ m₂ : ℝ}

local notation "ref₁" => thirdReference h𝒳 hL ref₂ v
local notation "r₀" => ς * (C.spacing hₛ / C.spacing n) + ωh + δn
local notation "rad" => thirdAverageRadius
  (CubeTestParams.hr (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  (CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) C.L
variable {Z₃ : MinimiserCentre G C.toScales}
  {Km : MinimiserConstants G 𝔫.cubeTest.r C.L}
  {Kd : BackgroundFieldNumbers}
  {T : Type*}
  {Q Qℝ : Set T}
  {u : T}
  {W : T → Config N C.size}
  {c : Finset (C.pi n ℓ.ord_le).Idx → T → Config N C.size}
  {a : Finset (C.pi n ℓ.ord_le).Idx → T → Form1 N C.size}
  {k : Finset (C.pi n ℓ.ord_le).Idx → T → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {σ₂ ϑ₂ : ℝ}

local notation "hr₁" => CubeTestParams.hr
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hG₁" => CubeTestParams.hG
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "Uᵣ" => GField.toConfig (ChainCentre.base Z)
local notation "Aᵣ" => pairArguments h𝒳 hL 𝔫 R s₀ 𝒵 Uᵣ f 0 0 0
local notation "Vn" => Data.averages hr₁ (ChainCentre.base Z) n
local notation "labSize" => IsSmallOld.exists_pairLabelData_eq Km hr₁ hG₁
local notation "avgSize" => exists_fieldAverage_extend_eq_complexAverage hr₁
  (Scales.L (CubeSystem.toScales C))

local notation "Zc" => MinimiserCentre.mk (Data.averages hr₁ (ChainCentre.field₁ Z))
  (ChainCentre.field₁ Z) (BackgroundFieldNumbers.Cd Kd * εs) (BackgroundFieldNumbers.B₆ Kd)
local notation "Vr" => pairThirdData h𝒳 hL 𝔫 R s₀ 𝒵 f Uᵣ 0 0 0 D₁ D₂ D₃ Z
local notation "moves" => DomainSeq.exists_complexAverage_eq_of_two_moves hr₁ hG₁
  (Scales.L (CubeSystem.toScales C))
local notation "cost" => (1 + Cfl * σ₂) * τ₀ + Cfl * σ₂
local notation "err" => 68 * K * ϑ₅
local notation "point" => thirdTransformAt ℓ P 𝒳 mc (ThirdSurfaceFields.gauge F₁) v χ kX k₂
local notation "block" => thirdTransform h𝒳 hL mc (ThirdSurfaceFields.gauge F₁) v χ kX k₂
local notation "avgBounds" => IsThirdRowComparison.exists_surface G C.L
local notation "avgCoeff" => Exists.choose (And.right (Exists.choose_spec avgBounds))
local notation "q₂" => C.spacing hₛ / C.spacing n * (C₂₈ * ς)
local notation "sizeAt" hK:arg => Exists.choose (exists_third_restriction_size (Kd := Kd) hK)

/-- The real centre for the link in `prop:third-configuration`. Read the refinement
regularity from any component of `lem:third-exists`. Use the second output and
the stage fields at the reference pair, with the boundary arguments set to zero.
The chart budget `d` majorises the row logarithms, the change of frame and
the cost of the two moves over the reference field. -/
theorem IsChainCentreAt.third_link_centre_of_stages
    (hZ : h𝒳.IsChainCentreAt hL 𝔫 R D₁ Y₂ Y₃ 𝒵 f Km Kd ν c₉ B₈ ϑ₁ aᵥ ε₀ εs t tΛ Z₃ Zr U₀ Z)
    (hK : Km.IsMinimalOrbit hr₁ hG₁) (hO : 𝔫.toBoundaryParams.IsOfMinimiser Km)
    (hS : HasSupportMovedMinimiser Km hr₁ hG₁ Kd)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hdom : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    {Y : Finset (Site C.size)} (hchain : ℓ.IsChainDomains 𝔫.toBoundaryParams 𝒳 D₁ D₂ D₃ Y)
    (hWp : D₁ ⊆ ℓ.chainNewSupport 𝒳) (he : 0 ≤ εs)
    (hν : ν.a₀v = Km.a₀v) (hν' : ν.a₁v = Km.a₁v)
    (hav : aᵥ ≤ rad) (hne : (ℓ.componentsIn 𝒳 D₁).Nonempty)
    (H : ∀ X ∈ ℓ.componentsIn 𝒳 D₁,
      h𝒳.HasThirdHypothesesOn hL 𝔫 D₁ X (f X).old Z₁ Vr a₀ (2 * P.aStar) η b₀ εs βr bᵣ)
    (ha : 2 * P.aStar ≤ sizeAt hK) (hη : 0 ≤ η)
    (hη' : η ≤ sizeAt hK) (hηr : η ≤ sizeAt hK * εs)
    (htavg : ϑ₁ ≤ (avgSize).choose) (haavg : aᵥ ≤ (avgSize).choose)
    (hstar : Kd.Cd' * (2 * P.aStar) ≤ Km.a₁v) (hsize : 2 * P.aStar ≤ (labSize).choose)
    (hB : ∀ X ∈ ℓ.componentsIn 𝒳 D₁, ∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ (labSize).choose)
    (hsmall : Km.B₃ * εs ≤
      (DomainSeq.exists_averagesAgree_of_restrict_eq_axialMinimiser hr₁ C.L).choose)
    (hA : A = Aᵣ) (h₂ : c₂ = Z.field₂.toConfig)
    (out : output₂)
    (hfirst : h𝒳.IsFirstOutput hL 𝔫 R s₀ ν Y₃ Y₂ 𝒵.box Z₃ Z ℓ.supportPlus Cfl Cl e C₂₈
      ϑbox τ₀ ς B 𝔄 A h₀ y₃ k₃)
    (h₂in : h𝒳.IsSecondArgument hL 𝔫 R s₀ ν Y₃ Y₂ 𝒵.box Zr Z t τ₀ tΛ ϑbox e₃ ς B g₀ 𝔄 A k₃)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀)
    (hbase : IsBaseRep 𝔖₃ hG₁ ν.βd τ₀ ((U₃).extend 1).toConfig B.form B.config)
    (hχ₂ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hh : h = ℓ.secondPairTransform P 𝒳 𝔫 R s₀ 𝒵.box v A k₃)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    (hg₀ : ∀ y ∈ (𝔖₁).Y, ‖(g₀ y : Mat) - 1‖ ≤ ς)
    (hGc : G.carrier ≤ G.complexified)
    (hU : IsReferenceField 𝔖₁ hG₁ t U₁)
    (hδ : 0 ≤ ν.rate) (hC : Real.exp (8 * C.L * ν.rate) ≤ Cfl) (hCl : 0 ≤ Cl) (he₀ : 0 ≤ e)
    (hβ₀ : 0 < β) (hβd : β ≤ ν.βd) (hd' : ν.βd ≤ 1)
    (he₃ : 0 ≤ e₃) (hτ₀ : 0 ≤ τ₀) (hϑ : 0 ≤ ϑbox) (hcβ : 0 ≤ Cβ β) (hc₂₈ : 0 ≤ C₂₈)
    (hg : 0 ≤ cg) (htcol : 0 ≤ ϑcol) (hgcol : cg * ϑcol ≤ 1 / 4)
    (hfl : Cfl * ϑcol ≤ min 1 (radius / 2))
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr Hinner Hreal D) (hD : D.third = c₁)
    (hsh : ∀ x ∈ (𝔖₁).Y, x ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ x ≤ sh)
    (hω : 0 ≤ ωh) (hδn : 0 ≤ δn) (hsh₀ : 0 ≤ sh) (heps : ε ≤ κ * r₀)
    (hm₂ : 0 ≤ m₂) (hq : 0 ≤ qE)
    (hm : ∀ x ∈ (𝔖₁).Y, 𝔪₂ x ≤ m₂)
    (hsum : C.M * ς + m₂ + r' + qE ≤ ϑ₅)
    (hσ : 0 ≤ σ₂) (hsrc : ∀ x ∈ (𝔖₂).Y, S₂ x ≤ σ₂)
    (hsource : t + τ₀ + σ₂ ≤ ϑ₂)
    (ht : t ≤ (moves).choose) (hcost : cost + err ≤ (moves).choose)
    (hmov : (moves).choose_spec.2.choose * (cost + err) ≤ d)
    (hd : err ≤ d) (hsup : 64 * d ≤ G.exists_isMoveOn_of_mem_sup.choose) (hf : 128 * d ≤ ϑf)
    (num : ThirdConfigNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L Cfl (Cβ β) cg C₂₈ κ KE ϑ K₀ K ϑ₂ ϑ₅)
    (j : ThirdStageInputs
     (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₁ := Y₁) (ν := ν) (Z := Z) (B := B) (y₂ := y₂)
     (k₂ := k₂) (aX := aX) (R := R) (s := s₀) (kX := kX) (KE := KE) (ϑbox := ϑbox) (δn := δn)
     (δmax := δmax) (qE := qE) (δ' := δ') (ω := ω) (DX := DX) (dj := dj) (eX := eX) (𝒵 := 𝒵)
     (f := f) (U := Uᵣ) (eMc := mc) (Km := Km) (Kd := Kd) (hr := hr₁) (hG := hG₁) (c₉ := c₉)
     (B₈ := B₈) (ε₀ := ε₀) (Wn := Vn) (Q := Q) (Qℝ := Qℝ) (u := u) (W := W) (c := c) (a := a)
     (k := k)) :
    (𝔖₁).IsLinkCentre hr₁ hG₁ ν ϑf U₁ ref₁ Zc := by
  subst A
  obtain ⟨hc, hloc, hsupp₁, hz, hp, hdef, hreg, -⟩ := hZ.third_restriction_of_rows
    hK hO hS hY h1 hn hWp he hν hav hne H ha hη hη' hηr
  have hreal := hZ.third_config_at_centre hK hO j.h𝔫 h1 hn hν hν' hdom hchain hS hWp he
    htavg haavg hstar hsize hB h₂
  have hmin := third_refinement_minimiserHyp (h𝒳 := h𝒳) (hL := hL) hK hO hY h1 hn
  have hres := (H _ hne.choose_spec).averages_refinement
  rw [inter_chainOuterRegion_inter_eq (P := P) (h𝒳.sdiff_chainNbhd_subset_supportPlus hWp)] at hres
  have hagree :=
    (DomainSeq.exists_averagesAgree_of_restrict_eq_axialMinimiser hr₁ C.L).choose_spec.2
      rfl hmin.toMinimiserUniquenessHyp hc Km.B₃_nonneg he (Kd.le_of_Cd'_mul_le he hZ.star_le)
      hsmall hres hreg.restrict_field
  rw [← hν, ← hν'] at hreg
  have hρ : ν.radius ≤ Kd.Cd * εs := hZ.isFirstCentre.radius_le.trans_eq
    hZ.isThirdCentreAt.isCentreAt.radius_eq
  have hbd : Kd.B₆ = ν.bound :=
    hZ.isThirdCentreAt.isCentreAt.bound_eq.symm.trans hZ.isFirstCentre.bound_eq
  have hc₂ := (hK.minimiserHyp_secondSetting j.h𝔫.toUsesMinimiserConstants
    hO.R₂_mul_M₁_le h𝒳 hL h1 hn hdom.second.isConn hdom.second.subset_of_nonempty_inter).hasCollar
  have hc₃ := (hK.minimiserHyp_firstSetting j.h𝔫.toUsesMinimiserConstants
    hO.R₂_mul_M₁_le h𝒳 hL Y₃).hasCollar
  have hWp₂ : (𝔖₂).Y ⊆ ℓ.supportPlus := h𝒳.sdiff_chainNbhd_subset_supportPlus
    ((unionSites_mono hdom.second_subset_first).trans hdom.subset_union_treatedRegion)
  have hdomains := Label.AreConfigDomains.mk hY hdom.second h₁₂
    ((unionSites_mono hdom.second_subset_first).trans hdom.subset_union_treatedRegion)
  have hsub := hdomains.second_subset_first
  have ht₀ := hZ.isFirstCentre.nonneg hdom.first.isConn.nonempty
  have htΛ := hZ.tΛ_nonneg
  have hsz := h₂in.sizes_le hdom.first.isConn.nonempty ht₀ he₃
  have hϑς : ϑbox ≤ ς := by linarith only [hsz, hτ₀, htΛ]
  have hς := hϑ.trans hϑς
  have hCfl : 1 ≤ Cfl := (Real.one_le_exp_iff.2 (by positivity)).trans hC
  have hC₀ := zero_le_one.trans hCfl
  have hk₀ := hg.trans num.gauge
  have hscale := (le_mul_of_one_le_left (show 0 ≤ 10 * (512 * K₀) by positivity)
    (avgBounds).choose_spec.2.choose_spec.1).trans num.crossing
  have hK₀ : K₀ ≤ K := by linarith only [hscale, hk₀]
  have hk₀K := hk₀.trans hK₀
  have hrho := (div_pos (C.spacing_pos hₛ) (C.spacing_pos n)).le
  have hr : 0 ≤ r' := by positivity
  have htot : ς + m₂ + r' + qE ≤ ϑ₅ := by
    linarith only [hsum, le_mul_of_one_le_left hς C.one_le_cast_M]
  have h₅ : 0 ≤ ϑ₅ := le_trans (by positivity) htot
  have herr : 0 ≤ err := by positivity
  have hsmall₀ := (mul_le_mul_of_nonneg_left
    (show ς + r' ≤ ϑ₅ by linarith only [htot, hq, hm₂]) hk₀).trans num.localSize
  obtain ⟨h₀', he', -, hkr, h7, hss⟩ := h₂in.third_surface_sizes hdom.first.isConn.nonempty
    ht₀ he₃ hτ₀ htΛ hϑ hC₀ hcβ hc₂₈ hω hδn hm₂ hsh₀ heps num.inside num.flow hsmall₀
  have hε : ε ≤ 1 / 131072 := by linarith only [he', hkr]
  have hβ := hβd.trans hd'
  obtain ⟨-, hχ, hsupp, hone, -, hdiff⟩ := (exists_third_stage_cutoffs ℓ P 𝒳 Y₁ hL).choose_spec
  have hY₂ := hdom.second
  have hsub' := hdom.second_subset_first
  have h₂₈ : 4 * C₂₈ ≤ K := by linarith only [hK₀, num.flow, hcβ, hc₂₈, hC₀]
  have hcG : 4 * cg ≤ K := by linarith only [num.gauge, hk₀, hscale]
  have hk₁ := one_le_two.trans num.scale
  have hle := (le_mul_of_one_le_left (show 0 ≤ KE + 1 by linarith only [j.hKE])
    (bounds).choose_spec.2.choose_spec.1).trans num.average
  have ht₂ : t ≤ ϑ₂ := by linarith only [hsource, hσ, hτ₀]
  have hςθ : ς ≤ ϑ₅ := by linarith only [htot, hm₂, hr, hq]
  have hvar := (show tΛ ≤ ς by linarith only [hsz, hτ₀, hϑ]).trans hςθ
  have ha₀ := hν.symm ▸ Km.a₀v_pos.le
  -- Both cell averages are computed in the same frame, including at the plateau.
  have hframe : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∈ ℓ.toDomainSeq.layerBonds i hi → ∀ X ∈ 𝒳, (∃ z ∈ C.bondCells hi b, χ X z ≠ 0) →
      ∃ cX, C.complexAverages Z.field₁.toConfig i b.1 b.2 = C.complexAverages cX i b.1 b.2 ∧
        EqOnBondsIn (C.bondCells hi b) cX ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X)) := by
    intro i hi b hb hy hl X hX ht
    obtain ⟨y, hyb, hy'⟩ := ht
    have hXY := (hsupp X hX y hy').1
    obtain ⟨hv, hv', ha', hk'⟩ := j.hval X hX hXY
    rw [← hreal, ← ha', ← hk', ← j.hw]
    exact hv.thirdConfig_frame j.hu hv' (j.hZ X hX hXY) j.h𝔫 j.hν j.hν' j.hcd j.hB₆
      (j.hx X hX hXY) hloc ha₀ hz hp hdef hsupp₁ j.hR (hsupp X hX) hb hy hl ⟨y, hyb, hy'⟩
  have hframe' := hframe
  rw [← hreal] at hframe'
  have hbox (X) (hX : X ∈ 𝒳) (hXY : X ⊆ Y₁) :=
    hfirst.hasThirdBoxData (hX := hX) (hXY.trans (hsub.trans hsub')) (j.hf X hX hXY)
  have hmove : (1 + Cfl * ϑcol) * τ₀ + Cfl * ϑcol ≤ radius := by
    obtain ⟨h1, h2⟩ := le_min_iff.mp hfl
    have hmul := mul_le_mul_of_nonneg_right (show 1 + Cfl * ϑcol ≤ 2 by linarith only [h1]) hτ₀
    linarith only [hmul, h2, ht₀, hσ, hsource, num.move]
  -- On exceptional bonds the logarithm costs at most 68 times the comparison.
  have hrows : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → ∃ u, 68 * u ≤ err ∧
        IsThirdRowComparison G u
          ((C.complexAverages Z.field₁.toConfig).transform (fun x ↦ ((block) x)⁻¹) i b.1 b.2)
          (C.complexAverages W₁ i b.1 b.2) := by
    let p := 512 * K₀ * (r')
    have hp₀ : 0 ≤ p := by unfold p; positivity
    have hprice : avgCoeff * (10 * p) ≤ K * r' := by
      simpa only [p, mul_assoc] using mul_le_mul_of_nonneg_right num.crossing hr
    have hten : 10 * p ≤ K * ϑ₅ :=
      ((le_mul_of_one_le_left (by positivity) (avgBounds).choose_spec.2.choose_spec.1).trans
        hprice).trans (mul_le_mul_of_nonneg_left (by linarith only [htot, hς, hm₂, hq]) hk₀K)
    have hdn : δn ≤ 1 / 2 := by
      linarith only [htot, hς, hm₂, hq, mul_nonneg hς hrho, hsh₀, hω, num.small,
        le_mul_of_one_le_left h₅ hk₁]
    have h₂ : 2 * (2 * ((1 + Cfl) * sh) + q₂) ≤ p := by
      have hq₂ : q₂ ≤ K₀ * (r') := by
        rw [show q₂ = C₂₈ * (ς * (C.spacing hₛ / C.spacing n)) by ring]
        exact mul_le_mul (by linarith only [num.flow, hcβ, hC₀, hc₂₈])
          (by linarith only [hsh₀, hω, hδn]) (by positivity) hk₀
      have hsh' : (1 + Cfl) * sh ≤ K₀ * (r') :=
        mul_le_mul (by linarith only [num.flow, hcβ, hc₂₈])
          (by linarith only [mul_nonneg hς hrho, hω, hδn]) hsh₀ hk₀
      unfold p
      linarith only [hq₂, hsh', mul_nonneg hk₀ hr]
    have hst : KE * ς + qE ≤ radius := by
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left htot hk₀K).trans num.stage_le)
      linarith only [mul_le_mul_of_nonneg_right hle hς, hς, mul_nonneg hk₀K hr,
        mul_nonneg hk₀K hm₂, le_mul_of_one_le_left hq hk₁]
    intro i hi b hb hy hE
    rw [← hreal]
    obtain ⟨u, hu, hu'⟩ := out.third_comparisons hY hY₂ hsub h₁₂ hn hc C.two_le_mT hU ht₀
      (by linarith only [ht₂, num.move, ht₀]) hmove hbox ((hϑς.trans hςθ).trans num.box) hdn
      hloc ha₀ hz hp hdef hsupp₁ hWp₂ hc₂ hh hk hF.gauge_mem hGc hg htcol hgcol hI hD hχ₂ hδ hC₀
      hsh₀ hβ hsh hε (by unfold p; linarith only [he']) hp₀
      (mul_le_mul (by linarith only [num.gauge, hk₀])
        (by linarith only [mul_nonneg hς hrho, hω, hδn]) hsh₀ (by positivity))
      (by positivity) h₂ (by linarith only [hten, num.small]) (hten.trans num.surfaceRadius)
      hsupp j.hstageB hframe' hχ j.ha j.heX j.hKE j.hdist j.hdj hϑ hϑς hδn j.hmax j.hδ' j.hqE
      hq hω hst num.scale num.average hprice i hi b hb hy hE
    rw [mul_assoc (68 : ℝ) K]
    exact ⟨u, mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left (by linarith only [htot, hm₂]) hk₀K)) (by norm_num), hu'⟩
  -- Compare the gauge at the centres, then the two moves and the data on each row.
  refine third_link_centre (h := point) (W := W₁) hreg hρ hbd hc hF.gauge_mem
    (secondReference_mem hF.gauge_mem) (herr.trans hd)
    (by linarith only [hsup, G.exists_isMoveOn_of_mem_sup.choose_spec.2.1]) hsup hf ?_ ?_ ?_
  · intro x hx
    have herror := out.third_error_at («a₂» := a₂) hY hY₂.subset_of_nonempty_inter hsub hsub'
      h₁₂ hdom.enlargeSites_subset hc hc₂ hc₃ hZ.isFirstCentre.isReferenceField
      (ht₂.trans num.reference) hZ.isFirstCentre.chainStep_eq_one hF hh hk hg₀ hGc hδ hCfl hCl he₀
      htΛ (hvar.trans num.variationRadius) (by linarith only [hsz, hτ₀, hϑ]) hI j.hstageB
      (fun X hx y hy _ ↦ j.heX X hx y hy) hsupp j.hdist j.hqE hk₁ h₂₈ hcG num.variation j.hKE
      (by linarith only [hle]) (h7.trans (mul_le_mul_of_nonneg_right hK₀ (by positivity)))
      hϑ hϑς hδn j.hmax hm₂ hr hq le_rfl (by simpa only [add_zero] using hsum)
      (by linarith only [num.small]) hm x hx
    refine herror.2.trans (le_trans ?_ hd)
    linarith only [mul_le_mul_of_nonneg_left htot (show 0 ≤ 68 * K by positivity),
      le_mul_of_one_le_left hq (show 1 ≤ 68 * K by linarith only [hk₁])]
  · obtain ⟨A', hW, hA'⟩ := third_prelink_move (Y₁ := Y₁) hsub out.collarFlow
      (fun z hz ↦ (LocalisedSetting.weightedUnitNorm_add_dataNorm_le_linkSource hδ).trans
        (hsrc z hz))
    have hσ' : (1 + 2 * Cfl) * σ₂ ≤ 1 / 1024 :=
      (mul_le_mul_of_nonneg_left (by linarith only [hsource, ht₀, hτ₀]) (by positivity)).trans
        (num.boundary.trans (min_le_right _ _))
    have hΨ := fun b hb ↦ out.third_surface_mem hY hsub hI hβ hε hδ hC₀ hsrc
      (by linarith only [hσ', mul_nonneg hC₀ hσ]) (by linarith only [hσ', hσ])
      (by linarith only [h₀', hτ₀, htΛ]) (d := b) hb
    refine third_centre_move (I := inner₁) hc hU ht₀ ht (by positivity) herr hcost hmov hW hA' ?_
    intro b hb
    refine ⟨thirdInner_mem_lieC (F := F₁) hG₁ hF.gauge_mem hΨ
      (fun X hx c hc _ ↦ j.ha X hx c hc) _ _, ?_⟩
    have hx := (𝔖₁).Y_subset_plusSites (mem_bondsIn.1 hb).1
    have hi := out.thirdInner_plus h1 hn hM hY₂.isConn hY₂.subset_of_nonempty_inter
      hY.subset_of_nonempty_inter hsub out.frame.isHoleCutoff hI hF hβ₀.le
      (by linarith only [hβd, hd']) hβ htΛ (by linarith only [h₀', hτ₀, mul_nonneg hc₂₈ hς])
      hε he' (fun _ hx hw ↦ out.firstFrame.thirdInner_surface h₂in out.collarFlow
        out.frame.isHoleCutoff hbase hY.subset_of_nonempty_inter hsub hsub' hI hF hδ hC₀
        hcβ hβ₀ hβd hd' ht₀ he₃ hτ₀ htΛ hϑ hc₂₈ hω hδn hsh₀ heps num.inside num.flow
        hsmall₀ hsh hx hw)
      j.hstageB hsupp (fun X hX x ↦ (abs_of_nonneg (hχ X hX x).1).trans_le (hχ X hX x).2)
      hdiff j.hKE hδ j.hdist j.hdj hϑ hϑς hδn j.hmax j.hδ' j.hqE hk₀ (by positivity) hr hq
      num.surface_le num.product hx
    exact (mul_norm_le_unitNorm (ℓ.toDomainSeq.spacingAt_pos _).le b.1).trans
      (hi.trans (mul_le_mul_of_nonneg_left (by linarith only [htot, hm₂]) (by positivity)))
  intro i hi b hb hy
  have hW := out.secondConfig.eq_gauge.mono (sdiff_subset_sdiff (unionSites_mono hsub) Subset.rfl)
  have hu : EqOnBondsIn K₂ Z.field₁.toConfig
      ((expMul (C.spacing 0 : ℂ) (F₁).field 1).gauge (F₁).gauge) := by
    rw [← hreal, ← hD]
    exact fun b hb ↦ (hI.field_mem_and_third_eq h𝒳 hY.subset_of_nonempty_inter a₂ θ v hG₁
      (by linarith only [hε]) hb).2
  have hw := out.gauge_thirdInner_on_strip («χ» := χ) (aX := aX) hY.subset_of_nonempty_inter
    hY₂.subset_of_nonempty_inter hsub hχ₂ hI hδ hC₀ hβ hε hsh hss
  obtain ⟨e, he, hr⟩ := third_centre_row (kX := kX) hY h1 hn hc out.frame.isHoleCutoff hW hu hw
    (fun X hx y hy ↦ (hsupp X hx y hy).2) hone herr (by linarith only [num.form]) num.log
    rfl hagree hb hy (by
      intro hd
      rw [← hreal]
      have hbdy := Label.AreSmallOld.third_boundary_average hY hc hloc ha₀ hz hp hdef hsupp₁ hd hy
      change C.complexAverages _ i b.1 b.2 = C.complexAverages
        (ℓ.toDomainSeq.gaugedMove 0 _) i b.1 b.2 at hbdy
      rw [DomainSeq.gaugedMove_zero] at hbdy
      exact hbdy) (hrows i hi b hb hy) (by
      intro hl hin _ X hX hstg
      have hx := C.centre_mem_bondCells_left hi b
      obtain ⟨z, hz, hdz⟩ := stage_plateau hl hin hstg hx
      have hcell := stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hz (hdz.trans (by omega))
        (x := (C.cells i hi).centre b.2) (by simp)
      have hXY := hY.subset_of_nonempty_inter.subset_of_mem_unionSites hX hcell.2.2
        (mem_sdiff.1 (Scales.mem_bondsWithin.1 hy).1).1
      exact hframe i hi b hb hy hl X hX ⟨_, hx,
        (hone X hX hXY _ ⟨z, hz, hdz⟩).trans_ne one_ne_zero⟩) (by
      intro hl ho hbox _
      rw [← hreal]
      exact out.secondConfig.thirdConfig_average_plain (unionSites_mono hsub) hWp₂ hc₂ hloc
        ha₀ hz hp hdef hb hy hl ho hbox)
  exact ⟨e, he.trans hd, hr⟩

end CoreLean.WilsonLoop.Label.AreSmallOld
