module

public import CoreLean.WilsonLoop.Core.ThirdConfigInputsCutoffs

/-!
# Choice of constants in the third configuration

## Main statements

* `exists_third_config_numbers` chooses the constants for the cut-offs,
  the charts and the link, given the coefficients of the preceding estimates.
* `IsSecondOutput.third_configuration_inputs` applies this choice to the
  hypotheses of `prop:third-configuration`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open AverageHolo

section Numbers

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ)

local notation "stage" => IsThirdRowComparison.exists_stage_average hr hG L
local notation "surface" => IsThirdRowComparison.exists_surface G L
local notation "chart" => DomainSeq.exists_moveChartAt G L
local notation "var" => DomainSeq.exists_norm_gauge_mul_inv_sub_one_le G L
local notation "cut" => 4 * (L : ℝ) ^ 4
local notation "λ₁" => Exists.choose (And.right (Exists.choose_spec stage))
local notation "λ₂" => Exists.choose (And.right (Exists.choose_spec surface))

/-- Simultaneous numerical tests in `prop:third-configuration`.
The first group covers the surface and the stage field, the second the
averages in (ii) and the gauge in (iii), and the last three the smallness
of the arguments of `lem:link-excess` and `lem:chain-link`, `form` that of
the forms at the bonds of `Y₁^∼`. -/
structure ThirdConfigNumbers (Cfl Cβ cg C₂₈ κ KE ϑ K₀ K ϑ₂ ϑ₅ : ℝ) : Prop where
  /-- Surface field, by `prop:third-inside` and `prop:second-configuration` (iv). -/
  inside : 7 * κ ≤ K₀
  flow : 1 + Cfl + Cβ + 1200 * (C₂₈ + 1) ≤ K₀
  gauge : cg ≤ K₀
  /-- Products and local moduli of `eq:third-objects`. -/
  scale : 2 ≤ K
  surface_le : 451800 * K₀ ≤ 68 * K
  product : (1 + cut) * (KE + 1) ≤ 68 * K
  modulus : 2 + 16 * cut ≤ 68 * K
  /-- Constants of `prop:relative-average-order` and the gauge variation. -/
  average : λ₁ * (KE + 1) ≤ K
  crossing : λ₂ * (10 * (512 * K₀)) ≤ K
  variation : 4 * (var).choose_spec.choose ≤ K
  /-- Charts used at the surface in (c) and for the real averages in (a). -/
  source : ϑ₂ ≤ 1
  boundary : (1 + 2 * Cfl) * ϑ₂ ≤ min (chart).choose (1 / 1024)
  reference : ϑ₂ ≤ regAvgSmallConst G r L
  move : ϑ₂ ≤ (stage).choose / 4
  /-- Radii for (i)–(iii) and the link after `eq:third-smallness`. -/
  localSize : K₀ * ϑ₅ ≤ 1 / 3100000
  small : K * ϑ₅ ≤ 1 / 1024
  stage_le : K * ϑ₅ ≤ (stage).choose
  surfaceRadius : K * ϑ₅ ≤ (surface).choose
  box : ϑ₅ ≤ (IsSmallOld.exists_boxPairReferenceAt_mem_sup G L).choose
  variationRadius : ϑ₅ ≤ (var).choose
  boundaryRadius : ϑ₅ ≤ (chart).choose
  log : 68 * K * ϑ₅ ≤ (exists_bondRows_mem_lieC G).choose
  form : 68 * K * ϑ₅ ≤ 1 / 2048
  link : (2 + 4 * (68 * K)) * ϑ₅ ≤ ϑ

/-- Fix the preceding coefficients (including the modulus at the chosen
exponent) and the two thresholds of `lem:link-excess` and `lem:chain-link`.
The choice of `C₃₁` and `ϑ₅` in `prop:third-configuration` is then uniform
in the lattice, the chain, its depth, the base and the pair. -/
theorem exists_third_config_numbers (hL : 0 < L) {Cfl : ℝ} (hc : 0 ≤ Cfl)
    (Cβ cg C₂₈ κ KE : ℝ) {ϑ δ₂ : ℝ} (hϑ : 0 < ϑ) (hδ : 0 < δ₂) :
    ∃ K₀ K C₃₁ ϑ₂ ϑ₅ : ℝ, 1 ≤ C₃₁ ∧ C₃₁ = 68 * K ∧ 0 < ϑ₂ ∧ ϑ₂ ≤ δ₂ ∧ 0 < ϑ₅ ∧
      ThirdConfigNumbers hr hG L Cfl Cβ cg C₂₈ κ KE ϑ K₀ K ϑ₂ ϑ₅ := by
  let K₀ := max (max (7 * κ) (1 + Cfl + Cβ + 1200 * (C₂₈ + 1))) (max 1 cg)
  have hi : 7 * κ ≤ K₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hf : 1 + Cfl + Cβ + 1200 * (C₂₈ + 1) ≤ K₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hg : cg ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hk₀ : 0 ≤ K₀ := zero_le_one.trans ((le_max_left _ _).trans (le_max_right _ _))
  let R := max (max 2 (2 + 16 * cut))
    (max (λ₁ * (KE + 1)) (max (λ₂ * (10 * (512 * K₀))) (4 * (var).choose_spec.choose)))
  obtain ⟨K, hK, _, hC, θ, hθ, hR, rfl, hscale, hprod, hloc, -, hlog, hform, ht⟩ :=
    exists_third_link_sizes (G := G) (Krow := R) (K₀ := K₀) (KE := KE) (κχ := cut) hϑ
  have hk := zero_lt_one.trans_le hK
  obtain ⟨⟨h₂, hχ⟩, h₁, hcross, hvar⟩ := by
    simpa only [R, max_le_iff] using hR
  obtain ⟨s, hs, -, -, hsu, hbd, -, -⟩ := exists_third_boundary_sizes G L Cfl K hc hK
  have ha := (stage).choose_spec.1
  have hb := (surface).choose_spec.1
  have hd := (chart).choose_spec.1
  have hu := regAvgSmallConst_pos G hr.pos hL
  have hv := (var).choose_spec.choose_spec.1
  have hx := (IsSmallOld.exists_boxPairReferenceAt_mem_sup G L).choose_spec.1
  let t := min (min δ₂ s) (min (regAvgSmallConst G r L) ((stage).choose / 4))
  let w := min (min θ (chart).choose) (min (var).choose
    (IsSmallOld.exists_boxPairReferenceAt_mem_sup G L).choose)
  let d := min w (min (1 / 1024) (min (stage).choose (surface).choose) / K)
  have hd₀ : 0 < d := by unfold d w; positivity
  have hdw : d ≤ w := min_le_left _ _
  have hdθ := hdw.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hdt : K * d ≤ min (1 / 1024) (min (stage).choose (surface).choose) :=
    (le_div_iff₀' hk).1 (min_le_right _ _)
  have hts : t ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨K₀, K, _, t, d, hC, rfl, by unfold t; positivity,
    (min_le_left _ _).trans (min_le_left _ _), hd₀, ?_⟩
  exact {
    inside := hi
    flow := hf
    gauge := hg
    scale := h₂
    surface_le := hscale
    product := hprod
    modulus := hχ.trans (le_mul_of_one_le_left hk.le (by norm_num))
    average := h₁
    crossing := hcross
    variation := hvar
    source := hts.trans hsu
    boundary := (mul_le_mul_of_nonneg_left hts (by positivity)).trans hbd
    reference := (min_le_right _ _).trans (min_le_left _ _)
    move := (min_le_right _ _).trans (min_le_right _ _)
    localSize := (mul_le_mul_of_nonneg_left hdθ hk₀).trans hloc
    small := hdt.trans (min_le_left _ _)
    stage_le := hdt.trans ((min_le_right _ _).trans (min_le_left _ _))
    surfaceRadius := hdt.trans ((min_le_right _ _).trans (min_le_right _ _))
    box := hdw.trans ((min_le_right _ _).trans (min_le_right _ _))
    variationRadius := hdw.trans ((min_le_right _ _).trans (min_le_left _ _))
    boundaryRadius := hdw.trans ((min_le_left _ _).trans (min_le_right _ _))
    log := (mul_le_mul_of_nonneg_left hdθ (by positivity)).trans hlog
    form := (mul_le_mul_of_nonneg_left hdθ (by positivity)).trans hform
    link := (mul_le_mul_of_nonneg_left hdθ (by positivity)).trans ht }

end Numbers

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports
open AverageHolo SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {Cfl Cl cg e C₂₈ ϑcol ϑf ϑ t τ₀ ς β : ℝ} {Cβ : ℝ → ℝ}
  {Zr : MinimiserCentre G C.toScales} {Wp : Finset (Site C.size)}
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
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

local notation "J₂" => secondPairArgument ℓ P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A y₃ k₃
local notation "output₂" => IsSecondOutput h𝒳 hL 𝔫 ν Y₃ Y₂ Zr Z Wp Cfl Cl e C₂₈ ϑcol ϑf
  ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J₂ h 𝒜 E υ y₂ g₂ k₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "V₂" => GField.toConfig (SupportField.extend 1 U₂)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "old" => chainOldSeq h𝒳 hL
local notation "near₉" => siteNbhd hole (9 * C.L ^ mc * C.L ^ hₛ)

local notation "lab" => Label.toDomainSeq ℓ
local notation "loc" => Label.labelSeqOn ℓ (StageNumbers.toBoundaryParams 𝔫) D₁
local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₁ D₂ D₃ Z A
local notation "c₂" => secondConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₂ D₃ Z A
local notation "Z₁" => Label.thirdLink (ROperationParams.toOperationParams P) 𝒳
  (StageNumbers.toBoundaryParams 𝔫) D₁ Z
local notation "V" => DomainSeq.linkData lab (ChainCentre.pairLabelData
  (ROperationParams.toOperationParams P) 𝒳 Z A D₁) (ChainArguments.form₁ A) c₂
local notation "supp" => D₁ ⊓ (Wp ⊔ Label.treatedRegion ℓ 𝒳)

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

local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))

variable {KE ϑbox δn δmax qE ωh K : ℝ} {δ' : ℕ → ℝ}
  {ω : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {DX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {dj : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}
  {eX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "bounds" => IsThirdRowComparison.exists_stage_average
  (CubeTestParams.hr (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  (CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) C.L
local notation "radius" => Exists.choose bounds
local notation "coeff" => Exists.choose (And.right (Exists.choose_spec bounds))
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "rows" => Scales.complexAverages (CubeSystem.toScales C) c₁
local notation "r'" => ς * (C.spacing hₛ / C.spacing n) + sh + ωh + δn

local notation "u₁" => thirdTransformOn ℓ P 𝒳 mc (ThirdSurfaceFields.gauge F₁) v
  (thirdCellSites ℓ χ) kX k₂

local notation "E₁" => thirdExponent h𝒳 hL χ u₁ rows W₁

local notation "fieldCost" X:arg y:arg => stageFieldBound C n KE (FlowNumbers.rate ν) ϑbox δn δ'
  (sc y) (DomainSeq.spacingAt old y) (DX X y) (dj X y) (ω X)

local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 (ChainArguments.form₃ A) J₂
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "ref₂" => secondReference h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃ h₀ v

local notation "variation" => DomainSeq.exists_norm_gauge_mul_inv_sub_one_le G (Scales.L
  (CubeSystem.toScales C))

variable {M : LinkMaps N C.toScales G} {g₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {Zc : MinimiserCentre G C.toScales} {K₀ κ e₃ tΛ ϑ₅ Hmax m₂ : ℝ}

local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "ref₁" => thirdReference h𝒳 hL ref₂ v
local notation "r₀" => ς * (C.spacing hₛ / C.spacing n) + ωh + δn
local notation "B₁" => FlowBase.mk (FlowBase.config B) (FlowBase.form B) g₁
local notation "J₁" => thirdData h𝒳 hL 𝔫 F₁ K₂ d₂ χ aX u₁ rows B₁ y₂ (ChainArguments.form₁ A) k₂
local notation "H" => AdF1 (fun x ↦ (k₂ x)⁻¹) (ChainArguments.form₁ A)
local notation "size₁" => (1 + 3 * (68 * K)) * ϑ₅

local notation "stage" X:arg => IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE
  (FlowNumbers.rate ν) ϑbox δn δmax δ' ω DX dj (GField.toConfig (ChainCentre.base Z)) X
local notation "rad" => thirdAverageRadius
  (CubeTestParams.hr (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  (CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) C.L
local notation "strip" => Label.chainStrip ℓ (ROperationParams.toOperationParams P) 𝒳
  (6 * C.L ^ mc * C.L ^ hₛ)

variable {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {U : Config N C.size}
  {H₁ H₂ H₃ : Form1 N C.size}
  {Z₃ : MinimiserCentre G C.toScales}
  {K₁ ς₃ : ℝ}
  {r : ℝ}
  {L eMc : ℕ}
  {Km : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers}
  {hr : G.IsLogRadius r}
  {hG : G.LieInput}
  {c₉ B₈ ε₀ : ℝ}
  {Wn : GField G (C.cellNum n)}
  {T : Type*}
  {Q Qℝ : Set T}
  {u : T}
  {W : T → Config N C.size}
  {c : Finset (C.pi n ℓ.ord_le).Idx → T → Config N C.size}
  {a : Finset (C.pi n ℓ.ord_le).Idx → T → Form1 N C.size}
  {k : Finset (C.pi n ℓ.ord_le).Idx → T → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {σ₂ ϑ₂ : ℝ}

/-- Inputs on the pair in `prop:third-configuration`. The domain and
argument are from `lem:third-exists`, the boxes, reference and first and
second configurations from `prop:first-configuration` and
`prop:second-configuration`. The complex and real interior forms `Hinner`,
`Hreal` of `eq:third-inside` are independent of the boundary arguments
`H₁`, `H₂`. Their bounds come from `prop:third-inside`. The majorants of the second source, boundary
and second field enter (a), (c) and `eq:third-smallness`. The boundary
form is also small on the collar of `Y₁`, as `lem:chain-link` needs
(`HasMoveSources.isSmallLinkArgument_third`).
The collars, maps, centre, minimiser restriction and gauge identities are
the inputs to `lem:chain-link`. We explicitly require the collar flow to
stay within the radius of the average comparison. -/
structure ThirdPairInputs : Prop where
  collarFlow : Cfl * ϑcol ≤ min 1 (radius / 2)
  hA : A = h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃
  hY : ℓ.IsConfigDomain 𝒳 Y₁
  hY₂ : ℓ.IsConfigDomain 𝒳 Y₂
  h1 : 1 ≤ hₛ
  hn : hₛ < n
  hM : 2 ≤ 𝔫.toBoundaryParams.M₁
  hsub : Y₁ ⊆ Y₂
  h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂
  h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃
  hδ : 0 ≤ ν.rate
  hC : Real.exp (8 * C.L * ν.rate) ≤ Cfl
  hCl : 0 ≤ Cl
  he : 0 ≤ e
  hχ₂ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂
  hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr Hinner Hreal D
  hD : D.third = c₁
  hsh : ∀ x ∈ (𝔖₁).Y, x ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ x ≤ sh
  h₂in : h𝒳.IsSecondArgument hL 𝔫 R s ν Y₃ Y₂ z Zr Z t τ₀ tΛ ϑbox e₃ ς B g₀ 𝔄 A k₃
  hsub' : Y₂ ⊆ Y₃
  hF : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀
  hbase : IsBaseRep 𝔖₃ 𝔫.cubeTest.hG ν.βd τ₀ ((U₃).extend 1).toConfig B.form B.config
  hβ₀ : 0 < β
  hβd : β ≤ ν.βd
  hd' : ν.βd ≤ 1
  ht₀ : 0 ≤ t
  he₃ : 0 ≤ e₃
  hτ₀ : 0 ≤ τ₀
  htΛ : 0 ≤ tΛ
  hϑ : 0 ≤ ϑbox
  hcβ : 0 ≤ Cβ β
  hc₂₈ : 0 ≤ C₂₈
  hω : 0 ≤ ωh
  hδn : 0 ≤ δn
  hsh₀ : 0 ≤ sh
  heps : ε ≤ κ * r₀
  hς : 0 ≤ ς
  hm₂ : 0 ≤ m₂
  hq : 0 ≤ qE
  hH₀ : 0 ≤ Hmax
  hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅
  hcol : (𝔖₁).D'.HasCollar (𝔖₁).Y
  hB : (𝔖₁).IsFlowBase 𝔫.cubeTest.hG ν U₁ M.centre τ₀ B₁
  hkX : ∀ x ∈ (𝔖₁).X, k₂ x ∈ G.carrier ⊔ G.complexified
  hH : ∀ b ∈ bondsIn (𝔖₁).X, A.form₁ b.1 b.2 ∈ G.lieC
  hm : ∀ x ∈ (𝔖₁).plusSites, 𝔪₂ x ≤ m₂
  hboundary : ∀ x ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate
      V₁ H x ≤ Hmax
  hHs : C.toScales.IsSmallForm ((𝔖₁).collarBonds n D₁) (1 / 2048) H
  hmaps : (𝔖₁).AreLinkMaps n D₁ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₁ M
  hc : (𝔖₁).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₁ ref₁ Zc
  hU : IsReferenceField 𝔖₁ 𝔫.cubeTest.hG t U₁
  hzbox : z = 𝒵.box
  hfirst : h𝒳.IsFirstOutput hL 𝔫 R s ν Y₃ Y₂ 𝒵.box Z₃ Z Wp Cfl Cl e K₁ ϑbox τ₀ ς₃ B 𝔄 A h₀ y₃ k₃
  hloc : (loc).HasCollar supp
  ha₀ : 0 ≤ ν.a₀v
  hz : 0 ≤ Z.bound
  hp : Z.HasSmallPolydisc ν.a₀v (thirdAverageRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L)
  hdef : (loc).IsMinimiserAtDefined 𝔫.cubeTest.hG supp ν.a₀v Z₁ V
  hsupp₁ : (𝔖₁).Y ⊆ supp
  hWp : (𝔖₂).Y ⊆ Wp
  hc₂ : (𝔖₂).D'.HasCollar (𝔖₂).Y
  hh : h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃
  hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹
  hσ : 0 ≤ σ₂
  hS : ∀ x ∈ (𝔖₂).Y, S₂ x ≤ σ₂
  hsource : t + τ₀ + σ₂ ≤ ϑ₂
  hc₃ : (𝔖₃).D'.HasCollar D₃
  hU₃ : IsReferenceField 𝔖₃ 𝔫.cubeTest.hG t U₃
  hax : ∀ y ∈ (𝔖₃).X, ∀ m < (𝔖₃).D.toDomSeq.sc y,
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG).chainStep 𝔫.cubeTest.hr
        ((U₃).extend 1) m y = 1
  hg₀ : ∀ y ∈ (𝔖₁).Y, ‖(g₀ y : Mat) - 1‖ ≤ ς
  hGc : G.carrier ≤ G.complexified
  hg : 0 ≤ cg
  htcol : 0 ≤ ϑcol
  hgcol : cg * ϑcol ≤ 1 / 4
  hres : EqOnBondsIn (𝔖₁).Y c₁ ((𝔖₁).D'.minimiserAt 𝔫.cubeTest.hG (𝔖₁).Y Zc rows)

/-- Component inputs to `prop:third-configuration`. The field, gauge,
distances and errors are from `lem:stage-frame` and (b). The box data,
label centre, chart sizes and definition of the label data belong to
`lem:third-exists`. The last fields identify the frame on the parameter
set with the given forms, gauge and configurations and require the
complex Lie algebra and group memberships used in (ii). -/
structure ThirdStageInputs : Prop where
  hstageB : ∀ X ∈ 𝒳, X ⊆ Y₁ → stage X
  hKE : 0 ≤ KE
  hdist : ∀ X ∈ 𝒳, ∀ x, 0 ≤ DX X x
  hdj : ∀ X ∈ 𝒳, ∀ x, ∀ j < n, 0 ≤ dj X x j
  hmax : 0 ≤ δmax
  hδ' : ∀ j < n, δ' j ≤ δmax
  hqE : ∀ X ∈ 𝒳, X ⊆ Y₁ → KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE
  hZ : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f Km Kd c₉ B₈ ε₀ Wn
  h𝔫 : 𝔫.MinimiserSetting Km hr hG eMc
  hν : 0 ≤ 𝔫.cubeTest.a₀v
  hν' : 𝔫.cubeTest.a₀v ≤ rad
  hcd : Kd.Cd * (2 * P.aStar) ≤ rad
  hB₆ : Kd.B₆ * (Kd.Cd * (2 * P.aStar)) ≤ rad
  hx : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → (h𝒳 X hX).IsLabelDataDefined hL 𝔫 (𝒵.label X)
      ((h𝒳 X hX).lastStageData hL 𝔫 (C.complexAverages U n)
        (boxPairReferenceAt ℓ P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages U n))
        (f X).box (f X).old.toComplex) ((f X).starForms ℓ X)
  hu : u ∈ Q
  hw : W u = W₂
  hR : P.depth + 2 ≤ C.R n
  hval : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → IsStageFrameValues G ℓ P 𝒳 X Q Qℝ (c X) W (a X) (k X) ∧
      c X u = h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U f ∧ a X u = aX X ∧ k X u = kX X
  ha : ∀ X ∈ 𝒳, ∀ c ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X), aX X c.1 c.2 ∈ G.lieC
  heX : ∀ X ∈ 𝒳, ∀ x ∈ detB ℓ.toDomainSeq.toDomSeq, eX X x ∈ G.complexified
  hf : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → ∀ i hi, i < n → ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
      (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ δn

/-- Assembly of `prop:third-configuration` at the constants chosen by
`exists_third_config_numbers`. The second argument sizes and (a), (c),
`eq:third-smallness` give the numerical tests on the pair. The cut-offs
are fixed by the sets of cubes alone. -/
theorem IsSecondOutput.third_configuration_inputs (H₂out : output₂)
    (num : ThirdConfigNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L Cfl (Cβ β) cg C₂₈ κ KE ϑ K₀ K ϑ₂ ϑ₅)
    (p : ThirdPairInputs
     (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (ν := ν) (Z := Z)
     (Cfl := Cfl) (Cl := Cl) (cg := cg) (e := e) (C₂₈ := C₂₈) (ϑcol := ϑcol) (ϑf := ϑf)
     (ϑ := ϑ) (t := t) (τ₀ := τ₀) (ς := ς) (β := β) (Cβ := Cβ) (Zr := Zr) (Wp := Wp) (B := B)
     (A := A) (h₀ := h₀) (θ := θ) (χ₂ := χ₂) (𝔄 := 𝔄) (A₀ := A₀) (y₃ := y₃) (𝒜 := 𝒜)
     (Hinner := Hinner) (Hreal := Hreal)
     (H₁ := H₁) (H₂ := H₂) (v := v) (k₃ := k₃) (h := h) (υ := υ) (g₂ := g₂) (k₂ := k₂)
     (E := E) (D := D) (cr := cr) (ε := ε) (g₀ := g₀) (R := R) (s := s) (z := z) (sh := sh)
     (ϑbox := ϑbox) (δn := δn) (qE := qE) (ωh := ωh) (M := M) (g₁ := g₁) (Zc := Zc) (κ := κ)
     (e₃ := e₃) (tΛ := tΛ) (ϑ₅ := ϑ₅) (Hmax := Hmax) (m₂ := m₂) (𝒵 := 𝒵) (f := f) (U := U)
     (H₃ := H₃) (Z₃ := Z₃) (K₁ := K₁) (ς₃ := ς₃) (σ₂ := σ₂) (ϑ₂ := ϑ₂))
    (j : ThirdStageInputs
     (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₁ := Y₁) (ν := ν) (Z := Z) (B := B) (y₂ := y₂)
     (k₂ := k₂) (aX := aX) (R := R) (s := s) (kX := kX) (KE := KE) (ϑbox := ϑbox) (δn := δn)
     (δmax := δmax) (qE := qE) (δ' := δ') (ω := ω) (DX := DX) (dj := dj) (eX := eX) (𝒵 := 𝒵)
     (f := f) (U := U) (eMc := eMc) (Km := Km) (Kd := Kd) (hr := hr) (hG := hG) (c₉ := c₉)
     (B₈ := B₈) (ε₀ := ε₀) (Wn := Wn) (Q := Q) (Qℝ := Qℝ) (u := u) (W := W) (c := c) (a := a)
     (k := k)) :
    EqOnBondsIn (𝔖₁).Y c₁ ((expMul (C.spacing 0 : ℂ) (M.eval τ₀ size₁ J₁).field B.config).gauge
      (h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge J₁ u₁)) ∧
    (∀ z ∈ (𝔖₁).Y,
      unitNorm V₁ (M.eval τ₀ size₁ J₁).field ((𝔖₁).D.spacingAt z) z ≤
        2 * Cfl * (𝔪₂ z + (𝔖₁).weightedUnitNorm ν.rate V₁ inner₁ z +
          Cl * (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate V₁ H z +
            (𝔖₁).dataNorm ν.rate (J₁).exponent z)) ∧
    (∀ μ x, x ∉ siteNbhd hole (8 * C.L ^ mc * C.L ^ hₛ) → (∀ X ∈ 𝒳, χ X x = 0) →
      (inner₁) μ x = 0) ∧
    (∀ x ∈ (𝔖₁).Y, x ∈ near₉ → unitNorm Z.base.toConfig inner₁ ((𝔖₁).D.spacingAt x) x +
      (𝔖₁).unitHolder β Z.base.toConfig inner₁ x ≤ 68 * K * r') ∧
    (∀ X ∈ 𝒳, ∀ x ∈ (𝔖₁).Y, χ X x ≠ 0 →
      unitNorm Z.base.toConfig inner₁ ((𝔖₁).D.spacingAt x) x +
        (𝔖₁).unitHolder β Z.base.toConfig inner₁ x ≤ 68 * K *
          (fieldCost X x + (𝔖₁).unitHolder β Z.base.toConfig (aX X) x)) ∧
    (∀ i hi b, ¬ h𝒳.IsThirdExponentBond hL χ i hi b → (E₁) i b.1 b.2 = 0) ∧
    (∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → (∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0) →
      ‖(E₁) i b.1 b.2‖ ≤ 68 * K *
        (if b ∈ C.bondsMeeting i hi near₉ then r' else ς * C.spacing i / C.spacing n + δn)) ∧
    (∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → ∀ X ∈ 𝒳, (∃ z ∈ C.bondCells hi b, χ X z ≠ 0) →
      ∀ r p : ℝ, 0 ≤ r → 0 ≤ p → (∀ x ∈ C.bondCells hi b, fieldCost X x ≤ r) →
      (∀ u ∈ ({b.2, b.2 + unit _ b.1} : Finset (Site (C.cellNum i))),
        (∀ z ∈ (C.cells i hi).sites u, χ X z = 0) →
        KE * (δn + (old).spacingAt ((C.cells i hi).centre u) / C.spacing n *
          Real.exp (-(1 / 2) * ν.rate * DX X ((C.cells i hi).centre u)) * ϑbox +
          P.depth * δmax) + ω X ≤ p) →
      ‖(E₁) i b.1 b.2‖ ≤ 68 * max (coeff * r) p) ∧
    (∀ x, (ref₁) x ∈ G.carrier) ∧
    (∀ x ∈ (𝔖₁).Y, (u₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq x) ∈ G.complexified ∧
      ‖((u₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq x) : Mat) - 1‖ ≤ 68 * K * (ς + m₂ + r') + qE) ∧
    (∀ b ∈ bondsIn K₂, (F₁).field b.1 b.2 ∈ G.lieC ∧
      (c₁) b.1 b.2 = ((expMul (C.spacing 0 : ℂ) (F₁).field 1).gauge (F₁).gauge) b.1 b.2) ∧
    (∀ x ∈ K₂, (F₁).gauge x ∈ G.complexified ∧
      unitNorm 1 (F₁).field (C.spacing hₛ) x + ‖((F₁).gauge x : Mat) - 1‖ ≤ 68 * K * r₀) ∧
    EqOnBondsIn (D₁ ∩ strip) ((W₁).gauge v) (expMul (C.spacing 0 : ℂ) (F₁).field 1) := by
  have hsz := p.h₂in.sizes_le (p.hY₂.isConn.nonempty.mono p.hsub') p.ht₀ p.he₃
  have hρ := (div_pos (C.spacing_pos hₛ) (C.spacing_pos n)).le
  have hr' := add_nonneg (add_nonneg (add_nonneg (mul_nonneg p.hς hρ) p.hsh₀) p.hω) p.hδn
  have hςθ : ς ≤ ϑ₅ := by
    have hM := le_mul_of_one_le_left p.hς C.one_le_cast_M
    linarith only [p.hsmall, hM, hr', p.hm₂, p.hH₀, p.hq]
  have hbox : ϑbox ≤ (IsSmallOld.exists_boxPairReferenceAt_mem_sup G C.L).choose :=
    le_trans (by linarith only [hsz, p.hτ₀, p.htΛ, hςθ]) num.box
  have hvar : tΛ ≤ (variation).choose :=
    le_trans (by linarith only [hsz, p.hτ₀, p.hϑ, hςθ]) num.variationRadius
  have htau : τ₀ ≤ ϑ := by
    have hK := mul_nonneg (zero_le_two.trans num.scale) (p.hς.trans hςθ)
    linarith only [hsz, p.htΛ, p.hϑ, hςθ, hK, num.link, p.hς]
  have ht₂ : t ≤ ϑ₂ := by linarith only [p.hτ₀, p.hσ, p.hsource]
  have htreg := ht₂.trans num.reference
  have htstage : t ≤ radius := by linarith only [ht₂, num.move, p.ht₀]
  have hmove : (1 + Cfl * ϑcol) * τ₀ + Cfl * ϑcol ≤ radius := by
    obtain ⟨h1, h2⟩ := le_min_iff.mp p.collarFlow
    have hr := mul_le_mul_of_nonneg_right (show 1 + Cfl * ϑcol ≤ 2 by linarith only [h1]) p.hτ₀
    linarith only [hr, h2, p.ht₀, p.hσ, p.hsource, num.move]
  exact H₂out.third_configuration_cutoffs
    p.hA p.hY p.hY₂ p.h1 p.hn p.hM p.hsub p.h₁₂ p.h₂₃ p.hδ p.hC p.hCl p.he p.hχ₂ p.hI p.hD p.hsh
    p.h₂in p.hsub' p.hF p.hbase p.hβ₀ p.hβd p.hd' p.ht₀ p.he₃ p.hτ₀ p.htΛ p.hϑ p.hcβ p.hc₂₈ p.hω
    p.hδn p.hsh₀ p.heps num.inside num.flow num.localSize j.hstageB j.hKE j.hdist j.hdj j.hmax
    j.hδ' j.hqE num.surface_le num.product num.scale p.hς p.hm₂ p.hq p.hH₀ p.hsmall num.log
    num.form p.hHs num.link htau p.hcol p.hB p.hkX p.hH p.hm p.hboundary p.hmaps p.hc C.two_le_mT
    p.hU htstage hmove p.hzbox p.hfirst j.hf hbox p.hloc p.ha₀ p.hz p.hp p.hdef p.hsupp₁ p.hWp
    p.hc₂ p.hh p.hk
    j.hZ j.h𝔫 j.hν j.hν' j.hcd j.hB₆ j.hx j.hu j.hw j.hR j.hval num.modulus p.hσ p.hS p.hsource
    num.source num.boundary num.boundaryRadius j.ha j.heX p.hc₃ p.hU₃ htreg p.hax p.hg₀ p.hGc p.hg
    num.gauge p.htcol p.hgcol hvar num.variation num.average num.crossing num.stage_le
    num.surfaceRadius num.small p.hres

end CoreLean.WilsonLoop.Label.AreSmallOld
