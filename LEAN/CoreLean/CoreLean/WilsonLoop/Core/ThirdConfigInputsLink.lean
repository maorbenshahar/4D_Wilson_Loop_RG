module

public import CoreLean.WilsonLoop.Core.ThirdConfigInputsRows

/-!
# The third link with the gauge on determining cells

## Main statements

`thirdTransformOn_row` identifies unchanged averages away from case (4)
of `prop:third-configuration`. `IsSecondOutput.third_configuration_cells`
assembles the link at the pair with this choice, using the bounds of
`lem:stage-frame` on the enlarged selection only in (iii) and case (4).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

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
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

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

variable {x : Site C.size}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "old" => chainOldSeq h𝒳 hL
local notation "near₉" => siteNbhd hole (9 * C.L ^ mc * C.L ^ hₛ)
variable {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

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
local notation "h₁" => thirdTransform h𝒳 hL mc (ThirdSurfaceFields.gauge F₁) v χ kX k₂

local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))
local notation "σ" => chainWidth C n (ROperationParams.toOperationParams P)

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

local notation "boxRadius" => IsSmallOld.exists_boxPairReferenceAt_mem_sup G C.L
local notation "avgBounds" => IsThirdRowComparison.exists_surface G C.L
local notation "avgCoeff" => Exists.choose (And.right (Exists.choose_spec avgBounds))
local notation "q₂" => C.spacing hₛ / C.spacing n * (C₂₈ * ς)
local notation "point" => thirdTransformAt ℓ P 𝒳 mc (ThirdSurfaceFields.gauge F₁) v χ kX k₂
local notation "u₁" => thirdTransformOn ℓ P 𝒳 mc (ThirdSurfaceFields.gauge F₁) v
  (thirdCellSites ℓ χ) kX k₂
local notation "mask" => fun X ↦ Set.indicator (thirdCellSites ℓ χ X) (fun _ ↦ (1 : ℝ))

local notation "leftEnd" => CubeGrid.centre (C.cells i hi) (Prod.snd b)
local notation "E₁" => thirdExponent h𝒳 hL χ u₁ rows W₁

local notation "ends" =>
  ({Prod.snd b, Prod.snd b + unit (C.cellNum i) (Prod.fst b)} : Finset (Site (C.cellNum i)))

omit [NeZero N] [CompactSpace G.carrier] in
/-- Agreement with the original prescription on a row with no stage
support, on a prescribed stage row, or off the layers of the label.
This covers cases (1)–(3) and the other bonds of `prop:third-configuration`. -/
theorem thirdTransformOn_row {F : ThirdSurfaceFields N C}
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hsupp : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (hone : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ sc z) → χ X y = 1)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hbdy : b ∉ (𝔖₁).boundaryBonds n D₁ i hi)
    (he : h𝒳.IsThirdExponentBond hL χ i hi b → ∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0)
    (data : ComplexData N C.toScales) :
    data.transform (fun x ↦ (thirdTransformOn ℓ P 𝒳 mc F.gauge F.v (thirdCellSites ℓ χ) kX k₂ x)⁻¹)
        i b.1 b.2 =
      data.transform (fun x ↦ (h𝒳.thirdTransform hL mc F.gauge F.v χ kX k₂ x)⁻¹) i b.1 b.2 := by
  rw [← thirdTransformAt_nonboundary (F := F) hY h1 hn hone hb hy hbdy data]
  have key (u : Site (C.cellNum i)) (hu : u ∈ ends) :
      thirdTransformOn ℓ P 𝒳 mc F.gauge F.v (thirdCellSites ℓ χ) kX k₂ ((C.cells i hi).centre u) =
      thirdTransformAt ℓ P 𝒳 mc F.gauge F.v χ kX k₂ ((C.cells i hi).centre u) := by
    let y := (C.cells i hi).centre u
    have hyb : y ∈ C.bondCells hi b := by
      simp only [mem_insert, mem_singleton] at hu
      unfold y
      rcases hu with rfl | rfl
      exacts [C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b]
    rw [thirdTransformOn, thirdTransformAt]
    by_cases hl : b ∈ ℓ.toDomainSeq.layerBonds i hi
    · have hbc : bc ℓ.toDomainSeq.toDomSeq y = y := by
        unfold y
        obtain ⟨hl', hr'⟩ := ℓ.toDomainSeq.bc_centre_of_mem_layerBonds hl
        simp only [mem_insert, mem_singleton] at hu
        exact hu.elim (fun h ↦ h.symm ▸ hl') (fun h ↦ h.symm ▸ hr')
      have hiff (X) (hX : X ∈ 𝒳) : y ∈ thirdCellSites ℓ χ X ↔ χ X y ≠ 0 := by
        refine ⟨fun h ↦ ?_, fun h ↦ ⟨_, h, hbc⟩⟩
        obtain ⟨z, hz, hz'⟩ := exists_mem_sites_of_mem_thirdCellSites hl hu h
        have hzb : z ∈ C.bondCells hi b := by
          rw [Scales.mem_bondCells, mem_sites.1 hz]
          simp only [mem_insert, mem_singleton] at hu
          exact hu
        by_cases hd : ∀ hi' : i < n, hₛ ≤ i → ∀ T ∈ 𝒳,
            b ∉ ℓ.stageFineBonds P.toOperationParams T i hi'
        · exact (hz' (he ⟨hl, hd, .inr ⟨X, hX, z, hzb, hz'⟩⟩ X hX z hzb)).elim
        push Not at hd
        obtain ⟨hi', -, T, hT, hs⟩ := hd
        obtain ⟨z', hz'', hd'⟩ := stage_plateau hl hi' hs hyb
        have hsub : T ⊆ Y₁ := by
          obtain ⟨w, hw, hdist⟩ := stage_plateau hl hi' hs (C.centre_mem_bondCells_left hi b)
          have hw' := stage_stencil (h𝒳 := h𝒳) (hL := hL) hT hw (hdist.trans (by omega))
            (x := leftEnd) (by simp)
          exact hY.subset_of_nonempty_inter.subset_of_mem_unionSites hT hw'.2.2
            (mem_sdiff.1 (Scales.mem_bondsWithin.1 hy).1).1
        have hx := stage_stencil (h𝒳 := h𝒳) (hL := hL) hT hz'' (hd'.trans (by omega))
          (x := y) (by simp)
        obtain rfl : X = T := eq_of_mem_unionSites_of_mem_largeComponents
          (h𝒳 X hX).mem_largeComponents (h𝒳 T hT).mem_largeComponents
          (thirdCellSites_region (h𝒳 := h𝒳) (hL := hL) hX (hsupp X hX) h).2.2.2 hx.2.2
        exact (hone _ hT hsub _ ⟨_, hz'', hd'⟩).trans_ne one_ne_zero
      have hfun : (fun X ↦ X ∈ 𝒳 ∧ y ∈ thirdCellSites ℓ χ X) =
          (fun X ↦ X ∈ 𝒳 ∧ χ X y ≠ 0) := by
        funext X
        exact propext (and_congr_right (hiff X))
      simp only [y] at hfun
      simp only [hfun]
    have hs := (mem_inter.1 (mem_inter.1
      ((third_other_cells hY h1 hn hb hy hbdy hl).2 hyb)).2).1
    have hf : y ∈ near₉ := siteNbhd_mono Subset.rfl
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 6 ≤ 9))) hs
    rw [ite_eq_left hf, ite_eq_left hf]
  rw [ComplexData.transform, ComplexData.transform, dite_eq_left hi, dite_eq_left hi,
    key b.2 (by simp)]
  exact congrArg (fun w ↦ _ * w⁻¹⁻¹) (key (b.2 + unit (C.cellNum i) b.1) (by simp))

local notation "fieldCost" X:arg y:arg => stageFieldBound C n KE (FlowNumbers.rate ν) ϑbox δn δ'
  (sc y) (DomainSeq.spacingAt old y) (DX X y) (dj X y) (ω X)

local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 (ChainArguments.form₃ A) J₂
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "ref₂" => secondReference h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃ h₀ v

local notation "variation" => DomainSeq.exists_norm_gauge_mul_inv_sub_one_le G (Scales.L
  (CubeSystem.toScales C))

variable {M : LinkMaps N C.toScales G} {g₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {Zc : MinimiserCentre G C.toScales} {K₀ κ e₃ κχ tΛ ϑ₅ Hmax m₂ : ℝ}

local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "ref₁" => thirdReference h𝒳 hL ref₂ v
local notation "r₀" => ς * (C.spacing hₛ / C.spacing n) + ωh + δn
local notation "B₁" => FlowBase.mk (FlowBase.config B) (FlowBase.form B) g₁
local notation "J₁" => thirdData h𝒳 hL 𝔫 F₁ K₂ d₂ χ aX u₁ rows B₁ y₂ (ChainArguments.form₁ A) k₂
local notation "H" => AdF1 (fun x ↦ (k₂ x)⁻¹) (ChainArguments.form₁ A)
local notation "size₁" => (1 + 3 * (68 * K)) * ϑ₅

local notation "stage" X:arg => IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE
  (FlowNumbers.rate ν) ϑbox δn δmax δ' ω DX dj (GField.toConfig (ChainCentre.base Z)) X
local notation "disc" => DomainSeq.exists_moveChartAt G (Scales.L (CubeSystem.toScales C))
local notation "rad" => thirdAverageRadius
  (CubeTestParams.hr (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  (CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) C.L
local notation "strip" => Label.chainStrip ℓ (ROperationParams.toOperationParams P) 𝒳
  (6 * C.L ^ mc * C.L ^ hₛ)

omit [NeZero N] [CompactSpace G.carrier] in
private theorem cell_mask_support :
    (fun X ↦ Function.support ((mask) X)) = thirdCellSites ℓ χ := by
  ext X x
  simp [Function.mem_support]

omit [NeZero N] [CompactSpace G.carrier] in
include h𝒳 hL in
private theorem cell_mask_region
    (hsupp : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (hX : X ∈ 𝒳) (hx : (mask) X x ≠ 0) :
    X ⊆ Y₁ ∧ x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) ∧
      ∀ w ∈ hole, σ ≤ 2 * dinf x w := by
  have h := thirdCellSites_region (h𝒳 := h𝒳) (hL := hL) hX (hsupp X hX)
    (x := x) (by simpa [Set.indicator] using hx)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Assembly at `def:chain-pair` (v) for the cell gauge with the hypotheses
of `third_configuration_pair`. In case (4), any local majorants of the
field on the two blocks and of the gauge on the uncovered ends suffice.
The global radii in `eq:third-smallness` are unchanged. -/
theorem IsSecondOutput.third_configuration_cells (H₂out : output₂)
    {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size}
    (hA : A = h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hsub : Y₁ ⊆ Y₂) (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hC : Real.exp (8 * C.L * ν.rate) ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hχ₂ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr Hinner Hreal D) (hD : D.third = c₁)
    (hsh : ∀ x ∈ (𝔖₁).Y, x ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ x ≤ sh)
    (h₂in : h𝒳.IsSecondArgument hL 𝔫 R s ν Y₃ Y₂ z Zr Z t τ₀ tΛ ϑbox e₃ ς B g₀ 𝔄 A k₃)
    (hsub' : Y₂ ⊆ Y₃)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀)
    (hbase : IsBaseRep 𝔖₃ 𝔫.cubeTest.hG ν.βd τ₀ ((U₃).extend 1).toConfig B.form B.config)
    (hβ₀ : 0 < β) (hβd : β ≤ ν.βd) (hd' : ν.βd ≤ 1)
    (ht₀ : 0 ≤ t) (he₃ : 0 ≤ e₃) (hτ₀ : 0 ≤ τ₀) (htΛ : 0 ≤ tΛ) (hϑ : 0 ≤ ϑbox)
    (hcβ : 0 ≤ Cβ β) (hc₂₈ : 0 ≤ C₂₈) (hω : 0 ≤ ωh) (hδn : 0 ≤ δn) (hsh₀ : 0 ≤ sh)
    (heps : ε ≤ κ * r₀) (hκ : 7 * κ ≤ K₀) (hcoeff : 1 + Cfl + Cβ β + 1200 * (C₂₈ + 1) ≤ K₀)
    (hsize : K₀ * ϑ₅ ≤ 1 / 3100000)
    (hstageB : ∀ X ∈ 𝒳, X ⊆ Y₁ → stage X)
    (hdiff : ∀ X ∈ 𝒳, ∀ x μ, ℓ.toDomainSeq.spacingAt x *
      |(C.spacing 0)⁻¹ * (χ X (x + unit _ μ) - χ X x)| ≤ κχ)
    (hKE : 0 ≤ KE) (hdist : ∀ X ∈ 𝒳, ∀ x, 0 ≤ DX X x)
    (hdj : ∀ X ∈ 𝒳, ∀ x, ∀ j < n, 0 ≤ dj X x j)
    (hmax : 0 ≤ δmax) (hδ' : ∀ j < n, δ' j ≤ δmax)
    (hqE : ∀ X ∈ 𝒳, X ⊆ Y₁ → KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE)
    (hκχ : 0 ≤ κχ) (hKK : 451800 * K₀ ≤ 68 * K) (hKK' : (1 + κχ) * (KE + 1) ≤ 68 * K)
    (hsupp : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (hone : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ sc z) → χ X y = 1)
    (hK : 2 ≤ K) (hς : 0 ≤ ς) (hm₂ : 0 ≤ m₂) (hq : 0 ≤ qE) (hH₀ : 0 ≤ Hmax)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅)
    (hlog : 68 * K * ϑ₅ ≤ (exists_bondRows_mem_lieC G).choose)
    (hs' : 68 * K * ϑ₅ ≤ 1 / 2048)
    (hHs : C.toScales.IsSmallForm ((𝔖₁).collarBonds n D₁) (1 / 2048) H)
    (ht : (2 + 4 * (68 * K)) * ϑ₅ ≤ ϑ) (hτ : τ₀ ≤ ϑ)
    (hcol : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hB : (𝔖₁).IsFlowBase 𝔫.cubeTest.hG ν U₁ M.centre τ₀ B₁)
    (hkX : ∀ x ∈ (𝔖₁).X, k₂ x ∈ G.carrier ⊔ G.complexified)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, A.form₁ b.1 b.2 ∈ G.lieC)
    (hm : ∀ x ∈ (𝔖₁).plusSites, 𝔪₂ x ≤ m₂)
    (hboundary : ∀ x ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate
      V₁ H x ≤ Hmax)
    (hmaps : (𝔖₁).AreLinkMaps n D₁ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₁ M)
    (hc : (𝔖₁).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₁ ref₁ Zc)
    (hmT : 2 ≤ C.mT) (hU : IsReferenceField 𝔖₁ 𝔫.cubeTest.hG t U₁)
    (ht' : t ≤ radius)
    (hmove : (1 + Cfl * ϑcol) * τ₀ + Cfl * ϑcol ≤ radius)
    {Z₃ : MinimiserCentre G C.toScales} {K₁ ς₃ : ℝ} (hzbox : z = 𝒵.box)
    (hfirst : h𝒳.IsFirstOutput hL 𝔫 R s ν Y₃ Y₂ 𝒵.box Z₃ Z Wp Cfl Cl e K₁ ϑbox τ₀ ς₃ B 𝔄 A h₀ y₃ k₃)
    (hf : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → ∀ i hi, i < n → ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
      (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ δn)
    (hbox' : ϑbox ≤ (boxRadius).choose)
    (hloc : (loc).HasCollar supp) (ha₀ : 0 ≤ ν.a₀v) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc ν.a₀v (thirdAverageRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L))
    (hdef : (loc).IsMinimiserAtDefined 𝔫.cubeTest.hG supp ν.a₀v Z₁ V)
    (hsupp₁ : (𝔖₁).Y ⊆ supp) (hWp : (𝔖₂).Y ⊆ Wp) (hc₂ : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (hh : h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    {r : ℝ} {L eMc : ℕ} {Km : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {c₉ B₈ ε₀ : ℝ} {Wn : GField G (C.cellNum n)}
    (hZ : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f Km Kd c₉ B₈ ε₀ Wn)
    (h𝔫 : 𝔫.MinimiserSetting Km hr hG eMc)
    (hν : 0 ≤ 𝔫.cubeTest.a₀v) (hν' : 𝔫.cubeTest.a₀v ≤ rad)
    (hcd : Kd.Cd * (2 * P.aStar) ≤ rad) (hB₆ : Kd.B₆ * (Kd.Cd * (2 * P.aStar)) ≤ rad)
    (hx : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → (h𝒳 X hX).IsLabelDataDefined hL 𝔫 (𝒵.label X)
      ((h𝒳 X hX).lastStageData hL 𝔫 (C.complexAverages U n)
        (boxPairReferenceAt ℓ P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages U n))
        (f X).box (f X).old.toComplex) ((f X).starForms ℓ X))
    {T : Type*} {Q Qℝ : Set T} {u : T} {W : T → Config N C.size}
    {c : Finset (C.pi n ℓ.ord_le).Idx → T → Config N C.size}
    {a : Finset (C.pi n ℓ.ord_le).Idx → T → Form1 N C.size}
    {k : Finset (C.pi n ℓ.ord_le).Idx → T → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : u ∈ Q) (hw : W u = W₂) (hR : P.depth + 2 ≤ C.R n)
    (hval : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → IsStageFrameValues G ℓ P 𝒳 X Q Qℝ (c X) W (a X) (k X) ∧
      c X u = h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U f ∧ a X u = aX X ∧ k X u = kX X)
    (hφ : ∀ X ∈ 𝒳, ∀ x ∈ (𝔖₁).Y, χ X x ≠ 0 → ∃ φ, IsUnitCutoff C.toScales (sc x) κχ φ ∧
      ∀ z, dinf x z ≤ C.L ^ sc x + 1 → χ X z = φ z)
    (hχK : 2 + 16 * κχ ≤ 68 * K)
    {σ₂ ϑ₂ : ℝ} (hσ : 0 ≤ σ₂) (hS : ∀ x ∈ (𝔖₂).Y, S₂ x ≤ σ₂)
    (hsource : t + τ₀ + σ₂ ≤ ϑ₂) (h₂ : ϑ₂ ≤ 1)
    (h₂' : (1 + 2 * Cfl) * ϑ₂ ≤ min (disc).choose (1 / 1024)) (h₅ : ϑ₅ ≤ (disc).choose)
    (hχ : ∀ X ∈ 𝒳, ∀ x, χ X x ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ X ∈ 𝒳, ∀ c ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X), aX X c.1 c.2 ∈ G.lieC)
    (heX : ∀ X ∈ 𝒳, ∀ x ∈ detB ℓ.toDomainSeq.toDomSeq, eX X x ∈ G.complexified)
    (hc₃ : (𝔖₃).D'.HasCollar D₃)
    (hU₃ : IsReferenceField 𝔖₃ 𝔫.cubeTest.hG t U₃)
    (ht₃ : t ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hax : ∀ y ∈ (𝔖₃).X, ∀ m < (𝔖₃).D.toDomSeq.sc y,
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG).chainStep 𝔫.cubeTest.hr
        ((U₃).extend 1) m y = 1)
    (hg₀ : ∀ y ∈ (𝔖₁).Y, ‖(g₀ y : Mat) - 1‖ ≤ ς)
    (hGc : G.carrier ≤ G.complexified)
    (hg : 0 ≤ cg) (hg' : cg ≤ K₀) (htcol : 0 ≤ ϑcol) (hgcol : cg * ϑcol ≤ 1 / 4)
    (hvar : tΛ ≤ (variation).choose) (hvar' : 4 * (variation).choose_spec.choose ≤ K)
    (hK' : coeff * (KE + 1) ≤ K) (hKp : avgCoeff * (10 * (512 * K₀)) ≤ K)
    (hst : K * ϑ₅ ≤ radius) (hsurf : K * ϑ₅ ≤ (avgBounds).choose)
    (hsize' : K * ϑ₅ ≤ 1 / 1024)
    (hres : EqOnBondsIn (𝔖₁).Y c₁ ((𝔖₁).D'.minimiserAt 𝔫.cubeTest.hG (𝔖₁).Y Zc rows)) :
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
  obtain ⟨-, -, hzero, hsurf', hholder, -, hboxrow, href, herr, hform, hnear, hstrip⟩ :=
    H₂out.third_configuration_pair
      hA hY hY₂ h1 hn hM hsub h₁₂ h₂₃ hδ hC hCl he hχ₂ hI hD hsh h₂in hsub' hF hbase hβ₀ hβd hd'
      ht₀ he₃ hτ₀ htΛ hϑ hcβ hc₂₈ hω hδn hsh₀ heps hκ hcoeff hsize hstageB hdiff hKE hdist hdj
      hmax hδ' hqE hκχ hKK hKK' hsupp hone hK hς hm₂ hq hH₀ hsmall hlog hs' hHs ht hτ hcol
      hB hkX hH hm hboundary hmaps hc hmT hU ht' hmove hzbox hfirst hf hbox' hloc ha₀ hz hp hdef
      hsupp₁ hWp hc₂ hh hk hZ h𝔫 hν hν' hcd hB₆ hx hu hw hR hval hφ hχK hσ hS hsource
      h₂ h₂' h₅ hχ ha heX hc₃ hU₃ ht₃ hax hg₀ hGc hg hg' htcol hgcol hvar hvar' hK' hKp hst hsurf
      hsize' hres
  have hCfl : 1 ≤ Cfl := (Real.one_le_exp_iff.2 (by positivity)).trans hC
  have hC₀ : 0 ≤ Cfl := by linarith only [hCfl]
  have hk₀ := hg.trans hg'
  have hscale := (le_mul_of_one_le_left (show 0 ≤ 10 * (512 * K₀) by positivity)
    (avgBounds).choose_spec.2.choose_spec.1).trans hKp
  have hK₀ : K₀ ≤ K := by linarith only [hscale, hk₀]
  have h₂₈ : 4 * C₂₈ ≤ K := by linarith only [hK₀, hcoeff, hcβ, hc₂₈, hC₀]
  have hcG : 4 * cg ≤ K := by linarith only [hg', hk₀, hscale]
  have hk₁ : 1 ≤ K := by linarith only [hK]
  have hρ := (div_pos (C.spacing_pos hₛ) (C.spacing_pos n)).le
  have hr : 0 ≤ r' := by positivity
  have hM₀ : (1 : ℝ) ≤ C.M := by exact_mod_cast (show 1 ≤ C.M from pow_pos C.L_pos _)
  have hsum : ς + r' + qE ≤ ϑ₅ := by
    linarith only [hsmall, mul_le_mul_of_nonneg_right hM₀ hς, hm₂, hH₀]
  have hdn : δn ≤ 1 / 2 := by
    have h₅ : 0 ≤ ϑ₅ := (show 0 ≤ (ς + r' + qE) by positivity).trans hsum
    linarith only [hsum, hς, mul_nonneg hς hρ, hsh₀, hω, hq, hsize',
      le_mul_of_one_le_left h₅ hk₁]
  have h₃ := hY₂.isConn.nonempty.mono hsub'
  have hsz := h₂in.sizes_le h₃ ht₀ he₃
  have hϑς : ϑbox ≤ ς := by linarith only [hsz, hτ₀, htΛ]
  obtain ⟨-, he', -, hkr, h7, -⟩ := h₂in.third_surface_sizes h₃ ht₀ he₃ hτ₀ htΛ hϑ
    hC₀ hcβ hc₂₈ hω hδn hm₂ hsh₀ heps hκ hcoeff
    ((mul_le_mul_of_nonneg_left (by linarith only [hsum, hq]) hk₀).trans hsize)
  have hs : K * ϑ₅ ≤ 1 / 32 := by linarith only [hsize']
  have hβ := hβd.trans hd'
  have hε : ε ≤ 1 / 131072 := by linarith only [he', hkr]
  obtain ⟨hAd, hchart, hΨ⟩ := H₂out.third_boundary_inputs hY h1 hn hsub h₁₂ h₂₃ hcol hU hI
    hβ hε hδ hCfl hCl he hg hk₁ (hg'.trans hK₀) (by linarith only [h₂₈, hc₂₈])
    ht₀ hτ₀ hσ hS hsource h₂ h₂' hς hm₂ hH₀ hr hq hsmall (by linarith only [hs, hsize'])
    h₅ hboundary hm hk hg₀
  have hbox (X) (hX : X ∈ 𝒳) (hXY : X ⊆ Y₁) : HasThirdBoxData h𝒳 hL 𝔫 A R s z X ϑbox δn hX := by
    rw [hzbox, hA]
    rw [hA] at hfirst
    exact hfirst.hasThirdBoxData (hXY.trans (hsub.trans hsub')) (hf X hX hXY)
  have hframe (i hi b) (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
      (hl : b ∈ ℓ.toDomainSeq.layerBonds i hi) (X) (hX : X ∈ 𝒳)
      (hcut : ∃ y ∈ C.bondCells hi b, χ X y ≠ 0) :
      ∃ cX, (rows) i b.1 b.2 = C.complexAverages cX i b.1 b.2 ∧
        EqOnBondsIn (C.bondCells hi b) cX ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X)) := by
    subst A
    obtain ⟨y, hyb, hy'⟩ := hcut
    have hXY := (hsupp X hX y hy').1
    obtain ⟨hv, hv', ha', hk'⟩ := hval X hX hXY
    rw [← ha', ← hk', ← hw]
    exact hv.thirdConfig_frame hu hv' (hZ X hX hXY) h𝔫 hν hν' hcd hB₆ (hx X hX hXY)
      hloc ha₀ hz hp hdef hsupp₁ hR (hsupp X hX) hb hy hl ⟨y, hyb, hy'⟩
  have hregion := fun X hX y hy ↦
    cell_mask_region (h𝒳 := h𝒳) (hL := hL) (x := y) hsupp (X := X) hX hy
  have hcf := (bounds).choose_spec.2.choose_spec.1
  have hcf₀ := zero_le_one.trans hcf
  have hle := (le_mul_of_one_le_left (show 0 ≤ KE + 1 by positivity) hcf).trans hK'
  have herr' (x) (hx : x ∈ (𝔖₁).Y) :
      (u₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq x) ∈ G.complexified ∧
      ‖((u₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq x) : Mat) - 1‖ ≤ 68 * K * (ς + m₂ + r') + qE := by
    let y := bc (𝔖₁).D'.toDomSeq x
    rw [← cell_mask_support, thirdTransformOn_support]
    have hold := H₂out.third_error_of_region (χ := mask) («a₂» := a₂) hY
      hY₂.subset_of_nonempty_inter hsub hsub' h₁₂ h₂₃ hcol hc₂ hc₃ hU₃ ht₃ hax hF hh hk hGc
      hδ hCfl hCl he htΛ hvar (by linarith only [hsz, hτ₀, hϑ]) hI hstageB
      (fun X hX y hy _ ↦ heX X hX y hy) hregion hdist hqE hk₁ h₂₈ hcG hvar' hKE
      (by linarith only [hle]) (h7.trans (mul_le_mul_of_nonneg_right hK₀ (by positivity)))
      hϑ hϑς hδn hmax hm₂ hr hq hH₀ hsmall hs (fun z hz ↦ hm z ((𝔖₁).Y_subset_plusSites hz)) x hx
    specialize herr x hx
    simp only [Pi.mul_apply, Pi.inv_apply, thirdTransformAt, thirdTransform] at hold herr ⊢
    by_cases hcell : ∃ X ∈ 𝒳, (mask) X y ≠ 0
    · dsimp only [y] at hcell
      simp only [dite_eq_left hcell] at hold ⊢
      exact hold
    by_cases hpt : ∃ X ∈ 𝒳, χ X y ≠ 0
    · obtain ⟨X, hX, hy⟩ := hpt
      by_cases hy' : y ∈ near₉
      · dsimp only [y] at hy'
        simp only [ite_eq_left hy'] at hold ⊢
        exact hold
      obtain ⟨hXY, z', hz', hd'⟩ := hsupp X hX y hy
      have hz := (stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hz' hd' (x := y) (by simp)).1
      have hd := third_stage_centre (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) hXY
        ((mem_detB_iff_bc_eq _ _).2 (bc_bc _ x)) hy' hz
      exact (hcell ⟨X, hX, by
        have hy₀ : y ∈ thirdCellSites ℓ χ X := ⟨_, hy, (mem_detB_iff_bc_eq _ _).1 hd⟩
        simp [hy₀]⟩).elim
    dsimp only [y] at hcell hpt
    simp only [dite_eq_right hcell, dite_eq_right hpt] at herr ⊢
    exact herr
  let d := KE * ς + qE
  have hd : 0 ≤ d := by unfold d; positivity
  have hdk : coeff * d ≤ K * (ς + r' + qE) := by
    have ht : d ≤ (KE + 1) * (ς + r' + qE) := by
      unfold d
      linarith only [hς, hr, mul_nonneg hKE hr, mul_nonneg hKE hq]
    exact (mul_le_mul_of_nonneg_left ht hcf₀).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hK' (by positivity))
  have hkm := mul_le_mul_of_nonneg_left hsum (hk₀.trans hK₀)
  have hdK := (le_mul_of_one_le_left hd hcf).trans hdk
  have hrad := hdK.trans (hkm.trans hst)
  have hgauge (X) (hX : X ∈ 𝒳) (hXY : X ⊆ Y₁) (x) :
      KE * (δn + (old).spacingAt x / C.spacing n *
        Real.exp (-(1 / 2) * ν.rate * DX X x) * ϑbox + P.depth * δmax) + ω X ≤ d := by
    have hsc : (old).toDomSeq.sc x ≤ n :=
      DomainSeq.sc_le_of_notMem fun h ↦
        absurd ((chainOldΩ_of_gt n.lt_succ_self).subset h) (notMem_empty _)
    have hratio : (old).spacingAt x / C.spacing n ≤ 1 :=
      (div_le_one (C.spacing_pos n)).2 (C.spacing_monotone hsc)
    have hh : Real.exp (-(1 / 2) * ν.rate * DX X x) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hδ) (hdist X hX x))
    have hu' := (mul_le_of_le_one_left (Real.exp_pos _).le hratio).trans hh
    have hv := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hϑ hu').trans hϑς) hKE
    have hpos : 0 ≤ KE * (P.depth * δn + δmax) := by positivity
    unfold d
    linarith only [hv, hpos, hqE X hX hXY]
  -- Clip both local costs at the global bound to stay in the averaging chart.
  have hcases (i hi b) (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
      (hb' : h𝒳.IsThirdExponentBond hL χ i hi b)
      (X) (hX : X ∈ 𝒳) (hcut : ∃ z ∈ C.bondCells hi b, χ X z ≠ 0)
      (r p : ℝ) (hr₀ : 0 ≤ r) (hp₀ : 0 ≤ p)
      (hr' : ∀ x ∈ C.bondCells hi b, fieldCost X x ≤ r)
      (hp' : ∀ u ∈ ({b.2, b.2 + unit _ b.1} : Finset (Site (C.cellNum i))),
        (∀ z ∈ (C.cells i hi).sites u, χ X z = 0) →
        KE * (δn + (old).spacingAt ((C.cells i hi).centre u) / C.spacing n *
          Real.exp (-(1 / 2) * ν.rate * DX X ((C.cells i hi).centre u)) * ϑbox +
          P.depth * δmax) + ω X ≤ p) :
      ∃ t ≤ K * (ς + r' + qE), t ≤ max (coeff * r) p ∧
        IsThirdRowComparison G t
          ((rows).transform (fun x ↦ ((u₁) x)⁻¹) i b.1 b.2) (C.complexAverages W₁ i b.1 b.2) := by
    have hXY := (hsupp X hX _ hcut.choose_spec.2).1
    have hmul := mul_le_mul_of_nonneg_left (min_le_right r d) hcf₀
    refine ⟨max (coeff * min r d) (min p d),
      max_le (hmul.trans hdk) ((min_le_right _ _).trans hdK),
      max_le_max (mul_le_mul_of_nonneg_left (min_le_left _ _) hcf₀) (min_le_left _ _), ?_⟩
    refine H₂out.third_stage_comparison_cells (D := D)
      (H₁ := Hinner) (H₂ := Hreal)
      hsub hcol hmT hU ht₀ ht' hmove hb hy hb' hX hcut hsupp (hstageB X hX) (hone X hX)
      (hframe i hi b hb hy hb'.1 X hX hcut) (hχ X hX) ?_ ?_ ?_ (le_min hr₀ hd)
        ((min_le_right _ _).trans hrad) (le_min hp₀ hd)
    · exact fun c hc ↦ ha X hX c (bondsIn_mono (fun x hx ↦
        (third_stage_cells (h𝒳 := h𝒳) (hL := hL) hX hb'.1
          (fun y h ↦ (hsupp X hX y h).2) hcut hx).2.2) hc)
    · exact fun x hx ↦ le_min (hr' x hx) (stageFieldBound_le hn hKE hδ (hdist X hX x)
        (hdj X hX x) hϑ hϑς hδn hmax hδ' (hqE X hX hXY))
    · intro u hu hmiss
      refine ⟨heX X hX _ ?_, le_min (hp' u hu hmiss) ?_⟩
      · obtain ⟨hl, hr⟩ := ℓ.toDomainSeq.bc_centre_of_mem_layerBonds hb'.1
        rw [mem_detB_iff_bc_eq]
        simp only [mem_insert, mem_singleton] at hu
        exact hu.elim (fun h ↦ h.symm ▸ hl) (fun h ↦ h.symm ▸ hr)
      exact hgauge X hX hXY _
  suffices link :
    EqOnBondsIn (𝔖₁).Y c₁ ((expMul (C.spacing 0 : ℂ) (M.eval τ₀ size₁ J₁).field B.config).gauge
      (h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge J₁ u₁)) ∧
    ∀ z ∈ (𝔖₁).Y,
      unitNorm V₁ (M.eval τ₀ size₁ J₁).field ((𝔖₁).D.spacingAt z) z ≤
        2 * Cfl * (𝔪₂ z + (𝔖₁).weightedUnitNorm ν.rate V₁ inner₁ z +
          Cl * (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate V₁ H z +
            (𝔖₁).dataNorm ν.rate (J₁).exponent z) by
    refine ⟨link.1, link.2, hzero, hsurf', hholder, fun _ _ _ h ↦ thirdExponent_eq_zero h,
      ?_, ?_, href, herr', hform, hnear, hstrip⟩
    · intro i hi b hb hy hE hnone
      specialize hboxrow i hi b hb hy hE hnone
      have heq : (E₁) i b.1 b.2 = h𝒳.thirdExponent hL χ point rows W₁ i b.1 b.2 := by
        unfold thirdExponent
        split
        · apply bondRows_congr _ rfl
          exact (thirdTransformOn_row (F := F₁) hY h1 hn hsupp hone hb hy
            (fun h ↦ (mem_sdiff.1 (mem_inter.1 h).1).2 hE.1) (fun _ ↦ hnone) rows).trans
            (thirdTransformAt_row (F := F₁) hE rows).symm
        rfl
      rw [heq]
      exact hboxrow
    intro i hi b hb hy hE X hX hcut r p hr₀ hp₀ hr' hp'
    obtain ⟨t, ht, ht', hc⟩ := hcases i hi b hb hy hE X hX hcut r p hr₀ hp₀ hr' hp'
    have ht₁ := ht.trans hkm
    have ht₀ : 0 ≤ K * ϑ₅ := (hd.trans hdK).trans hkm
    exact (IsThirdRowComparison.exponent (h := u₁) («V» := rows) (W := W₁) hE hc
      (ht₁.trans hs) (by linarith only [ht₁, ht₀, hlog])).2.1.trans
        (mul_le_mul_of_nonneg_left ht' (by norm_num))
  have hsm := H₂out.isSmallLinkArgument_of_sizes (g₁ := g₁) hY₂.subset_of_nonempty_inter hsub'
    h₁₂ hχ₂ h₂in hδ hC₀ hcβ hc₂₈ hcoeff hsize hς (by linarith only [hsum, hr, hq]) ht₀ hτ₀
    (by linarith only [hsz, hϑ, htΛ]) hσ hS hsource (h₂'.trans (min_le_right _ _)) hHs
  refine H₂out.third_configuration_of_rows u₁
    hY hY₂ h1 hn hM hsub h₁₂ h₂₃ hδ hC hCl he hχ₂ hI hD hsh h₂in hsub' hF hbase hβ₀ hβd hd'
    ht₀ he₃ hτ₀ htΛ hϑ hcβ hc₂₈ hω hδn hsh₀ heps hκ hcoeff hsize hstageB
    (fun X hx x ↦ by rw [abs_of_nonneg (hχ X hx x).1]; exact (hχ X hx x).2)
    hdiff hKE hdist hdj hmax hδ' hqE hκχ hKK hKK' hsupp hone hk₁ hς hm₂ hq hH₀ hsmall hs
    hlog hs' hsm ht hτ hcol hB hΨ (fun X hx c hc _ ↦ ha X hx c hc) hkX hH hm hboundary
    ?_ ?_ ?_ ?_ ?_ hmaps hc herr' hres
  · intro i hi b hb hy hE
    by_cases hcut : ∃ X ∈ 𝒳, ∃ z ∈ C.bondCells hi b, χ X z ≠ 0
    · obtain ⟨X, hX, hcut⟩ := hcut
      have hXY := (hsupp X hX _ hcut.choose_spec.2).1
      obtain ⟨t, ht, -, hc⟩ := hcases i hi b hb hy hE X hX hcut d d hd hd
        (fun x _ ↦ stageFieldBound_le hn hKE hδ (hdist X hX x) (hdj X hX x)
          hϑ hϑς hδn hmax hδ' (hqE X hX hXY)) (fun _ _ _ ↦ hgauge X hX hXY _)
      exact ⟨t, ht, hc⟩
    push Not at hcut
    erw [thirdTransformOn_row (F := F₁) hY h1 hn hsupp hone hb hy
      (fun h ↦ (mem_sdiff.1 (mem_inter.1 h).1).2 hE.1) (fun _ ↦ hcut)]
    let d := 512 * K₀ * (r')
    have hd : 0 ≤ d := by unfold d; positivity
    have hcost : avgCoeff * (10 * d) ≤ K * r' := by
      simpa only [d, mul_assoc] using mul_le_mul_of_nonneg_right hKp hr
    have hten : 10 * d ≤ K * ϑ₅ :=
      ((le_mul_of_one_le_left (by positivity) (avgBounds).choose_spec.2.choose_spec.1).trans
        hcost).trans (mul_le_mul_of_nonneg_left (by linarith only [hsum, hς, hq]) (hk₀.trans hK₀))
    refine H₂out.third_comparisons hY hY₂ hsub h₁₂ hn hcol hmT hU ht₀ ht' hmove hbox hbox' hdn
      hloc ha₀ hz hp hdef hsupp₁ hWp hc₂ hh hk hF.gauge_mem hGc hg htcol hgcol hI hD hχ₂ hδ hC₀
      hsh₀ (hβd.trans hd') hsh (by linarith only [he', hkr]) ?_ hd ?_ (by positivity) ?_
      (by linarith only [hten, hsize']) (hten.trans hsurf) hsupp hstageB hframe hχ ha heX hKE
      hdist hdj hϑ hϑς hδn hmax hδ' hqE hq hω hrad hK hK' hcost i hi b hb hy hE
    · unfold d
      linarith only [he']
    · exact mul_le_mul (by linarith only [hg', hk₀])
        (by linarith only [mul_nonneg hς hρ, hω, hδn]) hsh₀ (by positivity)
    · have hq₂ : q₂ ≤ K₀ * (r') := by
        rw [show q₂ = C₂₈ * (ς * (C.spacing hₛ / C.spacing n)) by ring]
        exact mul_le_mul (by linarith only [hcoeff, hcβ, hC₀, hc₂₈])
          (by linarith only [hsh₀, hω, hδn]) (by positivity) hk₀
      have hsh' : (1 + Cfl) * sh ≤ K₀ * (r') :=
        mul_le_mul (by linarith only [hcoeff, hcβ, hc₂₈])
          (by linarith only [mul_nonneg hς hρ, hω, hδn]) hsh₀ hk₀
      unfold d
      linarith only [hq₂, hsh', mul_nonneg hk₀ hr]
  · intro i hi b hb hy
    rw [← cell_mask_support, thirdTransformOn_support]
    exact third_boundary_at (F := F₁) (χ := mask) (kX := kX) hY hcol
      (fun X hx x hy ↦ (hregion X hx x hy).2.1) hb hy
      (third_boundary_average hY hcol hloc ha₀ hz hp hdef hsupp₁ hb hy)
      (H₂out.secondConfig.eq_gauge.mono fun _ hx ↦
        mem_sdiff.2 ⟨unionSites_mono hsub (mem_sdiff.1 hx).1, (mem_sdiff.1 hx).2⟩)
      (hchart i hi b hb hy) (fun z hz T ↦ (hAd z hz T).1)
  · exact fun _ _ _ hb hy hbdy hne ↦
      thirdTransformOn_row (F := F₁) hY h1 hn hsupp hone hb hy hbdy (fun h ↦ (hne h).elim) rows
  · intro i hi b hb hy hl hi' _ X hX hstage
    have hleft := C.centre_mem_bondCells_left hi b
    have hpl := stage_plateau hl hi' hstage hleft
    obtain ⟨z', hz', hd⟩ := hpl
    have hu := (stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hz' (hd.trans (by omega))
      (by simp : dinf ((C.cells i hi).centre b.2) ((C.cells i hi).centre b.2) ≤ 3)).2.2
    have hXY := hY.subset_of_nonempty_inter.subset_of_mem_unionSites hX hu
      (mem_sdiff.1 (Scales.mem_bondsWithin.1 hy).1).1
    exact hframe i hi b hb hy hl X hX ⟨_, hleft,
      (hone X hX hXY _ ⟨z', hz', hd⟩).trans_ne one_ne_zero⟩
  subst A
  exact fun _ _ _ hb hy hl ho hn _ ↦ H₂out.secondConfig.thirdConfig_average_plain
    (unionSites_mono hsub) hWp hc₂ hloc ha₀ hz hp hdef hb hy hl ho hn

end Label.AreSmallOld

end CoreLean.WilsonLoop
