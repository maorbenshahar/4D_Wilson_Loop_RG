module

public import CoreLean.WilsonLoop.Core.ThirdConfigInputsCells

/-!
# The logarithmic rows with the cell selection

In case (4) of `prop:third-configuration` (ii) the full and cut-off
fields are measured on both averaging blocks. Only ends with uncovered
cells contribute a gauge error. The field still uses the original
pointwise cut-off of `eq:third-objects`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid SmallFieldBlocks SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {Cfl Cl cg e C₂₈ ϑcol ϑf ϑ t τ₀ ς : ℝ} {Cβ : ℝ → ℝ}
  {Zr : MinimiserCentre G C.toScales} {Wp : Finset (Site C.size)}
  {B : FlowBase N C.toScales} {A : ℓ.ChainArguments N}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {θ χ₂ : Site C.size → ℝ} {𝔄 A₀ y₃ 𝒜 y₂ H₁ H₂ : Form1 N C.size}
  {u₀ v k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {D : ThirdPairData N C.toScales}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))

variable {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

local notation "J₂" => secondPairArgument ℓ P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A y₃ k₃
local notation "output₂" => IsSecondOutput h𝒳 hL 𝔫 ν Y₃ Y₂ Zr Z Wp Cfl Cl e C₂₈ ϑcol ϑf
  ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J₂ h 𝒜 E υ y₂ g₂ k₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "old" => chainOldSeq h𝒳 hL
variable {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
  {X : Finset (C.pi n ℓ.ord_le).Idx}
local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₁
  (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂) D₃ Z A

variable {p : ℝ}
  {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "d₂" => movedForm (C.spacing 0) y₂ (-𝒜)
local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ (FlowBase.form B) A₀
local notation "F₁" => ThirdPairData.surfaceFields D H₁ H₂ a₂ θ v
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F₁ K₂ d₂ χ aX
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config B)
local notation "W₁" => expMul (C.spacing 0 : ℂ) inner₁ W₂
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))

variable {KE ϑbox δn δmax : ℝ} {δ' : ℕ → ℝ}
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
local notation "stage" X:arg => IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE
  (FlowNumbers.rate ν) ϑbox δn δmax δ' ω DX dj (GField.toConfig (ChainCentre.base Z)) X
local notation "ends" =>
  ({Prod.snd b, Prod.snd b + unit _ (Prod.fst b)} : Finset (Site (C.cellNum i)))
local notation "u₁" => thirdTransformOn ℓ P 𝒳 mc (ThirdSurfaceFields.gauge F₁)
  (ThirdSurfaceFields.v F₁) (thirdCellSites ℓ χ) kX k₂
local notation "E₁" => thirdExponent h𝒳 hL χ u₁ rows W₁
local notation "mask" => fun X ↦ Set.indicator (thirdCellSites ℓ χ X) (fun _ ↦ (1 : ℝ))
local notation "fieldCost" X:arg y:arg => stageFieldBound C n KE (FlowNumbers.rate ν) ϑbox δn δ'
  (sc y) (DomainSeq.spacingAt old y) (DX X y) (dj X y) (ω X)
local notation "endPt" u:arg => CubeGrid.centre (C.cells i hi) u
local notation "gaugeCost" u:arg => KE * (δn + DomainSeq.spacingAt old (endPt u) / C.spacing n *
  Real.exp (-(1 / 2) * FlowNumbers.rate ν * DX X (endPt u)) * ϑbox +
  OperationParams.depth (ROperationParams.toOperationParams P) * δmax) + ω X

omit [NeZero N] [CompactSpace G.carrier] in
private theorem mask_ne_zero {x} :
    (mask) X x ≠ 0 ↔ x ∈ thirdCellSites ℓ χ X := by
  simp [Set.indicator]

omit [NeZero N] [CompactSpace G.carrier] in
private theorem mask_support :
    (fun X ↦ Function.support ((mask) X)) = thirdCellSites ℓ χ := by
  ext X x
  exact mask_ne_zero

/-- The comparison of the averages in case (4) of `prop:third-configuration`.
The parameter `r` is read on both blocks. The hypothesis on `p` can
be omitted at either end whose cell meets the support. -/
theorem IsSecondOutput.third_stage_comparison_cells (out₂ : output₂)
    (hsub : Y₁ ⊆ Y₂) (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hm : 2 ≤ C.mT) (hU : IsReferenceField 𝔖₁ 𝔫.cubeTest.hG t U₁)
    (ht : 0 ≤ t) (ht' : t ≤ radius)
    (hmove : (1 + Cfl * ϑcol) * τ₀ + Cfl * ϑcol ≤ radius)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (H : h𝒳.IsThirdExponentBond hL χ i hi b)
    (hX : X ∈ 𝒳) (hcut : ∃ z ∈ C.bondCells hi b, χ X z ≠ 0)
    (hsupp : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (hstage : X ⊆ Y₁ → stage X)
    (hone : X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ sc z) → χ X y = 1)
    (hframe : ∃ cX, (rows) i b.1 b.2 = C.complexAverages cX i b.1 b.2 ∧
      EqOnBondsIn (C.bondCells hi b) cX ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X)))
    (hχ : ∀ x, χ X x ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ c ∈ bondsIn (C.bondCells hi b), aX X c.1 c.2 ∈ G.lieC)
    {r : ℝ} (hr : ∀ x ∈ C.bondCells hi b, fieldCost X x ≤ r)
    (he : ∀ u ∈ ends, (∀ z ∈ (C.cells i hi).sites u, χ X z = 0) →
      eX X ((C.cells i hi).centre u) ∈ G.complexified ∧ gaugeCost u ≤ p)
    (hr₀ : 0 ≤ r) (hs : r ≤ radius) (hp : 0 ≤ p) :
    IsThirdRowComparison G (max (coeff * r) p)
      ((rows).transform (fun x ↦ ((u₁) x)⁻¹) i b.1 b.2) (C.complexAverages W₁ i b.1 b.2) := by
  obtain ⟨y, hy', hχy⟩ := hcut
  obtain ⟨hXY, z', hz, hd'⟩ := hsupp X hX y hχy
  have hz' (x) (hx : x ∈ C.bondCells hi b) := H.stage_cells hX hz hd' hy' hx
  have hcells := third_cells hc hb hy
  obtain ⟨cX, hV, hf⟩ := hframe
  rw [Scales.complexAverages_of_le cX hi] at hV
  obtain ⟨A', hW, hA⟩ := third_prelink_move (Y₁ := Y₁) hsub out₂.collarFlow
    out₂.chainLink.isFlowArgument.isFlowSource.norm_le
  rw [← mask_support, thirdTransformOn_support]
  obtain ⟨hl, hr'⟩ := (old).bc_centre_of_mem_layerBonds H.mem_old_layer
  have hrow {y} (hy : bc (old).toDomSeq y = y) :=
    thirdTransformAt_eq (χ := mask) (κ := (F₁).gauge) (v := (F₁).v)
      (kX := kX) (k₂ := k₂) (j := mc) (h𝒳 := h𝒳) (hL := hL) ((mem_detB_iff_bc_eq _ _).2 hy)
  rw [ComplexData.transform, dite_eq_left hi,
    hrow hl, hrow hr']
  have hav := (hstage hXY).comparison_on (ψ := mask) (F := F₁) (Y := Y₁) («d₂» := d₂)
    («V» := rows) («W₂» := W₂) (U := Z.base) hX H hm ht ht' hU.mem_regularFields
    (hcells.trans (𝔖₁).Y_subset_X) (hW.mono hcells)
    (fun c hc ↦ (hA c (bondsIn_mono hcells hc)).imp_right (fun h ↦ h.trans hmove))
    hV hf hz' (fun x _ ↦ hχ x) ha hr hr₀ hs hp
  have hdis : ∀ x ∈ C.bondCells hi b, ∀ T ∈ 𝒳, (mask) T x ≠ 0 → T = X := by
    intro x hx T hT htx
    have h := thirdCellSites_region (h𝒳 := h𝒳) (hL := hL) hT (hsupp T hT) (mask_ne_zero.1 htx)
    exact eq_of_mem_unionSites_of_mem_largeComponents
      (h𝒳 T hT).mem_largeComponents (h𝒳 X hX).mem_largeComponents h.2.2.2 (hz' x hx).2.2
  specialize hav hdis
  rw [ComplexData.transform, dite_eq_left hi] at hav
  apply hav
  intro x hx hxχ
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ ends, x = (C.cells i hi).centre u := by
    rcases hx with hl | hr
    exacts [⟨b.2, by simp, hl⟩, ⟨b.2 + unit _ b.1, by simp, hr⟩]
  have hmiss := mt (mem_thirdCellSites_iff (h𝒳 := h𝒳) (hL := hL) hX (hsupp X hX)
    hone H.1 hu).2 (fun h ↦ mask_ne_zero.2 h hxχ)
  push Not at hmiss
  exact ⟨Subgroup.mem_sup_left (he u hu hmiss).1, (he u hu hmiss).2⟩

/-- The local logarithmic bound in `prop:third-configuration` (ii).
The maximum uses the two blocks for the field and only the uncovered
ends for the gauge. In particular `p = 0` works for two covered ends. -/
theorem IsSecondOutput.thirdExponent_stage_cells (out₂ : output₂)
    (hsub : Y₁ ⊆ Y₂) (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hm : 2 ≤ C.mT) (hU : IsReferenceField 𝔖₁ 𝔫.cubeTest.hG t U₁)
    (ht : 0 ≤ t) (ht' : t ≤ radius)
    (hmove : (1 + Cfl * ϑcol) * τ₀ + Cfl * ϑcol ≤ radius)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (H : h𝒳.IsThirdExponentBond hL χ i hi b)
    (hX : X ∈ 𝒳) (hcut : ∃ z ∈ C.bondCells hi b, χ X z ≠ 0)
    (hsupp : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (hstage : X ⊆ Y₁ → stage X)
    (hone : X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ sc z) → χ X y = 1)
    (hframe : ∃ cX, (rows) i b.1 b.2 = C.complexAverages cX i b.1 b.2 ∧
      EqOnBondsIn (C.bondCells hi b) cX ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X)))
    (hχ : ∀ x, χ X x ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ c ∈ bondsIn (C.bondCells hi b), aX X c.1 c.2 ∈ G.lieC)
    {r : ℝ} (hr : ∀ x ∈ C.bondCells hi b, fieldCost X x ≤ r)
    (he : ∀ u ∈ ends, (∀ z ∈ (C.cells i hi).sites u, χ X z = 0) →
      eX X ((C.cells i hi).centre u) ∈ G.complexified ∧ gaugeCost u ≤ p)
    (hr₀ : 0 ≤ r) (hs : r ≤ radius) (hp : 0 ≤ p)
    (hsize : max (coeff * r) p ≤ 1 / 32)
    (hlog : 34 * max (coeff * r) p ≤ (exists_bondRows_mem_lieC G).choose) :
    ‖(E₁) i b.1 b.2‖ ≤ 68 * max (coeff * r) p := by
  have hc' := out₂.third_stage_comparison_cells (D := D) (H₁ := H₁) (H₂ := H₂)
    hsub hc hm hU ht ht' hmove hb hy H hX hcut hsupp hstage hone hframe hχ ha hr he hr₀ hs hp
  exact (IsThirdRowComparison.exponent (h := u₁) («V» := rows) (W := W₁) H hc' hsize hlog).2.1

end CoreLean.WilsonLoop.Label.AreSmallOld
