module

public import CoreLean.WilsonLoop.Core.StageFrameFamilyHolder
public import CoreLean.WilsonLoop.Core.ThirdConfigEndsForm
public import CoreLean.WilsonLoop.Core.ThirdConfigInputsSource

/-!
# The modulus of the stage field in the third configuration

## Main statements

* `stageFieldBound_eq_thirdStageBound` puts the component sum in the source notation.
* `ThirdFormModuli.of_stageFrameProduct` supplies the component estimate with factor two.

## Implementation notes

The stencil indicator tests the whole enlarged support. Its centre need not
belong to the support of the cutoff. Use the untruncated sequence of sizes
for summation and separate the top datum when passing to the third source.
Only the distances to ordinary rows have the factor `7/8` of the product estimate.

## References

Core `lem:stage-frame` (ii), `prop:third-configuration` (i), `prop:chain-excess`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks LocalisedSetting SmallFieldBlocks StageFrameData

variable {N : ℕ} {G : GaugeGroup N}
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X Y₁ : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Z : ℓ.ChainCentre G} {p : MoveExcessParams}
  {x : Site C.size} {ω : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {δ' : ℕ → ℝ} {K ϑ δmax ς r' : ℝ}

local notation "mask" => thirdStageStencil ℓ P 𝒳 hL Y₁
local notation "KE" => K * stageLayerFactor C.L (FlowNumbers.rate ν)
local notation "data₁" => thirdStageData h𝒳 hL 𝔫 (7 / 8) mask ω KE δ' δmax ς r'
local notation "a₀" x:arg => DomainSeq.spacingAt (chainOldSeq h𝒳 hL) x
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))
local notation "distances" hX:arg x:arg => stageFineDistance h𝒳 hX hL 𝔫 x

/-- The sum in `lem:stage-frame` (ii) stops before `n`. Hence the truncation
in `thirdStageData` preserves the sum when the top datum is supplied separately. -/
theorem stageFieldBound_eq_thirdStageBound {d : ℝ} (hX : X ∈ 𝒳)
    (hn : δ' n = p.δ') (hd : Real.exp (-(1 / 2) * ν.rate * d) = stageBoxWeight ℓ P ν X x) :
    stageFieldBound C n KE ν.rate ϑ (δ' n) δ' (sc x) (a₀ x) d
      (fun j ↦ 7 / 8 * (distances hX x) j) (ω X) =
      h𝒳.thirdStageBound hL ν data₁ p X ϑ x := by
  unfold stageFieldBound thirdStageBound
  rw [hn, hd]
  refine congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl ?_)) rfl
  refine sum_congr rfl fun j hj ↦ ?_
  rw [thirdStageData_distance hX]
  simp only [DomainSeq.spacingAt, thirdStageData, ite_eq_left (mem_Ico.1 hj).2]

variable [NeZero N] [CompactSpace G.carrier]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {Q Qℝ : Set V} {q : V} {Cl Cfl cg M : ℝ} {Cβ : ℝ → ℝ}
  {F : ThirdSurfaceFields N C} {d₂ : Form1 N C.size}
  {Y : Finset (C.pi n ℓ.ord_le).Idx → ℕ → Form1 N C.size}
  {T : Finset (C.pi n ℓ.ord_le).Idx → ℕ → StageFrameData G C.toScales V}
  {c : Finset (C.pi n ℓ.ord_le).Idx → ℕ → V → Config N C.size}
  {E : Finset (C.pi n ℓ.ord_le).Idx → ℕ → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}

local notation "Rₘ" hX:arg m:arg => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX m
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P)
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "aX" => stageFrameProduct (ℓ := ℓ) P Y
local notation "third" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)
local notation "χ" => thirdStageCutoffs ℓ P 𝒳 Y₁ hL
local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F K₂ d₂ χ aX

/-- Supply `ThirdFormModuli.component` for the product of the actual stage
fields. The test on the fringe of the hole is independent of those fields.
The row estimates may use any lower bound on the distance to the box, as
in `stageRowEstimates_of_rate`. -/
theorem ThirdFormModuli.of_stageFrameProduct
    (hp : q ∈ Q) (hm : P.depth + 2 ≤ C.R n)
    (hY : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ m ≤ P.depth, Y X m = (T X m).field q)
    (h : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → ∀ m ≤ P.depth,
      (T X m).Ready (Rₘ hX m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν Z.base n (Yₘ X m)
        Q Qℝ Cl Cfl cg Cβ (c X m))
    (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1)
    (hδ : 0 < ν.rate) (hlog : 8 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (ht : 0 ≤ ϑ) (hn : ∀ j ≤ n, 0 ≤ δ' j) (htop : δ' n = p.δ')
    (hmono : ∀ i ≤ n, ∀ j ≤ i, δ' j ≤ δ' i)
    (hrows : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → ∀ x, mask X x ≠ 0 →
      ∀ d : ℝ, 0 ≤ d → (∀ z ∈ ℓ.treatedBox P.toOperationParams X, d * (C.L : ℝ) ^ n ≤ dinf x z) →
      ∃ B η ξ : ℝ, 0 ≤ B ∧ 0 ≤ η + 2 * Cfl * ξ ∧
        h𝒳.StageRowEstimates hL 𝔫 hX ν Cl Cfl Z.base
          (fun i ↦ withComparisonRows (T X i) (E X i)) q x B η ϑ (δ' n) d δ' (distances hX x) ∧
        (∀ m ≤ P.depth, (Rₘ hX m).dataNorm ν.rate ((T X m).exponent q) x ≤
          (Rₘ hX m).dataNorm ν.rate (E X m) x + ξ) ∧
        2 * (2 * Cfl) * (B * stageScaleLoss C.L ν.rate) ≤ K ∧
        2 * (P.depth + 1) * (η + 2 * Cfl * ξ) ≤ ω X ∧
        stageFieldSum C ord n K ν.rate ϑ (δ' n) δ' (sc x) (a₀ x) d
          (distances hX x) (ω X) ≤ 1 / 20000)
    (hfringe : ∀ x ∈ (third).plusSites, x ∈ hole →
      (third).unitHolder ν.βd Z.base.toConfig inner₁ x ≤ M) :
    h𝒳.ThirdFormModuli hL 𝔫 ν Y₁ Z data₁ p ϑ F d₂ aX M 2 := by
  obtain ⟨D, hD⟩ := h𝒳.exists_third_box_distance hδ.le
  refine ⟨hfringe, fun X hX hsub x hx ↦ ?_⟩
  obtain ⟨-, hr, hf, -⟩ := thirdStageStencil_region (h𝒳 := h𝒳) hX hx
  obtain ⟨hd, hd', heq⟩ := hD X hX x
  obtain ⟨B, η, ξ, hB, hη, hs, he, hK, hω, hc⟩ := hrows X hX hsub x hx _ hd hd'
  rw [← stageFieldBound_eq_thirdStageBound hX htop heq]
  exact holder_stageFrameProduct hp hsub (hY X hX hsub) (h X hX hsub) hm hr hf
    hβ.1 hβ.2 hs he hδ hlog hB hη ht hn hmono hK hω hc

end CoreLean.WilsonLoop.Label.AreSmallOld
