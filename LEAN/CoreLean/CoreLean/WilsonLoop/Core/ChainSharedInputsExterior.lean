module

public import CoreLean.WilsonLoop.Core.ChainSourceBoundsExterior

/-!
# The sources of a chain from the raw tests of the boxes

## Main statements

* `MoveBoxInputs.chainSource_le` bounds the sources everywhere from the raw tests.

## Implementation notes

The late bounds in `MoveBoxBounds` already use the bounds of the second move.
Only the five raw terms are needed to estimate the sources before that step.

## References

Core `eq:chain-sources`, `prop:chain-excess`, `prop:membership-moves`(i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid RetainedSmallField

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {Λ₁ Λ₂ Λ₃ : LinkObjects N C.toScales G} {T : ChainStageData ℓ} {p : MoveExcessParams}

local notation "πₙ" => CubeSystem.pi C n (Label.ord_le ℓ)
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₃)
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₁)
local notation "Dₙ" => chainNewSeq h𝒳 hL
local notation "qₗ" => chainUnitRatio h𝒳 hL
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "𝔇₀" => stageSourceAt h𝒳 hL 𝔫 ν Y₁ T p
local notation "𝔇" => DomainSeq.decaySup (LocalisedSetting.D' 𝔖₃) (FlowNumbers.rate ν / 2)
  (fun _ ↦ True) id 𝔇₀
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "rad" => Scales.L (CubeSystem.toScales C) ^
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)) *
  Scales.L (CubeSystem.toScales C) ^
    OperationParams.oldOrder (ROperationParams.toOperationParams P) n

variable {a K r ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}

local notation "stages" => StageSourceData (P := P) 𝒳 ν Y₁ T p
local notation "𝔔" => chainGlobalSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) (ChainStageData.ς T)
local notation "globalTerm" => fun y ↦ qₗ y * 𝔔 + (MoveExcessParams.ω p + 𝔇 y)
local notation "coef" => a + 5 * MoveExcessParams.C₃₁ p * a
local notation "split₁" => ThirdSourceSplit h𝒳 hL 𝔫 ν Y₁ Y₃ Z Λ₁ T p a

local notation "𝔑" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "previous" => HasSecondFieldBound h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p a
local notation "factor" => (6210 + linkSourceConst Cl 1) *
  ((coef) * Scales.L (CubeSystem.toScales C))
open LatticeKappa LatticePaths SmallFieldBlocks Transports

local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)
local notation "K₁" => refinedLinkConst (Scales.L (CubeSystem.toScales C)) (FlowNumbers.rate ν) K
variable {ρ : EvaluationRadii} {Cα : ℝ} {j : ℕ} {Ω : ℕ → Finset (Site C.size)}
  {t ϑ₆ C₂₉ C₃₂ eh u C₂₈ : ℝ} {g g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
local notation "raw" => max (max (ChainStageData.r' T) (MoveExcessParams.q p))
  (ChainStageData.ς T + MoveExcessParams.δ' p)
local notation "thirdCap" => 5 * MoveExcessParams.C₃₁ p * (raw) + a * ChainStageData.ς T
local notation "rawCap" => max (C₂₈ * CubeSystem.M C * ChainStageData.ς T) (thirdCap)

/-- The five raw terms of Core `eq:chain-sources` together cost at most
`5 B / 6`. This estimate precedes the use of the link moduli. -/
theorem MoveBoxInputs.chainSource_le {f : ℕ → ℝ} {v : ℝ}
    (I : MoveBoxInputs h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₂ Λ₃ T p f a u C₂₈ g g₀)
    (S : split₁) (D : stages)
    (h : HasMoveSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁.cutoff Λ₂.cutoff Λ₃.cutoff
      Λ₁.argument Λ₂.argument Λ₃.argument f v) (hv : v ≤ 6) (x : Site C.size) :
    𝔑 x ≤ f n + 5 * p.B / 6 := by
  have hς := D.size
  have hc := I.nonneg
  have h₂ := I.second.hasInnerBound hc hς
  have h₁ := S.hasInnerBound D I.coeff
  have hb : 0 ≤ (rawCap) := le_max_of_le_left (by positivity)
  have hδ : 0 ≤ ν.rate / 2 := div_nonneg D.rate (by norm_num)
  have hbudget : 6 * (rawCap) ≤ p.B := by
    refine le_trans ?_ I.allowance
    exact mul_le_mul (le_mul_of_one_le_right (by norm_num)
      (Real.one_le_exp hδ)) (le_max_left _ _) hb (by positivity)
  have hd (z) : Real.exp (-(ν.rate / 2) * (𝔖₃).D'.siteDist x z) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 hδ) ((𝔖₃).D'.siteDist_nonneg _ _))
  refine (h.chainSource_le x).trans (add_le_add ?_ ?_)
  · have hn : 0 ≤ (Dₙ).layerProfile n f x := mul_nonneg (by positivity) (h.profile.nonneg _)
    refine (mul_le_of_le_one_left hn (by linarith only [hv])).trans ?_
    exact (mul_le_of_le_one_left (h.profile.nonneg _) (pow_le_one₀ (by norm_num)
      (by norm_num))).trans (h.profile.mono _ _
        (h𝒳.sc_le_of_Ω_subset hL (D := Dₙ) (fun _ ↦ subset_rfl) x) le_rfl)
  · unfold chainInnerSource LocalisedSetting.fieldSource
    refine le_trans ?_ (show (rawCap) + (rawCap) + ((rawCap) + (rawCap) + (rawCap)) ≤
      5 * p.B / 6 by linarith only [hbudget])
    refine add_le_add (add_le_add ((DomainSeq.decaySup_le_iff hb).2 fun y hy ↦ ?_)
      ((DomainSeq.decaySup_le_iff hb).2 fun y hy ↦ ?_))
      ((DomainSeq.decaySup_le_iff (add_nonneg (add_nonneg hb hb) hb)).2 fun c _ ↦ ?_)
    · exact (mul_le_mul_of_nonneg_left (le_max_of_le_left (h₂.form y hy))
        (Real.exp_nonneg _)).trans (mul_le_of_le_one_left hb (hd _))
    · exact (mul_le_mul_of_nonneg_left (le_max_of_le_right (h₁.form y hy))
        (Real.exp_nonneg _)).trans (mul_le_of_le_one_left hb (hd _))
    · exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_max_of_le_left (I.first c))
        (le_max_of_le_left (h₂.exponent c))) (le_max_of_le_right (h₁.exponent c)))
        (Real.exp_nonneg _)).trans
          (mul_le_of_le_one_left (add_nonneg (add_nonneg hb hb) hb) (hd _))

end CoreLean.WilsonLoop.Label.AreSmallOld
