module

public import CoreLean.WilsonLoop.Core.ChainFarStep
public import CoreLean.WilsonLoop.Core.PlainChain

/-!
# The three steps at a pair

## Main statements

* `Label.AreSmallOld.pairBoxData_eq_averages` and `pairCutData_eq_averages`
  give agreement on bonds beginning outside the treated region.
* `Label.AreSmallOld.isStep_chain` gives the inputs of `ChainFar.three_links`
  for the two actual chains, when the last domain contains no component.

## References

Core `def:chain-pair`, `def:plain-chain`, `lem:kept-anchors`(i), `lem:chain-far`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open ChainFar DomainSeq SequenceIndex

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G}
  {Y₁ Y₂ Y₃ Wp : Finset (Site C.size)} {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N}

namespace Label.AreSmallOld

variable {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

/-- Inner data for `c₃` and `c₃ᵖ` agree off the boxes, in particular at any bond
beginning outside the treated region, Core `lem:chain-far`. -/
theorem pairBoxData_eq_averages (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hz : (C.cells i hi).centre b.2 ∉ ℓ.treatedRegion 𝒳) :
    ℓ.pairBoxData P.toOperationParams 𝒳 A.boxField A.config i b.1 b.2 =
      C.complexAverages A.config i b.1 b.2 :=
  ComplexData.piecewise_apply_of_notMem hi fun h ↦ hz
    (h𝒳.centre_mem_treatedRegion_of_mem_bondsMeeting (mem_chainBoxBonds.1 h).1.le
      (mem_chainBoxBonds.1 h).2)

/-- The additional trivial bonds of `c₂` have an end in the reduced region, hence
also an end in a box, Core `lem:chain-far`. -/
theorem pairCutData_eq_averages (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hz : (C.cells i hi).centre b.2 ∉ ℓ.treatedRegion 𝒳) :
    ℓ.pairCutData P.toOperationParams 𝒳 A.cutReference A.config i b.1 b.2 =
      C.complexAverages A.config i b.1 b.2 := by
  rw [pairCutData, ComplexData.piecewise_apply_of_notMem hi (fun h ↦ hz
    (h𝒳.centre_mem_treatedRegion_of_mem_bondsMeeting (mem_chainBoxBonds.1 h).1.le
      (mem_chainBoxBonds.1 h).2))]
  exact ComplexData.piecewise_apply_of_notMem hi fun h ↦ hz
    (h𝒳.centre_mem_treatedRegion_of_mem_bondsMeeting (mem_chainCutTrivialBonds.1 h).1.le
      (Scales.bondsMeeting_mono h𝒳.chainReducedRegion_subset_treatedBoxRegion
        (mem_chainCutTrivialBonds.1 h).2.1))

/-- All inner data of the third link are averages if there is no component in
the domain, Core `def:chain-pair`(i). -/
theorem pairLabelData_eq_averages (hi : i ≤ C.k) (h : ℓ.componentsIn 𝒳 Y₁ = ∅) :
    Z.pairLabelData P.toOperationParams 𝒳 A Y₁ i b.1 b.2 =
      C.complexAverages A.config i b.1 b.2 := by
  apply gluedLabelData_of_notMem (hi := hi) (b := b)
  · simp [chainNbhd, h]
  · simp [h]

end Label.AreSmallOld

namespace ChainFar

variable {S : Scales} {e e' d d' k R R' T T' M : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} {hd : d ≤ S.mT} {hd' : d' ≤ S.mT} {hk : k ≤ S.mT}

/-- Representatives at a common base and the logarithms of their data, as in
“The links as moved minimisers” in `lem:chain-far`. -/
structure Comparison (G : GaugeGroup N) (S : Scales) where
  base : GField G S.size
  K : Form1 N S.size
  P : Form1 N S.size
  actual : ComplexData N S
  plain : ComplexData N S
  regular : ComplexData N S
  F : Form1 N S.size
  gauge : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  reference : Config N S.size
  sites : Finset (Site S.size)

namespace Comparison

variable (a : Comparison G S) (D' : DomainSeq S d' hd' T') [NeZero T']

/-- The two rows of `eq:link-difference`, subtracted. -/
def rows := rowDifference D' a.actual a.plain a.regular

/-- Joint field and gauge error of `lem:chain-far`. -/
def error := D'.linkError a.base.toConfig a.K a.P

/-- Size of the transported chain field on outer patches, Core `lem:chain-far`. -/
def size (𝔖 : LocalisedSetting he R he' R') (x : Site S.size) :=
  unitNorm (a.reference.gauge a.gauge) (AdF1 a.gauge a.F) (𝔖.D.spacingAt x) x

/-- Chart hypotheses, the input from `lem:kept-anchors`(i) and the response
estimate of `DomainSeq.exists_linkError_le` for a specified pair of prescriptions. -/
structure Fits (Q : Numbers) (D₀ : DomainSeq S k hk M) [NeZero M] (Z : Finset (Site S.size))
    (D : DomainSeq S d hd T) [NeZero T] (𝔖 : LocalisedSetting he R he' R')
    (I Ip : ComplexData N S) (H : Form1 N S.size) (W Wp : Config N S.size)
    (prev : Site S.size → ℝ) (β r l : ℝ) : Prop where
  charts : StepCharts Q G D₀ Z D D' 𝔖 a.sites a.F a.gauge (D.linkData I H W)
    (D.linkData Ip 0 Wp) a.actual a.plain a.regular prev r l
  kept : 𝔖.UnitDecaysFrom D₀ a.sites Z β (Q.δ₅ / 2) Q.KH a.reference a.F
  response : ∀ x, a.error D' x ≤ Q.response * D'.linkMoment Q.δ₂ (a.rows D') x

/-- When all bonds are inner and the prescribed data agree, vanishing fields
give an instance even at radius zero. This includes the uncut sequence with
the same data on both sides of the comparison in `lem:chain-far`. -/
theorem exists_fits_self (Q : Numbers) (D₀ : DomainSeq S k hk M) [NeZero M]
    (Z : Finset (Site S.size)) (𝔖 : LocalisedSetting he R he' R') (I : ComplexData N S)
    (W : Config N S.size) (U : GField G S.size) (β r l : ℝ) :
    ∃ a : Comparison G S, a.Fits D' Q D₀ Z D' 𝔖 I I 0 W W 0 β r l := by
  let B := D'.linkData I 0 W
  let a : Comparison G S := ⟨U, 0, 0, B, B, B, 0, 1, U.toConfig, univ⟩
  refine ⟨a, ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [a, layerRows_self, norm_zero] using Q.radius_nonneg
  · simpa only [a, layerRows_self, norm_zero] using Q.radius_nonneg
  · exact fun c _ hb ↦ (hb (D'.mem_layerBonds_lbondSite c)).elim
  · intro x _ t _
    simp only [a, unitNorm_zero, LocalisedSetting.unitHolder_zero, add_zero]
    exact mul_nonneg Q.KH_nonneg (Real.exp_nonneg _)
  · intro x
    have h : a.error D' x = 0 := by
      simp [a, error, linkError, linkGauge, unitNorm_zero]
    rw [h]
    exact mul_nonneg Q.response_nonneg (RetainedVariational.retainedComparisonMoment_nonneg
      _ _ _ _ _)

end Comparison

end ChainFar


namespace Label.AreSmallOld

variable [NeZero N] [CompactSpace G.carrier] {Zp : PlainCentre G C.toScales}
  {a₃ a₂ a₁ : Comparison G C.toScales} {Q : Numbers} {r l β : ℝ}

local notation "D₃" => newSeqOn h𝒳 𝔟 hL Y₃
local notation "D₂" => outerSeqOn h𝒳 𝔟 hL Y₂
local notation "D₁" => labelSeqOn ℓ 𝔟 Y₁
local notation "𝔖₃" => firstSetting h𝒳 𝔟 hL Y₃
local notation "𝔖₂" => secondSetting h𝒳 𝔟 hL Y₂
local notation "𝔖₁" => thirdSetting h𝒳 𝔟 hL Y₁
local notation "𝒟" => chainNewSeq h𝒳 hL
local notation "𝒵" => treatedRegion ℓ 𝒳
local notation "𝓈" => Source.ofSeq 𝒟 ↑𝒵

/-- **The three inputs of the recursion** in `lem:chain-far` when `Y₁` contains
no component. Link 2 forms averages with the outer part of the cut sequence,
and measures the chain field in the units of the old sequence. Link 1 uses
the full label sequence localised to `Y₁`. -/
theorem isStep_chain (hn : ℓ.componentsIn 𝒳 Y₁ = ∅)
    (hr : 0 < r) (hc : HasOuterAverageChart G C.L r)
    (hl : 1 ≤ l) (hav : outerDataConst r * l ≤ Q.Cav)
    (hsize : C.L ≤ 27 * C.L ^ 𝔟.eMc)
    (hsep : summationR1 C.L (1 / 2) (Q.rate / 8) ≤ ((27 * C.L ^ 𝔟.eMc : ℕ) : ℝ))
    (h₃ : a₃.Fits D₃ Q 𝒟 𝒵 𝒟 𝔖₃
      (ℓ.pairBoxData P.toOperationParams 𝒳 A.boxField A.config) (C.complexAverages A.config)
      A.form₃ A.config A.config 0 β r l)
    (h₂ : a₂.Fits D₂ Q 𝒟 𝒵 outerSeq[h𝒳, hL, 𝔟] 𝔖₂
      (ℓ.pairCutData P.toOperationParams 𝒳 A.cutReference A.config) (C.complexAverages A.config)
      A.form₂ (h𝒳.firstConfig 𝔟 hL Wp Y₃ Z A) (h𝒳.plainFirst 𝔟 hL Wp Y₃ Zp A.config)
      (a₃.error D₃) β r l)
    (h₁ : a₁.Fits D₁ Q 𝒟 𝒵 ℓ.toDomainSeq 𝔖₁
      (Z.pairLabelData P.toOperationParams 𝒳 A Y₁) (C.complexAverages A.config)
      A.form₁ (h𝒳.secondConfig 𝔟 hL Wp Y₂ Y₃ Z A)
      (h𝒳.plainSecond 𝔟 hL Wp Y₂ Y₃ Zp A.config) (a₂.error D₂) β r l) :
    IsStep Q 𝓈 D₃ (a₃.rows D₃) 0 (a₃.error D₃) (a₃.size 𝔖₃) ∧
    IsStep Q 𝓈 D₂ (a₂.rows D₂) (a₃.error D₃) (a₂.error D₂) (a₂.size 𝔖₂) ∧
    IsStep Q 𝓈 D₁ (a₁.rows D₁) (a₂.error D₂) (a₁.error D₁) (a₁.size 𝔖₁) := by
  have hm : 2 ≤ C.mT := by have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; omega
  refine ⟨h₃.charts.isStep 𝔟.hG hr hc hl hav hm (fun _ ↦ inter_subset_left) hsize hsep
    (fun i hi b hz ↦ h𝒳.pairBoxData_eq_averages (b := b) hz) h₃.kept h₃.response,
    h₂.charts.isStep 𝔟.hG hr hc hl hav hm ?_ hsize hsep
      (fun i hi b hz ↦ h𝒳.pairCutData_eq_averages (b := b) hz) h₂.kept h₂.response,
    h₁.charts.isStep 𝔟.hG hr hc hl hav hm ?_ hsize hsep
      (fun i hi b _ ↦ pairLabelData_eq_averages (b := b) hi hn) h₁.kept h₁.response⟩
  · exact fun j ↦ (outerSeqOn_Ω_subset_newSeqOn_Ω (𝔟 := 𝔟) (h𝒳 := h𝒳) (hL := hL)
      (Subset.refl Y₂) j).trans inter_subset_left
  · exact fun j ↦ (labelSeqOn_Ω_subset_newSeqOn (𝔟 := 𝔟) (h𝒳 := h𝒳) (hL := hL)
      (Subset.refl Y₁) j).trans inter_subset_left

end Label.AreSmallOld

end CoreLean.WilsonLoop
