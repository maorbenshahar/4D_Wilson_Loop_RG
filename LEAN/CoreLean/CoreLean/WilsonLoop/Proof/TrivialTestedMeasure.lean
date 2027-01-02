module

public import CoreLean.WilsonLoop.Core.TrivialBackgroundField
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.WithDensityMap
public import CoreLean.WilsonLoop.Proof.HistoryTermMajorant
public import CoreLean.WilsonLoop.Proof.RunTotalMass
public import CoreLean.WilsonLoop.Proof.TrivialTermLowerBound
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# The stopping test in the Haar bound for a term without large fields

## Main statements

* `CoreTerm.IsDensityTerm.toMeasure_le_of_noLargeFields` keeps the label test in the
  upper bound of [WL] `eq:term-majorant`, as a measure inequality on block fields.
* `exists_sharp_majorant_of_tested_measure_le` gives the integrable majorant for one
  side of [WL] `prop:stopping-shells`, assuming the tested upper bound and the mass
  lower bound with a common scalar factor.

## Implementation notes

The block law in Core `eq:density` is Haar before weighting for the label without
large fields. The test depends only on the block field. We retain this factor when
pushing the pointwise bound forward, so that the second result can cancel it wherever
it is positive. No estimate of the rest at a zero of the test is needed.

In the application to two runs, the identification of the physical variables
(Supplement `lem:matched-terms`) and the bounds with the rescaled masses are needed
separately for each run.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop

namespace CoreTerm.IsDensityTerm

variable {N n : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]
  {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C}
  {S : DensitySpaces N C}

/-- Upper bound for the real exponent of Core `eq:density` on the history where the
test is nonzero, in the case of [WL] `eq:term-majorant` without large fields.
The regular estimates are assumed here (expected from Core `eq:theorem-two`).
The constant of the term is kept before the common normalisation. -/
theorem re_exponent_le_of_noLargeFields (ht : t.IsDensityTerm c D S)
    (hz : t.label.NoLargeFields) {E b B : ℝ} (hE : 0 ≤ E) (hb : 0 < b)
    (hv : t.HasRegularValues c D E b) (hr : t.HasRemainingRegularBound c D B)
    {x : t.Field} (hx : x ∈ t.history) (hχ : t.testFunction c x ≠ 0) :
    (t.exponent c D x).re ≤
      (E * (1 - (C.L : ℝ) ^ (-b))⁻¹ + B) * (C.cellNum n : ℝ) ^ 4 - t.action.const := by
  have ha : 0 ≤ (weightedAction (fun _ ↦ (D.coupling n ^ 2)⁻¹) (t.backgroundConfig x)).re := by
    rw [weightedAction_const, Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (re_action_nonneg (t.isGField_backgroundConfig x).gauge)
  rw [ht.exponent_eq_of_noLargeFields hz, Complex.sub_re, Complex.ofReal_re,
    Complex.add_re, Complex.neg_re]
  refine sub_le_sub_right ((add_le_of_nonpos_left (neg_nonpos.mpr ha)).trans ?_) _
  refine (Complex.re_le_norm _).trans ?_
  rw [TermAction.regularPart_eq_firstRegularPart_add_secondRegularPart, add_assoc, add_mul]
  exact (norm_add_le _ _).trans
    (add_le_add ((hv x hx hχ).norm_firstRegularPart_le hz ht.cutoff hE hb) (hr x hx hχ))

/-- For a unit weight, retain the test in the positive part bound of [WL]
`eq:term-majorant`. In Core `eq:density` the upper bound on the exponent is needed
only on the history at points where the test is nonzero. -/
theorem posPart_le_test_mul_exp (ht : t.IsDensityTerm c D S) (hw : t.weight = 1)
    (x : t.Field) {A : ℝ}
    (hA : x ∈ t.history → t.testFunction c x ≠ 0 → (t.exponent c D x).re ≤ A) :
    (t.posPart x : ℝ≥0∞) ≤ ENNReal.ofReal (t.testFunction c x * Real.exp A) := by
  rw [ExpansionTerm.coe_posPart]
  apply ENNReal.ofReal_le_ofReal
  have hχ := t.testFunction_nonneg c x
  by_cases hx : x ∈ t.history
  · refine (Complex.re_le_norm _).trans ?_
    rw [ht.integrand_eq_of_mem hx, hw, Pi.one_apply, NNReal.coe_one, one_mul,
      norm_coreIntegrand, abs_of_nonneg hχ]
    by_cases hzero : t.testFunction c x = 0
    · rw [hzero, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hA hx hzero)) hχ
  · rw [ht.integrand_eq_zero_of_notMem hx, Complex.zero_re]
    exact mul_nonneg hχ (Real.exp_pos _).le

/-- The measure bound behind [WL] `eq:term-majorant` for one summand without large
fields, retaining its stopping test on the block field for `prop:stopping-shells`.
The unit weight and regular bounds are assumed here (expected from the construction
in Core `def:density` and the estimates in `eq:theorem-two`). -/
theorem toMeasure_le_of_noLargeFields (ht : t.IsDensityTerm c D S) (hz : t.label.NoLargeFields)
    (hw : t.weight = 1) {E b B : ℝ} (hE : 0 ≤ E) (hb : 0 < b)
    (hv : t.HasRegularValues c D E b) (hr : t.HasRemainingRegularBound c D B) :
    t.toMeasure ≤ (haarField G (C.cellNum n)).withDensity fun x ↦
      ENNReal.ofReal (c.historyTests.labelTest t.label x *
        Real.exp ((E * (1 - (C.L : ℝ) ^ (-b))⁻¹ + B) *
          (C.cellNum n : ℝ) ^ 4 - t.action.const)) := by
  obtain ⟨f⟩ := ht.componentForm
  have hm := f.measurePreserving_toBlock hz
  rw [← hm.map_eq, ← Measure.map_withDensity_comp _ hm.measurable]
  · refine Measure.map_mono ?_ hm.measurable
    refine withDensity_mono (ae_of_all _ fun x ↦ ?_)
    exact ht.posPart_le_test_mul_exp hw x fun hx hχ ↦
      ht.re_exponent_le_of_noLargeFields hz hE hb hv hr hx hχ
  · exact ((c.historyTests.measurable_labelTest t.label).mul_const _).ennreal_ofReal

end CoreTerm.IsDensityTerm

/-- The sharp integral estimate for one run in [WL] `prop:stopping-shells`.
In probability coordinates assume the tested measure comparison (expected from
`eq:term-majorant` after identifying the block fields) and the lower bound for
the rescaled term mass `z` (expected from `eq:trivial-term-lower`). Both use the same
nonnegative scalar `s`. Only the product of the test and the rest needs to be
measurable almost everywhere, and the rest is bounded only on the positive test. -/
theorem exists_sharp_majorant_of_tested_measure_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {test rest : Ω → ℝ} {s U z : ℝ} (hs : 0 ≤ s)
    (hmeas : AEMeasurable (fun x ↦ test x * rest x) μ)
    (hupper : μ.withDensity (fun x ↦ ENNReal.ofReal (test x * rest x)) ≤
      μ.withDensity (fun x ↦ ENNReal.ofReal (test x * (s * Real.exp U))))
    (hlower : s * Real.exp (-U) ≤ z) :
    ∃ u : Ω → ℝ, Integrable u μ ∧
      (∀ᵐ x ∂μ, 0 ≤ u x ∧ (0 < test x → rest x ≤ u x)) ∧
      (∫ x, u x ∂μ) ≤ Real.exp (2 * U) * z := by
  have hc : 0 ≤ s * Real.exp U := mul_nonneg hs (Real.exp_pos _).le
  refine ⟨fun _ ↦ s * Real.exp U, integrable_const _, ?_, ?_⟩
  · have hle : (fun x ↦ ENNReal.ofReal (test x * rest x)) ≤ᵐ[μ]
        (fun x ↦ ENNReal.ofReal (test x * (s * Real.exp U))) := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hmeas.ennreal_ofReal ?_
      intro a ha _
      rw [← withDensity_apply _ ha, ← withDensity_apply _ ha]
      exact hupper a
    filter_upwards [hle] with x hx
    refine ⟨hc, fun ht ↦ le_of_mul_le_mul_left ?_ ht⟩
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ht.le hc)).mp hx
  · rw [integral_const, probReal_univ, one_smul]
    calc
      s * Real.exp U = Real.exp (2 * U) * (s * Real.exp (-U)) := by
        rw [mul_left_comm, ← Real.exp_add, two_mul, add_neg_cancel_right]
      _ ≤ Real.exp (2 * U) * z := mul_le_mul_of_nonneg_left hlower (Real.exp_pos _).le

end CoreLean.WilsonLoop
