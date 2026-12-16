import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Integrability of the powers of the norm outside a ball and on a translated ball

For an additive Haar measure on a finite-dimensional space of dimension `d`, `x ↦ ‖x‖^p` is
integrable outside every ball `‖x‖ > r > 0` when `p < -d`, and `x ↦ ‖x + a‖^p` is integrable on
every closed ball centred at `0` when `p > -d`.  These are the integrability statements behind
the integrals `setIntegral_preimage_norm_Ioi_rpow` and `setIntegral_closedBall_norm_add_rpow_le`
(`ForMathlib/MeasureTheory/Constructions/HaarToSphere.lean`), needed to compare them with
integrals over smaller sets.

## Main statements

* `MeasureTheory.integrableOn_preimage_norm_Ioi_rpow`: `‖x‖^p` is integrable on `‖x‖ > r`.
* `MeasureTheory.integrableOn_closedBall_norm_add_rpow`: `‖x + a‖^p` is integrable on
  `‖x‖ ≤ r`.

## References

* Supplement `S-prop:bare-polarisation`, Step 3 (the inner and the outer region).
-/

open Set Metric

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Powers of the norm are integrable outside a ball** for `p < -d`: there
`‖x‖^p ≤ (1 + 1/r)^{-p} (1 + ‖x‖)^p` (`integrable_one_add_norm`). -/
theorem integrableOn_preimage_norm_Ioi_rpow {r p : ℝ} (hr : 0 < r)
    (hp : p < -(Module.finrank ℝ E : ℝ)) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ p) (norm ⁻¹' Ioi r) μ := by
  have hint := ((integrable_one_add_norm (μ := μ) (r := -p) (by linarith)).const_mul
    ((1 + 1 / r) ^ (-p))).integrableOn (s := norm ⁻¹' Ioi r)
  have hp₀ : p ≤ 0 := by
    have := (Module.finrank ℝ E).cast_nonneg (α := ℝ)
    linarith
  refine hint.mono' (measurable_norm.pow_const p).aestronglyMeasurable
    ((ae_restrict_iff' (measurableSet_Ioi.preimage
      measurable_norm)).2 (.of_forall fun x hx ↦ ?_))
  have hx : r < ‖x‖ := hx
  have hx₀ : 0 < ‖x‖ := hr.trans hx
  rw [Real.norm_of_nonneg (by positivity), neg_neg]
  calc ‖x‖ ^ p = (1 + 1 / r) ^ (-p) * ((1 + 1 / r) * ‖x‖) ^ p := by
        rw [Real.mul_rpow (by positivity) hx₀.le, ← mul_assoc, ← Real.rpow_add (by positivity),
          neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ (1 + 1 / r) ^ (-p) * (1 + ‖x‖) ^ p := by
        gcongr ?_ * ?_
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ hp₀
        have : 1 ≤ 1 / r * ‖x‖ := by
          rw [one_div, inv_mul_eq_div, one_le_div hr]
          exact hx.le
        linarith

/-- **Translated powers of the norm are integrable on a ball** for `p > -d`. -/
theorem integrableOn_closedBall_norm_add_rpow {p r : ℝ} (hp : -(Module.finrank ℝ E : ℝ) < p)
    (a : E) : IntegrableOn (fun x : E ↦ ‖x + a‖ ^ p) (closedBall 0 r) μ := by
  have hpre : (· + a) ⁻¹' closedBall a r = closedBall (0 : E) r := by
    ext x
    simp [dist_eq_norm]
  rw [← hpre]
  refine ((measurePreserving_add_right μ a).integrableOn_comp_preimage
    (measurableEmbedding_addRight a) (f := fun y ↦ ‖y‖ ^ p)).2 ?_
  refine (integrableOn_ball_norm_rpow μ hp (r + ‖a‖ + 1)).mono_set fun y hy ↦ ?_
  rw [mem_closedBall, dist_eq_norm] at hy
  rw [mem_ball_zero_iff]
  calc ‖y‖ = ‖y - a + a‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - a‖ + ‖a‖ := norm_add_le _ _
    _ < r + ‖a‖ + 1 := by linarith


end MeasureTheory
