module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Differences of exponentials, relative to the exponentials

## Main statements

* `Complex.norm_exp_sub_exp_le`: `|e^z - e^w| ≤ |z - w| max(e^{Re z}, e^{Re w})`.
* `Real.abs_exp_sub_exp_le_of_abs_sub_le`: `|e^y - e^x| ≤ (e^D - 1) e^x` for `|y - x| ≤ D`.

## Implementation notes

The first statement is the integration of the derivative of the exponential on the segment, in the
proof of `eq:common-integral` of the Supplement
(`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`); its real form with the sum in the place of
the maximum is `Real.abs_exp_sub_exp_le`.  The second is in the proof of
`lem:quantitative-tools`(ii) there.  Mathlib candidates, for
`Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean` and `Mathlib/Analysis/Complex/Exponential.lean`.
-/

public section

/-- **The difference of two complex exponentials**:
`|e^z - e^w| ≤ |z - w| max(e^{Re z}, e^{Re w})`, the mean value inequality on the half-plane
`Re u ≤ max(Re z, Re w)`. -/
theorem Complex.norm_exp_sub_exp_le (z w : ℂ) :
    ‖exp z - exp w‖ ≤ ‖z - w‖ * max (Real.exp z.re) (Real.exp w.re) := by
  rw [← Real.exp_monotone.map_max, mul_comm]
  exact (convex_halfSpace_re_le (max z.re w.re)).norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ differentiableAt_exp)
    (fun u hu ↦ by rw [Complex.deriv_exp, norm_exp]; exact Real.exp_le_exp.2 hu)
    (le_max_right z.re w.re) (le_max_left z.re w.re)

/-- `|e^y - e^x| ≤ (e^D - 1) e^x` for real `x, y` with `|y - x| ≤ D` (Supplement, the proof of
`lem:quantitative-tools`(ii)). -/
theorem Real.abs_exp_sub_exp_le_of_abs_sub_le {x y D : ℝ} (h : |y - x| ≤ D) :
    |exp y - exp x| ≤ (exp D - 1) * exp x := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  have hy : exp y = exp (y - x) * exp x := by rw [← exp_add, sub_add_cancel]
  have hle : exp (y - x) ≤ exp D := exp_le_exp.2 h₂
  -- `2 ≤ e^t + e^{-t}` for `t = y - x`
  have hge : 2 - exp D ≤ exp (y - x) := by
    have : exp (-(y - x)) ≤ exp D := exp_le_exp.2 (by linarith)
    linarith [add_one_le_exp (y - x), add_one_le_exp (-(y - x))]
  rw [hy, ← sub_one_mul, abs_mul, abs_exp]
  gcongr
  exact abs_le.2 ⟨by linarith, by linarith⟩
