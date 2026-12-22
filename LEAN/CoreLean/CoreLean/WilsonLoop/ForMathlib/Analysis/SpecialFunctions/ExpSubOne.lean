import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The exponential minus one near zero

`exp (K s) - 1` is at most a given `r > 0` for all `s` below a positive number, which depends on
`K` and `r` only.

## Main statements

* `Real.exists_pos_forall_exp_mul_sub_one_le`: for `K ≥ 0` and `r > 0` there is `c > 0` with
  `exp (K s) - 1 ≤ r` for every `s ≤ c`.
-/

namespace Real

/-- For `K ≥ 0` and `r > 0` there is `c > 0` such that `exp (K s) - 1 ≤ r` for every `s ≤ c`. -/
theorem exists_pos_forall_exp_mul_sub_one_le {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) :
    ∃ c > 0, ∀ s ≤ c, exp (K * s) - 1 ≤ r := by
  have h : ContinuousAt (fun s ↦ exp (K * s) - 1) 0 := by fun_prop
  obtain ⟨c, hc, hball⟩ := Metric.continuousAt_iff.1 h r hr
  refine ⟨c / 2, half_pos hc, fun s hs ↦ (sub_le_sub_right (exp_le_exp.2
    (mul_le_mul_of_nonneg_left hs hK)) 1).trans ?_⟩
  have h2 := hball (x := c / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos] <;> linarith)
  rw [Real.dist_eq, mul_zero, exp_zero, sub_self, sub_zero] at h2
  exact (le_abs_self _).trans h2.le

end Real
