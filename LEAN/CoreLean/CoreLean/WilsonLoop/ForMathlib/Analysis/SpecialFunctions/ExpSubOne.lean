import Mathlib.Analysis.SpecialFunctions.Log.Basic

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
  have hlog : 0 < log (1 + r) := log_pos (by linarith)
  refine ⟨log (1 + r) / (K + 1), by positivity, fun s hs ↦ ?_⟩
  rw [le_div_iff₀ (by positivity)] at hs
  rw [sub_le_iff_le_add', ← le_log_iff_exp_le (by linarith)]
  rcases le_total s 0 with h | h <;> nlinarith

end Real
