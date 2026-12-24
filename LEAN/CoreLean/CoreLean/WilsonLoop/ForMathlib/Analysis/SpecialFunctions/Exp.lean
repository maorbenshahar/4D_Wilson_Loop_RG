module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The square is at most the exponential

## Main statements

* `Real.sq_le_exp`: `x² ≤ e^x` for `x ≥ 0`.
-/

@[expose] public section

namespace Real

/-- `x² ≤ e^x` for `x ≥ 0`: the square of `x ≤ e^{x/2}` (`Real.two_mul_le_exp`). -/
theorem sq_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ exp x := by
  have h : x ≤ exp (x / 2) := by simpa [mul_div_cancel₀] using two_mul_le_exp (x := x / 2)
  calc x ^ 2 ≤ exp (x / 2) ^ 2 := by gcongr
    _ = exp x := by rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ x two_ne_zero]

end Real
