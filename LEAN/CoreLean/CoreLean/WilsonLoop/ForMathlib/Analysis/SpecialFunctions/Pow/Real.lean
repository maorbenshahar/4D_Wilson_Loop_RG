import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounds of real powers on an interval

On an interval `[a, b]` with `0 < a`, the power `x ↦ x ^ t` is monotone for `t ≥ 0` and antitone
for `t ≤ 0`, so that it is at most `max (a ^ t) (b ^ t)` there, whatever the sign of `t`.

## Main statements

* `Real.rpow_le_max_of_mem_Icc`: `x ^ t ≤ max (a ^ t) (b ^ t)` for `x ∈ [a, b]`, `0 < a`.
-/

namespace Real

/-- **A real power on an interval `[a, b]`, `0 < a`, is at most its larger value at the ends**,
whatever the sign of the exponent. -/
theorem rpow_le_max_of_mem_Icc {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Icc a b) (t : ℝ) :
    x ^ t ≤ max (a ^ t) (b ^ t) := by
  rcases le_total 0 t with ht | ht
  · exact (rpow_le_rpow (ha.le.trans hx.1) hx.2 ht).trans (le_max_right _ _)
  · exact (rpow_le_rpow_of_nonpos ha hx.1 ht).trans (le_max_left _ _)

end Real
