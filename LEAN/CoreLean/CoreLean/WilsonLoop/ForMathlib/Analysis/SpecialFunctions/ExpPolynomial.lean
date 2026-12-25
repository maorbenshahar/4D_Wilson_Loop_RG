module

public import Mathlib.Analysis.Complex.Exponential

/-!
# A power times a decaying exponential is bounded

## Main statements

* `Real.one_add_pow_mul_exp_neg_le`: `(1 + s)^p e^{-εs} ≤ p! ε^{-p} e^ε` for `s ≥ 0` and `ε > 0`.
-/

@[expose] public section

namespace Real

/-- **`(1 + s)^p e^{-εs} ≤ p! ε^{-p} e^ε`** for `s ≥ 0` and `ε > 0`: one term of the series of
`e^{ε(1 + s)}` (`Real.pow_div_factorial_le_exp`). -/
theorem one_add_pow_mul_exp_neg_le (p : ℕ) {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    (1 + s) ^ p * exp (-(ε * s)) ≤ p.factorial / ε ^ p * exp ε := by
  have h := pow_div_factorial_le_exp (ε * (1 + s)) (by positivity) p
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  have h' : (1 + s) ^ p ≤ p.factorial / ε ^ p * exp (ε * (1 + s)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc (1 + s) ^ p * exp (-(ε * s))
      ≤ p.factorial / ε ^ p * exp (ε * (1 + s)) * exp (-(ε * s)) := by gcongr
    _ = p.factorial / ε ^ p * exp ε := by
        rw [mul_assoc, ← exp_add]
        ring_nf

end Real
