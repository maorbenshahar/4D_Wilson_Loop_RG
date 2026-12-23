import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polynomial factors against exponential and logarithmic bounds

## Main statements

* `Real.eventually_mul_pow_mul_exp_neg_le` absorbs a polynomial prefactor when the
  exponent dominates a suitable multiple of the logarithm.
* `Real.eventually_mul_exp_neg_le_of_pow_mul_log_le` gives the corresponding
  squared-radius condition for Gaussian tails.
* `Real.eventually_mul_add_max_log_le` bounds a logarithmic cost with polynomial
  multiplicity by a constant times `x^m log x`.
* `Real.eventually_mul_pow_mul_log_le_pow_succ` absorbs that cost into any positive
  multiple of `x^(m+1)` for large `x`.

## Implementation notes

The first bound uses one extra power of `x` to absorb the fixed coefficient.
The second allows the multiplicity to vary between zero and a polynomial bound.

## References

Core `prop:box-denominator`, “The integral”. Here the degrees and coefficients are
arbitrary.
-/

open Filter

namespace Real

/-- For large `x`, an exponent at least `(m + 1) log x` absorbs a prefactor
`A x^m` at any prescribed tolerance (Core `prop:box-denominator`). -/
theorem eventually_mul_pow_mul_exp_neg_le (m : ℕ) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, (m + 1 : ℝ) * log x ≤ y →
      A * x ^ m * exp (-y) ≤ η := by
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (A / η)] with x hx hA y hy
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  calc A * x ^ m
      ≤ x * η * x ^ m := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hA) (by positivity)
    _ = η * exp ((m + 1 : ℝ) * log x) := by
      rw [add_mul, one_mul, exp_add, exp_nat_mul, exp_log hx]
      ring
    _ ≤ η * exp y := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hy) hη.le

/-- A Gaussian tail with polynomial prefactor and variance of order `x^n` is small
above a squared radius of order `x^n log x` (Core `prop:box-denominator`).
The threshold on `x` is independent of the positive scale factors `b` and `q`. -/
theorem eventually_mul_exp_neg_le_of_pow_mul_log_le (m n : ℕ) (A : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ b q t ρ : ℝ, 0 < b → 0 < q → t ≤ A * x ^ m →
      (m + 1 : ℝ) * b * q * x ^ n * log x ≤ ρ ^ 2 →
      t * exp (-((b * x ^ n)⁻¹ * ρ ^ 2 / q)) ≤ η := by
  filter_upwards [eventually_gt_atTop 0, eventually_mul_pow_mul_exp_neg_le m A hη]
    with x hx h b q t ρ hb hq ht hρ
  refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans (h _ ?_)
  rw [le_div_iff₀ hq, le_inv_mul_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) hρ

/-- A logarithmic cost of polynomial multiplicity is bounded by a multiple of
`x^m log x` for large `x`.
In Core `prop:box-denominator`, `m = 4` counts bonds and `n = 5` comes from
the reciprocal of the lower spectral bound. -/
theorem eventually_mul_add_max_log_le (m n : ℕ) {A b : ℝ} (hA : 0 ≤ A)
    (hb : 0 < b) (a c e : ℝ) :
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ A * x ^ m →
      t * (a + max (log (b * x ^ n)) c) + e ≤ C * x ^ m * log x := by
  let C := A * (n + 1 : ℝ) + 1
  refine ⟨C, by unfold C; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, tendsto_log_atTop.eventually_ge_atTop (a + log b),
    tendsto_log_atTop.eventually_ge_atTop (a + c), tendsto_log_atTop.eventually_ge_atTop e]
    with x hx hb' hc he t ht htm
  have hx' := zero_lt_one.trans_le hx
  have hl := log_nonneg hx
  have hn : a + max (log (b * x ^ n)) c ≤ (n + 1 : ℝ) * log x := by
    rw [log_mul hb.ne' (pow_pos hx' n).ne', log_pow, add_max, add_mul, one_mul]
    exact max_le (by linarith) (hc.trans (le_add_of_nonneg_left (by positivity)))
  have he' := he.trans (le_mul_of_one_le_left hl (one_le_pow₀ (n := m) hx))
  refine (add_le_add ((mul_le_mul_of_nonneg_left hn ht).trans
    (mul_le_mul_of_nonneg_right htm (by positivity))) he').trans_eq ?_
  unfold C
  ring

/-- Absorb the logarithmic factor into one more power with any prescribed
positive coefficient (Core `prop:box-denominator`). -/
theorem eventually_mul_pow_mul_log_le_pow_succ (m : ℕ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, C * x ^ m * log x ≤ ε * x ^ (m + 1) := by
  have hlog := (isLittleO_log_rpow_atTop zero_lt_one).const_mul_left C
  filter_upwards [eventually_ge_atTop 0, hlog.bound hε] with x hx hsmall
  rw [rpow_one, norm_of_nonneg hx] at hsmall
  calc C * x ^ m * log x
      = C * log x * x ^ m := mul_right_comm _ _ _
    _ ≤ ε * x * x ^ m :=
      mul_le_mul_of_nonneg_right ((le_norm_self _).trans hsmall) (by positivity)
    _ = _ := by rw [pow_succ', mul_assoc]

end Real
