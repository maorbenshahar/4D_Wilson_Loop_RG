module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential decay compared with a real power

`Real.exp_neg_mul_sub_two_le_rpow` compares exponential decay in the truncated difference
`h - j - 2` with a power of the geometric ratio `L^{j - h}`. The loss `L⁸` accounts for
the shift by two when the exponent is at most four.

Mathlib candidate, next to `Mathlib/Analysis/SpecialFunctions/Pow/Real.lean`.
-/

public section

namespace Real

/-- For `A ≥ 4 log L` and `0 ≤ s ≤ 4`, we have
`e^{-A (h - j - 2)₊} ≤ L⁸ (L^{j - h})^s` for all natural numbers `j` and `h`.
Used with `s = 2 + D` in the second inequality of Supplement `eq:cut-variation`. -/
theorem exp_neg_mul_sub_two_le_rpow {L A s : ℝ} (hL : 1 ≤ L)
    (hA : 4 * log L ≤ A) (hs : 0 ≤ s) (hs' : s ≤ 4) (j h : ℕ) :
    exp (-(A * (h - j - 2 : ℕ))) ≤ L ^ 8 * (L ^ ((j : ℤ) - h)) ^ s := by
  have hL₀ : 0 < L := one_pos.trans_le hL
  have hlog : 0 ≤ log L := log_nonneg hL
  have hrhs : L ^ 8 * (L ^ ((j : ℤ) - h)) ^ s =
      exp (log L * (8 + ((j : ℝ) - h) * s)) := by
    rw [← rpow_intCast, ← rpow_mul hL₀.le, ← rpow_natCast,
      ← rpow_add hL₀, rpow_def_of_pos hL₀]
    push_cast
    rfl
  -- the exponents, in units of `log L`
  have hexp : -(4 * ((h - j - 2 : ℕ) : ℝ)) ≤ 8 + ((j : ℝ) - h) * s := by
    have hm : (h : ℝ) - j ≤ (h - j - 2 : ℕ) + 2 := by
      have : (h : ℤ) - j ≤ (h - j - 2 : ℕ) + 2 := by omega
      exact_mod_cast this
    have hm₀ : (0 : ℝ) ≤ (h - j - 2 : ℕ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hm hs]
  rw [hrhs, exp_le_exp]
  calc -(A * (h - j - 2 : ℕ)) ≤ -(4 * log L * (h - j - 2 : ℕ)) :=
        neg_le_neg (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
    _ = log L * -(4 * ((h - j - 2 : ℕ) : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp hlog

end Real
