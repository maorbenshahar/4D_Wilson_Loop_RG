import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith

/-!
# Representatives of least absolute value modulo `N`

A number of absolute value at most `N / 2` is a representative of least absolute value of its
class modulo `N` (`abs_le_abs_sub_mul_of_abs_le_half`).  A Mathlib candidate, for
`Mathlib/Algebra/Order/Round.lean`, next to `round_le`.
-/

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- A number of absolute value at most `N / 2` is a representative of least absolute value of
its class modulo `N`. -/
theorem abs_le_abs_sub_mul_of_abs_le_half {N d : α} (hd : |d| ≤ N / 2) (z : ℤ) :
    |d| ≤ |d - N * z| := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have h1 : (1 : α) ≤ |(z : α)| := by exact_mod_cast Int.one_le_abs hz
    have hN : 0 ≤ N := by linarith [abs_nonneg d]
    have h2 : |N * z| - |d| ≤ |d - N * z| := by
      have := abs_sub_abs_le_abs_sub (N * z) d
      rwa [abs_sub_comm (N * z) d] at this
    rw [abs_mul, abs_of_nonneg hN] at h2
    nlinarith
