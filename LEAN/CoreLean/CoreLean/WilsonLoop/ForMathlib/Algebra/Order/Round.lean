import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith

/-!
# Nearest integers and representatives of least absolute value

* `abs_le_abs_sub_mul_of_abs_le_half`: a number of absolute value at most `N / 2` is a
  representative of least absolute value of its class modulo `N`.
* `exists_int_abs_le_and_abs_sub_le_half`: a number within `l + 1/2` of `0` is within `1/2` of an
  integer within `l` of `0`.

Mathlib candidates, for `Mathlib/Algebra/Order/Round.lean`, next to `round_le` and
`abs_sub_round`.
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

/-- A number within `l + 1/2` of `0` is within `1/2` of an integer within `l` of `0`: the
intervals `[k - 1/2, k + 1/2]`, `|k| ≤ l`, cover `[-(l + 1/2), l + 1/2]`.  The integer is not
`round x` in general, since `round (l + 1/2) = l + 1`. -/
theorem exists_int_abs_le_and_abs_sub_le_half [FloorRing α] {x : α} {l : ℕ}
    (hx : |x| ≤ l + 1 / 2) : ∃ k : ℤ, |k| ≤ l ∧ |x - k| ≤ 1 / 2 := by
  rw [abs_le] at hx
  set k₀ := ⌈x - 1 / 2⌉
  have h1 : x - 1 / 2 ≤ k₀ := Int.le_ceil _
  have h2 : (k₀ : α) < x - 1 / 2 + 1 := Int.ceil_lt_add_one _
  have hk₀ : k₀ ≤ l := Int.ceil_le.2 (by push_cast; linarith)
  refine ⟨max (-l) k₀, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> omega
  · rcases le_total (-(l : ℤ)) k₀ with hk | hk
    · rw [max_eq_right hk, abs_le]
      constructor <;> linarith
    · have : (k₀ : α) ≤ -l := by exact_mod_cast hk
      rw [max_eq_left hk, abs_le]
      push_cast
      constructor <;> linarith
