module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Geometric sums over the lags of a finite set of indices

For a finite set `s` of natural numbers below `n` and `0 ≤ x < 1`, the sum of `x ^ (n - j)` over
`j ∈ s` is at most `(1 - x)⁻¹`: the lags `n - j` are distinct, so the sum is part of the geometric
series. This is the form in which geometric kernels of convolutions over earlier orders are
summed, as in Supplement `lem:loop-recursion`.

A Mathlib candidate, for `Mathlib/Algebra/Order/Field/GeomSum.lean`, beside
`geom_sum_Ico_le_of_lt_one`.
-/

public section

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The geometric sum over the lags `n - j` of a finite set of indices `j ≤ n` is at most
`(1 - x)⁻¹`, for `0 ≤ x < 1`. -/
theorem Finset.sum_pow_sub_le_inv_one_sub {s : Finset ℕ} {n : ℕ} {x : K}
    (hs : ∀ j ∈ s, j ≤ n) (hx : 0 ≤ x) (hx₁ : x < 1) :
    ∑ j ∈ s, x ^ (n - j) ≤ (1 - x)⁻¹ := by
  calc
    _ ≤ ∑ j ∈ range (n + 1), x ^ (n + 1 - 1 - j) :=
      sum_le_sum_of_subset_of_nonneg (fun j hj ↦ mem_range.mpr (Nat.lt_succ_of_le (hs j hj)))
        fun _ _ _ ↦ pow_nonneg hx _
    _ = ∑ k ∈ Ico 0 (n + 1), x ^ k := by rw [sum_range_reflect (x ^ ·), range_eq_Ico]
    _ ≤ (1 - x)⁻¹ := by simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := n + 1) hx hx₁
