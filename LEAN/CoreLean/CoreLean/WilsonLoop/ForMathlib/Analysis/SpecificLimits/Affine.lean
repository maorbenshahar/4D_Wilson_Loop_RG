module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Iterating an affine inequality on a natural interval

## Main statement

`le_geom_add_of_le_mul_add` bounds the last value of a real sequence using only the
affine inequalities on `Ico b n` and the initial value at `b`.

## Implementation notes

Shifting the index by `b` and subtracting the fixed point `z` gives the homogeneous
recurrence of `le_geom`. This avoids division by `1 - q` and includes `q = 1`.

## References

Supplement `lem:young-constants`, iteration of the birth maxima at the rate of
`eq:comparison-scales`.
-/

public section

open Finset

/-- Iterate the upper bound given by the affine map with slope `q` and fixed point `z`
from `b` to `n` (Supplement `lem:young-constants`). Any nonnegative slope is allowed,
and both `u` and `z` may have either sign. -/
theorem le_geom_add_of_le_mul_add {q : ℝ} (hq : 0 ≤ q)
    (u : ℕ → ℝ) (z : ℝ) {b n : ℕ} (hn : b ≤ n)
    (h : ∀ k ∈ Ico b n, u (k + 1) ≤ q * u k + (1 - q) * z) :
    u n ≤ q ^ (n - b) * (u b - z) + z := by
  have hstep (k : ℕ) (hk : k < n - b) :
      u (b + (k + 1)) - z ≤ q * (u (b + k) - z) := by
    rw [← Nat.add_assoc, sub_le_iff_le_add]
    refine (h (b + k) (mem_Ico.mpr (by omega))).trans_eq ?_
    ring
  apply sub_le_iff_le_add.mp
  simpa only [Nat.add_sub_of_le hn, Nat.add_zero] using
    le_geom (u := fun k ↦ u (b + k) - z) hq (n - b) hstep
