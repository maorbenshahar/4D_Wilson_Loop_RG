module

public import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# The norm of `𝔤` against the operator norm

The norm `|X| = (tr X^* X)^{1/2}` of `𝔤` (`LieSpace`, the normalised trace) is at most the operator
norm `‖X‖` (Core, `lem:norms`(i)); with `‖X‖ ≤ √N |X|` (`LieSpace.norm_val_le`) the two norms are
equivalent.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.norm_le_norm_val`: `|X| ≤ ‖X‖`.

## Implementation notes

This belongs next to `LieSpace.norm_val_le` in `GaugeGroup/LieSpace.lean`; it is in its own file
because that module is imported by most of the tree.  For `N = 0` both norms vanish.

## References

* Core, `lem:norms`(i), `def:group`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- **`|X| ≤ ‖X‖` on `𝔤`** (Core, `lem:norms`(i)): the norm of the normalised trace is at most the
operator norm (`CoreLean.hs_le_opNorm`). -/
theorem norm_le_norm_val (X : LieSpace hG) : ‖X‖ ≤ ‖val X‖ := by
  rw [norm_eq_hs]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Subsingleton.elim (val X) 0]
    simp [hs, hs2, ntr]
  · exact hs_le_opNorm hN _

end CoreLean.GaugeGroup.LieSpace
