import CoreLean.WilsonLoop.Core.MomentumMinimalAPI

/-!
# Upstream's pairing and squared norm of `ℂ⁴` as those of the Euclidean space

Upstream's `MomentumMinimal` (Core `prop:momentum-space`(iv)) has its own scalar product `ip` and
squared norm `nsq` of `ℂ⁴`.  They are the inner product and the squared norm of
`EuclideanSpace ℂ (Fin 4)`, conjugate linear in the first argument, so that Mathlib's lemmas apply.

## Main statements

* `MomentumMinimal.ip_eq_inner_toLp`, `MomentumMinimal.nsq_eq_norm_toLp_sq`: the two bridges.
* `MomentumMinimal.ip_self`, `ip_add_right`, `ip_smul_left`, `ip_smul_right`, `nsq_smul`,
  `nsq_pos`: the algebra of `ip` and `nsq`, read off from them.

## Implementation notes

An upstream candidate, for `CoreLean/MomentumMinimal.lean`; upstream's file is not edited here.
-/

open Finset
open scoped ComplexConjugate

namespace CoreLean.MomentumMinimal

/-- **`ip` is the inner product** of `EuclideanSpace ℂ (Fin 4)`. -/
theorem ip_eq_inner_toLp (x y : Fin 4 → ℂ) :
    ip x y = inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  simp only [ip, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- **`nsq` is the squared norm** of `EuclideanSpace ℂ (Fin 4)`; compare `sqrt_nsq_eq_norm_toLp`. -/
theorem nsq_eq_norm_toLp_sq (x : Fin 4 → ℂ) : nsq x = ‖WithLp.toLp 2 x‖ ^ 2 :=
  (EuclideanSpace.norm_sq_eq _).symm

/-- The pairing of a vector with itself is its squared norm. -/
theorem ip_self (x : Fin 4 → ℂ) : ip x x = nsq x := by
  rw [ip_eq_inner_toLp, nsq_eq_norm_toLp_sq, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The pairing is additive in the second argument. -/
theorem ip_add_right (x y z : Fin 4 → ℂ) : ip x (y + z) = ip x y + ip x z := by
  simp only [ip_eq_inner_toLp, WithLp.toLp_add, inner_add_right]

/-- The pairing is conjugate linear in the first argument. -/
theorem ip_smul_left (a : ℂ) (x y : Fin 4 → ℂ) : ip (a • x) y = conj a * ip x y := by
  simp only [ip_eq_inner_toLp, WithLp.toLp_smul, inner_smul_left]

/-- The pairing is linear in the second argument. -/
theorem ip_smul_right (a : ℂ) (x y : Fin 4 → ℂ) : ip x (a • y) = a * ip x y := by
  simp only [ip_eq_inner_toLp, WithLp.toLp_smul, inner_smul_right]

/-- The squared norm is homogeneous of degree two. -/
theorem nsq_smul (a : ℂ) (x : Fin 4 → ℂ) : nsq (a • x) = ‖a‖ ^ 2 * nsq x := by
  simp only [nsq_eq_norm_toLp_sq, WithLp.toLp_smul, norm_smul, mul_pow]

/-- The squared norm is positive exactly on the nonzero vectors. -/
@[simp]
theorem nsq_pos {x : Fin 4 → ℂ} : 0 < nsq x ↔ x ≠ 0 := by
  rw [nsq_eq_norm_toLp_sq, sq_pos_iff, norm_ne_zero_iff, ne_eq, WithLp.toLp_eq_zero]

end CoreLean.MomentumMinimal
