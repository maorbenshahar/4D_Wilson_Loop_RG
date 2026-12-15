import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Tactic.Abel

/-!
# Inverses in a corner of a ring, and their perturbation

For an idempotent `R` of a ring, `Y` is an *inverse of `A` in the corner of `R`* if `AY = YA = R`
and `RY = Y = YR`: on the range of `R`, `Y` inverts `A`, and `Y` vanishes off it.  For `R = 1_S`,
the restriction to the functions on a set `S` of bonds, this is the inverse of an operator on the
functions on `S`, extended by `0` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:unit-second-entry`(iii), `thm:unit-lattice`(v), and the proofs of `lem:square-root-walks` and
`lem:logarithm-walks`, "Large `x`").

The Core inverts `x + Γ^0 + Γ^J` by two Neumann series: `x^{-1}1_S` inverts `x1_S`, and an
inverse `Y` of `A` is perturbed to an inverse of `A + Γ` by
`(A + Γ)^{-1} = Y(I + ΓY)^{-1} = Y + Y((I + ΓY)^{-1} - I)`, where `Γ = 1_SΓ1_S`.

## Main definitions

* `IsCornerInverse R A Y`: `AY = YA = R` and `RY = Y = YR`.

## Main statements

* `IsCornerInverse.smul_self`: `x^{-1}R` is an inverse of `xR` in the corner of `R`.
* `IsCornerInverse.add`: if `Y` is an inverse of `A` in the corner of `R`, `RΓ = Γ = ΓR` and `J` is
  an inverse of `1 + ΓY`, then `Y + Y(J - 1)` is an inverse of `A + Γ` in the corner of `R`.
* `mul_sub_one_of_mul_eq_one`: there `R(J - 1) = J - 1`, so that for `Y = x^{-1}R` the inverse is
  `x^{-1}R + x^{-1}(J - 1)`.
-/

variable {α : Type*} [Ring α] {R A Y Γ J : α}

/-- `J - 1 = -ΓYJ` for a right inverse `J` of `1 + ΓY`. -/
theorem sub_one_eq_neg_mul_of_mul_eq_one (hJ : (1 + Γ * Y) * J = 1) : J - 1 = -(Γ * Y * J) := by
  rw [add_mul, one_mul] at hJ
  rw [← hJ]
  abel

/-- `J - 1 = -JΓY` for a left inverse `J` of `1 + ΓY`. -/
theorem sub_one_eq_neg_mul_of_mul_eq_one' (hJ : J * (1 + Γ * Y) = 1) :
    J - 1 = -(J * (Γ * Y)) := by
  rw [mul_add, mul_one] at hJ
  rw [← hJ]
  abel

/-- **`J - 1` is compressed by `R` on the left**, for a right inverse `J` of `1 + ΓY` with
`RΓ = Γ`: `R(J - 1) = J - 1`. -/
theorem mul_sub_one_of_mul_eq_one (hΓ : R * Γ = Γ) (hJ : (1 + Γ * Y) * J = 1) :
    R * (J - 1) = J - 1 := by
  rw [sub_one_eq_neg_mul_of_mul_eq_one hJ, mul_neg, ← mul_assoc, ← mul_assoc, hΓ]

/-- **`Y` is an inverse of `A` in the corner of `R`**: `AY = YA = R` and `RY = Y = YR`. -/
structure IsCornerInverse (R A Y : α) : Prop where
  /-- `AY = R`. -/
  mul_inv : A * Y = R
  /-- `YA = R`. -/
  inv_mul : Y * A = R
  /-- `RY = Y`: the outputs of `Y` lie in the range of `R`. -/
  mul_inv_left : R * Y = Y
  /-- `YR = Y`: `Y` reads its inputs through `R`. -/
  inv_mul_right : Y * R = Y

namespace IsCornerInverse

/-- **`x^{-1}R` is an inverse of `xR` in the corner of an idempotent `R`.** -/
theorem smul_self {𝕜 : Type*} [Field 𝕜] [Algebra 𝕜 α] (hR : IsIdempotentElem R) {x : 𝕜}
    (hx : x ≠ 0) : IsCornerInverse R (x • R) (x⁻¹ • R) where
  mul_inv := by rw [smul_mul_smul_comm, mul_inv_cancel₀ hx, one_smul, hR.eq]
  inv_mul := by rw [smul_mul_smul_comm, inv_mul_cancel₀ hx, one_smul, hR.eq]
  mul_inv_left := by rw [mul_smul_comm, hR.eq]
  inv_mul_right := by rw [smul_mul_assoc, hR.eq]

/-- **`J - 1` is compressed by `R` on the right**, for a left inverse `J` of `1 + ΓY`, `Y` an
inverse in the corner of `R`: `(J - 1)R = J - 1`. -/
theorem sub_one_mul (h : IsCornerInverse R A Y) (hJ : J * (1 + Γ * Y) = 1) :
    (J - 1) * R = J - 1 := by
  rw [sub_one_eq_neg_mul_of_mul_eq_one' hJ, neg_mul, mul_assoc, mul_assoc, h.inv_mul_right]

/-- **The perturbation of an inverse in a corner** (Core, the proofs of `lem:square-root-walks` and
`lem:logarithm-walks`, "Large `x`": `(x + Γ_S(𝐔, 𝐉))^{-1} = (x + Γ^0)^{-1} +
(x + Γ^0)^{-1}((I + Γ^J(x + Γ^0)^{-1})^{-1} - I)`): if `Y` is an inverse of `A` in the corner of
`R`, `RΓ = Γ = ΓR` and `J` is an inverse of `1 + ΓY`, then `Y + Y(J - 1)` is an inverse of `A + Γ`
in the corner of `R`. -/
theorem add (h : IsCornerInverse R A Y) (hΓ : R * Γ = Γ) (hΓ' : Γ * R = Γ)
    (hJ : (1 + Γ * Y) * J = 1) (hJ' : J * (1 + Γ * Y) = 1) :
    IsCornerInverse R (A + Γ) (Y + Y * (J - 1)) := by
  have hX : Y + Y * (J - 1) = Y * J := by
    rw [mul_sub, mul_one]
    abel
  rw [hX]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `(A + Γ)YJ = (R + ΓY)J = R(1 + ΓY)J = R`
    rw [← mul_assoc, add_mul, h.mul_inv, ← mul_one R, ← hΓ, mul_assoc, ← mul_add, mul_assoc, hJ,
      mul_one]
  · -- `YJ(A + Γ) = YJ(1 + ΓY)A = YA = R`
    have hA : A + Γ = (1 + Γ * Y) * A := by
      rw [add_mul, one_mul, mul_assoc, h.inv_mul, hΓ']
    rw [hA, mul_assoc, ← mul_assoc J, hJ', one_mul, h.inv_mul]
  · rw [← mul_assoc, h.mul_inv_left]
  · -- `JR = R + (J - 1)R = R + (J - 1)`
    have hJR : J * R = R + (J - 1) := by
      rw [← h.sub_one_mul hJ', sub_mul, one_mul]
      abel
    rw [mul_assoc, hJR, mul_add, h.inv_mul_right, ← hX]

end IsCornerInverse
