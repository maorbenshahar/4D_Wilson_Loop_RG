import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Spectral bounds for the Hessian of the box exponent

## Main statements

* `mul_norm_sq_le_boxHessian` subtracts the two errors, each
  at most a quarter of the lower bound furnished by a Poincaré inequality.
* `boxHessian_le_mul_norm_sq` gives the corresponding upper bound.

## Implementation notes

In Core `prop:box-denominator`, `E` consists of the real variations on the free
bonds, with the ℓ² norm of `def:norms`(iv), and `H` is the second derivative of
the weighted action increment at zero. The bracket `Q` of `eq:data-expansion`
is evaluated at the box background `U₀ʳ` and `Q₀` is the same bracket at the
pure gauge pair `(U, 0)` of `lem:free-hessian`. The subtracted form `B` is the
second derivative of `Φ_{1-ζ}` at zero. The energy is the sum of the squared
Hilbert–Schmidt norms of the discrete curls of the extended variation.

Only `H` needs to be supplied as a quadratic form. The estimates for the
intermediate expressions can be supplied pointwise.

## References

* Core `prop:box-denominator`, “The exponent”, `lem:free-hessian` and
  `lem:axial-poincare` (the crossing-bond inequality).
-/

namespace CoreLean.WilsonLoop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : QuadraticForm ℝ E} {Q B : E → ℝ} {ℓ : ℝ}

/-- Lower bound for `H₂ = Q - B` in Core `prop:box-denominator`. The pure gauge
bracket `Q₀` controls the energy `x ↦ ‖dx‖₂²`. Comparison to `Q` and subtraction
of the boundary Hessian `B` each cost at most `(16 ℓ⁵)⁻¹ ‖x‖₂²`. -/
theorem mul_norm_sq_le_boxHessian {energy Q₀ : E → ℝ} (hℓ : 0 < ℓ)
    (hH : ∀ x, H x = Q x - B x)
    (hp : ∀ x, ‖x‖ ^ 2 ≤ 4 * ℓ ^ 5 * energy x)
    (h₀ : ∀ x, energy x ≤ Q₀ x)
    (hQ : ∀ x, Q₀ x - (16 * ℓ ^ 5)⁻¹ * ‖x‖ ^ 2 ≤ Q x)
    (hB : ∀ x, |B x| ≤ (16 * ℓ ^ 5)⁻¹ * ‖x‖ ^ 2) :
    ∀ x, (8 * ℓ ^ 5)⁻¹ * ‖x‖ ^ 2 ≤ H x := by
  intro x
  have he : (4 * ℓ ^ 5)⁻¹ * ‖x‖ ^ 2 ≤ energy x :=
    (inv_mul_le_iff₀ (by positivity)).mpr (hp x)
  have hgap : (8 * ℓ ^ 5)⁻¹ * ‖x‖ ^ 2 =
      (4 * ℓ ^ 5)⁻¹ * ‖x‖ ^ 2 - 2 * ((16 * ℓ ^ 5)⁻¹ * ‖x‖ ^ 2) := by
    field_simp
    ring
  rw [hH, hgap]
  linarith only [he, h₀ x, hQ x, (le_abs_self _).trans (hB x)]

/-- Upper bound for `H₂` in Core `prop:box-denominator`. The estimate from
`eq:block-form-inverse` and Schur's test supplies a bound of `C_K + 1` for the
bracket, leaving one unit for the boundary term when `ℓ ≥ 1`. -/
theorem boxHessian_le_mul_norm_sq {C : ℝ} (hℓ : 1 ≤ ℓ) (hH : ∀ x, H x = Q x - B x)
    (hQ : ∀ x, Q x ≤ (C + 1) * ‖x‖ ^ 2)
    (hB : ∀ x, |B x| ≤ (16 * ℓ ^ 5)⁻¹ * ‖x‖ ^ 2) :
    ∀ x, H x ≤ (C + 2) * ‖x‖ ^ 2 := by
  intro x
  have hc : (16 * ℓ ^ 5)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hℓ))
  have hb := (neg_le_abs (B x)).trans ((hB x).trans (mul_le_of_le_one_left (sq_nonneg _) hc))
  rw [hH]
  linarith only [hb, hQ x]

end CoreLean.WilsonLoop
