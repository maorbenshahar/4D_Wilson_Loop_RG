module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pointwise bounds for the Hessian of the box exponent

## Main statements

* `mul_sq_le_sub_of_poincare` subtracts two errors, each at most a quarter
  of the lower bound furnished by the Poincaré inequality.
* `sub_le_mul_sq_of_abs_le` gives the corresponding upper bound.

## Implementation notes

Evaluate the forms of Core `prop:box-denominator` on a real variation `δ` on
the free bonds. Write `s = ‖δ‖₂` in the norm of `def:norms`(iv) and `energy` for the
sum of the squared Hilbert–Schmidt norms of the circulations of its zero extension.
The Hessian is `H₂(δ, δ) = Q - B`, where `Q` is the bracket of `eq:data-expansion`
at the box background and `B` is the second derivative of the boundary action.
The pure gauge bracket `Q₀` controls the energy by `lem:free-hessian`.

## References

* Core `prop:box-denominator`, “The exponent”, `lem:free-hessian` and
  `lem:axial-poincare`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {s ℓ Q B : ℝ}

/-- The lower bound for `H₂` in Core `prop:box-denominator`. The hypothesis `hp`
is the crossing-bond version of `lem:axial-poincare`, applied componentwise.
`CoreLean.Axial.axial_poincare` treats the interior bonds. Including the crossing
bonds uses vanishing on the joining bond of `G_r` and at most `ℓ / 16` sites per side. -/
theorem mul_sq_le_sub_of_poincare {energy Q₀ : ℝ} (hℓ : 0 < ℓ)
    (hp : s ^ 2 ≤ 4 * ℓ ^ 5 * energy) (h₀ : energy ≤ Q₀)
    (hQ : Q₀ - (16 * ℓ ^ 5)⁻¹ * s ^ 2 ≤ Q) (hB : |B| ≤ (16 * ℓ ^ 5)⁻¹ * s ^ 2) :
    (8 * ℓ ^ 5)⁻¹ * s ^ 2 ≤ Q - B := by
  have he : (4 * ℓ ^ 5)⁻¹ * s ^ 2 ≤ energy :=
    (inv_mul_le_iff₀ (by positivity)).mpr hp
  have hgap : (8 * ℓ ^ 5)⁻¹ * s ^ 2 =
      (4 * ℓ ^ 5)⁻¹ * s ^ 2 - 2 * ((16 * ℓ ^ 5)⁻¹ * s ^ 2) := by
    field_simp
    ring
  rw [hgap]
  linarith only [he, h₀, hQ, (le_abs_self _).trans hB]

/-- The upper bound for `H₂` in Core `prop:box-denominator`. The estimate from
`eq:block-form-inverse` and Schur's test supplies a bound of `C_K + 1` for the
bracket, leaving one unit for the boundary term when `ℓ ≥ 1`. -/
theorem sub_le_mul_sq_of_abs_le {C : ℝ} (hℓ : 1 ≤ ℓ)
    (hQ : Q ≤ (C + 1) * s ^ 2) (hB : |B| ≤ (16 * ℓ ^ 5)⁻¹ * s ^ 2) :
    Q - B ≤ (C + 2) * s ^ 2 := by
  have hc : (16 * ℓ ^ 5)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hℓ))
  have hb := (neg_le_abs B).trans (hB.trans (mul_le_of_le_one_left (sq_nonneg _) hc))
  linarith only [hb, hQ]

end CoreLean.WilsonLoop
