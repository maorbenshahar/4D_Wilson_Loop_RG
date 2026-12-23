import CoreLean.RetainedUnitForm
import CoreLean.WilsonLoop.Proof.PlaquetteTest

/-!
# Circulations of additive forms

## Main definitions

`curlSumSqOn B P` sums the squared norms of the circulations of `B` on the plaquettes
of `P`. The abbreviation `curlSum B` takes all positive plaquettes of the torus.

## Main statements

* `curlSum_eq_sum_lt` writes the full sum in the order of the pairing in Core `eq:pairing`.
* `curlSumSqOn_filter_of_support` restricts the sum to plaquettes incident to a set of sites.

## Implementation notes

Use upstream's `RetainedUnit.circG` with its curried argument. For a form on
positive bonds, `Function.curry` gives the same form indexed first by direction, then by site.

## References

Core, `lem:axial-poincare`, `lem:box-gauges`(iii), `lem:unit-form-trivial`.
-/

open Finset

namespace CoreLean.WilsonLoop

open RetainedUnit (circG)

variable {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]

/-- Squared ℓ² norm of the circulation on a plaquette set (Core `lem:axial-poincare`). -/
noncomputable def curlSumSqOn (B : Fin 4 × Site m → E)
    (P : Finset (Site m × Fin 4 × Fin 4)) : ℝ :=
  ∑ p ∈ P, ‖circG (Function.curry B) p.2.1 p.2.2 p.1‖ ^ 2

/-- The squared ℓ² norm on all positive plaquettes (Core `lem:box-gauges`(iii)).
See `curlSum_eq_curvatureEnergy` for the half-sum over ordered direction pairs. -/
noncomputable abbrev curlSum (B : Fin 4 × Site m → E) : ℝ :=
  curlSumSqOn B (plaquettesIn univ)

theorem curlSumSqOn_nonneg (B : Fin 4 × Site m → E)
    (P : Finset (Site m × Fin 4 × Fin 4)) : 0 ≤ curlSumSqOn B P :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem curlSum_nonneg (B : Fin 4 × Site m → E) : 0 ≤ curlSum B :=
  curlSumSqOn_nonneg B _

/-- Group the positive plaquettes by their plane (Core `eq:pairing`). -/
theorem curlSum_eq_sum_lt (B : Fin 4 × Site m → E) :
    curlSum B = ∑ μ, ∑ ν, if μ < ν then ∑ x, ‖circG (Function.curry B) μ ν x‖ ^ 2 else 0 := by
  simp only [curlSum, curlSumSqOn, plaquettesIn, sum_filter, subset_univ, and_true,
    Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun ν _ ↦ by split_ifs <;> simp

theorem curlSumSqOn_mono (B : Fin 4 × Site m → E) {P P' : Finset (Site m × Fin 4 × Fin 4)}
    (h : P ⊆ P') : curlSumSqOn B P ≤ curlSumSqOn B P' :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ sq_nonneg _

/-- Only plaquettes incident to `Q` contribute when every nonzero bond has an end in `Q`
(Core, second assertion of `lem:axial-poincare`). -/
theorem curlSumSqOn_filter_of_support {B : Fin 4 × Site m → E} {Q : Finset (Site m)}
    (hsupp : ∀ b, B b ≠ 0 → b.2 ∈ Q ∨ b.2 + unit m b.1 ∈ Q)
    (P : Finset (Site m × Fin 4 × Fin 4)) :
    curlSumSqOn B (P.filter fun p ↦ ¬Disjoint (plaqCorners p.1 p.2.1 p.2.2) Q) =
      curlSumSqOn B P := by
  refine sum_filter_of_ne ?_
  rintro ⟨x, μ, ν⟩ _ hn hd
  have hz (i : Fin 4) (y : Site m) (hy : y ∈ plaqCorners x μ ν)
      (hy' : y + unit m i ∈ plaqCorners x μ ν) : B (i, y) = 0 := by
    by_contra h
    exact (hsupp _ h).elim (disjoint_left.mp hd hy) (disjoint_left.mp hd hy')
  apply hn
  simp only [circG, Function.curry_apply, hz μ x (by simp [plaqCorners]) (by simp [plaqCorners]),
    hz ν x (by simp [plaqCorners]) (by simp [plaqCorners]),
    hz ν (x + unit m μ) (by simp [plaqCorners]) (by simp [plaqCorners]),
    hz μ (x + unit m ν) (by simp [plaqCorners]) (by rw [add_right_comm]; simp [plaqCorners]),
    add_zero, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]

end CoreLean.WilsonLoop
