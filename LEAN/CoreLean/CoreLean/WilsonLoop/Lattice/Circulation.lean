import CoreLean.RetainedUnitForm
import CoreLean.WilsonLoop.Proof.PlaquetteTest

/-!
# Circulations of additive forms

## Main definitions

`curlSum B P` is the sum of squared norms of the circulations of `B` on the plaquettes
of `P`. The default set consists of all positive plaquettes of the torus.

## Main statements

* `circG_grad` says that the circulation of a gradient vanishes.
* `curlSum_filter_of_support` restricts the sum to plaquettes incident to a set of sites.

## Implementation notes

Use `RetainedUnit.circG` and `RetainedUnit.grad` with their curried arguments. For a form on
positive bonds, `Function.curry` gives the same form indexed first by direction, then by site.

## References

Core, `lem:axial-poincare`, `lem:box-gauges`(iii), `lem:unit-form-trivial`.
-/

open Finset

namespace CoreLean.WilsonLoop

open RetainedUnit (circG grad)

variable {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]

/-- Exchanging the directions reverses a plaquette (Core, `lem:axial-poincare`). -/
theorem circG_swap (A : Fin 4 → Site m → E) (μ ν : Fin 4) (x : Site m) :
    circG A ν μ x = -circG A μ ν x := by
  unfold circG
  abel

/-- Circulation respects differences of forms (Core, `lem:box-gauges`(iii)). -/
theorem circG_sub (A B : Fin 4 → Site m → E) (μ ν : Fin 4) (x : Site m) :
    circG (A - B) μ ν x = circG A μ ν x - circG B μ ν x := by
  simp only [circG, Pi.sub_apply]
  abel

/-- The circulation of a gradient is zero (Core, `lem:unit-form-trivial`). -/
@[simp]
theorem circG_grad (φ : Site m → E) (μ ν : Fin 4) (x : Site m) :
    circG (grad φ) μ ν x = 0 := by
  simp only [circG, grad, add_right_comm x (unit m μ) (unit m ν)]
  abel

/-- The squared ℓ² norm of the circulation on a set of plaquettes, by default all positive
plaquettes of the torus (Core, `lem:axial-poincare` and `lem:box-gauges`(iii)). -/
noncomputable def curlSum (B : Fin 4 × Site m → E)
    (P : Finset (Site m × Fin 4 × Fin 4) := plaquettesIn univ) : ℝ :=
  ∑ p ∈ P, ‖circG (Function.curry B) p.2.1 p.2.2 p.1‖ ^ 2

theorem curlSum_nonneg (B : Fin 4 × Site m → E)
    (P : Finset (Site m × Fin 4 × Fin 4) := plaquettesIn univ) : 0 ≤ curlSum B P :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem curlSum_mono (B : Fin 4 × Site m → E) {P P' : Finset (Site m × Fin 4 × Fin 4)}
    (h : P ⊆ P') : curlSum B P ≤ curlSum B P' :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ sq_nonneg _

/-- Only plaquettes incident to `Q` contribute when every nonzero bond has an end in `Q`
(Core, second assertion of `lem:axial-poincare`). -/
theorem curlSum_filter_of_support {B : Fin 4 × Site m → E} {Q : Finset (Site m)}
    (hsupp : ∀ b, B b ≠ 0 → b.2 ∈ Q ∨ b.2 + unit m b.1 ∈ Q)
    (P : Finset (Site m × Fin 4 × Fin 4) := plaquettesIn univ) :
    curlSum B (P.filter fun p ↦ ¬Disjoint (plaqCorners p.1 p.2.1 p.2.2) Q) = curlSum B P := by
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
