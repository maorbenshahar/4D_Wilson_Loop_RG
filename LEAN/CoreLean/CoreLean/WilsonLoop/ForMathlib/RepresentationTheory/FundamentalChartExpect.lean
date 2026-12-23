import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibre
import Mathlib.Algebra.BigOperators.Expect

/-!
# Averages over a fundamental domain

## Main definitions

We use `AddAction.FundamentalChart` and the uniform average `Finset.expect`.

## Main statements

* `AddAction.FundamentalChart.expect_eq_of_invariant` computes the average of an
  invariant function on any one fundamental domain.

## Implementation notes

The chart identifies the uniform distribution on the space with a product.

## References

* `Finset.expect_product` for the product formula.
-/

open Finset
open scoped BigOperators NNRat

namespace AddAction.FundamentalChart

/-- The average of an invariant function is its average over the fundamental domain. -/
theorem expect_eq_of_invariant {H D X M : Type*} [AddGroup H] [AddAction H X]
    [Finite H] [Fintype D] [Fintype X] [AddCommMonoid M] [Module ℚ≥0 M]
    (c : FundamentalChart H D X) (f : X → M) (hf : ∀ (g : H) x, f (g +ᵥ x) = f x) :
    (𝔼 x, f x) = 𝔼 t, f (c.equiv (0, t)) := by
  let := Fintype.ofFinite H
  rw [← Fintype.expect_equiv c.equiv (fun p ↦ f (c.equiv p)) f (fun _ ↦ rfl),
    ← univ_product_univ, expect_product]
  have h (g : H) (t : D) : f (c.equiv (g, t)) = f (c.equiv (0, t)) := by
    rw [c.equiv_eq_vadd g, hf]
  simp only [h, Fintype.expect_const]

end AddAction.FundamentalChart
