import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Sums of translates on a finite group

## Main statements

* `Finset.sum_sum_add_eq_card_nsmul` counts a family of right translates with multiplicity.

## Implementation notes

Exchange the sums and use that each right translation permutes the group. In particular
the group need not be commutative and the family of shifts need not be injective.

## References

* Core `lem:averaged-plaquettes` uses the family of shifts in a square on a torus.
-/

namespace Finset

/-- Summing a family of right translates over a finite group multiplies the sum by the
number of shifts, counted with multiplicity (Core `lem:averaged-plaquettes`). -/
theorem sum_sum_add_eq_card_nsmul {ι G M : Type*} [AddGroup G] [Fintype G] [AddCommMonoid M]
    (t : Finset ι) (g : ι → G) (f : G → M) :
    ∑ z, ∑ s ∈ t, f (z + g s) = t.card • ∑ z, f z := by
  rw [sum_comm, ← sum_const]
  exact sum_congr rfl fun s _ ↦ Equiv.sum_comp (Equiv.addRight (g s)) f

end Finset
