import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Basic

/-!
# Sums over the ordered pairs through a point

A sum over the pairs `μ < μ'` of a linearly ordered finite type of terms which vanish unless the
pair contains a given point `ν` is a sum over the other points:

`∑_{μ < μ'} ([μ = ν] f(μ, μ') + [μ' = ν] f(μ', μ)) = ∑_{κ ≠ ν} f(ν, κ)`

(`Finset.sum_sum_ite_lt_ite_eq_add_ite_eq`).  On a lattice, the plaquettes `p_{μμ'}`, `μ < μ'`,
through the direction `ν` are those of the planes `(ν, κ)`, `κ ≠ ν`, and the terms of a plaquette
which do not depend on its orientation are summed this way.

## Main statements

* `Finset.sum_sum_ite_lt_ite_eq_add_ite_eq`.
-/

namespace Finset

variable {ι M : Type*} [Fintype ι] [LinearOrder ι] [AddCommMonoid M]

/-- **A sum over the pairs `μ < μ'` of the terms through `ν`** is a sum over the other points:
`∑_{μ < μ'} ([μ = ν] f(μ, μ') + [μ' = ν] f(μ', μ)) = ∑_{κ ≠ ν} f(ν, κ)`. -/
theorem sum_sum_ite_lt_ite_eq_add_ite_eq (f : ι → ι → M) (ν : ι) :
    ∑ μ, ∑ μ', (if μ < μ' then (if μ = ν then f μ μ' else 0) + (if μ' = ν then f μ' μ else 0)
      else 0) = ∑ κ ∈ univ.erase ν, f ν κ := by
  have h₁ (μ μ' : ι) : (if μ < μ' then (if μ = ν then f μ μ' else 0) +
      (if μ' = ν then f μ' μ else 0) else 0) =
      (if μ = ν then (if ν < μ' then f ν μ' else 0) else 0) +
        if μ' = ν then (if μ < ν then f ν μ else 0) else 0 := by
    by_cases h : μ < μ' <;> by_cases hμ : μ = ν <;> by_cases hμ' : μ' = ν <;> simp_all
  rw [sum_congr rfl fun μ _ ↦ sum_congr rfl fun μ' _ ↦ h₁ μ μ']
  simp only [sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
  rw [← sum_add_distrib, ← filter_ne', sum_filter]
  refine sum_congr rfl fun κ _ ↦ ?_
  rcases lt_trichotomy ν κ with h | rfl | h
  · simp [h, h.ne', not_lt.2 h.le]
  · simp
  · simp [h, h.ne, not_lt.2 h.le]

end Finset
