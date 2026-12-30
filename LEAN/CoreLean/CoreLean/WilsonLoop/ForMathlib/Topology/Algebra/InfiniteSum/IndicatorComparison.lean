module

public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Algebra.Order.Group.Indicator

/-!
# Comparison of sums over sets along an injection

A Mathlib candidate for `Mathlib/Topology/Algebra/InfiniteSum/Order.lean`,
next to `tsum_comp_le_tsum_of_injective`.
-/

@[expose] public section

/-- An injection bounds the sum over the part of `I` mapping into `s` by the sum over `s`
whenever the summands are bounded there by their counterparts along the injection. -/
theorem tsum_indicator_le_tsum_of_injective {α β M : Type*} [AddCommMonoid M]
    [CompleteLattice M] [CanonicallyOrderedAdd M] [TopologicalSpace M] [SupConvergenceClass M]
    [IsOrderedAddMonoid M] [OrderClosedTopology M] {i : α → β} (hi : Function.Injective i)
    (I : Set α) (s : Set β) (f : α → M) (g : β → M)
    (h : ∀ a ∈ I, i a ∈ s → f a ≤ g (i a)) :
    ∑' a, (I ∩ i ⁻¹' s).indicator f a ≤ ∑' b, s.indicator g b := by
  refine le_trans (tsum_le_tsum ?_) (tsum_comp_le_tsum_of_injective hi (s.indicator g))
  refine Set.indicator_le' (fun a ha ↦ ?_) (fun _ _ ↦ zero_le)
  exact (h a ha.1 ha.2).trans_eq (Set.indicator_of_mem (show i a ∈ s from ha.2) g).symm
