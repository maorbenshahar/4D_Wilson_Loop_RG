module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.Separated

/-!
# The components of a finite set in a part separated from the rest

If no edge of a graph `Γ` joins `s ∩ t` and `s \ t`, a walk inside `s` which starts in `t` stays in
`t`, so that the component of a vertex of `s ∩ t` is the same in `s` and in `s ∩ t`.

A Mathlib candidate, for `Mathlib/Combinatorics/SimpleGraph/Connectivity/`.

## Main statements

* `SimpleGraph.ReachableIn.inter_of_separated`: a walk inside `s` from a vertex of `s ∩ t` is a walk
  inside `s ∩ t`.
* `SimpleGraph.part_componentsIn_inter`: the component of a vertex of `s ∩ t` in `s ∩ t` is its
  component in `s`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {α : Type*} {Γ : SimpleGraph α}

/-- **A walk inside `s` from a vertex of a part `s ∩ t` separated from the rest is a walk inside the
part.** -/
theorem ReachableIn.inter_of_separated {s t : Set α} {a b : α} (h : Γ.ReachableIn s a b)
    (hst : Γ.Separated (s ∩ t) (s \ t)) (ha : a ∈ s ∩ t) : Γ.ReachableIn (s ∩ t) a b := by
  rw [← Set.inter_union_sdiff s t] at h
  exact h.of_union_of_separated hst ha

/-- **The components in a part `s ∩ t` separated from the rest of `s`** are components of `s`: a
vertex of the part has the same component in `s ∩ t` and in `s`. -/
theorem part_componentsIn_inter [DecidableEq α] {s t : Finset α} {a : α}
    (hst : Γ.Separated (↑(s ∩ t) : Set α) ↑(s \ t)) (ha : a ∈ s ∩ t) :
    (Γ.componentsIn (s ∩ t)).part a = (Γ.componentsIn s).part a := by
  refine Subset.antisymm (part_componentsIn_subset_of_subset inter_subset_left a) fun b hb ↦ ?_
  obtain ⟨-, -, hab⟩ := mem_part_componentsIn.1 hb
  rw [coe_inter, coe_sdiff] at hst
  have h := hab.inter_of_separated hst (by simpa using ha)
  rw [← coe_inter] at h
  exact mem_part_componentsIn.2 ⟨ha, h.mem ha, h⟩

end SimpleGraph
