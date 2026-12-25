module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.Separated

/-!
# Walks which stay in a closed set

A walk inside a set `s` which starts in a set `t` closed in `s`, that is, a set which no edge leaves
to a vertex of `s`, is a walk inside `t`.  The set `t` need not lie in `s`.

A Mathlib candidate, for `Mathlib/Combinatorics/SimpleGraph/Connectivity/`.

## Main statements

* `SimpleGraph.ReachableIn.of_closed`: the walk stays in the closed set.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} {Γ : SimpleGraph α} {s t : Set α} {a b : α}

/-- **A walk inside `s` which starts in a set `t` closed in `s` is a walk inside `t`**;
`SimpleGraph.ReachableIn.mem_of_closed` says it for the last vertex. -/
theorem ReachableIn.of_closed (h : Γ.ReachableIn s a b) (ha : a ∈ t)
    (ht : ∀ u ∈ t, ∀ v ∈ s, Γ.Adj u v → v ∈ t) : Γ.ReachableIn t a b := by
  have hs : s ⊆ t ∪ s \ t := by rw [Set.union_sdiff_self]; exact Set.subset_union_right
  refine (h.mono le_rfl hs).of_union_of_separated (fun u hu v hv ↦ ⟨?_, fun huv ↦ ?_⟩) ha
  · rintro rfl
    exact hv.2 hu
  · exact hv.2 (ht u hu v hv.1 huv)

end SimpleGraph
