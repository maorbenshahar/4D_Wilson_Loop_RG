import Mathlib.Topology.Maps.Proper.Basic

/-!
# Continuity on a set from a closed graph

Mathlib proves that a function into a compact space with a closed graph is continuous
(`continuous_of_isClosed_graph`).  This file gives the form on a set which the uniqueness of a
solution of a closed condition provides: if over every point `x` of a set `s` the value `f x` is
the only point `y` with `(x, y)` in a closed set `C`, then `f` is continuous on `s`.  This is the
usual argument for the continuity of a unique minimiser or critical point in its data: the limit
points of the values satisfy the closed condition, so they are the value.  Its measurable twin is
`measurable_of_unique_mem_measurableSet` (`ForMathlib/MeasureTheory/BorelGraph.lean`).

## Main statements

* `continuousOn_of_unique_mem_isClosed`: a function into a compact space whose values over `s` are
  the only points of the fibres of a closed set is continuous on `s`.
-/

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]

/-- **A function into a compact space is continuous on a set over which its values are the only
points of the fibres of a closed set**: if `C ⊆ X × Y` is closed, `(x, f x) ∈ C` for `x ∈ s`, and
`(x, y) ∈ C` with `x ∈ s` forces `y = f x`, then `f` is continuous on `s`.  The graph of the
restriction of `f` to `s` is the preimage of `C` in `s × Y`, hence closed
(`continuous_of_isClosed_graph`).  The measurable twin, for standard Borel spaces, is
`measurable_of_unique_mem_measurableSet`. -/
theorem continuousOn_of_unique_mem_isClosed {f : X → Y} {s : Set X} {C : Set (X × Y)}
    (hC : IsClosed C) (hf : ∀ x ∈ s, (x, f x) ∈ C)
    (huniq : ∀ x ∈ s, ∀ y, (x, y) ∈ C → y = f x) : ContinuousOn f s := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_isClosed_graph ?_
  have e : Function.graph (s.domRestrict f) = Prod.map Subtype.val id ⁻¹' C := by
    ext ⟨x, y⟩
    simp only [Function.graph, Set.mem_ofPred_eq, Set.domRestrict_apply, Set.mem_preimage,
      Prod.map_apply, id_eq]
    exact ⟨fun h ↦ h ▸ hf x x.2, fun h ↦ (huniq x x.2 y h).symm⟩
  rw [e]
  exact hC.preimage (continuous_subtype_val.prodMap continuous_id)
