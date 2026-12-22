import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentFamilies
import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentsInCount

/-!
# The components of a finite set of vertices when the set grows

For a graph `Γ` and finite sets `s ⊆ t` of vertices, every component of `t` is a union of
components of `s` and of vertices of `t \ s`.  Hence a set `u` which meets every component of `s`
(`SimpleGraph.ComponentsMeet`) still meets every component of `t` when the new vertices belong to
`u`, or when they are attached to `s` by connected sets.  For the complements of a decreasing
sequence of sets this says how their components change: they grow, merge, and are born only at
removed vertices.

A Mathlib candidate, for `Mathlib/Combinatorics/SimpleGraph/Connectivity/`.

## Main statements

* `SimpleGraph.subset_or_disjoint_of_mem_parts_componentsIn`: a connected subset of `t` lies in a
  component of `t` or misses it; `SimpleGraph.subset_or_disjoint_of_mem_parts_of_subset`: so do
  the components of `s ⊆ t`.
* `SimpleGraph.eq_sup_union_sdiff_of_mem_parts`: a component `C` of `t` is the union of the
  components of `s` contained in it and of `C \ s`.
* `SimpleGraph.componentsMeet_iff_forall_reachableIn`: `u` meets every component of `s` iff every
  vertex of `s` is joined inside `s` to a vertex of `u`.
* `SimpleGraph.ComponentsMeet.trans`, `SimpleGraph.ComponentsMeet.of_sdiff_subset`,
  `SimpleGraph.componentsMeet_union_biUnion`: the passage from `s` to a larger set.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:region-cascade`(vi) ("a
  component of the complement of `Λ'` either is a component of the complement of `Λ^{(i)}` or
  contains a cube which is not kept", "components which merge keep their points").
-/

open Finset

namespace SimpleGraph

variable {α : Type*} [DecidableEq α] {Γ : SimpleGraph α} {s t u u' C D : Finset α}

/-! ### The components of a larger set -/

/-- **A connected subset of `t` lies in a component of `t` or misses it.** -/
theorem subset_or_disjoint_of_mem_parts_componentsIn (hD : (Γ.induce (D : Set α)).Connected)
    (hDt : D ⊆ t) (hC : C ∈ (Γ.componentsIn t).parts) : D ⊆ C ∨ Disjoint D C := by
  refine or_iff_not_imp_right.2 fun h ↦ ?_
  obtain ⟨a, haD, haC⟩ := not_disjoint_iff.1 h
  rw [← (Γ.componentsIn t).part_eq_of_mem hC haC]
  exact subset_part_componentsIn_of_connected hD hDt haD

/-- **A component of `s ⊆ t` lies in a component of `t` or misses it.** -/
theorem subset_or_disjoint_of_mem_parts_of_subset (hst : s ⊆ t)
    (hD : D ∈ (Γ.componentsIn s).parts) (hC : C ∈ (Γ.componentsIn t).parts) :
    D ⊆ C ∨ Disjoint D C :=
  subset_or_disjoint_of_mem_parts_componentsIn (connected_induce_of_mem_parts hD)
    (((Γ.componentsIn s).le hD).trans hst) hC

/-- **A component of `t` is a union of components of `s ⊆ t` and of vertices of `t \ s`.** -/
theorem eq_sup_union_sdiff_of_mem_parts (hst : s ⊆ t) (hC : C ∈ (Γ.componentsIn t).parts) :
    {D ∈ (Γ.componentsIn s).parts | D ⊆ C}.sup id ∪ C \ s = C := by
  refine (union_subset (Finset.sup_le fun D hD ↦ (mem_filter.1 hD).2) sdiff_subset).antisymm
    fun a ha ↦ ?_
  by_cases has : a ∈ s
  · have hD := (Γ.componentsIn s).part_mem.2 has
    have haD := (Γ.componentsIn s).mem_part has
    refine mem_union_left _ (mem_sup.2 ⟨_, mem_filter.2 ⟨hD, ?_⟩, haD⟩)
    exact (subset_or_disjoint_of_mem_parts_of_subset hst hD hC).resolve_right
      (not_disjoint_iff.2 ⟨a, haD, ha⟩)
  · exact mem_union_right _ (mem_sdiff.2 ⟨ha, has⟩)

/-! ### Sets which meet every component -/

/-- **`u` meets every component of `s`** iff every vertex of `s` is joined inside `s` to a vertex
of `u`. -/
theorem componentsMeet_iff_forall_reachableIn :
    Γ.ComponentsMeet s u ↔ ∀ a ∈ s, ∃ b ∈ u, Γ.ReachableIn s a b := by
  constructor
  · intro h a ha
    obtain ⟨b, hb, hbu⟩ := not_disjoint_iff.1 (h _ ((Γ.componentsIn s).part_mem.2 ha))
    exact ⟨b, hbu, (mem_part_componentsIn.1 hb).2.2⟩
  · intro h C hC
    obtain ⟨a, ha, rfl⟩ := (Γ.componentsIn s).part_surjOn hC
    obtain ⟨b, hbu, hab⟩ := h a ha
    exact not_disjoint_iff.2 ⟨b, mem_part_componentsIn.2 ⟨ha, hab.mem ha, hab⟩, hbu⟩

/-- A larger set meets every component as well. -/
theorem ComponentsMeet.mono_right (h : Γ.ComponentsMeet s u) (hu : u ⊆ u') :
    Γ.ComponentsMeet s u' :=
  fun C hC hd ↦ h C hC (hd.mono_right hu)

/-- **Transitivity**: if `s ⊆ t` meets every component of `t` and `u` every component of `s`, then
`u` meets every component of `t`. -/
theorem ComponentsMeet.trans (hts : Γ.ComponentsMeet t s) (hsu : Γ.ComponentsMeet s u)
    (hst : s ⊆ t) : Γ.ComponentsMeet t u := by
  rw [componentsMeet_iff_forall_reachableIn] at *
  intro a ha
  obtain ⟨b, hb, hab⟩ := hts a ha
  obtain ⟨c, hc, hbc⟩ := hsu b hb
  exact ⟨c, hc, hab.trans (hbc.mono le_rfl (coe_subset.2 hst))⟩

/-- **A set which meets every component of `s` and contains the new vertices meets every component
of a larger set `t`.** -/
theorem ComponentsMeet.of_sdiff_subset (h : Γ.ComponentsMeet s u) (hst : s ⊆ t)
    (htu : t \ s ⊆ u) : Γ.ComponentsMeet t u := by
  rw [componentsMeet_iff_forall_reachableIn] at *
  intro a ha
  by_cases has : a ∈ s
  · obtain ⟨b, hb, hab⟩ := h a has
    exact ⟨b, hb, hab.mono le_rfl (coe_subset.2 hst)⟩
  · exact ⟨a, htu (mem_sdiff.2 ⟨ha, has⟩), ReachableIn.rfl⟩

/-- **Attaching connected sets to `s` creates no component away from `s`**: if the sets `A i` are
connected and meet `s`, every component of `s ∪ ⋃ i, A i` meets `s`. -/
theorem componentsMeet_union_biUnion {ι : Type*} {I : Finset ι} {A : ι → Finset α}
    (hA : ∀ i ∈ I, (Γ.induce (A i : Set α)).Connected) (hAs : ∀ i ∈ I, ¬Disjoint (A i) s) :
    Γ.ComponentsMeet (s ∪ I.biUnion A) s := by
  rw [componentsMeet_iff_forall_reachableIn]
  intro a ha
  rcases mem_union.1 ha with has | ha
  · exact ⟨a, has, ReachableIn.rfl⟩
  obtain ⟨i, hi, hai⟩ := mem_biUnion.1 ha
  obtain ⟨b, hbi, hbs⟩ := not_disjoint_iff.1 (hAs i hi)
  exact ⟨b, hbs, ((connected_induce_iff_reachableIn.1 (hA i hi)).2 a hai b hbi).mono le_rfl
    (coe_subset.2 ((subset_biUnion_of_mem A hi).trans subset_union_right))⟩

end SimpleGraph
