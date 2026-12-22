import CoreLean.WilsonLoop.Core.BoxDiameter
import CoreLean.WilsonLoop.Core.LinkedClasses
import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentsInMono

/-!
# The components of the complement of a filling

The filling of a union `Λ` of cubes (`CoreLean.WilsonLoop.Cubes.fill`; Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`, `def:step-regions`(vi)) adds to the complement of `Λ` the hulls of its
small components.  The hulls are connected and contain the components, so the filling may merge
components of the complement but creates none, and every added cube is near every cube of a
component of the complement of `Λ`.

## Main statements

* `CoreLean.WilsonLoop.Cubes.compl_fill`: the complement of the filling.
* `CoreLean.WilsonLoop.Cubes.componentsMeet_compl_fill`: every component of the complement of the
  filling meets the complement of `Λ`.
* `CoreLean.WilsonLoop.Cubes.exists_mem_components_of_notMem_fill`: a cube of `Λ` outside the
  filling is within `w - 1` cubes of every cube of some component of the complement of `Λ`.

## References

* Core, `def:step-regions`(vi), the proof of `lem:region-cascade`(vi) ("The filling adds to the
  complement ...").
-/

open Finset

namespace CoreLean.WilsonLoop.Cubes

variable {m : ℕ} [NeZero m] {Λ : Finset (Fin 4 → ZMod m)} {c : Fin 4 → ZMod m} {w : ℕ}

open Classical in
/-- **The complement of the filling** is the complement of `Λ` and the hulls of its small
components. -/
theorem compl_fill (w : ℕ) (Λ : Finset (Fin 4 → ZMod m)) :
    (fill w Λ)ᶜ = Λᶜ ∪ ((components Λᶜ).filter (IsSmall w)).biUnion hull := by
  rw [fill, sdiff_eq_inter_compl, compl_inter, compl_compl]

/-- **The filling creates no component**: every component of the complement of the filling of `Λ`
meets the complement of `Λ`. -/
theorem componentsMeet_compl_fill (w : ℕ) (Λ : Finset (Fin 4 → ZMod m)) :
    (wallGraph (ZMod m)).ComponentsMeet (fill w Λ)ᶜ Λᶜ := by
  classical
  have h : ∀ C ∈ (components Λᶜ).filter (IsSmall w), ∃ c ∈ C, c ∈ Λᶜ := fun C hC ↦ by
    obtain ⟨c, hc, rfl⟩ := mem_components.1 (mem_filter.1 hC).1
    exact ⟨c, self_mem_component hc, hc⟩
  rw [compl_fill]
  refine SimpleGraph.componentsMeet_union_biUnion (fun C hC ↦ ?_) fun C hC ↦ ?_
  · obtain ⟨c, hc, -⟩ := h C hC
    exact isConn_hull ⟨c, hc⟩
  · obtain ⟨c, hc, hcΛ⟩ := h C hC
    exact not_disjoint_iff.2 ⟨c, subset_hull C hc, hcΛ⟩

/-- **A cube which the filling removes from `Λ` is near a whole component**: it lies within `w - 1`
cubes of every cube of some component of the complement of `Λ`. -/
theorem exists_mem_components_of_notMem_fill (hc : c ∈ Λ) (hc' : c ∉ fill w Λ) :
    ∃ C ∈ components Λᶜ, ∀ c' ∈ C, Near (w - 1) c c' := by
  classical
  rw [← mem_compl, compl_fill, mem_union, mem_compl] at hc'
  obtain ⟨C, hC, hcC⟩ := mem_biUnion.1 (hc'.resolve_left (not_not_intro hc))
  obtain ⟨hC, hCw⟩ := mem_filter.1 hC
  exact ⟨C, hC, fun c' hc' ↦ hCw.near_of_mem_hull hcC (subset_hull C hc')⟩

end CoreLean.WilsonLoop.Cubes
