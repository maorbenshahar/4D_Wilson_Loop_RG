import CoreLean.WilsonLoop.Core.FillingComponents

/-!
# The region removed by a cascade lies near its removed cubes

The cascade `CoreLean.WilsonLoop.Cubes.cascade` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-regions`(vi)) removes at every stage the cubes touching a cube of `bad Λ^{(i)}`, and
fills.  With `𝓡^{(i)}` the union of the cubes which are not kept at the stages before `i`
(`CoreLean.WilsonLoop.Cubes.cascadeRemoved`), this file proves the two claims by induction on `i`
in the proof of `lem:region-cascade`(vi), for an arbitrary function `bad` of the current region and
an arbitrary width `w` of the filling:

* every connected component of the complement of `Λ^{(i)}` contains a cube of the complement of
  `Λ^{(0)}` or of `𝓡^{(i)}`;
* every cube outside `Λ^{(i)}` is within `w - 1` cubes of such a cube.

Hence a cube outside `Λ^{(i)}` is within `w - 1` cubes of the complement of `Λ^{(0)}`, or within `w`
cubes of a cube of `bad` of an earlier stage.

## Main definitions

* `CoreLean.WilsonLoop.Cubes.cascadeRemoved`: the cubes `𝓡^{(i)}` which are not kept at the stages
  before `i`.

## Main statements

* `CoreLean.WilsonLoop.Cubes.componentsMeet_compl_cascade`: the claim on the components.
* `CoreLean.WilsonLoop.Cubes.exists_near_of_notMem_cascade`: the claim on the distance.
* `CoreLean.WilsonLoop.Cubes.exists_near_or_near_bad_of_notMem_cascade`,
  `CoreLean.WilsonLoop.Cubes.exists_near_or_near_bad_of_notMem_cascadeLimit`: the conclusion, for
  the stages and for the final value.

## References

* Core, `def:step-regions`(vi), `lem:region-cascade`(vi) and its proof.
-/

open Finset

namespace CoreLean.WilsonLoop.Cubes

variable {m : ℕ} [NeZero m]

/-! ### The cubes which are not kept -/

/-- **The cubes `𝓡^{(i)}` which are not kept at the stages before `i`** (Core, the proof of
`lem:region-cascade`(vi)): the cubes of a set `Λ^{(j)}`, `j < i`, which touch a cube of
`bad Λ^{(j)}`.  The cubes removed by the filling do not belong to it. -/
noncomputable def cascadeRemoved (w : ℕ) (bad : Finset (Fin 4 → ZMod m) → Finset (Fin 4 → ZMod m))
    (Λ0 : Finset (Fin 4 → ZMod m)) (i : ℕ) : Finset (Fin 4 → ZMod m) :=
  (range i).biUnion fun j ↦ cascade w bad Λ0 j ∩ enlarge (bad (cascade w bad Λ0 j))

variable {w : ℕ} {bad : Finset (Fin 4 → ZMod m) → Finset (Fin 4 → ZMod m)}
  {Λ0 : Finset (Fin 4 → ZMod m)} {c : Fin 4 → ZMod m} {i i' : ℕ}

theorem mem_cascadeRemoved : c ∈ cascadeRemoved w bad Λ0 i ↔
    ∃ j < i, c ∈ cascade w bad Λ0 j ∧ c ∈ enlarge (bad (cascade w bad Λ0 j)) := by
  simp only [cascadeRemoved, mem_biUnion, mem_range, mem_inter]

@[simp]
theorem cascadeRemoved_zero : cascadeRemoved w bad Λ0 0 = ∅ := by
  simp [cascadeRemoved]

theorem cascadeRemoved_mono (h : i ≤ i') :
    cascadeRemoved w bad Λ0 i ⊆ cascadeRemoved w bad Λ0 i' :=
  biUnion_subset_biUnion_of_subset_left _ (range_mono h)

/-- The cubes which are not kept lie outside the later sets of the cascade. -/
theorem disjoint_cascade_cascadeRemoved :
    Disjoint (cascade w bad Λ0 i) (cascadeRemoved w bad Λ0 i) := by
  refine Finset.disjoint_right.2 fun c hc hci ↦ ?_
  obtain ⟨j, hj, -, hcj⟩ := mem_cascadeRemoved.1 hc
  have h := cascade_anti (Nat.succ_le_of_lt hj) hci
  rw [cascade_succ] at h
  exact (mem_sdiff.1 (fill_subset _ _ h)).2 hcj

/-! ### The invariant -/

/-- The components of the complement of the kept cubes of a stage: they contain a cube of the
complement of `Λ^{(0)}` or a cube which is not kept, if those of the complement of `Λ^{(i)}` do. -/
private theorem componentsMeet_compl_kept
    (h : (wallGraph (ZMod m)).ComponentsMeet (cascade w bad Λ0 i)ᶜ
      (Λ0ᶜ ∪ cascadeRemoved w bad Λ0 i)) :
    (wallGraph (ZMod m)).ComponentsMeet
      (cascade w bad Λ0 i \ enlarge (bad (cascade w bad Λ0 i)))ᶜ
      (Λ0ᶜ ∪ cascadeRemoved w bad Λ0 (i + 1)) := by
  refine (h.mono_right (union_subset_union_right (cascadeRemoved_mono i.le_succ))).of_sdiff_subset
    (compl_subset_compl.2 sdiff_subset) fun c hc ↦ mem_union_right _ ?_
  simp only [mem_sdiff, mem_compl, not_and, not_not] at hc
  exact mem_cascadeRemoved.2 ⟨i, i.lt_succ_self, hc.2, hc.1 hc.2⟩

/-- **Every component of the complement of `Λ^{(i)}` contains a cube of the complement of `Λ^{(0)}`
or a cube which is not kept at a stage before `i`** (Core, the proof of
`lem:region-cascade`(vi)). -/
theorem componentsMeet_compl_cascade (i : ℕ) :
    (wallGraph (ZMod m)).ComponentsMeet (cascade w bad Λ0 i)ᶜ
      (Λ0ᶜ ∪ cascadeRemoved w bad Λ0 i) := by
  induction i with
  | zero =>
    exact SimpleGraph.componentsMeet_iff_forall_reachableIn.2 fun c hc ↦
      ⟨c, mem_union_left _ hc, .rfl⟩
  | succ i ih =>
    rw [cascade_succ, cascadeStep]
    exact (componentsMeet_compl_fill _ _).trans (componentsMeet_compl_kept ih)
      (compl_subset_compl.2 (fill_subset _ _))

/-- **Every cube outside `Λ^{(i)}` is within `w - 1` cubes of a cube of the complement of `Λ^{(0)}`
or of a cube which is not kept at a stage before `i`** (Core, the proof of
`lem:region-cascade`(vi)). -/
theorem exists_near_of_notMem_cascade (hc : c ∉ cascade w bad Λ0 i) :
    ∃ p ∈ Λ0ᶜ ∪ cascadeRemoved w bad Λ0 i, Near (w - 1) c p := by
  induction i with
  | zero => exact ⟨c, mem_union_left _ (mem_compl.2 hc), near_refl _ c⟩
  | succ i ih =>
    have hmono : Λ0ᶜ ∪ cascadeRemoved w bad Λ0 i ⊆ Λ0ᶜ ∪ cascadeRemoved w bad Λ0 (i + 1) :=
      union_subset_union_right (cascadeRemoved_mono i.le_succ)
    by_cases hci : c ∈ cascade w bad Λ0 i
    · by_cases hcb : c ∈ enlarge (bad (cascade w bad Λ0 i))
      · exact ⟨c, mem_union_right _ (mem_cascadeRemoved.2 ⟨i, i.lt_succ_self, hci, hcb⟩),
          near_refl _ c⟩
      -- the cube is removed by the filling, with a component of the complement of the kept cubes
      rw [cascade_succ, cascadeStep] at hc
      obtain ⟨C, hC, hnear⟩ :=
        exists_mem_components_of_notMem_fill (mem_sdiff.2 ⟨hci, hcb⟩) hc
      rw [components_eq_parts_componentsIn] at hC
      obtain ⟨p, hpC, hp⟩ := not_disjoint_iff.1
        (componentsMeet_compl_kept (componentsMeet_compl_cascade i) C hC)
      exact ⟨p, hp, hnear p hpC⟩
    · obtain ⟨p, hp, hcp⟩ := ih hci
      exact ⟨p, hmono hp, hcp⟩

/-- **A cube outside `Λ^{(i)}` is within `w - 1` cubes of a cube outside `Λ^{(0)}`, or within `w`
cubes of a cube of `bad` of an earlier stage** (Core, `lem:region-cascade`(vi), for the cubes and
an arbitrary function `bad`). -/
theorem exists_near_or_near_bad_of_notMem_cascade (hw : 0 < w) (hc : c ∉ cascade w bad Λ0 i) :
    (∃ p ∉ Λ0, Near (w - 1) c p) ∨ ∃ j < i, ∃ q ∈ bad (cascade w bad Λ0 j), Near w c q := by
  obtain ⟨p, hp, hcp⟩ := exists_near_of_notMem_cascade hc
  rcases mem_union.1 hp with hp | hp
  · exact Or.inl ⟨p, mem_compl.1 hp, hcp⟩
  · obtain ⟨j, hj, -, hpj⟩ := mem_cascadeRemoved.1 hp
    obtain ⟨q, hq, hqp⟩ := mem_enlarge.1 hpj
    exact Or.inr ⟨j, hj, q, hq, (hcp.trans hqp.symm).mono (Nat.sub_add_cancel hw).le⟩

/-- **A cube outside the final value of the cascade** is within `w - 1` cubes of a cube outside
`Λ^{(0)}`, or within `w` cubes of a cube of `bad` of a stage (Core, `lem:region-cascade`(vi), for
the cubes and an arbitrary function `bad`). -/
theorem exists_near_or_near_bad_of_notMem_cascadeLimit (hw : 0 < w)
    (hc : c ∉ cascadeLimit w bad Λ0) :
    (∃ p ∉ Λ0, Near (w - 1) c p) ∨ ∃ i, ∃ q ∈ bad (cascade w bad Λ0 i), Near w c q :=
  (exists_near_or_near_bad_of_notMem_cascade hw hc).imp_right fun ⟨j, _, h⟩ ↦ ⟨j, h⟩

end CoreLean.WilsonLoop.Cubes
