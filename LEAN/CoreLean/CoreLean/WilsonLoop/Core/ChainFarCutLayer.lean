module

public import CoreLean.WilsonLoop.Core.ShortBox
public import CoreLean.WilsonLoop.Core.WallConnectedSets

/-!
# Removing the inner cubes of boxes

For “The domain of the third link” in Core `lem:chain-far`, the retained outer
layer of a short box is wall connected. Every wall crossing the box boundary
has its inside end on this layer. We can therefore remove the inner cubes
of any number of disjoint boxes from a connected domain containing them.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Cubes

open Blocks

variable {m : ℕ} [NeZero m] {X Y : Finset (Fin 4 → ZMod m)}
  {c x y : Fin 4 → ZMod m} {l : Fin 4 → ℕ} {μ : Fin 4}

/-- A coordinate of a cube in the outer layer, Core `lem:chain-far`. -/
private def Exposed (c : Fin 4 → ZMod m) (l : Fin 4 → ℕ) (μ : Fin 4) (u : ZMod m) :=
  ∃ v ∉ arc (c μ) (l μ), cd (u - v) ≤ 1

private theorem exposed_corner (hl : l μ ≤ m - 1) : Exposed c l μ (c μ) := by
  refine ⟨c μ - 1, ?_, by simpa using (cd_one_le (m := m))⟩
  have hm := NeZero.pos m
  have he : c μ - 1 - c μ = ((m - 1 : ℕ) : ZMod m) := by
    rw [Nat.cast_sub hm, ZMod.natCast_self]
    ring
  rw [mem_arc, he, ZMod.val_cast_of_lt (Nat.sub_one_lt hm.ne')]
  exact not_lt.mpr hl

private theorem Exposed.mem (h : Exposed c l μ (x μ)) (hx : x ∈ box c l) :
    x ∈ box c l \ shrink 1 (box c l) := by
  obtain ⟨v, hv, hd⟩ := h
  refine mem_sdiff.2 ⟨hx, fun h' ↦ hv ?_⟩
  have hn : Near 1 x (Function.update x μ v) := near_iff.2 fun ν ↦ by
    rcases eq_or_ne ν μ with rfl | hν
    · simpa using hd
    · simp [Function.update_of_ne hν, cd_zero]
  simpa using mem_box.1 (mem_shrink.1 h' _ hn) μ

private theorem Exposed.linked (h : Exposed c l μ (x μ)) (hx : x ∈ box c l)
    (hy : y ∈ box c l) (he : y μ = x μ) :
    Linked (box c l \ shrink 1 (box c l)) x y := by
  let D := box (Function.update c μ (x μ)) (Function.update l μ 1)
  have hD (z) : z ∈ D ↔ z ∈ box c l ∧ z μ = x μ := by
    unfold D
    rw [mem_box]
    constructor
    · intro hz
      have heq : z μ = x μ := by simpa [mem_arc, sub_eq_zero] using hz μ
      refine ⟨mem_box.2 fun ν ↦ ?_, heq⟩
      rcases eq_or_ne ν μ with rfl | hν
      · rw [heq]
        exact mem_box.1 hx _
      · simpa [Function.update_of_ne hν] using hz ν
    · rintro ⟨hz, heq⟩ ν
      rcases eq_or_ne ν μ with rfl | hν
      · simp [heq, mem_arc]
      · simpa [Function.update_of_ne hν] using mem_box.1 hz ν
  have hxd := (hD x).2 ⟨hx, rfl⟩
  refine ((isConn_box ⟨x, hxd⟩).linked hxd ((hD y).2 ⟨hy, he⟩)).mono ?_
  intro z hz
  obtain ⟨hz, he⟩ := (hD z).1 hz
  exact Exposed.mem (he.symm ▸ h : Exposed c l μ (z μ)) hz

/-- **The outer layer of a component is connected**, Core `lem:chain-far`.
Move along a face to the edge through the corner, then along another face. -/
theorem IsBox.isConn_outer_layer (h : IsBox X) (hs : InShortBox X) (hne : X.Nonempty) :
    IsConn (X \ Cubes.shrink 1 X) := by
  obtain ⟨_, hw⟩ := isSmall_iff_exists_subset_box.1 (inShortBox_iff_isSmall.1 hs)
  obtain ⟨c, l, hl, rfl⟩ := h.exists_eq_box_of_subset_box hne hw
  have hc : c ∈ box c l := mem_box.2 fun μ ↦ mem_arc.2 (by simpa using (show 0 < l μ from (hl μ).1))
  refine isConn_of_linked ((exposed_corner (hl 0).2).mem hc) fun x hx ↦ ?_
  obtain ⟨hx, hn⟩ := mem_sdiff.1 hx
  rw [mem_shrink] at hn
  push Not at hn
  obtain ⟨y, hy, hny⟩ := hn
  rw [mem_box] at hny
  push Not at hny
  obtain ⟨μ, hμ⟩ := hny
  have hface : Exposed c l μ (x μ) := ⟨y μ, hμ, near_iff.1 hy μ⟩
  obtain ⟨ν, hν⟩ := exists_ne μ
  have hz : Function.update c μ (x μ) ∈ box c l := mem_box.2 fun i ↦ by
    rcases eq_or_ne i μ with rfl | hi
    · simpa using mem_box.1 hx i
    · simpa [Function.update_of_ne hi] using mem_box.1 hc i
  exact ((exposed_corner (hl ν).2).linked hc hz (Function.update_of_ne hν _ _)).trans
    (hface.linked hx hz (Function.update_self ..)).symm


/-- **Every exit crosses the outer layer**, Core `lem:chain-far`. Starting from
a cube of the layer, follow any wall path. While inside the box one can reach
every cube of the retained layer, so an excursion through the removed part
can be bypassed. -/
theorem IsConn.remove_inner {K : Finset (Fin 4 → ZMod m)} (hK : K ⊆ shrink 1 X)
    (hY : IsConn Y) (hX : X ⊆ Y)
    (hs : IsConn (X \ K)) : IsConn (Y \ K) := by
  obtain ⟨a, ha⟩ := hs.nonempty
  have hsub : X \ K ⊆ Y \ K := sdiff_subset_sdiff hX Subset.rfl
  have hshell (b) (hb : b ∈ X \ K) := (hs.linked ha hb).mono hsub
  refine isConn_of_linked (hsub ha) fun b hb ↦ ?_
  have hp := hY.linked (hX (mem_sdiff.1 ha).1) (mem_sdiff.1 hb).1
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ huv ih =>
    by_cases hv : v ∈ X
    · exact hshell _ (mem_sdiff.2 ⟨hv, (mem_sdiff.1 hb).2⟩)
    have hu : u ∈ Y \ K := mem_sdiff.2
      ⟨huv.2.1, fun h ↦ hv (mem_shrink.1 (hK h) _ (touch_of_adj huv.1))⟩
    exact (ih hu).tail ⟨huv.1, hu, hb⟩

/-- Cut the interiors of disjoint boxes out of a connected domain, retaining
one layer of cubes of each box as in `lem:chain-far`. -/
theorem IsConn.remove_boxes {ι : Type*} (hY : IsConn Y) {s : Finset ι}
    {B K : ι → Finset (Fin 4 → ZMod m)}
    (hsub : ∀ i ∈ s, B i ⊆ Y) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j))
    (hin : ∀ i ∈ s, K i ⊆ shrink 1 (B i))
    (hbox : ∀ i ∈ s, IsConn (B i \ K i)) : IsConn (Y \ s.biUnion K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    have h (j) (hj : j ∈ s) : j ∈ insert i s := mem_insert_of_mem hj
    have hc := ih (fun j hj ↦ hsub _ (h j hj))
      (fun j hj k hk ↦ hd _ (h j hj) _ (h k hk)) (fun j hj ↦ hin _ (h j hj))
      (fun j hj ↦ hbox _ (h j hj))
    have hi' := mem_insert_self i s
    rw [biUnion_insert, union_comm, ← sdiff_sdiff]
    refine hc.remove_inner (hin i hi') ?_ (hbox i hi')
    intro x hxi
    refine mem_sdiff.2 ⟨hsub _ hi' hxi, fun hbad ↦ ?_⟩
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 hbad
    exact disjoint_left.1 (hd _ hi' _ (h j hj) (fun e ↦ hi (e ▸ hj))) hxi
      (shrink_subset 1 _ (hin j (h j hj) hxj))

end CoreLean.WilsonLoop.Cubes
