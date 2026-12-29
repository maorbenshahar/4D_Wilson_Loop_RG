module

public import CoreLean.WilsonLoop.Core.CollectedTerms
public import CoreLean.WilsonLoop.Core.ComponentInputsTail
public import CoreLean.WilsonLoop.Core.FreeDataRegion
public import CoreLean.WilsonLoop.Core.SmallOldExample

/-!
# Geometry of the outer cubes of the action

Core `lem:piece-domain`, `def:left-behind` (K4). Each coordinate line in a
box is a chain. Four such lines give the component bound in `PieceGeometry`.
The outer action has no extra part, and its source gap follows by taking
parents on the grid of the treated components.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

namespace Cubes

variable {m : ℕ} [NeZero m] {c a b : Fin 4 → ZMod m} {l : Fin 4 → ℕ}

/-- A coordinate line across a box is a chain in the box (Core `lem:piece-domain`(i)). -/
private theorem chainIn_line (ha : a ∈ box c l) (hb : b ∈ box c l) (i : Fin 4)
    (he : ∀ j, j ≠ i → a j = b j) :
    (wallGraph (ZMod m)).ChainIn (box c l) (l i) a b := by
  let L := box (Function.update a i (c i)) (Function.update (fun _ ↦ 1) i (l i))
  have hL (x) : x ∈ L ↔ x i ∈ arc (c i) (l i) ∧ ∀ j, j ≠ i → x j = a j := by
    unfold L
    rw [mem_box]
    constructor
    · intro hx
      refine ⟨by simpa only [Function.update_self] using hx i, fun j hj ↦ ?_⟩
      have h := hx j
      rw [Function.update_of_ne hj, Function.update_of_ne hj, mem_arc] at h
      exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (Nat.lt_one_iff.mp h))
    · rintro ⟨hi, hx⟩ j
      by_cases h : j = i
      · subst j
        simpa only [Function.update_self] using hi
      simp [Function.update_of_ne h, hx j h]
  have haL := (hL a).2 ⟨mem_box.1 ha i, fun _ _ ↦ rfl⟩
  refine ⟨L, ⟨(isBox_box _ _).isConn ⟨a, haL⟩, ?_, ?_⟩, haL,
    (hL b).2 ⟨mem_box.1 hb i, fun j hj ↦ (he j hj).symm⟩⟩
  · refine le_trans (card_le_card_of_injOn (fun x ↦ x i)
      (fun x hx ↦ ((hL x).1 hx).1) ?_) ((card_arc _ _).trans_le (min_le_left _ _))
    intro x hx y hy heq
    funext j
    by_cases h : j = i
    · exact h.symm ▸ heq
    exact (((hL x).1 hx).2 j h).trans (((hL y).1 hy).2 j h).symm
  intro x hx
  apply mem_box.2
  intro j
  by_cases h : j = i
  · subst j
    exact ((hL x).1 hx).1
  rw [((hL x).1 hx).2 j h]
  exact mem_box.1 ha j

/-- Two cubes in a box of at most `w` cubes per side are joined inside the box
by at most `4w + 1` cubes, including the endpoints (Core `lem:piece-domain`(i)). -/
theorem chainIn_box {w : ℕ} (hl : ∀ i, l i ≤ w) (ha : a ∈ box c l) (hb : b ∈ box c l) :
    (wallGraph (ZMod m)).ChainIn (box c l) (4 * w + 1) a b := by
  let x (s : Finset (Fin 4)) := fun i ↦ if i ∈ s then b i else a i
  have hx (s) : x s ∈ box c l := mem_box.2 fun i ↦ by
    unfold x
    split
    exacts [mem_box.1 hb i, mem_box.1 ha i]
  have h (s : Finset (Fin 4)) :
      (wallGraph (ZMod m)).ChainIn (box c l) (#s * w + 1) a (x s) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨{a}, ⟨isConn_singleton _, by simp, singleton_subset_iff.2 ha⟩,
        mem_singleton_self _, by simp [x]⟩
    | @insert i s hi ih =>
      have hline := chainIn_line (hx s) (hx (insert i s)) i (fun j hj ↦ by simp [x, hj])
      apply (ih.trans hline).mono Subset.rfl
      rw [card_insert_of_notMem hi, Nat.add_mul, one_mul]
      have := hl i
      omega
  simpa [x] using h univ

end Cubes

namespace Label

open Cubes CubeGrid

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}

private theorem side_ratio (hn : n ≤ C.k) : (C.r n hn).side / (C.pi n hn).side = C.R n := by
  have h := (C.pi n hn).side_pos
  rw [show (C.r n hn).side = C.R n * (C.pi n hn).side by rw [C.r_side, C.pi_side]; ring]
  exact Nat.mul_div_cancel _ h

/-- The component chain of Core `lem:piece-domain`(i), in cubes of `π_n`. -/
theorem IsSmallOld.chainIn_enlargeIter_three (hX : ℓ.IsSmallOld P X)
    {a b} (ha : a ∈ enlargeIter 3 X) (hb : b ∈ enlargeIter 3 X) :
    (wallGraph (ZMod (C.pi n ℓ.ord_le).num)).ChainIn (enlargeIter 3 X) (400 * C.R n + 27) a b := by
  obtain ⟨_, c, l, hl, he⟩ := hX.isRelicBox
  have hd := C.pi_side_dvd_r ℓ.ord_le
  obtain ⟨z, hz⟩ := exists_refine_box_eq hd c l
  rw [← unionSites_refine hd, unionSites_inj, hz, side_ratio] at he
  have hp : 0 < C.R n := by rw [← side_ratio ℓ.ord_le]; exact (odd_div_side hd).pos
  have hpos (i) : 1 ≤ C.R n * l i := Nat.mul_pos hp (hl i).1
  rw [he, enlargeIter_box hpos] at ha hb ⊢
  apply (chainIn_box (w := 100 * C.R n + 6) _ ha hb).mono Subset.rfl (by omega)
  intro i
  rw [Nat.mul_comm]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hl i).2) _

/-- The geometry in Core `lem:piece-domain` for any connected term with no extra
part, in particular the enlarged singleton in `def:left-behind` (K4). -/
theorem AreSmallOld.pieceGeometry_empty (h𝒳 : ℓ.AreSmallOld P 𝒳) (hR : 4 < C.R n)
    {D : Finset (C.pi n ℓ.ord_le).Idx} (hD : IsConn D) :
    PieceGeometry (fun Z : 𝒳 ↦ Z.1)
      (fun Z : 𝒳 ↦ (C.pi n ℓ.ord_le).meeting (ℓ.componentInterior Z.1)) D ∅ (C.R n) where
  isConn_term := hD
  isConn_component Z := isConn_of_mem_largeComponents (h𝒳 _ Z.2).mem_largeComponents
  separated := by
    intro Z W hne c hc d hd hcd
    have h := h𝒳.disjoint_bodyCubes_enlargeIter Z.2 W.2 (fun h ↦ hne (Subtype.ext h.symm))
      (Nat.zero_le 3) le_rfl
    have hd' : d ∈ enlargeIter 6 Z.1 := by
      obtain ⟨x, hx, hxc⟩ := mem_enlargeIter.1 hc
      exact mem_enlargeIter.2 ⟨x, hx, hxc.trans hcd⟩
    exact disjoint_left.1 h (mem_meeting_iff_exists_cubeOf_eq.2 ⟨_,
      (h𝒳 _ Z.2).centre_mem_componentNbhd (l := 2) (by omega) hd', cubeOf_centre _⟩) hd
  chain_component Z _ ha _ hb := (h𝒳 _ Z.2).chainIn_enlargeIter_three ha hb
  chain_extra := by simp
  chain_extra_of_near := by simp
  gap := by
    intro Z c hc d hd hcd
    obtain ⟨x, hx, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 hc
    have hp := CubeGrid.Near.parent_of_le (C.pi_side_dvd_r ℓ.ord_le) (r' := 1)
      (by rw [side_ratio, mul_one]) hcd
    rw [parent_cubeOf (C.pi_side_dvd_r ℓ.ord_le),
      ← cubeOf_centre_eq_parent (C.pi_side_dvd_r ℓ.ord_le) d] at hp
    have hm := mem_componentInterior.1 hx _ hp (mem_sites_cubeOf _)
    apply hd
    apply subset_enlargeIter
    simpa only [mem_unionSites, cubeOf_centre] using hm

end Label
end CoreLean.WilsonLoop
