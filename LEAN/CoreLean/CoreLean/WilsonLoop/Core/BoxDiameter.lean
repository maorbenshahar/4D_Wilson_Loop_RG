import CoreLean.WilsonLoop.Core.Filling
import CoreLean.WilsonLoop.Core.WallConnectedSets
import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.Basic

/-!
# The boxes of cubes are connected, and as wide as their sides

A box of cubes (`CoreLean.WilsonLoop.Cubes.box`, a product of four arcs) is connected, and two
cubes of a box with sides of at most `w` cubes differ by at most `w - 1` in every index.  So the
hull of a set of cubes, the smallest box which contains it, is within its extent of the set: this
is the step "every added point lies within `100 s` of it in the `ℓ^∞`-distance" of the proof of
`lem:region-cascade`(vi) in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), where a component
of extent at most `100` cubes is filled.  The bounds hold on every torus, also on one with fewer
than `2 w` cubes per side: they use only that the hull is one box which contains the set.

## Main statements

* `CoreLean.WilsonLoop.Cubes.near_of_mem_box`, `CoreLean.WilsonLoop.Cubes.IsSmall.near_of_mem_hull`:
  two cubes of a box, or of the hull of a small set, are near.
* `CoreLean.WilsonLoop.Cubes.isConn_box`, `CoreLean.WilsonLoop.Cubes.isConn_hull`: boxes and hulls
  are connected.
* `CoreLean.WilsonLoop.CubeGrid.dinf_lt_of_near_cubeOf`: the sites of two cubes within the index
  distance `r` are at an `ℓ^∞`-distance below `(r + 1) s`, `s` the side of the grid (the converse
  of `CubeGrid.near_cubeOf_of_dinf_le`).
* `CoreLean.WilsonLoop.CubeGrid.dinf_lt_of_mem_hull`: the sites of the hull of a set of cubes in a
  cube of side `w s` are at an `ℓ^∞`-distance below `w s`.

## References

* Core, `def:step-regions`(vi) (the filling), `lem:region-cascade`(vi).
-/

open Finset

namespace CoreLean.WilsonLoop

open Blocks

namespace Cubes

variable {m : ℕ} [NeZero m] {X : Finset (Fin 4 → ZMod m)} {c c' : Fin 4 → ZMod m} {w : ℕ}

/-! ### The width of a box -/

/-- **Two points of an arc of `l` points** differ by at most `l - 1`, in the cyclic distance. -/
theorem cd_sub_le_of_mem_arc {a v v' : ZMod m} {l : ℕ} (hv : v ∈ arc a l) (hv' : v' ∈ arc a l) :
    cd (v - v') ≤ l - 1 := by
  rw [mem_arc] at hv hv'
  have h : v - v' = (((v - a).val - (v' - a).val : ℤ) : ZMod m) := by
    push_cast [ZMod.natCast_zmod_val]
    ring
  rw [h]
  exact (cd_intCast_le _).trans (by omega)

/-- **Two cubes of a box** with sides of at most `w` cubes differ by at most `w - 1` in every
index. -/
theorem near_of_mem_box {a : Fin 4 → ZMod m} {l : Fin 4 → ℕ} (hl : ∀ μ, l μ ≤ w)
    (hc : c ∈ box a l) (hc' : c' ∈ box a l) : Near (w - 1) c c' :=
  near_iff.2 fun μ ↦ (cd_sub_le_of_mem_arc (mem_box.1 hc μ) (mem_box.1 hc' μ)).trans
    (Nat.sub_le_sub_right (hl μ) 1)

/-- **The hull is within its extent**: two cubes of the hull of a set of cubes which lies in a cube
of side `w` cubes differ by at most `w - 1` in every index. -/
theorem IsSmall.near_of_mem_hull (h : IsSmall w X) (hc : c ∈ hull X) (hc' : c' ∈ hull X) :
    Near (w - 1) c c' :=
  near_of_mem_box h hc hc'

/-! ### Boxes are connected -/

/-- **A nonempty box is connected**: a cube of the box `a + t`, `0 ≤ t_μ < l_μ`, other than its
corner `a` shares a wall with the cube of the box one step closer to the corner. -/
theorem isConn_box {a : Fin 4 → ZMod m} {l : Fin 4 → ℕ} (h : (box a l).Nonempty) :
    IsConn (box a l) := by
  obtain ⟨b, hb⟩ := h
  have ha : a ∈ box a l := mem_box.2 fun μ ↦ mem_arc.2 <| by
    rw [sub_self, ZMod.val_zero]
    exact Nat.zero_lt_of_lt (mem_arc.1 (mem_box.1 hb μ))
  refine isConn_of_descent ha (fun d ↦ ∑ μ, (d μ - a μ).val) fun d hd hda ↦ ?_
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hda
  -- the coordinates of the next cube
  have hlt : ((d - Pi.single μ 1 : Fin 4 → ZMod m) μ - a μ).val < (d μ - a μ).val := by
    rw [Pi.sub_apply, Pi.single_eq_same, sub_right_comm]
    exact ZMod.val_sub_one_lt (sub_ne_zero.2 hμ)
  have hle : ∀ ν, ((d - Pi.single μ 1 : Fin 4 → ZMod m) ν - a ν).val ≤ (d ν - a ν).val := by
    intro ν
    rcases eq_or_ne ν μ with rfl | hν
    · exact hlt.le
    · rw [Pi.sub_apply, Pi.single_eq_of_ne hν, sub_zero]
  refine ⟨d - Pi.single μ 1, mem_box.2 fun ν ↦ mem_arc.2 ?_,
    sum_lt_sum (fun ν _ ↦ hle ν) ⟨μ, mem_univ _, hlt⟩, fun h ↦ ?_, (μ, false), rfl⟩
  · exact (hle ν).trans_lt (mem_arc.1 (mem_box.1 hd ν))
  · rw [← h] at hlt
    exact hlt.false

/-- **The hull of a nonempty set of cubes is connected.** -/
theorem isConn_hull (hX : X.Nonempty) : IsConn (hull X) :=
  isConn_box (hX.mono (subset_hull X))

end Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {x y : Site n}

/-- **The sites of near cubes are close**: two sites in cubes of a grid of side `s` within the
index distance `r` are at an `ℓ^∞`-distance below `(r + 1) s`.  Conversely, sites at a distance of
at most `r` lie in cubes within the index distance `r` (`near_cubeOf_of_dinf_le`). -/
theorem dinf_lt_of_near_cubeOf {r : ℕ} (h : Cubes.Near r (g.cubeOf x) (g.cubeOf y)) :
    dinf x y < (r + 1) * g.side := by
  have h₁ := near_cubeOf_iff_dinf_centre_le.1 h
  have h₂ := mem_siteBox.1 (sites_subset_siteBox _ (mem_sites_cubeOf (g := g) y))
  have htri := dinf_triangle x (g.centre (g.cubeOf y)) y
  rw [dinf_comm (g.centre _) y] at htri
  rw [add_mul, one_mul, mul_comm r]
  obtain ⟨a, ha⟩ := g.odd_side
  generalize g.side * r = sr at h₁ ⊢
  omega

/-- **The sites of the hull of a set of cubes in a cube of side `w s`**, `s` the side of the grid,
are at an `ℓ^∞`-distance below `w s` from each other. -/
theorem dinf_lt_of_mem_hull {w : ℕ} {X : Finset g.Idx} (h : Cubes.IsSmall w X)
    (hx : g.cubeOf x ∈ Cubes.hull X) (hy : g.cubeOf y ∈ Cubes.hull X) :
    dinf x y < w * g.side := by
  have hw : 0 < w := (Nat.zero_lt_of_lt (Cubes.mem_arc.1 (Cubes.mem_box.1 hx 0))).trans_le (h 0)
  simpa [Nat.sub_add_cancel hw] using dinf_lt_of_near_cubeOf (h.near_of_mem_hull hx hy)

end CubeGrid

end CoreLean.WilsonLoop
