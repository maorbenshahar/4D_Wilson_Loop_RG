module

public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance

/-!
# Neighbourhoods of unions of cubes

The sites within `k s` of a union of cubes of side `s` form a union of cubes, and the shortest paths
from a site to the centre of its cube stay in the cube.  So a bound which holds at the centres of
the cubes near a union of cubes and which is carried along shortest paths holds at all sites of the
neighbourhood, without a loss of a layer of cubes at its outer end (Core, the proof of
`prop:third-pair`(iii), "The transformation between the two gauges").

## Main statements

* `dinf_le_of_between`: the `ℓ^∞`-distance along a shortest path.
* `CubeGrid.cubeOf_eq_of_between_centre`: a shortest path to the centre stays in the cube.
* `CubeGrid.IsUnion.siteNbhd`: the neighbourhood is a union of cubes.

## References

* Core, `def:grids`, `prop:third-pair`(iii).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

/-- **The points of a shortest path from `x` to `z` are not farther from `z` than `x`** in the
`ℓ^∞`-distance. -/
theorem dinf_le_of_between {n : ℕ} [NeZero n] {x p z : Site n}
    (h : d1 x p + d1 p z = d1 x z) : dinf p z ≤ dinf x z :=
  Finset.sup_le fun μ _ ↦ (Nat.le.intro ((Nat.add_comm _ _).trans
    (Transports.coord_between h μ))).trans (cd_le_dinf x z μ)

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n}

/-- A site within `(s - 1) / 2` of the centre of a cube of side `s` lies in the cube. -/
theorem cubeOf_eq_of_dinf_centre_le {x : Site n} {c : g.Idx}
    (h : dinf x (g.centre c) ≤ (g.side - 1) / 2) : g.cubeOf x = c := by
  have h₁ := near_cubeOf_iff_dinf_centre_le (g := g) (x := x) (c := c) (r := 0)
  have h₂ := Cubes.near_iff.1 (h₁.2 (by simpa using h))
  exact dinf_eq_zero.1 (Nat.le_zero.1 (dinf_le_iff.2 h₂))

/-- **A shortest path from a site to the centre of its cube stays in the cube.** -/
theorem cubeOf_eq_of_between_centre {x p : Site n}
    (h : d1 x p + d1 p (g.centre (g.cubeOf x)) = d1 x (g.centre (g.cubeOf x))) :
    g.cubeOf p = g.cubeOf x :=
  cubeOf_eq_of_dinf_centre_le ((dinf_le_of_between h).trans (g.dinf_centre_cubeOf_le x))

/-- **The sites within `k s` of a union of cubes of side `s` form a union of cubes.** -/
theorem IsUnion.siteNbhd {X : Finset (Site n)} (hX : g.IsUnion X) (k : ℕ) :
    g.IsUnion (siteNbhd X (g.side * k)) := fun x hx z hz ↦ by
  obtain ⟨w, hw, hwx⟩ := mem_siteNbhd.1 hx
  have hz := mem_sites.1 hz
  set c := g.cubeOf x
  set c₀ := g.cubeOf w
  have hc : dinf (g.centre c) (g.centre c₀) ≤ g.side * k := by
    have h₁ : dinf x (g.centre c) ≤ _ := g.dinf_centre_cubeOf_le x
    have h₂ : dinf w (g.centre c₀) ≤ _ := g.dinf_centre_cubeOf_le w
    have h₃ := dinf_triangle (g.centre c) x (g.centre c₀)
    have h₄ := dinf_triangle x w (g.centre c₀)
    rw [dinf_comm (g.centre c) x] at h₃
    have hs := g.side_pos
    rw [g.dinf_centre_centre] at h₃ ⊢
    refine Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left (a := g.side) ?_))
    rw [Nat.mul_succ]
    have h₅ : dinf x w ≤ g.side * k := hwx
    omega
  have hd (a b : Site n) : dinf (z - a + b) b = dinf z a := by
    simp only [dinf, Pi.add_apply, Pi.sub_apply, add_sub_cancel_right]
  refine mem_siteNbhd.2 ⟨z - g.centre c + g.centre c₀, hX w hw (mem_sites.2
    (cubeOf_eq_of_dinf_centre_le ?_)), ?_⟩
  · rw [hd, ← hz]
    exact g.dinf_centre_cubeOf_le z
  · refine le_of_eq_of_le ?_ hc
    simp only [dinf, Pi.add_apply, Pi.sub_apply]
    congr 1
    ext μ
    congr 1
    abel

end CubeGrid

end CoreLean.WilsonLoop

end
