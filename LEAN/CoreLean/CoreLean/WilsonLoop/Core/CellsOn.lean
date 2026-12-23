import CoreLean.WilsonLoop.Core.StraightAverages

/-!
# Cell grids on intermediate lattices

## Main statements

* `Scales.spacing_eq_pow_mul` gives the spacing of `T^{(j)}` in fine units.
* `Scales.cubeOf_cellsOn` and `Scales.pointsIn_unionSites_cells` identify the blocks of
  order `j - i` with the intersections of the cells of `T^{(j)}` with `T^{(i)}`.

## Implementation notes

`Scales.cellsOn` has side `L^(j-i)` in units of `a_i`. Its cube index is the parent in the
grid of side `L^j` of the cell of side `L^i`, both measured in fine units.

## References

* Core, `def:lattices`(iii)–(iv), `eq:spacings`, `eq:block`.
-/

namespace CoreLean.WilsonLoop

variable {S : Scales}

/-- `a_j = L^j a₀` in the units of `eq:spacings`. -/
theorem Scales.spacing_eq_pow_mul (j : ℕ) : S.spacing j = (S.L : ℝ) ^ j * S.spacing 0 := by
  rw [← div_eq_iff (S.spacing_pos 0).ne', Scales.spacing_div_spacing,
    Nat.cast_zero, sub_zero, zpow_natCast]

/-- **The block `B^{j-i}(y)` which contains a point of `T^{(i)}`**, `i ≤ j`: the cube of
`Scales.cellsOn` of a point is the cell of `T^{(j)}` of its centre on the fine lattice
(Core, `def:lattices`(iv)). -/
theorem Scales.cubeOf_cellsOn {i j : ℕ} (hij : i ≤ j) (hj : j ≤ S.k) (y : Site (S.cellNum i)) :
    (S.cellsOn hij hj).cubeOf y =
      (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre y) := by
  refine Eq.trans ?_ (CubeGrid.cubeOf_centre_eq_parent (g := S.cells i (hij.trans hj))
    (G := S.cells j hj) (Scales.grid_side_dvd _ _ hij) y).symm
  funext μ
  simp only [CubeGrid.cubeOf, CubeGrid.parent, Scales.cellsOn, CubeGrid.coarsen, CubeGrid.cast,
    Scales.cells_side, Nat.pow_div hij S.L_pos]
  rfl

/-- Reading a union of cells of `T^{(n)}` on `T^{(l)}` gives the union of the same cubes
of `cellsOn` (Core, `def:lattices`(iv)). -/
theorem Scales.pointsIn_unionSites_cells {n l : ℕ} (hl : l ≤ n) (hn : n ≤ S.k)
    (X : Finset (Site (S.cellNum n))) :
    (S.cells l (hl.trans hn)).pointsIn ((S.cells n hn).unionSites X) =
      (S.cellsOn hl hn).unionSites X := by
  ext (z : Site (S.cellNum l))
  refine CubeGrid.mem_pointsIn.trans (CubeGrid.mem_unionSites.trans ?_)
  rw [← Scales.cubeOf_cellsOn hl hn]
  exact (CubeGrid.mem_unionSites (g := S.cellsOn hl hn)).symm

end CoreLean.WilsonLoop
