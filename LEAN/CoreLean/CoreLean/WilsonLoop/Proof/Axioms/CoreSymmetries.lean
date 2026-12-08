import CoreLean.AverageAlgebra
import CoreLean.AverageCanonical
import CoreLean.WilsonLoop.Core.AverageLatticeSymm
import CoreLean.WilsonLoop.Core.GridSymmetry

/-!
# Axiom guards: the symmetries of the lattice in the Core

`#guard_msgs` checks of `#print axioms` for the symmetries of the lattices of the Core: the lifts
of the symmetries of the lattices of the cubes of nested grids to the fine lattice
(`Core/GridSymmetry.lean`, Core `def:grids`, `def:grid-maps`(iii)), and the symmetry of the average,
`lem:average`(iv), with `lem:average`(i) for the ball of `def:average`
(`Core/AverageLatticeSymm.lean`).  The guards are grouped by the module which declares the result;
each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.AverageLatticeSymm` -/

/--
info: 'CoreLean.AverageHolo.avgZ_inBall_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.AverageHolo.avgZ_inBall_neg

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.bond_permute' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.bond_permute

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.bond_reflection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.bond_reflection

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.act_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.act_translation

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.act_permute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.act_permute

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.act_reflection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.act_reflection

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.scalePow' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.scalePow

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.scalePow_shift' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.scalePow_shift

/--
info: 'CoreLean.WilsonLoop.GField.toConfig_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.toConfig_pullback

/--
info: 'CoreLean.WilsonLoop.blockAverage_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockAverage_pullback

/--
info: 'CoreLean.WilsonLoop.averagePow_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.averagePow_pullback

/--
info: 'CoreLean.WilsonLoop.Scales.cast_liftSymm_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.cast_liftSymm_cells

/--
info: 'CoreLean.WilsonLoop.fieldAverage_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fieldAverage_pullback

/--
info: 'CoreLean.WilsonLoop.fieldAverage_pullback_refineSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fieldAverage_pullback_refineSymm

/-! ### `Core.GridSymmetry` -/

/--
info: 'CoreLean.WilsonLoop.CubeGrid.liftSymm_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.liftSymm_one

/--
info: 'CoreLean.WilsonLoop.CubeGrid.liftSymm_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.liftSymm_mul

/--
info: 'CoreLean.WilsonLoop.CubeGrid.liftSymmHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.liftSymmHom

/--
info: 'CoreLean.WilsonLoop.CubeGrid.liftSymm_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.liftSymm_inv

/--
info: 'CoreLean.WilsonLoop.CubeGrid.liftSymm_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.liftSymm_injective

/--
info: 'CoreLean.WilsonLoop.CubeGrid.centre_cubeOf_centre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.centre_cubeOf_centre

/--
info: 'CoreLean.WilsonLoop.CubeGrid.refineSymm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.refineSymm

/--
info: 'CoreLean.WilsonLoop.CubeGrid.liftSymm_refineSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.liftSymm_refineSymm

/--
info: 'CoreLean.WilsonLoop.CubeGrid.refineSymm_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.refineSymm_mul

/--
info: 'CoreLean.WilsonLoop.CubeGrid.refineSymm_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.refineSymm_inv

/--
info: 'CoreLean.WilsonLoop.CubeGrid.refineSymm_refineSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.refineSymm_refineSymm

/--
info: 'CoreLean.WilsonLoop.CubeGrid.parent_refineSymm_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.parent_refineSymm_site

/-! ### `CoreLean.AverageAlgebra` -/

/--
info: 'CoreLean.Average.avg_reverse_of_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Average.avg_reverse_of_loop

/--
info: 'CoreLean.Average.LogInput.conj_inv_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Average.LogInput.conj_inv_iff

/--
info: 'CoreLean.Average.LogInput.log_conj_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Average.LogInput.log_conj_inv

/-! ### `CoreLean.AverageCanonical` -/

/--
info: 'CoreLean.AverageHolo.avgZ_neg_of_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.AverageHolo.avgZ_neg_of_loop
