import CoreLean.AverageAlgebra
import CoreLean.AverageCanonical
import CoreLean.WilsonLoop.Core.AverageLatticeSymm
import CoreLean.WilsonLoop.Core.CurrentLatticeSymm
import CoreLean.WilsonLoop.Core.GridSymmetry
import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm

/-!
# Axiom guards: the symmetries of the lattice in the Core

`#guard_msgs` checks of `#print axioms` for the symmetries of the lattices of the Core: the lifts
of the symmetries of the lattices of the cubes of nested grids to the fine lattice
(`Core/GridSymmetry.lean`, Core `def:grids`, `def:grid-maps`(iii)), the symmetry of the average,
`lem:average`(iv), with `lem:average`(i) for the ball of `def:average`
(`Core/AverageLatticeSymm.lean`), the covariance of the current and of the plaquettes
(`Core/CurrentLatticeSymm.lean`, `def:current`, `def:grid-maps`(iii)), and the symmetry of the
problem and of the minimal configuration of the torus sequence (`Core/MinimiserLatticeSymm.lean`,
the proof of `prop:polarisation`(ii), `thm:minimiser`(ii)).  The guards are grouped by the module
which declares the result; each fails the build if the list of axioms of the declaration changes.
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

/-! ### `Core.CurrentLatticeSymm` -/

/--
info: 'CoreLean.orientedCurrent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.orientedCurrent

/--
info: 'CoreLean.piProj_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.piProj_neg

/--
info: 'CoreLean.current_eq_orientedCurrent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.current_eq_orientedCurrent

/--
info: 'CoreLean.orientedCurrent_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.orientedCurrent_rev

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.orientedCurrent_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.orientedCurrent_pullback

/--
info: 'CoreLean.WilsonLoop.norm_orientedCurrent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_orientedCurrent

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.norm_current_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.norm_current_pullback

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.plaqDev_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.plaqDev_pullback

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.plaqDev_pullback_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.plaqDev_pullback_le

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

/-! ### `Core.MinimiserLatticeSymm` -/

/--
info: 'CoreLean.WilsonLoop.SupportField.extend_restrict_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.extend_restrict_univ

/--
info: 'CoreLean.WilsonLoop.SupportField.restrict_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.restrict_gauge

/--
info: 'CoreLean.WilsonLoop.SupportField.action_restrict_univ_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.action_restrict_univ_pullback

/--
info: 'CoreLean.WilsonLoop.DomainSeq.mem_torus_layerBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.mem_torus_layerBonds

/--
info: 'CoreLean.WilsonLoop.DomainSeq.mem_torus_layerPlaquettes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.mem_torus_layerPlaquettes

/--
info: 'CoreLean.WilsonLoop.DomainSeq.torus_mem_fieldsWithData_univ_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.torus_mem_fieldsWithData_univ_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.torus_isRegularData_univ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.torus_isRegularData_univ_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.torus_isRegularData_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.torus_isRegularData_pullback

/--
info: 'CoreLean.WilsonLoop.DomainSeq.restrict_univ_pullback_mem_torus_regularFields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.restrict_univ_pullback_mem_torus_regularFields

/--
info: 'CoreLean.WilsonLoop.DomainSeq.restrict_univ_pullback_mem_torus_constraintSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.restrict_univ_pullback_mem_torus_constraintSet

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isMinimal_restrict_univ_pullback_torus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isMinimal_restrict_univ_pullback_torus

/--
info: 'CoreLean.WilsonLoop.DomainSeq.torus_stepBackgroundField_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.torus_stepBackgroundField_pullback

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
