import CoreLean.WilsonLoop.Core.CubeProblem
import CoreLean.WilsonLoop.Core.Filling
import CoreLean.WilsonLoop.Core.SiteSets
import CoreLean.WilsonLoop.Core.StepCascade
import CoreLean.WilsonLoop.Core.StepRegions

/-!
# Axiom guards: CoreStepCascade

The guards of the regions of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-regions`(vi), `lem:region-cascade`): the bonds `𝖻^∂(Λ')`, the stages and the final
value `Λ_{n+1}` of the cascade for a region `Ω_{n+1}` (`Core/StepRegions.lean`), the cascades with
equal stages (`Core/Filling.lean`), the neighbourhood `□'^{∼2}` of a cube (`Core/CubeProblem.lean`,
`Core/SiteSets.lean`), and the dependence of `Λ_{n+1}` on the fluctuation field
(`Core/StepCascade.lean`), with the sets `□'^{∼l}` of the cubes in `Ω^{∼-1}_{n+1}`
(`lem:old-tests`(iii)).  The guards are grouped by the module which declares the result; each
fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.CubeProblem` -/

/--
info: 'CoreLean.WilsonLoop.cubeSupport_subset_unionSites_enlarge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeSupport_subset_unionSites_enlarge

/--
info: 'CoreLean.WilsonLoop.CubeSystem.plaqValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.plaqValue

/--
info: 'CoreLean.WilsonLoop.CubeSystem.plaqTestValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.plaqTestValue

/--
info: 'CoreLean.WilsonLoop.CubeSystem.continuous_plaqValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.continuous_plaqValue

/--
info: 'CoreLean.WilsonLoop.CubeSystem.continuous_plaqTestValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.continuous_plaqTestValue

/--
info: 'CoreLean.WilsonLoop.CubeSystem.plaqValue_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.plaqValue_gauge

/--
info: 'CoreLean.WilsonLoop.CubeSystem.plaqTestValue_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.plaqTestValue_gauge

/-! ### `Core.Filling` -/

/--
info: 'CoreLean.WilsonLoop.Cubes.cascade_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.cascade_congr

/--
info: 'CoreLean.WilsonLoop.Cubes.cascadeLimit_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.cascadeLimit_congr

/-! ### `Core.SiteSets` -/

/--
info: 'CoreLean.WilsonLoop.CubeGrid.near_cubeOf_iff_dinf_centre_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.near_cubeOf_iff_dinf_centre_le

/-! ### `Core.StepCascade` -/

/--
info: 'CoreLean.WilsonLoop.failingBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.failingBonds

/--
info: 'CoreLean.WilsonLoop.mem_failingBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_failingBonds

/--
info: 'CoreLean.WilsonLoop.exists_failingBonds_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_failingBonds_eq

/--
info: 'CoreLean.WilsonLoop.measurable_failingBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_failingBonds

/--
info: 'CoreLean.WilsonLoop.blockIdx_cast_apply' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockIdx_cast_apply

/--
info: 'CoreLean.WilsonLoop.Scales.parent_centralBondAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.parent_centralBondAt

/--
info: 'CoreLean.WilsonLoop.Scales.parent_centralBondAt_add_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.parent_centralBondAt_add_unit

/--
info: 'CoreLean.WilsonLoop.Scales.mem_bondsMeeting_of_centralBondAt_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_bondsMeeting_of_centralBondAt_mem

/--
info: 'CoreLean.WilsonLoop.CubeSystem.fluctTestBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.fluctTestBonds

/--
info: 'CoreLean.WilsonLoop.CubeSystem.cubeSupport_two_subset_unionSites' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.cubeSupport_two_subset_unionSites

/--
info: 'CoreLean.WilsonLoop.CubeSystem.fluctTestBonds_subset_stepStarBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.fluctTestBonds_subset_stepStarBonds

/--
info: 'CoreLean.WilsonLoop.CubeSystem.bondsAtBoundary_subset_fluctTestBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.bondsAtBoundary_subset_fluctTestBonds

/--
info: 'CoreLean.WilsonLoop.CubeSystem.lt_of_mem_bondsAtBoundary_cascadeRegion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.lt_of_mem_bondsAtBoundary_cascadeRegion

/--
info: 'CoreLean.WilsonLoop.CubeSystem.cascade_subset_shrink_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.cascade_subset_shrink_two

/--
info: 'CoreLean.WilsonLoop.CubeSystem.cascadeRegion_eq_of_forall_notMem_bondsWithin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.cascadeRegion_eq_of_forall_notMem_bondsWithin

/--
info: 'CoreLean.WilsonLoop.CubeSystem.cascadeRegion_eq_iff_of_forall_notMem_bondsWithin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.cascadeRegion_eq_iff_of_forall_notMem_bondsWithin

/--
info: 'CoreLean.WilsonLoop.CubeSystem.cascadeRegion_failingBonds_eq_iff_of_eqOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.cascadeRegion_failingBonds_eq_iff_of_eqOn

/--
info: 'CoreLean.WilsonLoop.CubeSystem.measurableSet_cascadeRegion_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.measurableSet_cascadeRegion_eq

/--
info: 'CoreLean.WilsonLoop.CubeSystem.cascadeRegion_eq_of_forall_fluctTestBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.cascadeRegion_eq_of_forall_fluctTestBonds

/--
info: 'CoreLean.WilsonLoop.CubeSystem.cascadeRegion_failingBonds_eq_of_forall_fluctTestBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.cascadeRegion_failingBonds_eq_of_forall_fluctTestBonds

/--
info: 'CoreLean.WilsonLoop.CubeSystem.dinf_le_of_mem_cascadeStart_sdiff_cascadeRegion' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.dinf_le_of_mem_cascadeStart_sdiff_cascadeRegion

/--
info: 'CoreLean.WilsonLoop.CubeSystem.cubeSupport_subset_unionSites' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.cubeSupport_subset_unionSites

/--
info: 'CoreLean.WilsonLoop.CubeSystem.cubeSupport_four_subset_unionSites' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.cubeSupport_four_subset_unionSites

/--
info: 'CoreLean.WilsonLoop.CubeSystem.deviationBonds_subset_fluctTestBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.deviationBonds_subset_fluctTestBonds

/-! ### `Core.StepRegions` -/

/--
info: 'CoreLean.WilsonLoop.Scales.endCubes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.endCubes

/--
info: 'CoreLean.WilsonLoop.Scales.mem_endCubes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_endCubes

/--
info: 'CoreLean.WilsonLoop.Scales.endCubes_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.endCubes_mono

/--
info: 'CoreLean.WilsonLoop.CubeSystem.cascadeStart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.cascadeStart

/--
info: 'CoreLean.WilsonLoop.CubeSystem.bondsAtBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.bondsAtBoundary

/--
info: 'CoreLean.WilsonLoop.CubeSystem.badOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.badOf

/--
info: 'CoreLean.WilsonLoop.CubeSystem.cascadeRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.cascadeRegion

/--
info: 'CoreLean.WilsonLoop.CubeSystem.cascadeStart_subset_shrink_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.cascadeStart_subset_shrink_two

/--
info: 'CoreLean.WilsonLoop.CubeSystem.disjoint_cascadeStart_enlarge_meet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.disjoint_cascadeStart_enlarge_meet

/--
info: 'CoreLean.WilsonLoop.CubeSystem.mem_bondsAtBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.mem_bondsAtBoundary

/--
info: 'CoreLean.WilsonLoop.CubeSystem.bondsAtBoundary_subset_stepStarBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.bondsAtBoundary_subset_stepStarBonds

/--
info: 'CoreLean.WilsonLoop.CubeSystem.badOf_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.badOf_congr

/--
info: 'CoreLean.WilsonLoop.CubeSystem.notMem_of_mem_bondsAtBoundary_cascadeRegion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.notMem_of_mem_bondsAtBoundary_cascadeRegion

/--
info: 'CoreLean.WilsonLoop.Label.gaugePointsOff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.gaugePointsOff

/--
info: 'CoreLean.WilsonLoop.Label.StepChoice.bad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.StepChoice.bad

/--
info: 'CoreLean.WilsonLoop.Label.StepChoice.newΛ_eq_cascadeLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.StepChoice.newΛ_eq_cascadeLimit
