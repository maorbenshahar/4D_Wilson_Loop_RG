import CoreLean.WilsonLoop.Core.AxialTree
import CoreLean.WilsonLoop.Core.BoxBackground
import CoreLean.WilsonLoop.Core.FreeData
import CoreLean.WilsonLoop.Lattice.GaugeTransform

/-!
# Axiom guards: CoreOperationBox

The box of the operation `𝐑` on small regions of large fields (Core, `sec:free-data`,
`sec:box`): the tree of `lem:axial-poincare` of a box and `lem:box-gauges`(i)
(`Core/AxialTree.lean`), the minimiser with free data `U_{n,Z}`, the small extensions of an outer
field into a box, their critical points and `prop:free-data` (`Core/FreeData.lean`), and the
background of the box `V^r_Λ`, `U^r_0`, the test `f_{n,Λ}`, the graph of the box problem,
`prop:box-general` and `prop:box-background` (`Core/BoxBackground.lean`).  The guards are
grouped by the module which declares the result; each fails the build if the list of axioms of
the declaration changes.  The guards which record `sorryAx` are those of the sorried statements
`free_data`, `CubeTestParams.isFreeMinimiserContinuous`, `existsUnique_smul_eq_one_on_gaugeTree`,
`box_general` and `box_background`.  The guard of
`GaugeTransform.mem_trivialOff_iff_mulSupport_subset` is here because the `Lattice` guard file is
full.
-/

/-! ### `Core.AxialTree` -/

/--
info: 'CoreLean.WilsonLoop.axialTree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.axialTree

/--
info: 'CoreLean.WilsonLoop.axialRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.axialRoot

/--
info: 'CoreLean.WilsonLoop.mem_axialTree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_axialTree

/--
info: 'CoreLean.WilsonLoop.mem_axialRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_axialRoot

/--
info: 'CoreLean.WilsonLoop.axialTree_subset_bondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.axialTree_subset_bondsIn

/--
info: 'CoreLean.WilsonLoop.pt_mem_box_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.pt_mem_box_iff

/--
info: 'CoreLean.WilsonLoop.exists_pt_eq_of_mem_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_pt_eq_of_mem_box

/--
info: 'CoreLean.WilsonLoop.pt_sub_unit_mem_box_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.pt_sub_unit_mem_box_iff

/--
info: 'CoreLean.WilsonLoop.isTree_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isTree_iff

/--
info: 'CoreLean.WilsonLoop.pt_add_unit_mem_box_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.pt_add_unit_mem_box_iff

/--
info: 'CoreLean.WilsonLoop.mem_axialTree_box_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_axialTree_box_iff

/--
info: 'CoreLean.WilsonLoop.GField.hs_sub_one_le_of_eq_one_on_axialTree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.hs_sub_one_le_of_eq_one_on_axialTree

/--
info: 'CoreLean.WilsonLoop.GField.norm_sub_one_le_of_eq_one_on_axialTree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.norm_sub_one_le_of_eq_one_on_axialTree

/-! ### `Core.BoxBackground` -/

/--
info: 'CoreLean.WilsonLoop.gaugeTree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.gaugeTree

/--
info: 'CoreLean.WilsonLoop.mem_gaugeTree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_gaugeTree

/--
info: 'CoreLean.WilsonLoop.existsUnique_smul_eq_one_on_gaugeTree' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.existsUnique_smul_eq_one_on_gaugeTree

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.HasBoxBackground' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.HasBoxBackground

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.boxBackground' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.boxBackground

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.boxMinimiser' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.boxMinimiser

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.boxBackground_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.boxBackground_spec

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.boxBackground_of_not_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.boxBackground_of_not_exists

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.boxBackground_mem_extensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.boxBackground_mem_extensions

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.boxTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.boxTest

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.boxTestFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.boxTestFactor

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.boxTest_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.boxTest_le

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.boxTest_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.boxTest_eq_top

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.boxTestFactor_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.boxTestFactor_mem_Icc

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.exists_isFreeDefined_of_boxTestFactor_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.exists_isFreeDefined_of_boxTestFactor_ne_zero

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.boxTest_eq_fiberInf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.boxTest_eq_fiberInf

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.lowerSemicontinuous_boxTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.lowerSemicontinuous_boxTest

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.measurable_boxTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.measurable_boxTest

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.measurable_boxTestFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.measurable_boxTestFactor

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.boxGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.boxGraph

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.isClosed_boxGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.isClosed_boxGraph

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.boxObservable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.boxObservable

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.measurable_boxObservable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.measurable_boxObservable

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.BoxBackgroundProperty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.BoxBackgroundProperty

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.IsBoxGeneralConstants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.IsBoxGeneralConstants

/--
info: 'CoreLean.WilsonLoop.box_general' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.box_general

/--
info: 'CoreLean.WilsonLoop.box_background' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.box_background

/-! ### `Core.FreeData` -/

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.freeSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.freeSeq

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.IsFreeDefined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.IsFreeDefined

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.freeMinimiser' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.freeMinimiser

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.freeAction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.freeAction

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.freeMinimiser_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.freeMinimiser_spec

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.freeMinimiser_of_not_isFreeDefined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.freeMinimiser_of_not_isFreeDefined

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.measurable_freeMinimiser' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.measurable_freeMinimiser

/--
info: 'CoreLean.WilsonLoop.Scales.entryBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.entryBonds

/--
info: 'CoreLean.WilsonLoop.Scales.outerBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.outerBonds

/--
info: 'CoreLean.WilsonLoop.Scales.mem_entryBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_entryBonds

/--
info: 'CoreLean.WilsonLoop.Scales.entryBonds_subset_bondsMeeting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.entryBonds_subset_bondsMeeting

/--
info: 'CoreLean.WilsonLoop.Scales.mem_outerBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_outerBonds

/--
info: 'CoreLean.WilsonLoop.Scales.disjoint_outerBonds_bondsMeeting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.disjoint_outerBonds_bondsMeeting

/--
info: 'CoreLean.WilsonLoop.Scales.notMem_pointsIn_of_notMem_bondsMeeting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.notMem_pointsIn_of_notMem_bondsMeeting

/--
info: 'CoreLean.WilsonLoop.Scales.PlaqSmallOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.PlaqSmallOn

/--
info: 'CoreLean.WilsonLoop.Scales.isClosed_setOf_plaqSmallOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.isClosed_setOf_plaqSmallOn

/--
info: 'CoreLean.WilsonLoop.Scales.PlaqSmallOn.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.PlaqSmallOn.mono

/--
info: 'CoreLean.WilsonLoop.Scales.plaqSmallOn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.plaqSmallOn_iff

/--
info: 'CoreLean.WilsonLoop.Scales.boxGauges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.boxGauges

/--
info: 'CoreLean.WilsonLoop.Scales.boxOrbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.boxOrbit

/--
info: 'CoreLean.WilsonLoop.Scales.mem_boxGauges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_boxGauges

/--
info: 'CoreLean.WilsonLoop.Scales.boxGauges_smul_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.boxGauges_smul_of_notMem

/--
info: 'CoreLean.WilsonLoop.Scales.smul_mem_extensions_of_mem_boxGauges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.smul_mem_extensions_of_mem_boxGauges

/--
info: 'CoreLean.WilsonLoop.Scales.mem_boxOrbit_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_boxOrbit_iff

/--
info: 'CoreLean.WilsonLoop.Scales.smallExtensions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.smallExtensions

/--
info: 'CoreLean.WilsonLoop.Scales.mem_smallExtensions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_smallExtensions

/--
info: 'CoreLean.WilsonLoop.Scales.isClosed_smallExtensions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.isClosed_smallExtensions

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.freeCriticalSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.freeCriticalSet

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.freeMinSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.freeMinSet

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.HasFreeCriticalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.HasFreeCriticalOrbit

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.freeCriticalSet_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.freeCriticalSet_subset

/--
info: 'CoreLean.WilsonLoop.CubeSystem.IsFreeDataRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.IsFreeDataRegion

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.FreeDataProperty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.FreeDataProperty

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.IsFreeDataConstants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.IsFreeDataConstants

/--
info: 'CoreLean.WilsonLoop.free_data' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.free_data

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.IsFreeMinimiserContinuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.IsFreeMinimiserContinuous

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.isFreeMinimiserContinuous' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.isFreeMinimiserContinuous

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.IsFreeMinimiserContinuous.continuousOn_plaqValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.IsFreeMinimiserContinuous.continuousOn_plaqValue

/-! ### `Lattice.GaugeTransform` -/

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.mem_trivialOff_iff_mulSupport_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.mem_trivialOff_iff_mulSupport_subset
