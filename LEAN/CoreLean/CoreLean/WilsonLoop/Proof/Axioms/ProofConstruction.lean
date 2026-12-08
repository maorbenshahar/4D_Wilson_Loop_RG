import CoreLean.WilsonLoop.Proof.Coefficients
import CoreLean.WilsonLoop.Proof.Construction
import CoreLean.WilsonLoop.Proof.ConstructionConstants
import CoreLean.WilsonLoop.Proof.CouplingFlow
import CoreLean.WilsonLoop.Proof.CouplingWindow
import CoreLean.WilsonLoop.Proof.FlowData
import CoreLean.WilsonLoop.Proof.Parameters
import CoreLean.WilsonLoop.Proof.Reduction
import CoreLean.WilsonLoop.Proof.ScaleSums
import CoreLean.WilsonLoop.Proof.StoppingIndex

/-!
# Axiom guards: the parameters, the coupling flow and the construction (`Proof/`)

`#guard_msgs` checks of `#print axioms` for the results of the files of
`CoreLean/WilsonLoop/Proof/` on the parameters, the coefficients, the coupling flow, the scale sums
and the stopping index, the construction and the reduction of the main theorem.  The guards are
grouped by the module which declares the result; each fails the build if the list of axioms of the
declaration changes.

The guards which record `sorryAx` are those of
`CoreLean.WilsonLoop.exists_flowData_stepCoefficients_of_window`, a statement which remains to be
proved, and of `CoreLean.WilsonLoop.exists_flowData_stepCoefficients` and
`CoreLean.WilsonLoop.exists_rgConstruction`, which rest on it and on the one-loop window.
-/

/-! ### `Proof.Coefficients` -/

/--
info: 'CoreLean.WilsonLoop.ClusterGas.norm_lineCoeff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.norm_lineCoeff_le

/--
info: 'CoreLean.WilsonLoop.ClusterGas.norm_meanLineCoeff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.norm_meanLineCoeff_le

/--
info: 'CoreLean.WilsonLoop.ClusterGas.summable_norm_cornerExcess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.summable_norm_cornerExcess

/--
info: 'CoreLean.WilsonLoop.ClusterGas.norm_cornerCoeff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.norm_cornerCoeff_le

/-! ### `Proof.Construction` -/

/--
info: 'CoreLean.WilsonLoop.exists_rgConstruction' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_rgConstruction

/--
info: 'CoreLean.WilsonLoop.exists_flowData_stepCoefficients' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_flowData_stepCoefficients

/--
info: 'CoreLean.WilsonLoop.exists_flowData_stepCoefficients_of_window' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_flowData_stepCoefficients_of_window

/-! ### `Proof.ConstructionConstants` -/

/--
info: 'CoreLean.WilsonLoop.ConstructionConstants.toParameters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ConstructionConstants.toParameters

/--
info: 'CoreLean.WilsonLoop.ConstructionConstants.tube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ConstructionConstants.tube

/--
info: 'CoreLean.WilsonLoop.ConstructionConstants.step_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ConstructionConstants.step_le

/--
info: 'CoreLean.WilsonLoop.ConstructionConstants.cubeExp_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ConstructionConstants.cubeExp_succ_le

/--
info: 'CoreLean.WilsonLoop.ConstructionConstants.cubeSize_add_le_succ_mul_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ConstructionConstants.cubeSize_add_le_succ_mul_rpow

/--
info: 'CoreLean.WilsonLoop.ConstructionConstants.sq_mul_cubeSize_stoppingIndex_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ConstructionConstants.sq_mul_cubeSize_stoppingIndex_add_le

/--
info: 'CoreLean.WilsonLoop.ConstructionConstants.depthZero_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ConstructionConstants.depthZero_mono

/--
info: 'CoreLean.WilsonLoop.ConstructionConstants.pow_depthZero_succ_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ConstructionConstants.pow_depthZero_succ_le

/--
info: 'CoreLean.WilsonLoop.DepthConstants.depth_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DepthConstants.depth_mono

/--
info: 'CoreLean.WilsonLoop.DepthConstants.pow_depth_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DepthConstants.pow_depth_le

/--
info: 'CoreLean.WilsonLoop.DepthConstants.depth_le_cubeSize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DepthConstants.depth_le_cubeSize

/--
info: 'CoreLean.WilsonLoop.DepthConstants.zpow_neg_depth_le_of_isHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DepthConstants.zpow_neg_depth_le_of_isHistory

/--
info: 'CoreLean.WilsonLoop.DepthConstants.pow_depth_le_of_isHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DepthConstants.pow_depth_le_of_isHistory

/-! ### `Proof.CouplingFlow` -/

/--
info: 'CoreLean.WilsonLoop.Tube.exists_history_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.exists_history_flow

/--
info: 'CoreLean.WilsonLoop.Tube.exists_history_flow_of_oneLoop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.exists_history_flow_of_oneLoop

/--
info: 'CoreLean.WilsonLoop.flowState_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.flowState_congr

/--
info: 'CoreLean.WilsonLoop.Tube.bareInvSq_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.bareInvSq_mem

/--
info: 'CoreLean.WilsonLoop.Tube.bareInvSq_mem_of_oneLoop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.bareInvSq_mem_of_oneLoop

/-! ### `Proof.CouplingWindow` -/

/--
info: 'CoreLean.WilsonLoop.RGConstruction.couplingFlow_of_histories' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RGConstruction.couplingFlow_of_histories

/-! ### `Proof.FlowData` -/

/--
info: 'CoreLean.WilsonLoop.FlowData.isHistory_invSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FlowData.isHistory_invSq

/--
info: 'CoreLean.WilsonLoop.FlowData.invSq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FlowData.invSq_self

/--
info: 'CoreLean.WilsonLoop.FlowData.invSq_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FlowData.invSq_succ

/--
info: 'CoreLean.WilsonLoop.FlowData.rgConstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FlowData.rgConstruction

/--
info: 'CoreLean.WilsonLoop.FlowData.couplingFlow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FlowData.couplingFlow

/--
info: 'CoreLean.WilsonLoop.FlowData.hasOneLoopRate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FlowData.hasOneLoopRate

/-! ### `Proof.Parameters` -/

/--
info: 'CoreLean.WilsonLoop.Parameters.rgConstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Parameters.rgConstruction

/--
info: 'CoreLean.WilsonLoop.Parameters.stoppingCoupling_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Parameters.stoppingCoupling_le

/-! ### `Proof.Reduction` -/

/--
info: 'CoreLean.WilsonLoop.RGConstruction.boundAndLimit_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RGConstruction.boundAndLimit_of

/-! ### `Proof.ScaleSums` -/

/--
info: 'CoreLean.WilsonLoop.tsum_scale_mul_exp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.tsum_scale_mul_exp_le

/--
info: 'CoreLean.WilsonLoop.tsum_scale_exp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.tsum_scale_exp_le

/--
info: 'CoreLean.WilsonLoop.tsum_corner_part_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.tsum_corner_part_le

/-! ### `Proof.StoppingIndex` -/

/--
info: 'CoreLean.WilsonLoop.StoppingData.stoppingIndex_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.stoppingIndex_eq

/--
info: 'CoreLean.WilsonLoop.StoppingData.pow_stoppingIndex_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.pow_stoppingIndex_sub

/--
info: 'CoreLean.WilsonLoop.StoppingData.cubeExp_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.cubeExp_succ_le

/--
info: 'CoreLean.WilsonLoop.StoppingData.sq_mul_cubeSize_stoppingIndex_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.sq_mul_cubeSize_stoppingIndex_add_le

/--
info: 'CoreLean.WilsonLoop.StoppingData.cube_mul_cubeSize_stoppingIndex_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.cube_mul_cubeSize_stoppingIndex_le

/--
info: 'CoreLean.WilsonLoop.StoppingData.step_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.step_of_le
