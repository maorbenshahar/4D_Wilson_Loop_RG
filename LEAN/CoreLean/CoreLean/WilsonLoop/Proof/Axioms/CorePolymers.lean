import CoreLean.ParameterExpansion
import CoreLean.WilsonLoop.Core.ParameterExpansion
import CoreLean.WilsonLoop.Core.PolymerExpansion
import CoreLean.WilsonLoop.Core.PolymerGas

/-!
# Axiom guards: the polymer expansion

The results on the polymer sum and its logarithm on the grids of cubes of the Core (`def:polymers`,
`eq:polymer-sum`, `eq:polymer-logarithm`, `thm:polymer-logarithm`), with the holomorphy in
parameters of a complex normed space, and the polymers as a hard-core gas whose cluster sums at
fixed union are the terms of the logarithm.  Also the expansion in parameters of the activities
(`lem:parameter-expansion`): upstream's statements for functions with values in a complex Banach
space (`CoreLean/ParameterExpansion.lean`) and their form on the open polydisc
(`Core/ParameterExpansion.lean`).  The guards are grouped by the module which declares the
result; each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.ParameterExpansion` -/

/--
info: 'CoreLean.ParamExp.poly_const_eq_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.poly_const_eq_closedBall

/--
info: 'CoreLean.ParamExp.poly_const_subset_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.poly_const_subset_ball

/--
info: 'CoreLean.ParamExp.zero_mem_poly_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.zero_mem_poly_const

/--
info: 'CoreLean.ParamExp.expansion_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.expansion_of_ball

/--
info: 'CoreLean.ParamExp.norm_term_le_div_pow_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.norm_term_le_div_pow_of_ball

/--
info: 'CoreLean.ParamExp.norm_term_le_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.norm_term_le_of_ball

/--
info: 'CoreLean.ParamExp.term_eq_zero_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.term_eq_zero_of_ball

/--
info: 'CoreLean.ParamExp.parameter_expansion_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.parameter_expansion_of_ball

/--
info: 'CoreLean.ParamExp.exists_mem_poly_const_subset_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.exists_mem_poly_const_subset_ball

/-! ### `Core.PolymerExpansion` -/

/--
info: 'CoreLean.TreeGraph.differentiableOn_polymer_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.TreeGraph.differentiableOn_polymer_log

/--
info: 'CoreLean.WilsonLoop.Cubes.isConn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.isConn_iff

/--
info: 'CoreLean.WilsonLoop.Cubes.polymerSum_eq_sum_sequences' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.polymerSum_eq_sum_sequences

/--
info: 'CoreLean.WilsonLoop.Cubes.polymerLog_eq_zero_of_not_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.polymerLog_eq_zero_of_not_subset

/--
info: 'CoreLean.WilsonLoop.CubeGrid.polymer_logarithm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.polymer_logarithm

/--
info: 'CoreLean.WilsonLoop.CubeGrid.polymer_logarithm_eq_of_continuousOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.polymer_logarithm_eq_of_continuousOn

/--
info: 'CoreLean.WilsonLoop.CubeGrid.polymer_logarithm_holomorphic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.polymer_logarithm_holomorphic

/--
info: 'CoreLean.WilsonLoop.Cubes.empty_notMem_of_isConn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.empty_notMem_of_isConn

/--
info: 'CoreLean.WilsonLoop.Cubes.incP_refl_of_empty_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.incP_refl_of_empty_notMem

/-! ### `Core.PolymerGas` -/

/--
info: 'CoreLean.WilsonLoop.Cubes.toHardCoreGas_incompatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.toHardCoreGas_incompatible

/--
info: 'CoreLean.WilsonLoop.Cubes.toHardCoreGas_activity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.toHardCoreGas_activity

/--
info: 'CoreLean.WilsonLoop.Cubes.toHardCoreGas_withActivity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.toHardCoreGas_withActivity

/--
info: 'CoreLean.WilsonLoop.Cubes.polymerSum_eq_partitionFunction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.polymerSum_eq_partitionFunction

/--
info: 'CoreLean.WilsonLoop.Cubes.polymerLog_eq_tsum_clusterWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.polymerLog_eq_tsum_clusterWeight

/--
info: 'CoreLean.WilsonLoop.CubeGrid.summable_norm_clusterWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.summable_norm_clusterWeight

/--
info: 'CoreLean.WilsonLoop.CubeGrid.polymerLog_eq_tsum_clusterWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.polymerLog_eq_tsum_clusterWeight

/--
info: 'CoreLean.WilsonLoop.CubeGrid.sum_polymerLog_eq_tsum_clusterWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.sum_polymerLog_eq_tsum_clusterWeight

/--
info: 'CoreLean.WilsonLoop.CubeGrid.kp_toHardCoreGas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.kp_toHardCoreGas

/--
info: 'CoreLean.WilsonLoop.CubeGrid.norm_le_kpWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.norm_le_kpWeight

/-! ### `CoreLean.ParameterExpansion` -/

/--
info: 'CoreLean.ParamExp.expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.expansion

/--
info: 'CoreLean.ParamExp.norm_term_le_div_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.norm_term_le_div_pow

/--
info: 'CoreLean.ParamExp.norm_term_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.norm_term_le

/--
info: 'CoreLean.ParamExp.term_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.term_eq_zero

/--
info: 'CoreLean.ParamExp.parameter_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.parameter_expansion
