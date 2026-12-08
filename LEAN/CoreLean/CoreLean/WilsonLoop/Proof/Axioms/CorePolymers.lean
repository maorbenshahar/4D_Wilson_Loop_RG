import CoreLean.ParameterExpansion
import CoreLean.WilsonLoop.Core.ParameterBoxDiff
import CoreLean.WilsonLoop.Core.ParameterCoefficient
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
space (`CoreLean/ParameterExpansion.lean`), their form on the open polydisc
(`Core/ParameterExpansion.lean`), and the Core's order-free coefficient with the alternating sum
over the corners of the box and its identification with upstream's term
(`Core/ParameterBoxDiff.lean`, `Core/ParameterCoefficient.lean`).  The guards are grouped by the
module which declares the result; each fails the build if the list of axioms of the declaration
changes.
-/

/-! ### `Core.ParameterBoxDiff` -/

/--
info: 'CoreLean.ParamExp.boxDiff_eq_sum_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.boxDiff_eq_sum_smul

/--
info: 'CoreLean.ParamExp.boxDiff_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.boxDiff_empty

/--
info: 'CoreLean.ParamExp.boxDiff_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.boxDiff_insert

/--
info: 'CoreLean.ParamExp.boxDiff_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.boxDiff_singleton

/--
info: 'CoreLean.ParamExp.boxDiff_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.boxDiff_congr

/--
info: 'CoreLean.ParamExp.boxDiff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.boxDiff_zero

/--
info: 'CoreLean.ParamExp.boxDiff_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.boxDiff_add

/--
info: 'CoreLean.ParamExp.boxDiff_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.boxDiff_neg

/--
info: 'CoreLean.ParamExp.boxDiff_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.boxDiff_sub

/--
info: 'CoreLean.ParamExp.boxDiff_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.boxDiff_sum

/--
info: 'CoreLean.ParamExp.boxDiff_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.boxDiff_smul

/--
info: 'CoreLean.ParamExp.map_boxDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.map_boxDiff

/--
info: 'CoreLean.ParamExp.boxDiff_eq_zero_of_update' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.boxDiff_eq_zero_of_update

/--
info: 'CoreLean.ParamExp.boxDiff_map_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.boxDiff_map_equiv

/-! ### `Core.ParameterCoefficient` -/

/--
info: 'CoreLean.ParamExp.unitBox_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.unitBox_empty

/--
info: 'CoreLean.ParamExp.unitBox_eq_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.unitBox_eq_image

/--
info: 'CoreLean.ParamExp.isCompact_unitBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.isCompact_unitBox

/--
info: 'CoreLean.ParamExp.unitBox_subset_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.unitBox_subset_ball

/--
info: 'CoreLean.ParamExp.setOne_eq_piecewise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.setOne_eq_piecewise

/--
info: 'CoreLean.ParamExp.integral_boxDiff_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.integral_boxDiff_pd

/--
info: 'CoreLean.ParamExp.term_eq_boxDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.term_eq_boxDiff

/--
info: 'CoreLean.ParamExp.coeff_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.coeff_empty

/--
info: 'CoreLean.ParamExp.coeff_congr_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.coeff_congr_base

/--
info: 'CoreLean.ParamExp.setIntegral_Dσ_eq_boxDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.setIntegral_Dσ_eq_boxDiff

/--
info: 'CoreLean.ParamExp.coeff_eq_boxDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.coeff_eq_boxDiff

/--
info: 'CoreLean.ParamExp.setIntegral_Dσ_eq_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.setIntegral_Dσ_eq_coeff

/--
info: 'CoreLean.ParamExp.term_eq_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.term_eq_coeff

/--
info: 'CoreLean.ParamExp.term_eq_of_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.term_eq_of_perm

/--
info: 'CoreLean.ParamExp.term_filter_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.term_filter_mem

/--
info: 'CoreLean.ParamExp.coeff_congr_of_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.coeff_congr_of_eqOn

/--
info: 'CoreLean.ParamExp.coeff_eq_zero_of_update' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.coeff_eq_zero_of_update

/--
info: 'CoreLean.ParamExp.coeff_eq_zero_of_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.coeff_eq_zero_of_inv

/--
info: 'CoreLean.ParamExp.coeff_map_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.coeff_map_equiv

/--
info: 'CoreLean.ParamExp.coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.coeff_zero

/--
info: 'CoreLean.ParamExp.coeff_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.coeff_add

/--
info: 'CoreLean.ParamExp.coeff_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.coeff_neg

/--
info: 'CoreLean.ParamExp.coeff_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.coeff_sub

/--
info: 'CoreLean.ParamExp.coeff_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.coeff_smul

/--
info: 'CoreLean.ParamExp.coeff_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.coeff_sum

/--
info: 'CoreLean.ParamExp.map_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.map_coeff

/--
info: 'CoreLean.ParamExp.integral_boxDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.integral_boxDiff

/--
info: 'CoreLean.ParamExp.integral_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.integral_coeff

/--
info: 'CoreLean.ParamExp.continuous_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.continuous_coeff

/--
info: 'CoreLean.ParamExp.analyticAt_boxDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.analyticAt_boxDiff

/--
info: 'CoreLean.ParamExp.analyticOnNhd_coeff_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.analyticOnNhd_coeff_of_ball

/--
info: 'CoreLean.ParamExp.norm_coeff_le_div_pow_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.norm_coeff_le_div_pow_of_ball

/--
info: 'CoreLean.ParamExp.norm_coeff_le_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.norm_coeff_le_of_ball

/--
info: 'CoreLean.ParamExp.expansion_coeff_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.expansion_coeff_of_ball

/--
info: 'CoreLean.ParamExp.parameter_expansion_coeff_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ParamExp.parameter_expansion_coeff_of_ball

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
