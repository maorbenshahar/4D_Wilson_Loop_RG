import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Constructions
import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Determinant
import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.ImplicitFunction
import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.IsolatedZeros
import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Uniqueness
import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Exponential
import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix
import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Unitary.Connected
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Differentiable
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.Deriv.Slope
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.DiffeomorphOn
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Analytic
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Equiv
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Prod
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.MeanValue
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.TaylorIntegral
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.LocallyUniformLimit
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TaylorRemainder
import CoreLean.WilsonLoop.ForMathlib.Analysis.Convex.Basic
import CoreLean.WilsonLoop.ForMathlib.Analysis.Matrix.TracePower

/-!
# Axiom guards: general lemmas, analysis

`#guard_msgs` checks of `#print axioms` for the results of the folders `Analysis/Analytic`,
`Analysis/CStarAlgebra`, `Analysis/Calculus`, `Analysis/Complex` and `Analysis/Convex` of
`CoreLean/WilsonLoop/ForMathlib/`, lemmas within Mathlib's scope which Mathlib does not state.
The guards are grouped by the module which declares the result; each fails the build if the list
of axioms of the declaration changes.
-/

/-! ### `ForMathlib.Analysis.Analytic.Constructions` -/

/--
info: 'AnalyticAt.clm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticAt.clm_apply

/--
info: 'AnalyticAt.clm_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticAt.clm_comp

/--
info: 'AnalyticAt.abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticAt.abs

/-! ### `ForMathlib.Analysis.Analytic.Determinant` -/

/--
info: 'AnalyticAt.matrix_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticAt.matrix_det

/--
info: 'AnalyticAt.linearMap_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticAt.linearMap_det

/-! ### `ForMathlib.Analysis.Analytic.ImplicitFunction` -/

/--
info: 'AnalyticAt.analyticAt_of_eventually_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticAt.analyticAt_of_eventually_apply_eq

/--
info: 'analyticAt_of_isFixedPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms analyticAt_of_isFixedPt

/--
info: 'analyticAt_of_isFixedPt_of_norm_fderiv_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms analyticAt_of_isFixedPt_of_norm_fderiv_lt_one

/--
info: 'analyticOnNhd_of_isFixedPt_of_lipschitzOnWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms analyticOnNhd_of_isFixedPt_of_lipschitzOnWith

/-! ### `ForMathlib.Analysis.Analytic.IsolatedZeros` -/

/--
info: 'AnalyticOnNhd.mapsTo_of_frequently_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticOnNhd.mapsTo_of_frequently_mem

/--
info: 'RCLike.tendsto_ofReal_nhdsNE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms RCLike.tendsto_ofReal_nhdsNE

/--
info: 'AnalyticOnNhd.mapsTo_of_frequently_ofReal_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticOnNhd.mapsTo_of_frequently_ofReal_mem

/--
info: 'AnalyticOnNhd.mapsTo_of_eventually_ofReal_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticOnNhd.mapsTo_of_eventually_ofReal_mem

/-! ### `ForMathlib.Analysis.Analytic.Uniqueness` -/

/--
info: 'AnalyticOnNhd.mapsTo_of_eventually_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticOnNhd.mapsTo_of_eventually_mem

/-! ### `ForMathlib.Analysis.CStarAlgebra.Exponential` -/

/--
info: 'norm_exp_sub_one_le_of_forall_mem_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_sub_one_le_of_forall_mem_unitary

/--
info: 'NormedSpace.norm_exp_sub_one_le_of_mem_skewAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NormedSpace.norm_exp_sub_one_le_of_mem_skewAdjoint

/--
info: 'IsSelfAdjoint.norm_exp_I_smul_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsSelfAdjoint.norm_exp_I_smul_sub_one

/--
info: 'selfAdjoint.coe_expUnitary_smul_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms selfAdjoint.coe_expUnitary_smul_one

/--
info: 'mem_skewAdjoint_of_forall_exp_smul_mem_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mem_skewAdjoint_of_forall_exp_smul_mem_unitary

/--
info: 'forall_exp_smul_mem_unitary_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms forall_exp_smul_mem_unitary_iff

/--
info: 'norm_le_pi_div_of_forall_norm_exp_smul_sub_one_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_pi_div_of_forall_norm_exp_smul_sub_one_lt

/-! ### `ForMathlib.Analysis.CStarAlgebra.Matrix` -/

/--
info: 'Matrix.isCompact_unitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.isCompact_unitaryGroup

/--
info: 'Matrix.isClosed_specialUnitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.isClosed_specialUnitaryGroup

/--
info: 'Matrix.isCompact_specialUnitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.isCompact_specialUnitaryGroup

/-! ### `ForMathlib.Analysis.CStarAlgebra.Unitary.Connected` -/

/--
info: 'Unitary.joined_one_of_notMem_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Unitary.joined_one_of_notMem_spectrum

/--
info: 'Unitary.joined_one_of_finite_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Unitary.joined_one_of_finite_spectrum

/--
info: 'Unitary.pathConnectedSpace_of_finite_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Unitary.pathConnectedSpace_of_finite_spectrum

/--
info: 'Matrix.isPathConnected_unitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.isPathConnected_unitaryGroup

/--
info: 'Matrix.isPathConnected_specialUnitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.isPathConnected_specialUnitaryGroup

/--
info: 'spectrum.finite_of_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms spectrum.finite_of_finiteDimensional

/--
info: 'Unitary.instPathConnectedSpaceOfFiniteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Unitary.instPathConnectedSpaceOfFiniteDimensional

/-! ### `ForMathlib.Analysis.Calculus.ContDiff.Differentiable` -/

/--
info: 'ContDiffAt.eventually_differentiableAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContDiffAt.eventually_differentiableAt

/--
info: 'ContDiffAt.differentiableAt_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContDiffAt.differentiableAt_fderiv

/-! ### `ForMathlib.Analysis.Calculus.Deriv.Slope` -/

/--
info: 'HasDerivAt.mem_of_eventually_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HasDerivAt.mem_of_eventually_mem

/--
info: 'fderiv_apply_mem_of_eventually_ofReal_smul_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_apply_mem_of_eventually_ofReal_smul_mem

/--
info: 'fderiv_fderiv_apply_mem_of_eventually_ofReal_smul_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_fderiv_apply_mem_of_eventually_ofReal_smul_mem

/-! ### `ForMathlib.Analysis.Calculus.DiffeomorphOn` -/

/--
info: 'IsDiffeomorphOn.mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.mapsTo

/--
info: 'IsDiffeomorphOn.surjOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.surjOn

/--
info: 'IsDiffeomorphOn.bijOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.bijOn

/--
info: 'IsDiffeomorphOn.hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.hasFDerivAt

/--
info: 'IsDiffeomorphOn.hasFDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.hasFDerivWithinAt

/--
info: 'IsDiffeomorphOn.of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.of_le

/--
info: 'IsDiffeomorphOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn

/--
info: 'IsDiffeomorphOn.hasStrictFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.hasStrictFDerivAt

/--
info: 'IsDiffeomorphOn.map_nhds_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.map_nhds_eq

/--
info: 'IsDiffeomorphOn.isOpen_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.isOpen_image

/--
info: 'IsDiffeomorphOn.isOpen_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.isOpen_target

/--
info: 'IsDiffeomorphOn.toOpenPartialHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.toOpenPartialHomeomorph

/--
info: 'IsDiffeomorphOn.coe_toOpenPartialHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.coe_toOpenPartialHomeomorph

/--
info: 'IsDiffeomorphOn.toOpenPartialHomeomorph_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.toOpenPartialHomeomorph_source

/--
info: 'IsDiffeomorphOn.toOpenPartialHomeomorph_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.toOpenPartialHomeomorph_target

/--
info: 'IsDiffeomorphOn.hasFDerivAt_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.hasFDerivAt_symm

/--
info: 'IsDiffeomorphOn.contDiffOn_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.contDiffOn_symm

/--
info: 'IsDiffeomorphOn.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.symm

/-! ### `ForMathlib.Analysis.Calculus.FDeriv.Analytic` -/

/--
info: 'AnalyticAt.fderiv_curry_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticAt.fderiv_curry_right

/--
info: 'AnalyticAt.fderiv_curry_right_curry_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticAt.fderiv_curry_right_curry_left

/-! ### `ForMathlib.Analysis.Calculus.FDeriv.Equiv` -/

/--
info: 'ContinuousLinearEquiv.fderiv_comp_comp_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearEquiv.fderiv_comp_comp_symm

/--
info: 'ContinuousLinearEquiv.fderiv_fderiv_comp_comp_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearEquiv.fderiv_fderiv_comp_comp_symm_apply

/--
info: 'ContinuousLinearEquiv.fderiv_comp_comp_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearEquiv.fderiv_comp_comp_symm_apply

/-! ### `ForMathlib.Analysis.Calculus.FDeriv.Prod` -/

/--
info: 'DifferentiableAt.fderiv_comp_prodMk_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DifferentiableAt.fderiv_comp_prodMk_right

/-! ### `ForMathlib.Analysis.Calculus.MeanValue` -/

/--
info: 'Convex.norm_image_sub_sub_le_of_lipschitzOnWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Convex.norm_image_sub_sub_le_of_lipschitzOnWith

/--
info: 'Convex.norm_secondCentralDiff_le_of_lipschitzOnWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Convex.norm_secondCentralDiff_le_of_lipschitzOnWith

/--
info: 'Convex.norm_secondCentralDiff_le_of_norm_fderiv_fderiv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Convex.norm_secondCentralDiff_le_of_norm_fderiv_fderiv_le

/--
info: 'norm_image_one_le_of_norm_deriv_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_image_one_le_of_norm_deriv_le_mul

/--
info: 'norm_image_add_sub_sub_fderiv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_image_add_sub_sub_fderiv_le

/-! ### `ForMathlib.Analysis.Calculus.TaylorIntegral` -/

/--
info: 'HasFDerivAt.hasDerivAt_comp_real_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HasFDerivAt.hasDerivAt_comp_real_line

/--
info: 'continuousOn_fderiv_fderiv_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms continuousOn_fderiv_fderiv_segment

/--
info: 'taylor_integral_remainder_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms taylor_integral_remainder_fderiv

/--
info: 'taylor_integral_remainder_two_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms taylor_integral_remainder_two_fderiv

/--
info: 'quadraticRemainderForm_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms quadraticRemainderForm_zero_right

/--
info: 'quadraticRemainderForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms quadraticRemainderForm_apply

/--
info: 'quadraticRemainderForm_apply_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms quadraticRemainderForm_apply_comm

/--
info: 'quadraticRemainderForm_apply_comm_of_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms quadraticRemainderForm_apply_comm_of_contDiffAt

/--
info: 'taylor_remainder_two_eq_quadraticRemainderForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms taylor_remainder_two_eq_quadraticRemainderForm

/--
info: 'norm_quadraticRemainderForm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_quadraticRemainderForm_le

/-! ### `ForMathlib.Analysis.Complex.CauchyEstimates` -/

/--
info: 'ContDiffAt.iteratedDeriv_comp_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContDiffAt.iteratedDeriv_comp_line

/--
info: 'ContDiffOn.iteratedDeriv_comp_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContDiffOn.iteratedDeriv_comp_line

/--
info: 'AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_line

/--
info: 'AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_ball

/--
info: 'AnalyticOnNhd.iteratedFDeriv_apply_eq_zero_of_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticOnNhd.iteratedFDeriv_apply_eq_zero_of_line

/--
info: 'norm_fderiv_le_of_forall_mem_ball_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_fderiv_le_of_forall_mem_ball_norm_le

/--
info: 'AnalyticOnNhd.norm_iteratedFDeriv_le_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticOnNhd.norm_iteratedFDeriv_le_of_ball

/--
info: 'AnalyticOnNhd.norm_fderiv_fderiv_le_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticOnNhd.norm_fderiv_fderiv_le_of_ball

/--
info: 'norm_fderiv_sub_fderiv_le_of_forall_mem_ball_norm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_fderiv_sub_fderiv_le_of_forall_mem_ball_norm_sub_le

/--
info: 'lipschitzOnWith_fderiv_of_forall_mem_ball_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lipschitzOnWith_fderiv_of_forall_mem_ball_norm_le

/--
info: 'norm_iteratedFDeriv_le_of_ball_of_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_iteratedFDeriv_le_of_ball_of_differentiableOn

/--
info: 'ContDiffOn.norm_iteratedFDeriv_le_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContDiffOn.norm_iteratedFDeriv_le_of_ball

/--
info: 'lipschitzOnWith_of_forall_mem_ball_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lipschitzOnWith_of_forall_mem_ball_norm_le

/-! ### `ForMathlib.Analysis.Complex.HolomorphicAnalytic` -/

/--
info: 'DifferentiableOn.fderiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DifferentiableOn.fderiv_apply

/--
info: 'DifferentiableOn.hasFPowerSeriesOnBall_of_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DifferentiableOn.hasFPowerSeriesOnBall_of_finiteDimensional

/--
info: 'DifferentiableOn.analyticAt_of_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DifferentiableOn.analyticAt_of_finiteDimensional

/--
info: 'DifferentiableOn.analyticOnNhd_of_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DifferentiableOn.analyticOnNhd_of_finiteDimensional

/--
info: 'Complex.analyticOnNhd_iff_differentiableOn_of_finiteDimensional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Complex.analyticOnNhd_iff_differentiableOn_of_finiteDimensional

/--
info: 'Complex.analyticAt_iff_eventually_differentiableAt_of_finiteDimensional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Complex.analyticAt_iff_eventually_differentiableAt_of_finiteDimensional

/--
info: 'DifferentiableOn.contDiffOn_of_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DifferentiableOn.contDiffOn_of_finiteDimensional

/--
info: 'DifferentiableOn.fderiv_of_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DifferentiableOn.fderiv_of_finiteDimensional

/--
info: 'Differentiable.analyticAt_of_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Differentiable.analyticAt_of_finiteDimensional

/--
info: 'Differentiable.contDiff_of_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Differentiable.contDiff_of_finiteDimensional

/--
info: 'DifferentiableOn.locallyLipschitzOn_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DifferentiableOn.locallyLipschitzOn_fderiv

/--
info: 'DifferentiableOn.continuousOn_fderiv_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DifferentiableOn.continuousOn_fderiv_of_isOpen

/--
info: 'DifferentiableOn.norm_iteratedFDeriv_le_of_forall_mem_ball_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DifferentiableOn.norm_iteratedFDeriv_le_of_forall_mem_ball_norm_le

/--
info: 'DifferentiableOn.le_radius_of_forall_mem_ball_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DifferentiableOn.le_radius_of_forall_mem_ball_norm_le

/--
info: 'DifferentiableOn.analyticOn_of_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DifferentiableOn.analyticOn_of_finiteDimensional

/--
info: 'Complex.analyticOn_iff_differentiableOn_of_finiteDimensional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Complex.analyticOn_iff_differentiableOn_of_finiteDimensional

/--
info: 'Complex.analyticOnNhd_univ_iff_differentiable_of_finiteDimensional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Complex.analyticOnNhd_univ_iff_differentiable_of_finiteDimensional

/--
info: 'Complex.analyticOn_univ_iff_differentiable_of_finiteDimensional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Complex.analyticOn_univ_iff_differentiable_of_finiteDimensional

/--
info: 'DifferentiableOn.iteratedFDeriv_of_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DifferentiableOn.iteratedFDeriv_of_finiteDimensional

/--
info: 'Differentiable.fderiv_of_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Differentiable.fderiv_of_finiteDimensional

/-! ### `ForMathlib.Analysis.Complex.LocallyUniformLimit` -/

/--
info: 'Complex.differentiableOn_tsum_of_summable_norm'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Complex.differentiableOn_tsum_of_summable_norm'

/--
info: 'TendstoUniformlyOn.differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TendstoUniformlyOn.differentiableOn

/--
info: 'TendstoLocallyUniformlyOn.differentiableOn'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TendstoLocallyUniformlyOn.differentiableOn'

/--
info: 'TendstoUniformlyOn.tendstoUniformlyOn_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TendstoUniformlyOn.tendstoUniformlyOn_fderiv

/--
info: 'TendstoLocallyUniformlyOn.fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TendstoLocallyUniformlyOn.fderiv

/-! ### `ForMathlib.Analysis.Complex.TaylorRemainder` -/

/--
info: 'AnalyticOnNhd.norm_quadraticRemainderForm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticOnNhd.norm_quadraticRemainderForm_le

/-! ### `ForMathlib.Analysis.Convex.Basic` -/

/--
info: 'Convex.setOf_add_smul_mem' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Convex.setOf_add_smul_mem

/-! ### `ForMathlib.Analysis.Matrix.TracePower` -/

/--
info: 'Matrix.IsHermitian.trace_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.IsHermitian.trace_pow

/--
info: 'Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues

/--
info: 'Matrix.IsHermitian.abs_eigenvalues_le_l2_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.IsHermitian.abs_eigenvalues_le_l2_opNorm

/--
info: 'Matrix.IsHermitian.exists_abs_eigenvalues_eq_l2_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.IsHermitian.exists_abs_eigenvalues_eq_l2_opNorm

/--
info: 'Matrix.IsHermitian.re_trace_pow_of_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.IsHermitian.re_trace_pow_of_even

/--
info: 'Matrix.IsHermitian.l2_opNorm_pow_le_re_trace_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.IsHermitian.l2_opNorm_pow_le_re_trace_pow

/--
info: 'Matrix.IsHermitian.re_trace_pow_le_card_mul_l2_opNorm_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.IsHermitian.re_trace_pow_le_card_mul_l2_opNorm_pow

/--
info: 'Matrix.IsHermitian.l2_opNorm_le_re_trace_pow_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.IsHermitian.l2_opNorm_le_re_trace_pow_rpow

/--
info: 'Matrix.IsHermitian.re_trace_pow_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.IsHermitian.re_trace_pow_rpow_le

/--
info: 'Matrix.contDiffAt_re_trace_pow_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.contDiffAt_re_trace_pow_rpow

/--
info: 'Unitary.norm_conjStarAlgAut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Unitary.norm_conjStarAlgAut
