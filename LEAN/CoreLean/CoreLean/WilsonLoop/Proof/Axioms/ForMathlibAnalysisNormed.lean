import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.BilinTrace
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Compression
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.HilbertSchmidt
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.NormDet
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PiL2
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SchurDeterminant
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Spectrum
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Algebra.MatrixExponential
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Algebra.OneParameterGroup
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Group.List
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.QuadraticForm
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.InverseOn
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.MulAction
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Invertible
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Basic
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Units
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Analytic
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Constrained
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Determinant
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Splitting
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.MayerExpansion
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.MeanExp
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecificLimits.Normed

/-!
# Axiom guards: general lemmas, analysis on normed spaces

`#guard_msgs` checks of `#print axioms` for the results of the folders
`Analysis/InnerProductSpace`, `Analysis/Normed`, `Analysis/SpecialFunctions` and
`Analysis/SpecificLimits` of `CoreLean/WilsonLoop/ForMathlib/` (operators on inner product spaces,
normed algebras, Gaussian integrals and limits in normed spaces), lemmas within Mathlib's scope
which Mathlib does not state.  The guards are grouped by the module which declares the result;
each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `ForMathlib.Analysis.InnerProductSpace.BilinTrace` -/

/--
info: 'ContinuousLinearMap.bilinTrace_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.bilinTrace_eq_sum

/--
info: 'ContinuousLinearMap.bilinTrace_eq_sum_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.bilinTrace_eq_sum_single

/--
info: 'ContinuousLinearMap.bilinTrace_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.bilinTrace_flip

/--
info: 'ContinuousLinearMap.bilinTrace_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.bilinTrace_add

/--
info: 'ContinuousLinearMap.bilinTrace_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.bilinTrace_smul

/--
info: 'OrthonormalBasis.map_eq_sum_inner_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OrthonormalBasis.map_eq_sum_inner_smul

/--
info: 'OrthonormalBasis.apply_apply_eq_sum_inner_mul_inner_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OrthonormalBasis.apply_apply_eq_sum_inner_mul_inner_smul

/--
info: 'InnerProductSpace.laplacian_apply_eq_bilinTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms InnerProductSpace.laplacian_apply_eq_bilinTrace

/--
info: 'Matrix.toEuclideanBilin_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.toEuclideanBilin_apply

/--
info: 'Matrix.toEuclideanBilin_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.toEuclideanBilin_single

/--
info: 'Matrix.bilinTrace_toEuclideanBilin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.bilinTrace_toEuclideanBilin

/-! ### `ForMathlib.Analysis.InnerProductSpace.Compression` -/

/--
info: 'LinearMap.compress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.compress

/--
info: 'LinearMap.compress_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.compress_apply

/--
info: 'LinearMap.inner_compress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.inner_compress

/--
info: 'LinearMap.inner_compress_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.inner_compress_left

/--
info: 'LinearMap.IsSymmetric.compress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.IsSymmetric.compress

/--
info: 'LinearMap.IsPositive.compress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.IsPositive.compress

/--
info: 'LinearMap.IsPositive.apply_eq_zero_of_inner_self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.IsPositive.apply_eq_zero_of_inner_self_eq_zero

/--
info: 'LinearMap.IsPositive.exists_linear_forall_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.IsPositive.exists_linear_forall_le

/--
info: 'LinearMap.IsSymmetric.det_add_comp_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.IsSymmetric.det_add_comp_adjoint

/--
info: 'LinearMap.coe_compress_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.coe_compress_apply

/--
info: 'LinearMap.compress_eq_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.compress_eq_restrict

/--
info: 'LinearMap.compress_adjoint_comp_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.compress_adjoint_comp_self

/--
info: 'Submodule.adjoint_subtype_comp_subtype' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Submodule.adjoint_subtype_comp_subtype

/--
info: 'Submodule.ker_adjoint_subtype' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Submodule.ker_adjoint_subtype

/--
info: 'Submodule.adjoint_subtype_apply_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Submodule.adjoint_subtype_apply_coe

/--
info: 'LinearMap.compress_map_subtype' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.compress_map_subtype

/--
info: 'LinearMap.det_compress_compress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.det_compress_compress

/--
info: 'LinearMap.IsSymmetric.inner_apply_eq_zero_of_forall_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.IsSymmetric.inner_apply_eq_zero_of_forall_le

/--
info: 'LinearMap.IsSymmetric.det_compress_add_comp_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.IsSymmetric.det_compress_add_comp_adjoint

/--
info: 'Submodule.adjoint_subtype' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Submodule.adjoint_subtype

/--
info: 'LinearMap.IsSymmetric.inner_add_apply_add_of_apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.IsSymmetric.inner_add_apply_add_of_apply_eq_zero

/--
info: 'LinearMap.IsPositive.exists_linear_forall_le_of_sub_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.IsPositive.exists_linear_forall_le_of_sub_mem

/-! ### `ForMathlib.Analysis.InnerProductSpace.HilbertSchmidt` -/

/--
info: 'OrthonormalBasis.opNorm_le_sqrt_sum_norm_apply_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OrthonormalBasis.opNorm_le_sqrt_sum_norm_apply_sq

/--
info: 'OrthonormalBasis.opNorm_le_sqrt_sum_norm_inner_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OrthonormalBasis.opNorm_le_sqrt_sum_norm_inner_sq

/--
info: 'OrthonormalBasis.opNorm_le_of_norm_inner_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OrthonormalBasis.opNorm_le_of_norm_inner_le

/-! ### `ForMathlib.Analysis.InnerProductSpace.NormDet` -/

/--
info: 'LinearMap.apply_norm_sq_eq_inner_adjoint_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.apply_norm_sq_eq_inner_adjoint_right

/--
info: 'LinearMap.sqrt_det_comp_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.sqrt_det_comp_adjoint

/--
info: 'LinearMap.det_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.det_adjoint

/--
info: 'LinearMap.det_adjoint_comp_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.det_adjoint_comp_comp

/--
info: 'LinearMap.exists_adjoint_apply_add_apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.exists_adjoint_apply_add_apply_eq_zero

/--
info: 'LinearMap.inner_self_comp_adjoint_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.inner_self_comp_adjoint_pos

/--
info: 'LinearMap.isUnit_self_comp_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.isUnit_self_comp_adjoint

/--
info: 'LinearMap.det_self_comp_adjoint_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.det_self_comp_adjoint_pos

/--
info: 'LinearMap.isUnit_adjoint_comp_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.isUnit_adjoint_comp_self

/--
info: 'LinearMap.det_adjoint_comp_self_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.det_adjoint_comp_self_pos

/-! ### `ForMathlib.Analysis.InnerProductSpace.PiL2` -/

/--
info: 'OrthonormalBasis.toBasis_equivFun_dotProduct_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OrthonormalBasis.toBasis_equivFun_dotProduct_self

/-! ### `ForMathlib.Analysis.InnerProductSpace.SchurDeterminant` -/

/--
info: 'LinearMap.IsSymmetric.det_eq_det_compress_ker_mul_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.IsSymmetric.det_eq_det_compress_ker_mul_det

/--
info: 'LinearMap.IsPositive.exists_rightInverse_forall_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.IsPositive.exists_rightInverse_forall_le

/--
info: 'LinearMap.IsPositive.det_eq_det_compress_ker_mul_det_of_isLeast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.IsPositive.det_eq_det_compress_ker_mul_det_of_isLeast

/-! ### `ForMathlib.Analysis.InnerProductSpace.Spectrum` -/

/--
info: 'LinearMap.IsPositive.det_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.IsPositive.det_pos

/--
info: 'LinearMap.IsPositive.eigenvalues_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.IsPositive.eigenvalues_pos

/--
info: 'LinearMap.IsSymmetric.isPositive_of_forall_inner_self_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.IsSymmetric.isPositive_of_forall_inner_self_pos

/--
info: 'LinearMap.isUnit_of_forall_inner_self_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.isUnit_of_forall_inner_self_pos

/-! ### `ForMathlib.Analysis.Normed.Algebra.MatrixExponential` -/

/--
info: 'Matrix.hasDerivAt_det_one_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.hasDerivAt_det_one_add_smul

/--
info: 'Matrix.hasDerivAt_det_exp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.hasDerivAt_det_exp_smul

/--
info: 'Matrix.det_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.det_exp

/--
info: 'Matrix.det_exp_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.det_exp_complex

/--
info: 'Matrix.exp_mem_unitaryGroup_of_mem_skewAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.exp_mem_unitaryGroup_of_mem_skewAdjoint

/-! ### `ForMathlib.Analysis.Normed.Algebra.OneParameterGroup` -/

/--
info: 'eq_of_forall_exp_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_forall_exp_smul_eq

/--
info: 'hasDerivAt_of_map_add_of_hasDerivAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_of_map_add_of_hasDerivAt_zero

/--
info: 'eq_exp_smul_of_map_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eq_exp_smul_of_map_add

/--
info: 'exists_hasDerivAt_zero_of_continuous_of_map_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_hasDerivAt_zero_of_continuous_of_map_add

/--
info: 'eq_exp_smul_deriv_of_continuous_of_map_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eq_exp_smul_deriv_of_continuous_of_map_add

/--
info: 'exists_eq_exp_smul_of_continuous_of_map_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_eq_exp_smul_of_continuous_of_map_add

/-! ### `ForMathlib.Analysis.Normed.Group.List` -/

/--
info: 'List.norm_sum_le_length_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms List.norm_sum_le_length_mul

/-! ### `ForMathlib.Analysis.Normed.Module.QuadraticForm` -/

/--
info: 'QuadraticMap.continuous_of_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.continuous_of_finiteDimensional

/--
info: 'QuadraticMap.PosDef.exists_mul_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.PosDef.exists_mul_norm_sq_le

/--
info: 'QuadraticMap.PosDef.eventually_nhds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.PosDef.eventually_nhds

/--
info: 'Matrix.abs_dotProduct_mulVec_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.abs_dotProduct_mulVec_le

/--
info: 'QuadraticMap.associatedCLM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.associatedCLM

/--
info: 'QuadraticMap.associatedCLM_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.associatedCLM_apply

/--
info: 'QuadraticMap.associatedCLM_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.associatedCLM_apply_self

/--
info: 'QuadraticMap.associatedInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.associatedInv

/--
info: 'QuadraticMap.associated_associatedInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.associated_associatedInv

/--
info: 'QuadraticMap.associatedInv_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.associatedInv_eq_iff

/--
info: 'QuadraticMap.associatedInv_associatedCLM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.associatedInv_associatedCLM

/--
info: 'QuadraticMap.associatedInv_of_not_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.associatedInv_of_not_nondegenerate

/--
info: 'QuadraticMap.invBilinDual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.invBilinDual

/--
info: 'QuadraticMap.invBilinDual_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.invBilinDual_apply

/--
info: 'QuadraticMap.invBilinDual_eq_associated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.invBilinDual_eq_associated

/--
info: 'QuadraticMap.invBilinDual_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.invBilinDual_comm

/--
info: 'QuadraticMap.isSymm_toBilinForm_invBilinDual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.isSymm_toBilinForm_invBilinDual

/--
info: 'QuadraticMap.invBilinDual_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.invBilinDual_apply_self

/--
info: 'QuadraticMap.invBilinDual_associatedCLM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.invBilinDual_associatedCLM

/--
info: 'QuadraticMap.PosDef.invBilinDual_apply_self_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.PosDef.invBilinDual_apply_self_pos

/--
info: 'QuadraticMap.PosDef.isPosSemidef_toBilinForm_invBilinDual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.PosDef.isPosSemidef_toBilinForm_invBilinDual

/-! ### `ForMathlib.Analysis.Normed.Operator.InverseOn` -/

/--
info: 'ContinuousLinearMap.inter_fixedPoints_eq_inter_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.inter_fixedPoints_eq_inter_range

/--
info: 'ContinuousLinearMap.isInverseOn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.isInverseOn_iff

/--
info: 'ContinuousLinearMap.IsInverseOn.of_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.IsInverseOn.of_comp_eq

/--
info: 'ContinuousLinearMap.IsInverseOn.of_comp_eq'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.IsInverseOn.of_comp_eq'

/--
info: 'ContinuousLinearMap.IsInverseOn.comp_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.IsInverseOn.comp_left

/--
info: 'ContinuousLinearMap.IsInverseOn.comp_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.IsInverseOn.comp_right

/--
info: 'ContinuousLinearMap.IsInverseOn.eqOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.IsInverseOn.eqOn

/--
info: 'ContinuousLinearMap.IsInverseOn.invOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.IsInverseOn.invOn

/--
info: 'ContinuousLinearMap.IsInvSqrtOn.eqOn' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.IsInvSqrtOn.eqOn

/--
info: 'ContinuousLinearMap.IsLogOn.eqOn' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.IsLogOn.eqOn

/-! ### `ForMathlib.Analysis.Normed.MulAction` -/

/--
info: 'norm_smul_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_smul_le_of_le

/-! ### `ForMathlib.Analysis.Normed.Operator.Invertible` -/

/--
info: 'ContinuousLinearMap.isInvertible_id_sub_of_norm_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.isInvertible_id_sub_of_norm_lt_one

/-! ### `ForMathlib.Analysis.Normed.Ring.Basic` -/

/--
info: 'Finset.norm_prod_sub_prod_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.norm_prod_sub_prod_le

/--
info: 'List.norm_prod_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms List.norm_prod_sub_one_le

/--
info: 'List.norm_prod_map_one_add_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms List.norm_prod_map_one_add_sub_one_le

/--
info: 'List.norm_prod_sub_one_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms List.norm_prod_sub_one_le_pow

/--
info: 'Units.norm_mul_inv_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Units.norm_mul_inv_sub_one_le

/--
info: 'Units.norm_inv_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Units.norm_inv_sub_one_le

/--
info: 'Units.norm_inv_mul_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Units.norm_inv_mul_sub_one_le

/-! ### `ForMathlib.Analysis.Normed.Ring.Units` -/

/--
info: 'Units.unitOrOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Units.unitOrOne

/--
info: 'Units.val_unitOrOne_of_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Units.val_unitOrOne_of_isUnit

/--
info: 'Units.unitOrOne_of_not_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Units.unitOrOne_of_not_isUnit

/--
info: 'Units.unitOrOne_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Units.unitOrOne_val

/--
info: 'Units.unitOrOne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Units.unitOrOne_one

/--
info: 'Units.val_unitOrOne_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Units.val_unitOrOne_eventuallyEq

/--
info: 'analyticAt_val_unitOrOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms analyticAt_val_unitOrOne

/-! ### `ForMathlib.Analysis.SpecialFunctions.Gaussian.Analytic` -/

/--
info: 'Matrix.PosDef.integral_exp_neg_dotProduct_mulVec_div_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.PosDef.integral_exp_neg_dotProduct_mulVec_div_two

/--
info: 'QuadraticMap.PosDef.integral_exp_neg_div_two_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.PosDef.integral_exp_neg_div_two_eq

/--
info: 'AnalyticAt.integral_exp_neg_div_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticAt.integral_exp_neg_div_two

/-! ### `ForMathlib.Analysis.SpecialFunctions.Gaussian.Constrained` -/

/--
info: 'LinearMap.constrainedGaussianIntegral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.constrainedGaussianIntegral

/--
info: 'LinearMap.constrainedGaussianIntegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.constrainedGaussianIntegral_eq

/--
info: 'LinearMap.constrainedGaussianIntegral_eq_of_coprod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.constrainedGaussianIntegral_eq_of_coprod

/--
info: 'LinearMap.constrainedGaussianIntegral_eq_of_isSymmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.constrainedGaussianIntegral_eq_of_isSymmetric

/--
info: 'LinearMap.constrainedGaussianIntegral_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.constrainedGaussianIntegral_pos

/--
info: 'LinearMap.constrainedGaussianIntegral_eq_of_triangular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.constrainedGaussianIntegral_eq_of_triangular

/--
info: 'LinearMap.constrainedGaussianIntegral_eq_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.constrainedGaussianIntegral_eq_of_equiv

/-! ### `ForMathlib.Analysis.SpecialFunctions.Gaussian.Determinant` -/

/--
info: 'LinearMap.IsPositive.integral_exp_neg_inner_div_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.IsPositive.integral_exp_neg_inner_div_two

/-! ### `ForMathlib.Analysis.SpecialFunctions.Gaussian.Splitting` -/

/--
info: 'QuadraticForm.integral_exp_neg_half_apply_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.integral_exp_neg_half_apply_add

/-! ### `ForMathlib.Analysis.SpecialFunctions.MayerExpansion` -/

/--
info: 'NormedSpace.exp_sum_eq_sum_powerset_prod_exp_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NormedSpace.exp_sum_eq_sum_powerset_prod_exp_sub_one

/--
info: 'Complex.exp_sum_eq_sum_powerset_prod_exp_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Complex.exp_sum_eq_sum_powerset_prod_exp_sub_one

/--
info: 'Complex.integral_exp_ofReal_mul_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Complex.integral_exp_ofReal_mul_mul

/--
info: 'Complex.setIntegral_pi_Icc_exp_sum_mul_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Complex.setIntegral_pi_Icc_exp_sum_mul_prod

/-! ### `ForMathlib.Analysis.SpecialFunctions.MeanExp` -/

/--
info: 'Complex.exp_neg_div_two_le_re_mean_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Complex.exp_neg_div_two_le_re_mean_exp

/--
info: 'Complex.norm_mean_exp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Complex.norm_mean_exp_le

/--
info: 'Complex.norm_log_mean_exp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Complex.norm_log_mean_exp_le

/--
info: 'Complex.re_mean_exp_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Complex.re_mean_exp_pos

/--
info: 'Complex.im_mean_exp_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Complex.im_mean_exp_eq_zero

/--
info: 'Complex.differentiableOn_log_mean_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Complex.differentiableOn_log_mean_exp

/-! ### `ForMathlib.Analysis.SpecificLimits.Normed` -/

/--
info: 'hasSum_pow_natAbs_of_abs_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_pow_natAbs_of_abs_lt_one

/--
info: 'summable_pow_natAbs_of_abs_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms summable_pow_natAbs_of_abs_lt_one

/--
info: 'tsum_pow_natAbs_of_abs_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tsum_pow_natAbs_of_abs_lt_one
