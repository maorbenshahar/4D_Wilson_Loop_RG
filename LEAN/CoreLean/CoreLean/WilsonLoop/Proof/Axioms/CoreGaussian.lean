import CoreLean.WilsonLoop.Core.ComplexGaussian
import CoreLean.WilsonLoop.Core.FluctuationGaussian
import CoreLean.WilsonLoop.Core.FluctuationIntegral
import CoreLean.WilsonLoop.Core.GaussianFormBridge
import CoreLean.WilsonLoop.Core.GaussianNormalisation
import CoreLean.WilsonLoop.Core.GaussianNormalisationCovariance
import CoreLean.WilsonLoop.Core.RealUnitAverage
import CoreLean.WilsonLoop.Core.StepGaussian

/-!
# Axiom guards: the Gaussian measure of a form and the fluctuation fields

The results connecting the Gaussian measure `exp(-Q/2) dx / Z` of a quadratic form
(`ProbabilityTheory.gaussianOfForm`) with upstream's density measure, with Mathlib's
`multivariateGaussian` and with upstream's normalised Gaussian (`Core/GaussianFormBridge.lean`), and
the fluctuation fields `T → F` of the Core with their pairing, the operator and the covariance of a
form, its kernels and its orthonormal coordinates (`def:unit-form`(iii)); a real invertible average
on the unit lattice, its real linear maps `L q_c` of `𝔤`, and a real setting of the coordinates
(`Core/RealUnitAverage.lean`); and the Gaussian normalisation `Z^{(n)}` of a step with its closed
form (`eq:gaussian-normalisation`, `lem:zero-coupling-family`) and its positivity at the background
of a step, whose guard records `sorryAx` through `thm:unit-lattice`(i) and
`prop:unit-linearising`(iv) (`Core/GaussianNormalisation.lean`); and the splitting of the
Gaussian weight of a step into the inner field, its mean and the form of the outer field
(`lem:gaussian-splitting`, `Core/StepGaussian.lean`); and the data of a fluctuation integral with
its integral (`def:fluctuation-data`, `eq:data-integral`, `Core/FluctuationIntegral.lean`); and
the Gaussian measure `ν_Q` of a complex form (`lem:complex-gaussian`(i)–(iii),
`Core/ComplexGaussian.lean`).  The guards are grouped by the module which declares the result;
each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.ComplexGaussian` -/

/--
info: 'Module.Basis.qf_complexFormMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.qf_complexFormMatrix

/--
info: 'Module.Basis.dotProduct_complexCoords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.dotProduct_complexCoords

/--
info: 'Module.Basis.cexp_complexFormMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.cexp_complexFormMatrix

/--
info: 'Module.Basis.complexFormMatrix_mem_QSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.complexFormMatrix_mem_QSet

/--
info: 'Module.Basis.complexFormMatrix_mem_U0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.complexFormMatrix_mem_U0

/--
info: 'Module.Basis.posDef_reM_complexFormMatrix_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.posDef_reM_complexFormMatrix_sub

/--
info: 'ProbabilityTheory.isOpen_setOf_isRePosDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.isOpen_setOf_isRePosDef

/--
info: 'ProbabilityTheory.complexGaussianRoot_eq_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianRoot_eq_root

/--
info: 'ProbabilityTheory.complexGaussianIntegral_eq_integral_coords' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianIntegral_eq_integral_coords

/--
info: 'ProbabilityTheory.complexInvForm_eq_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexInvForm_eq_dotProduct

/--
info: 'ProbabilityTheory.complexGaussianIntegral_cexp_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianIntegral_cexp_neg

/--
info: 'ProbabilityTheory.complexGaussianIntegral_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianIntegral_one

/--
info: 'ProbabilityTheory.complexGaussianRoot_sq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianRoot_sq_mul

/--
info: 'ProbabilityTheory.complexGaussianRoot_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianRoot_ne_zero

/--
info: 'ProbabilityTheory.differentiableOn_complexGaussianRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.differentiableOn_complexGaussianRoot

/--
info: 'ProbabilityTheory.complexGaussianRoot_pos_of_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianRoot_pos_of_real

/--
info: 'ProbabilityTheory.exists_mem_complexGaussianForms_of_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.exists_mem_complexGaussianForms_of_real

/--
info: 'ProbabilityTheory.complexGaussianRoot_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianRoot_unique

/--
info: 'ProbabilityTheory.integrable_cexp_neg_half_sub_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.integrable_cexp_neg_half_sub_smul

/--
info: 'ProbabilityTheory.complexGaussian_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussian_bound

/--
info: 'ProbabilityTheory.differentiableAt_complexGaussianIntegral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.differentiableAt_complexGaussianIntegral

/--
info: 'ProbabilityTheory.differentiableOn_complexGaussianIntegral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.differentiableOn_complexGaussianIntegral

/--
info: 'DifferentiableOn.complexGaussianIntegral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DifferentiableOn.complexGaussianIntegral

/--
info: 'ProbabilityTheory.complexGaussianRoot_eq_root_of_orthonormal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianRoot_eq_root_of_orthonormal

/--
info: 'ProbabilityTheory.complexGaussianRoot_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianRoot_sq

/-! ### `Core.FluctuationGaussian` -/

/--
info: 'CoreLean.WilsonLoop.fluctPairing_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_apply

/--
info: 'CoreLean.WilsonLoop.fluctPairing_apply_eq_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_apply_eq_inner

/--
info: 'CoreLean.WilsonLoop.fluctPairing_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_comm

/--
info: 'CoreLean.WilsonLoop.fluctPairing_self_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_self_pos

/--
info: 'CoreLean.WilsonLoop.fluctPairing_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_nondegenerate

/--
info: 'CoreLean.WilsonLoop.fluctPairing_formOperator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_formOperator

/--
info: 'CoreLean.WilsonLoop.fluctPairing_formOperator_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_formOperator_self

/--
info: 'CoreLean.WilsonLoop.isUnit_formOperator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isUnit_formOperator

/--
info: 'CoreLean.WilsonLoop.formCovariance_eq_symmCompOfNondegenerate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.formCovariance_eq_symmCompOfNondegenerate

/--
info: 'CoreLean.WilsonLoop.formCovariance_formOperator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.formCovariance_formOperator

/--
info: 'CoreLean.WilsonLoop.formOperator_formCovariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.formOperator_formCovariance

/--
info: 'CoreLean.WilsonLoop.formCovariance_formOperator_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.formCovariance_formOperator_apply

/--
info: 'CoreLean.WilsonLoop.formOperator_formCovariance_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.formOperator_formCovariance_apply

/--
info: 'CoreLean.WilsonLoop.polar_formCovariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polar_formCovariance

/--
info: 'CoreLean.WilsonLoop.blockKernel_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockKernel_apply

/--
info: 'CoreLean.WilsonLoop.blockKernel_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockKernel_sum

/--
info: 'CoreLean.WilsonLoop.piOrthonormalCoords_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.piOrthonormalCoords_apply

/--
info: 'CoreLean.WilsonLoop.fluctPairing_eq_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_eq_dotProduct

/--
info: 'CoreLean.WilsonLoop.toMatrix'_comp_piOrthonormalCoords_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toMatrix'_comp_piOrthonormalCoords_symm

/--
info: 'CoreLean.WilsonLoop.map_gaussianOfForm_eq_multivariateGaussian_formCovariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.map_gaussianOfForm_eq_multivariateGaussian_formCovariance

/--
info: 'CoreLean.WilsonLoop.IsOrthonormalCoords.trans_funCongrLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsOrthonormalCoords.trans_funCongrLeft

/--
info: 'CoreLean.WilsonLoop.IsOrthonormalCoords.toMatrix'_comp_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsOrthonormalCoords.toMatrix'_comp_symm

/--
info: 'CoreLean.WilsonLoop.IsOrthonormalCoords.toMatrix'_formCovariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsOrthonormalCoords.toMatrix'_formCovariance

/--
info: 'CoreLean.WilsonLoop.IsOrthonormalCoords.map_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsOrthonormalCoords.map_gaussianOfForm

/--
info: 'CoreLean.WilsonLoop.isOrthonormalCoords_piOrthonormalCoords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isOrthonormalCoords_piOrthonormalCoords

/--
info: 'CoreLean.WilsonLoop.isOrthonormalCoords_repr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isOrthonormalCoords_repr

/--
info: 'CoreLean.WilsonLoop.piOrthonormalCoords_apply_eq_repr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.piOrthonormalCoords_apply_eq_repr

/--
info: 'CoreLean.WilsonLoop.fluctPairing_self_eq_sum_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_self_eq_sum_norm_sq

/--
info: 'CoreLean.WilsonLoop.formOperator_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.formOperator_map

/--
info: 'CoreLean.WilsonLoop.formCovariance_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.formCovariance_map

/--
info: 'CoreLean.WilsonLoop.norm_blockKernel_le_of_inner_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_blockKernel_le_of_inner_le

/-! ### `Core.FluctuationIntegral` -/

/--
info: 'CoreLean.WilsonLoop.DomainGeometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainGeometry

/--
info: 'CoreLean.WilsonLoop.FluctuationData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.norm_potential_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.norm_potential_le

/--
info: 'CoreLean.WilsonLoop.FluctuationData.integrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.integrand

/--
info: 'CoreLean.WilsonLoop.FluctuationData.integrand_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.integrand_apply

/--
info: 'CoreLean.WilsonLoop.FluctuationData.integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.integral

/--
info: 'CoreLean.WilsonLoop.FluctuationData.integral_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.integral_def

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.integrand_eq_zero_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.integrand_eq_zero_of_le

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.exists_norm_integrand_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.exists_norm_integrand_le

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.stronglyMeasurable_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.stronglyMeasurable_integrand

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.integrable_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.integrable_integrand

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.integrable_integrand_gaussianOfForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.integrable_integrand_gaussianOfForm

/-! ### `Core.GaussianFormBridge` -/

/--
info: 'ProbabilityTheory.gdens_toMatrix'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.gdens_toMatrix'

/--
info: 'ProbabilityTheory.integral_exp_neg_half_eq_inv_re_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.integral_exp_neg_half_eq_inv_re_root

/--
info: 'ProbabilityTheory.gaussianOfForm_eq_gaussM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.gaussianOfForm_eq_gaussM

/--
info: 'ProbabilityTheory.map_gaussianOfForm_eq_multivariateGaussian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.map_gaussianOfForm_eq_multivariateGaussian

/--
info: 'ProbabilityTheory.retainedFluctuationMeasure_eq_gaussianOfForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.retainedFluctuationMeasure_eq_gaussianOfForm

/--
info: 'Matrix.PosDef.integral_cexp_quadratic_form_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.PosDef.integral_cexp_quadratic_form_zero

/-! ### `Core.RealUnitAverage` -/

/--
info: 'CoreLean.WilsonLoop.IsRealUnitAverage.of_isNearTrivialWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealUnitAverage.of_isNearTrivialWith

/--
info: 'CoreLean.WilsonLoop.IsRealUnitAverage.mapsTo_unitQc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealUnitAverage.mapsTo_unitQc

/--
info: 'CoreLean.WilsonLoop.IsRealUnitAverage.mapsTo_inverse_unitQc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealUnitAverage.mapsTo_inverse_unitQc

/--
info: 'CoreLean.WilsonLoop.IsRealUnitAverage.unitH_apply_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealUnitAverage.unitH_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.IsRealUnitAverage.unitProj_apply_mem_lie' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealUnitAverage.unitProj_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.IsRealCoordinateSetting.of_gField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealCoordinateSetting.of_gField

/--
info: 'CoreLean.WilsonLoop.IsRealCoordinateSetting.apply_mem_carrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealCoordinateSetting.apply_mem_carrier

/--
info: 'CoreLean.WilsonLoop.IsRealCoordinateSetting.valuedIn_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealCoordinateSetting.valuedIn_lie

/--
info: 'CoreLean.WilsonLoop.IsRealCoordinateSetting.isRealUnitAverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealCoordinateSetting.isRealUnitAverage

/--
info: 'CoreLean.WilsonLoop.IsRealCoordinateSetting.unitLinearising_apply_mem_lie' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealCoordinateSetting.unitLinearising_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.IsRealUnitAverage.bijective_unitQcLie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealUnitAverage.bijective_unitQcLie

/--
info: 'CoreLean.WilsonLoop.IsRealUnitAverage.centralFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealUnitAverage.centralFactor_pos

/--
info: 'CoreLean.WilsonLoop.IsRealUnitAverage.det_unitQcLie_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealUnitAverage.det_unitQcLie_ne_zero

/-! ### `Core.GaussianNormalisation` -/

/--
info: 'CoreLean.WilsonLoop.CoordinateSets.measurePreserving_bondSplit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoordinateSets.measurePreserving_bondSplit

/--
info: 'CoreLean.WilsonLoop.unitGaussianNormalisation_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitGaussianNormalisation_pos

/--
info: 'CoreLean.WilsonLoop.val_unitConstraint_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.val_unitConstraint_apply

/--
info: 'CoreLean.WilsonLoop.lieForm_unitProjLie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieForm_unitProjLie

/--
info: 'CoreLean.WilsonLoop.unitFineForm_unitProjLie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFineForm_unitProjLie

/--
info: 'CoreLean.WilsonLoop.unitConstraint_bondSplit_symm_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitConstraint_bondSplit_symm_zero

/--
info: 'CoreLean.WilsonLoop.unitConstraint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitConstraint_eq

/--
info: 'CoreLean.WilsonLoop.unitConstraint_unitProjLie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitConstraint_unitProjLie

/--
info: 'CoreLean.WilsonLoop.bondSplit_unitProjLie_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.bondSplit_unitProjLie_fst

/--
info: 'CoreLean.WilsonLoop.unitGaussianNormalisation_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitGaussianNormalisation_eq

/--
info: 'CoreLean.WilsonLoop.unitGaussianNormalisation_pos_of_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitGaussianNormalisation_pos_of_posDef

/--
info: 'CoreLean.WilsonLoop.gaussianNormalisation_stepBackground' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.gaussianNormalisation_stepBackground

/--
info: 'CoreLean.WilsonLoop.gaussianNormalisation_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.gaussianNormalisation_eq

/--
info: 'CoreLean.WilsonLoop.gaussianNormalisation_pos_of_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.gaussianNormalisation_pos_of_posDef

/--
info: 'CoreLean.WilsonLoop.gaussianNormalisation_stepBackground_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.gaussianNormalisation_stepBackground_pos

/--
info: 'CoreLean.WilsonLoop.exists_pos_gaussianNormalisation_stepBackground' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_pos_gaussianNormalisation_stepBackground

/--
info: 'CoreLean.WilsonLoop.StepPoint.exists_isRealUnitAverage_posDef_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.exists_isRealUnitAverage_posDef_background

/-! ### `Core.GaussianNormalisationCovariance` -/

/--
info: 'CoreLean.WilsonLoop.unitConstraint_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitConstraint_gauge

/--
info: 'CoreLean.WilsonLoop.unitFineForm_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFineForm_gauge

/--
info: 'CoreLean.WilsonLoop.unitGaussianNormalisation_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitGaussianNormalisation_gauge

/--
info: 'CoreLean.WilsonLoop.gaussianNormalisation_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.gaussianNormalisation_gauge

/-! ### `Core.StepGaussian` -/

/--
info: 'CoreLean.WilsonLoop.fluctPairing_extendByZero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_extendByZero

/--
info: 'CoreLean.WilsonLoop.schurShift_extendByZero_eq_formCovariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.schurShift_extendByZero_eq_formCovariance

/--
info: 'CoreLean.WilsonLoop.schurComplement_extendByZero_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.schurComplement_extendByZero_apply

/--
info: 'CoreLean.WilsonLoop.bondInclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.bondInclusion

/--
info: 'CoreLean.WilsonLoop.injective_bondInclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.injective_bondInclusion

/--
info: 'CoreLean.WilsonLoop.extendFluct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.extendFluct

/--
info: 'CoreLean.WilsonLoop.lieForm_extendFluct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieForm_extendFluct

/--
info: 'CoreLean.WilsonLoop.lieQuadForm_comp_extendFluct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieQuadForm_comp_extendFluct

/--
info: 'CoreLean.WilsonLoop.unitRealForm_comp_extendFluct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitRealForm_comp_extendFluct

/--
info: 'CoreLean.WilsonLoop.unitInnerMean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitInnerMean

/--
info: 'CoreLean.WilsonLoop.unitOuterForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitOuterForm

/--
info: 'CoreLean.WilsonLoop.unitInnerMean_eq_unitCovariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitInnerMean_eq_unitCovariance

/--
info: 'CoreLean.WilsonLoop.unitOuterForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitOuterForm_apply

/--
info: 'CoreLean.WilsonLoop.unitRealForm_extendFluct_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitRealForm_extendFluct_add

/--
info: 'CoreLean.WilsonLoop.unitOuterForm_extendFluct_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitOuterForm_extendFluct_add

/--
info: 'CoreLean.WilsonLoop.integral_exp_neg_half_unitRealForm_extendFluct_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.integral_exp_neg_half_unitRealForm_extendFluct_add

/--
info: 'CoreLean.WilsonLoop.measurePreserving_piOrthonormalCoords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurePreserving_piOrthonormalCoords

/--
info: 'CoreLean.WilsonLoop.integral_exp_neg_half_eq_div_sqrt_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.integral_exp_neg_half_eq_div_sqrt_det

/--
info: 'CoreLean.WilsonLoop.integral_exp_neg_half_unitRealForm_extendFluct_add_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.integral_exp_neg_half_unitRealForm_extendFluct_add_eq
