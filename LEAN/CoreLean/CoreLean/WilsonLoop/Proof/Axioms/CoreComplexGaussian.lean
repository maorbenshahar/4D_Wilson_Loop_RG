import CoreLean.WilsonLoop.Core.ComplexGaussian
import CoreLean.WilsonLoop.Core.GaussianConditioning

/-!
# Axiom guards: Gaussian measures with a complex form and conditioning

The Gaussian measure `ν_Q` of a complex form (`lem:complex-gaussian`(i)–(iii),
`Core/ComplexGaussian.lean`), and the conditioning of a Gaussian measure on a product with the
image of the standard Gaussian measure under a square root of the covariance
(`lem:gaussian-conditioning`, `Core/GaussianConditioning.lean`).  The guards are grouped by the
module which declares the result; each fails the build if the list of axioms of the declaration
changes.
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
info: 'ContinuousLinearMap.isOpen_setOf_isRePosDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.isOpen_setOf_isRePosDef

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

/-! ### `Core.GaussianConditioning` -/

/--
info: 'ProbabilityTheory.charFunDual_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.charFunDual_gaussianOfForm

/--
info: 'ProbabilityTheory.map_stdGaussian_eq_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.map_stdGaussian_eq_gaussianOfForm

/--
info: 'ProbabilityTheory.complexGaussianTiltedIntegral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianTiltedIntegral

/--
info: 'ProbabilityTheory.complexGaussianTiltedIntegral_addHaar_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianTiltedIntegral_addHaar_eq

/--
info: 'ProbabilityTheory.aestronglyMeasurable_complexGaussianTiltedIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.aestronglyMeasurable_complexGaussianTiltedIntegral

/--
info: 'ProbabilityTheory.integral_cexp_smul_eq_smul_complexGaussianTiltedIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.integral_cexp_smul_eq_smul_complexGaussianTiltedIntegral

/--
info: 'ProbabilityTheory.integral_comp_fst_gaussianOfForm_eq_integral_tilted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.integral_comp_fst_gaussianOfForm_eq_integral_tilted

/--
info: 'ProbabilityTheory.integral_comp_fst_gaussianOfForm_eq_integral_stdGaussian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.integral_comp_fst_gaussianOfForm_eq_integral_stdGaussian

/--
info: 'ProbabilityTheory.isGaussian_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.isGaussian_gaussianOfForm

/--
info: 'ProbabilityTheory.integral_id_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.integral_id_gaussianOfForm

/--
info: 'ProbabilityTheory.covarianceBilinDual_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.covarianceBilinDual_gaussianOfForm

/--
info: 'ProbabilityTheory.map_stdGaussian_eq_gaussianOfForm_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.map_stdGaussian_eq_gaussianOfForm_iff

/--
info: 'ProbabilityTheory.complexGaussianTiltedIntegral_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianTiltedIntegral_zero

/--
info: 'ProbabilityTheory.complexGaussianTiltedIntegral_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianTiltedIntegral_smul

/--
info: 'ProbabilityTheory.complexGaussianTiltedIntegral_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianTiltedIntegral_add

/--
info: 'ProbabilityTheory.complexGaussianTiltedIntegral_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianTiltedIntegral_const

/--
info: 'ProbabilityTheory.complexGaussianTiltedIntegral_complexForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianTiltedIntegral_complexForm

/--
info: 'ProbabilityTheory.norm_complexGaussianTiltedIntegral_complexForm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.norm_complexGaussianTiltedIntegral_complexForm_le

/--
info: 'QuadraticMap.PosDef.complexGaussianTiltedIntegral_eq_integral_sub_schurShift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.PosDef.complexGaussianTiltedIntegral_eq_integral_sub_schurShift
