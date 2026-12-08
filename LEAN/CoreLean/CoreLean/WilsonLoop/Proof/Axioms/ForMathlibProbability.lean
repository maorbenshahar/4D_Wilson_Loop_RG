import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexGaussian
import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianForm

/-!
# Axiom guards: general lemmas, probability

`#guard_msgs` checks of `#print axioms` for the results of the folder `Probability/` of
`CoreLean/WilsonLoop/ForMathlib/`, lemmas within Mathlib's scope which Mathlib does not state.
The guards are grouped by the module which declares the result; each fails the build if the list
of axioms of the declaration changes.
-/

/-! ### `ForMathlib.Probability.ComplexGaussian` -/

/--
info: 'ContinuousLinearMap.IsRePosDef.re_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.IsRePosDef.re_nonneg

/--
info: 'ContinuousLinearMap.convex_setOf_isSymmForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.convex_setOf_isSymmForm

/--
info: 'ContinuousLinearMap.convex_setOf_isRePosDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.convex_setOf_isRePosDef

/--
info: 'ContinuousLinearMap.injective_complexDualMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.injective_complexDualMap

/--
info: 'ContinuousLinearMap.isInvertible_complexDualMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.isInvertible_complexDualMap

/--
info: 'ContinuousLinearMap.complexInvForm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.complexInvForm_eq

/--
info: 'ContinuousLinearMap.complexInvForm_complexDualMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.complexInvForm_complexDualMap

/--
info: 'ProbabilityTheory.convex_complexGaussianForms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.convex_complexGaussianForms

/--
info: 'ProbabilityTheory.complexGaussianIntegral_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianIntegral_smul

/--
info: 'ProbabilityTheory.complexGaussianRoot_smul_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianRoot_smul_measure

/--
info: 'ProbabilityTheory.complexGaussianIntegral_smul_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianIntegral_smul_measure

/--
info: 'ProbabilityTheory.complexGaussianIntegral_addHaar_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianIntegral_addHaar_eq

/--
info: 'ProbabilityTheory.complexGaussianRoot_of_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianRoot_of_real

/--
info: 'ProbabilityTheory.complexGaussianIntegral_eq_integral_tilted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianIntegral_eq_integral_tilted

/--
info: 'ProbabilityTheory.complexGaussianIntegral_eq_integral_gaussianOfForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianIntegral_eq_integral_gaussianOfForm

/--
info: 'ContinuousLinearMap.IsSymmForm.bilinearComp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.IsSymmForm.bilinearComp

/--
info: 'ContinuousLinearMap.IsRePosDef.bilinearComp_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.IsRePosDef.bilinearComp_of_injective

/--
info: 'ContinuousLinearMap.complexInvForm_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.complexInvForm_smul

/--
info: 'ContinuousLinearMap.complexInvForm_ofReal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.complexInvForm_ofReal_eq

/--
info: 'ContinuousLinearMap.continuous_complexInvForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.continuous_complexInvForm

/--
info: 'QuadraticMap.complexForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.complexForm

/--
info: 'QuadraticMap.complexForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.complexForm_apply

/--
info: 'QuadraticMap.complexForm_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.complexForm_apply_self

/--
info: 'QuadraticMap.isSymmForm_complexForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.isSymmForm_complexForm

/--
info: 'QuadraticMap.PosDef.isRePosDef_complexForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.PosDef.isRePosDef_complexForm

/--
info: 'QuadraticMap.complexForm_bilinearComp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.complexForm_bilinearComp

/--
info: 'ProbabilityTheory.bilinearComp_mem_complexGaussianForms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.bilinearComp_mem_complexGaussianForms

/--
info: 'QuadraticMap.PosDef.complexForm_mem_complexGaussianForms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.PosDef.complexForm_mem_complexGaussianForms

/--
info: 'ProbabilityTheory.integral_cexp_smul_eq_inv_smul_complexGaussianIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.integral_cexp_smul_eq_inv_smul_complexGaussianIntegral

/--
info: 'ProbabilityTheory.complexGaussianRoot_pos_of_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.complexGaussianRoot_pos_of_real

/--
info: 'QuadraticMap.complexForm_apply_eq_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.complexForm_apply_eq_comp

/--
info: 'QuadraticMap.PosDef.complexInvForm_complexForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.PosDef.complexInvForm_complexForm

/--
info: 'QuadraticMap.complexForm_bilinearComp_flip_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.complexForm_bilinearComp_flip_apply

/-! ### `ForMathlib.Probability.GaussianForm` -/

/--
info: 'ProbabilityTheory.gaussianOfForm_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.gaussianOfForm_def

/--
info: 'ProbabilityTheory.integral_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.integral_gaussianOfForm

/--
info: 'ProbabilityTheory.gaussianOfForm_of_not_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.gaussianOfForm_of_not_integrable

/--
info: 'ProbabilityTheory.integrable_exp_neg_half_of_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.integrable_exp_neg_half_of_posDef

/--
info: 'ProbabilityTheory.tilted_eq_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.tilted_eq_gaussianOfForm

/--
info: 'ProbabilityTheory.withDensity_eq_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.withDensity_eq_gaussianOfForm

/--
info: 'ProbabilityTheory.isProbabilityMeasure_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.isProbabilityMeasure_gaussianOfForm

/--
info: 'ProbabilityTheory.integral_exp_associated_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.integral_exp_associated_gaussianOfForm

/--
info: 'ProbabilityTheory.map_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.map_gaussianOfForm

/--
info: 'ProbabilityTheory.integral_exp_associated_smul_gaussianOfForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.integral_exp_associated_smul_gaussianOfForm
