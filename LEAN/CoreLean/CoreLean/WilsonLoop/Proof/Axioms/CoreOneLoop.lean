import CoreLean.WilsonLoop.Core.AngularCoefficient
import CoreLean.WilsonLoop.Core.BubbleIntegrand
import CoreLean.WilsonLoop.Core.ExactDecomposition
import CoreLean.WilsonLoop.Core.ExactDecompositionProof
import CoreLean.WilsonLoop.Core.SecondDiffClass

/-!
# Axiom guards: the one-loop analysis at zero coupling

`#guard_msgs` checks of `#print axioms` for the one-loop analysis of the coefficients at zero
coupling (Supplement `S-sec:zero-coupling`): the exact decomposition of the one-loop factor of an
average into the functionals of the levels (`S-sec:exact-decomposition`,
`Core/ExactDecomposition.lean`), with its proof (Supplement `S-prop:exact-decomposition`,
`Core/ExactDecompositionProof.lean`) and the two parts of `S-cor:one-step`, and the continuum
bubble of `S-lem:infrared`: its homogeneous integrand and Taylor coefficient `f₂`
(`Core/BubbleIntegrand.lean`), with the angular averages and the coefficient `c = 11κ/(48π²)` of
`S-lem:angular-coefficient` (`Core/AngularCoefficient.lean`).  The guards are grouped by the
module which declares the result; each fails the build if the list of axioms of the declaration
changes.
-/

/-! ### `Core.AngularCoefficient` -/

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.integral_quadraticPart_toSphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.integral_quadraticPart_toSphere

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.convective_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.convective_apply

/--
info: 'CoreLean.WilsonLoop.transverseForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.transverseForm_apply

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.magnetic_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.magnetic_apply

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.integral_convective_quadraticPart_toSphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.integral_convective_quadraticPart_toSphere

set_option linter.style.longLine false in
/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.integral_convective_quadraticPart_toSphere_of_finrank_eq_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.integral_convective_quadraticPart_toSphere_of_finrank_eq_four

set_option linter.style.longLine false in
/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.average_convective_quadraticPart_toSphere_of_finrank_eq_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.average_convective_quadraticPart_toSphere_of_finrank_eq_four

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.logCoefficient_eq_inv_smul_average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.logCoefficient_eq_inv_smul_average

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.logCoefficient_convective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.logCoefficient_convective

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.logCoefficient_magnetic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.logCoefficient_magnetic

/--
info: 'CoreLean.WilsonLoop.feynmanLogCoefficient_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.feynmanLogCoefficient_eq

/--
info: 'CoreLean.WilsonLoop.killingConstant_smul_feynmanLogCoefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.killingConstant_smul_feynmanLogCoefficient

/--
info: 'CoreLean.WilsonLoop.log_smul_killingConstant_smul_feynmanLogCoefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.log_smul_killingConstant_smul_feynmanLogCoefficient

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.continuous_quadraticPart_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.continuous_quadraticPart_sphere

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.quadraticPart_ofSnd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.quadraticPart_ofSnd

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.integral_ofSnd_quadraticPart_toSphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.integral_ofSnd_quadraticPart_toSphere

/--
info: 'CoreLean.WilsonLoop.transverseForm_toEuclideanBilin_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.transverseForm_toEuclideanBilin_apply

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.logCoefficient_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.logCoefficient_add

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.logCoefficient_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.logCoefficient_smul

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.logCoefficient_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.logCoefficient_congr

/--
info: 'CoreLean.WilsonLoop.feynmanLogCoefficient_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.feynmanLogCoefficient_eq_sum

/-! ### `Core.BubbleIntegrand` -/

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.apply_smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.apply_smul_smul

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.integrand_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.integrand_smul_right

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.iteratedDeriv_two_integrand_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.iteratedDeriv_two_integrand_smul

set_option linter.style.longLine false in
/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.quadraticPart_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.quadraticPart_smul_left

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.quadraticPart_smul_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.quadraticPart_smul_right

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.norm_quadraticPart_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.norm_quadraticPart_le

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.setIntegral_preimage_norm_Ioo_quadraticPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.setIntegral_preimage_norm_Ioo_quadraticPart

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.quadraticPart_of_norm_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.quadraticPart_of_norm_eq_one

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.ofBilin_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.ofBilin_apply

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.integrand_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.integrand_congr

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.quadraticPart_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.quadraticPart_congr

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.coe_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.coe_add

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.coe_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.coe_smul

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.contDiffOn_integrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.contDiffOn_integrand

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.contDiffAt_integrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.contDiffAt_integrand

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.contDiffOn_quadraticPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.contDiffOn_quadraticPart

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.iteratedFDeriv_two_integrand_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.iteratedFDeriv_two_integrand_zero

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.secondCentralDiff_integrand_sub_quadraticPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.secondCentralDiff_integrand_sub_quadraticPart

set_option linter.style.longLine false in
/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.norm_secondCentralDiff_integrand_sub_quadraticPart_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.norm_secondCentralDiff_integrand_sub_quadraticPart_le

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.integrableOn_preimage_norm_quadraticPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.integrableOn_preimage_norm_quadraticPart

/--
info: 'CoreLean.WilsonLoop.BubbleNumerator.integrableOn_preimage_norm_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BubbleNumerator.integrableOn_preimage_norm_integrand

/-! ### `Core.SecondDiffClass` -/

/--
info: 'CoreLean.WilsonLoop.isSecondDiffRegion_setOf_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isSecondDiffRegion_setOf_norm_le

/--
info: 'CoreLean.WilsonLoop.isSecondDiffRegion_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isSecondDiffRegion_inner

/--
info: 'CoreLean.WilsonLoop.isSecondDiffRegion_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isSecondDiffRegion_outer

/--
info: 'CoreLean.WilsonLoop.IsSecondDiffRegion.inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsSecondDiffRegion.inter

/--
info: 'CoreLean.WilsonLoop.IsSecondDiffRegion.inter_preimage_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsSecondDiffRegion.inter_preimage_fst

/--
info: 'CoreLean.WilsonLoop.SecondDiffClassWith.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClassWith.add

/--
info: 'CoreLean.WilsonLoop.SecondDiffClassWith.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClassWith.sum

/--
info: 'CoreLean.WilsonLoop.SecondDiffClassWith.const_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClassWith.const_smul

/--
info: 'CoreLean.WilsonLoop.SecondDiffClassWith.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClassWith.congr

/--
info: 'CoreLean.WilsonLoop.SecondDiffClassWith.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClassWith.smul

/--
info: 'CoreLean.WilsonLoop.SecondDiffClassWith.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClassWith.mul

/--
info: 'CoreLean.WilsonLoop.SecondDiffClassWith.inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClassWith.inv

/--
info: 'CoreLean.WilsonLoop.SecondDiffClassWith.div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClassWith.div

/--
info: 'CoreLean.WilsonLoop.SecondDiffClassWith.of_zpow_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClassWith.of_zpow_le_mul

/--
info: 'CoreLean.WilsonLoop.SecondDiffClassWith.of_le_of_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClassWith.of_le_of_norm_le

/--
info: 'CoreLean.WilsonLoop.SecondDiffClassWith.of_le_of_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClassWith.of_le_of_le_norm

/--
info: 'CoreLean.WilsonLoop.secondDiffClassWith_const_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.secondDiffClassWith_const_step

/--
info: 'CoreLean.WilsonLoop.secondDiffClassWith_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.secondDiffClassWith_const

/--
info: 'CoreLean.WilsonLoop.secondDiffClassWith_bilin_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.secondDiffClassWith_bilin_add

/--
info: 'CoreLean.WilsonLoop.secondDiffClassWith_norm_add_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.secondDiffClassWith_norm_add_sq

/--
info: 'CoreLean.WilsonLoop.SecondDiffClassWith.of_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClassWith.of_fderiv

/--
info: 'CoreLean.WilsonLoop.SecondDiffClassWith.of_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClassWith.of_contDiff

/--
info: 'CoreLean.WilsonLoop.SecondDiffClass.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClass.sum

/--
info: 'CoreLean.WilsonLoop.SecondDiffClass.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClass.smul

/--
info: 'CoreLean.WilsonLoop.SecondDiffClass.inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClass.inv

/--
info: 'CoreLean.WilsonLoop.SecondDiffClass.div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClass.div

/--
info: 'CoreLean.WilsonLoop.SecondDiffClassWith.of_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondDiffClassWith.of_contDiffAt

/-! ### `Core.ExactDecomposition` -/

/--
info: 'CoreLean.WilsonLoop.levelFormValues' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.levelFormValues

/--
info: 'CoreLean.WilsonLoop.IsLevelForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLevelForm

/--
info: 'CoreLean.WilsonLoop.levelForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.levelForm

/--
info: 'CoreLean.WilsonLoop.levelFunctional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.levelFunctional

/--
info: 'CoreLean.WilsonLoop.IsLevelForm.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLevelForm.unique

/--
info: 'CoreLean.WilsonLoop.IsLevelForm.levelForm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLevelForm.levelForm_eq

/--
info: 'CoreLean.WilsonLoop.levelFormValues_add_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.levelFormValues_add_apply

/--
info: 'CoreLean.WilsonLoop.IsLevelForm.inner_add_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLevelForm.inner_add_apply

/--
info: 'CoreLean.WilsonLoop.exists_isLevelForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_isLevelForm

/--
info: 'CoreLean.WilsonLoop.isLevelForm_levelForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isLevelForm_levelForm

/--
info: 'CoreLean.WilsonLoop.isPositive_levelForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isPositive_levelForm

/--
info: 'CoreLean.WilsonLoop.levelForm_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.levelForm_id

/--
info: 'CoreLean.WilsonLoop.levelFunctional_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.levelFunctional_id

/--
info: 'CoreLean.WilsonLoop.oneLoopFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.oneLoopFactor

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.surjective_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.surjective_P

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.mem_range_D_of_inner_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.mem_range_D_of_inner_eq_zero

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.levelForm_comp_Dbar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.levelForm_comp_Dbar

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.inner_levelForm_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.inner_levelForm_pos

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.levelFunctional_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.levelFunctional_eq

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.levelForm_levelForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.levelForm_levelForm

/--
info: 'CoreLean.WilsonLoop.seqComp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.seqComp

/--
info: 'CoreLean.WilsonLoop.seqComp_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.seqComp_zero

/--
info: 'CoreLean.WilsonLoop.seqComp_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.seqComp_succ

/--
info: 'CoreLean.WilsonLoop.levelForm_levelForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.levelForm_levelForm

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.isLinearGaugeSetting_levelForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.isLinearGaugeSetting_levelForm

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.P_comp_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.P_comp_adjoint

/--
info: 'CoreLean.WilsonLoop.residualGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.residualGauge

/--
info: 'CoreLean.WilsonLoop.residualGauge_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.residualGauge_apply

/--
info: 'CoreLean.WilsonLoop.range_residualGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.range_residualGauge

/--
info: 'CoreLean.WilsonLoop.adjoint_comp_self_residualGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.adjoint_comp_self_residualGauge

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.injective_residualGauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.injective_residualGauge

/-! ### `Core.ExactDecompositionProof` -/

/--
info: 'CoreLean.WilsonLoop.gaugeFixedForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.gaugeFixedForm

/--
info: 'CoreLean.WilsonLoop.inner_gaugeFixedForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.inner_gaugeFixedForm

/--
info: 'CoreLean.WilsonLoop.inner_gaugeFixedForm_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.inner_gaugeFixedForm_self

/--
info: 'CoreLean.WilsonLoop.isPositive_gaugeFixedForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isPositive_gaugeFixedForm

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.exists_orthogonalGauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.exists_orthogonalGauge

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.inner_add_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.inner_add_apply

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.isLeast_inner_gaugeFixedForm_fibre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.isLeast_inner_gaugeFixedForm_fibre

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.det_compress_ker_gaugeFixedForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.det_compress_ker_gaugeFixedForm

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.det_gaugeFixedForm_eq_fibre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.det_gaugeFixedForm_eq_fibre

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.inner_pos_of_mem_ker_inf_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.inner_pos_of_mem_ker_inf_orthogonal

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.isLeast_inner_gaugeFixedForm_orbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.isLeast_inner_gaugeFixedForm_orbit

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.det_gaugeFixedForm_eq_orbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.det_gaugeFixedForm_eq_orbit

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.det_compress_range_gaugeFixedForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.det_compress_range_gaugeFixedForm

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.log_oneLoopFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.log_oneLoopFactor

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.log_oneLoopFactor_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.log_oneLoopFactor_step

/--
info: 'CoreLean.WilsonLoop.sum_log_oneLoopFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_log_oneLoopFactor
