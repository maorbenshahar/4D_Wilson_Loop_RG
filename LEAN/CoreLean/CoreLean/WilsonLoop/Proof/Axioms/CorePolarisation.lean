import CoreLean.WilsonLoop.Core.Polarisation

/-!
# Axiom guards: the polarisation and its coefficient

`#guard_msgs` checks of `#print axioms` for the polarisation of a function of the unit fields
(Core `def:polarisation`): the second derivative `Π`, the coefficients `Π(b, b')` of the bonds and
their decomposition along the trace form for a gauge invariant function, the kernel `Π_{μν}(x)`
and the coefficient `β` of the torus (`eq:coefficient`, [WL] `eq:polarisation-coefficient`), their
symmetries (`prop:polarisation`(ii)), and the bridge to upstream's moment algebra
(`Core/Polarisation.lean`).  The guards are grouped by the module which declares the result; each
fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.Polarisation` -/

/--
info: 'CoreLean.WilsonLoop.polarisation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisation

/--
info: 'CoreLean.WilsonLoop.polarisation_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisation_apply

/--
info: 'CoreLean.WilsonLoop.polarisation_eq_iteratedFDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisation_eq_iteratedFDeriv

/--
info: 'CoreLean.WilsonLoop.polarisation_eq_deriv_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisation_eq_deriv_deriv

/--
info: 'CoreLean.WilsonLoop.polarisation_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisation_comm

/--
info: 'CoreLean.WilsonLoop.polarisation_comp_continuousLinearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisation_comp_continuousLinearEquiv

/--
info: 'CoreLean.WilsonLoop.polarisation_map_of_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisation_map_of_comp_eq

/--
info: 'CoreLean.WilsonLoop.polarisation_add_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisation_add_const

/--
info: 'CoreLean.WilsonLoop.polarisation_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisation_add

/--
info: 'CoreLean.WilsonLoop.polarisationCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationCoeff

/--
info: 'CoreLean.WilsonLoop.polarisationCoeff_eq_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationCoeff_eq_of_forall

/--
info: 'CoreLean.WilsonLoop.polarisationCoeff_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationCoeff_comm

/--
info: 'CoreLean.WilsonLoop.polarisationCoeff_add_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationCoeff_add_const

/--
info: 'CoreLean.WilsonLoop.polarisationCoeff_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationCoeff_add

/--
info: 'CoreLean.WilsonLoop.permField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.permField

/--
info: 'CoreLean.WilsonLoop.permField_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.permField_apply

/--
info: 'CoreLean.WilsonLoop.permField_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.permField_single

/--
info: 'CoreLean.WilsonLoop.polarisationCoeff_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationCoeff_perm

/--
info: 'CoreLean.WilsonLoop.adField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.adField

/--
info: 'CoreLean.WilsonLoop.adField_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.adField_apply

/--
info: 'CoreLean.WilsonLoop.adField_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.adField_single

/--
info: 'CoreLean.WilsonLoop.polarisation_single_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisation_single_single

/--
info: 'CoreLean.WilsonLoop.polarisation_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisation_eq_sum

/--
info: 'CoreLean.WilsonLoop.polarisationKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationKernel

/--
info: 'CoreLean.WilsonLoop.polarisationMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationMoment

/--
info: 'CoreLean.WilsonLoop.polarisationBeta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationBeta

/--
info: 'CoreLean.WilsonLoop.translateBond' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.translateBond

/--
info: 'CoreLean.WilsonLoop.translateBond_apply' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.translateBond_apply

/--
info: 'CoreLean.WilsonLoop.polarisationCoeff_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationCoeff_translate

/--
info: 'CoreLean.WilsonLoop.polarisationKernel_add_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationKernel_add_const

/--
info: 'CoreLean.WilsonLoop.polarisationMoment_add_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationMoment_add_const

/--
info: 'CoreLean.WilsonLoop.polarisationBeta_add_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationBeta_add_const

/--
info: 'CoreLean.WilsonLoop.polarisationBeta_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationBeta_add

/--
info: 'CoreLean.WilsonLoop.fundamentalBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fundamentalBox

/--
info: 'CoreLean.WilsonLoop.mem_fundamentalBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_fundamentalBox

/--
info: 'CoreLean.WilsonLoop.liftKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.liftKernel

/--
info: 'CoreLean.WilsonLoop.liftKernel_eq_zero_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.liftKernel_eq_zero_of_notMem

/--
info: 'CoreLean.WilsonLoop.sum_fundamentalBox_liftKernel_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_fundamentalBox_liftKernel_mul

/--
info: 'CoreLean.WilsonLoop.polarisationMoment_eq_m2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationMoment_eq_m2

/--
info: 'CoreLean.WilsonLoop.sum_polarisationKernel_mul_eq_m1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_polarisationKernel_mul_eq_m1

/--
info: 'CoreLean.WilsonLoop.sum_polarisationKernel_eq_m0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_polarisationKernel_eq_m0

/--
info: 'CoreLean.WilsonLoop.polarisationBeta_eq_m2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationBeta_eq_m2

/--
info: 'CoreLean.WilsonLoop.adField_eq_lieAd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.adField_eq_lieAd

/--
info: 'CoreLean.WilsonLoop.polarisation_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisation_congr

/--
info: 'CoreLean.WilsonLoop.permField_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.permField_one

/--
info: 'CoreLean.WilsonLoop.permField_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.permField_trans

/--
info: 'CoreLean.WilsonLoop.adField_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.adField_one

/--
info: 'CoreLean.WilsonLoop.adField_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.adField_mul
