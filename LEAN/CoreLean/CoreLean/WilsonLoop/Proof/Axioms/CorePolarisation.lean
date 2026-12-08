import CoreLean.WilsonLoop.Core.Polarisation
import CoreLean.WilsonLoop.Core.PolarisationSymmetry

/-!
# Axiom guards: the polarisation and its coefficient

`#guard_msgs` checks of `#print axioms` for the polarisation of a function of the unit fields
(Core `def:polarisation`): the second derivative `Π`, the coefficients `Π(b, b')` of the bonds and
their decomposition along the trace form for a gauge invariant function, the kernel `Π_{μν}(x)`
and the coefficient `β` of the torus (`eq:coefficient`, [WL] `eq:polarisation-coefficient`), their
symmetries (`prop:polarisation`(ii)), and the bridge to upstream's moment algebra
(`Core/Polarisation.lean`); the action of the symmetries of the lattice on the unit fields and
the invariance `Π(hb, hb') = Π(b, b')` (`Core/PolarisationSymmetry.lean`).  The guards are
grouped by the module which declares the result; each fails the build if the list of axioms of
the declaration changes.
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

/--
info: 'CoreLean.WilsonLoop.planeWave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.planeWave

/--
info: 'CoreLean.WilsonLoop.planeWave_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.planeWave_apply

/--
info: 'CoreLean.WilsonLoop.planeWave_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.planeWave_zero

/--
info: 'CoreLean.WilsonLoop.momentum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.momentum

/--
info: 'CoreLean.WilsonLoop.abs_momentum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.abs_momentum_le

/--
info: 'CoreLean.WilsonLoop.momentum_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.momentum_eq_zero_iff

/--
info: 'CoreLean.WilsonLoop.planeWave_apply_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.planeWave_apply_eq_exp

/--
info: 'CoreLean.WilsonLoop.polarisationSymbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationSymbol

/--
info: 'CoreLean.WilsonLoop.polarisationSymbol_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationSymbol_apply

/--
info: 'CoreLean.WilsonLoop.polarisationSymbol_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationSymbol_one

/--
info: 'CoreLean.WilsonLoop.polarisationSymbol_add_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationSymbol_add_const

/--
info: 'CoreLean.WilsonLoop.polarisationSymbol_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationSymbol_add

/-! ### `Core.PolarisationSymmetry` -/

/--
info: 'CoreLean.WilsonLoop.orientedVal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.orientedVal

/--
info: 'CoreLean.WilsonLoop.orientedVal_mk_true' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.orientedVal_mk_true

/--
info: 'CoreLean.WilsonLoop.orientedVal_rev' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.orientedVal_rev

/--
info: 'CoreLean.WilsonLoop.orientedVal_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.orientedVal_congr

/--
info: 'CoreLean.WilsonLoop.orientedVal_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.orientedVal_smul

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.orientedVal_bond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.orientedVal_bond

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.fieldEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.fieldEquiv

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.fieldEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.fieldEquiv_apply

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.fieldEquiv_apply_imageBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.fieldEquiv_apply_imageBond

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.orientedVal_fieldEquiv_bond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.orientedVal_fieldEquiv_bond

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.fieldEquiv_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.fieldEquiv_mul

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.fieldEquiv_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.fieldEquiv_one

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.fieldEquiv_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.fieldEquiv_translation

/--
info: 'CoreLean.WilsonLoop.PairOn.transport_ofConfig_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.transport_ofConfig_one

/--
info: 'CoreLean.WilsonLoop.PairOn.transport_ofConfig_one_lieSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.transport_ofConfig_one_lieSpace

/--
info: 'CoreLean.WilsonLoop.polarisationCoeff_latticeSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationCoeff_latticeSymm

/--
info: 'CoreLean.WilsonLoop.polarisationCoeffBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationCoeffBond

/--
info: 'CoreLean.WilsonLoop.polarisationCoeffBond_mk_true' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationCoeffBond_mk_true

/--
info: 'CoreLean.WilsonLoop.polarisationCoeffBond_rev_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationCoeffBond_rev_left

/--
info: 'CoreLean.WilsonLoop.polarisationCoeffBond_rev_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationCoeffBond_rev_right

/--
info: 'CoreLean.WilsonLoop.polarisationCoeffBond_latticeSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationCoeffBond_latticeSymm

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.bondPerm_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.bondPerm_translation

/--
info: 'CoreLean.WilsonLoop.orientedVal_mk_false' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.orientedVal_mk_false

/--
info: 'CoreLean.WilsonLoop.orientedVal_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.orientedVal_zero

/--
info: 'CoreLean.WilsonLoop.orientedVal_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.orientedVal_add

/--
info: 'CoreLean.WilsonLoop.orientedVal_neg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.orientedVal_neg

/--
info: 'CoreLean.WilsonLoop.orientedVal_const_smul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.orientedVal_const_smul

/--
info: 'CoreLean.WilsonLoop.orientedValL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.orientedValL

/--
info: 'CoreLean.WilsonLoop.orientedValL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.orientedValL_apply

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.fieldEquivHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.fieldEquivHom

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.fieldEquivHom_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.fieldEquivHom_apply

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.fieldEquiv_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.fieldEquiv_inv

/--
info: 'CoreLean.WilsonLoop.polarisationCoeffBond_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polarisationCoeffBond_comm
