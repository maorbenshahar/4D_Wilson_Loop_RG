import CoreLean.WilsonLoop.Core.OneLoopLipschitz
import CoreLean.WilsonLoop.Core.MomentumDist
import CoreLean.WilsonLoop.Core.SecondOrderVanishing
import CoreLean.WilsonLoop.Core.SymbolBridges

/-!
# Axiom guards: the symbols of the one-loop analysis

`#guard_msgs` checks of `#print axioms` for the results of Supplement `S-sec:symbols` on the
symbols of the one-loop analysis: their second-order vanishing (`S-lem:second-order-vanishing`,
`Core/SecondOrderVanishing.lean`), the bridges of the symbols to upstream's momenta and signed
permutations (`Core/SymbolBridges.lean`), the distance `d(q)` of a momentum to `2π ℤ^d`
(`Core/MomentumDist.lean`), and the bounds on the one-loop integrals (`S-lem:one-loop-lipschitz`,
`Core/OneLoopLipschitz.lean`).  The guards are grouped by the module which declares the result;
each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.MomentumDist` -/

/--
info: 'CoreLean.WilsonLoop.momentumDist_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.momentumDist_nonneg

/--
info: 'CoreLean.WilsonLoop.momentumDist_add_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.momentumDist_add_of_mem

/--
info: 'CoreLean.WilsonLoop.momentumDist_of_mem_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.momentumDist_of_mem_cube

/--
info: 'CoreLean.WilsonLoop.momentumDist_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.momentumDist_le_norm

/--
info: 'CoreLean.WilsonLoop.momentumDist_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.momentumDist_zero

/--
info: 'CoreLean.WilsonLoop.momentumDist_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.momentumDist_neg

/--
info: 'CoreLean.WilsonLoop.momentumDist_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.momentumDist_pos_iff

/--
info: 'CoreLean.WilsonLoop.momentumDist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.momentumDist_le

/--
info: 'CoreLean.WilsonLoop.lipschitzWith_momentumDist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lipschitzWith_momentumDist

/--
info: 'CoreLean.WilsonLoop.momentumDist_sub_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.momentumDist_sub_norm_le

/--
info: 'CoreLean.WilsonLoop.continuous_momentumDist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuous_momentumDist

/--
info: 'CoreLean.WilsonLoop.setIntegral_cube_comp_momentumDist_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.setIntegral_cube_comp_momentumDist_add

/--
info: 'CoreLean.WilsonLoop.integrableOn_cube_comp_momentumDist_add_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.integrableOn_cube_comp_momentumDist_add_iff

/--
info: 'CoreLean.WilsonLoop.ae_restrict_cube_momentumDist_add_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ae_restrict_cube_momentumDist_add_pos

/-! ### `Core.OneLoopLipschitz` -/

/--
info: 'CoreLean.WilsonLoop.oneLoopConst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.oneLoopConst_nonneg

/--
info: 'CoreLean.WilsonLoop.oneLoopConst_fin_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.oneLoopConst_fin_four

/--
info: 'CoreLean.WilsonLoop.IsOneLoopIntegrand.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsOneLoopIntegrand.nonneg

/--
info: 'CoreLean.WilsonLoop.IsOneLoopIntegrand.integrableOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsOneLoopIntegrand.integrableOn

/--
info: 'CoreLean.WilsonLoop.IsOneLoopIntegrand.norm_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsOneLoopIntegrand.norm_integral_le

/--
info: 'CoreLean.WilsonLoop.IsOneLoopIntegrand.norm_integral_sub_integral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsOneLoopIntegrand.norm_integral_sub_integral_le

/--
info: 'CoreLean.WilsonLoop.IsOneLoopIntegrand.norm_integral_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsOneLoopIntegrand.norm_integral_sum_le

/--
info: 'CoreLean.WilsonLoop.IsOneLoopIntegrand.norm_integral_sum_sub_integral_sum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsOneLoopIntegrand.norm_integral_sum_sub_integral_sum_le

/--
info: 'CoreLean.WilsonLoop.IsOneLoopIntegrand.norm_integral_sum_le_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsOneLoopIntegrand.norm_integral_sum_le_card

/--
info: 'CoreLean.WilsonLoop.IsOneLoopIntegrand.norm_integral_sum_sub_integral_sum_le_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsOneLoopIntegrand.norm_integral_sum_sub_integral_sum_le_card

/-! ### `Core.SecondOrderVanishing` -/

/--
info: 'CoreLean.WilsonLoop.pureGaugeAmplitude_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.pureGaugeAmplitude_single

/--
info: 'CoreLean.WilsonLoop.AnnihilatesPureGaugeNearZero.apply_zero_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AnnihilatesPureGaugeNearZero.apply_zero_eq_zero

/--
info: 'CoreLean.WilsonLoop.AnnihilatesPureGauge.apply_zero_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AnnihilatesPureGauge.apply_zero_eq_zero

/--
info: 'CoreLean.WilsonLoop.AnnihilatesPureGauge.norm_le_of_norm_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AnnihilatesPureGauge.norm_le_of_norm_sub_le

/--
info: 'CoreLean.WilsonLoop.IsSignedPermCovariant.isReflectionCovariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsSignedPermCovariant.isReflectionCovariant

/--
info: 'CoreLean.WilsonLoop.IsReflectionCovariant.fderiv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsReflectionCovariant.fderiv_eq_zero

/--
info: 'CoreLean.WilsonLoop.AnnihilatesPureGaugeNearZero.norm_le_of_isReflectionCovariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AnnihilatesPureGaugeNearZero.norm_le_of_isReflectionCovariant

/--
info: 'CoreLean.WilsonLoop.AnnihilatesPureGauge.norm_le_of_isSignedPermCovariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AnnihilatesPureGauge.norm_le_of_isSignedPermCovariant

/-! ### `Core.SymbolBridges` -/

/--
info: 'CoreLean.WilsonLoop.pureGaugeAmplitude_apply_eq_d1sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.pureGaugeAmplitude_apply_eq_d1sym

/--
info: 'CoreLean.RetainedSmallField.SignedPerm.toSignedPerm_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.SignedPerm.toSignedPerm_injective

/--
info: 'CoreLean.RetainedSmallField.SignedPerm.sgn_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.SignedPerm.sgn_eq

/--
info: 'CoreLean.RetainedSmallField.SignedPerm.apply_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.SignedPerm.apply_eq

/--
info: 'CoreLean.RetainedSmallField.SignedPerm.linearPart_signedPerm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.SignedPerm.linearPart_signedPerm
