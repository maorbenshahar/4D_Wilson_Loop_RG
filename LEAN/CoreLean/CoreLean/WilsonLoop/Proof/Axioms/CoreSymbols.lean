import CoreLean.WilsonLoop.Core.SecondOrderVanishing
import CoreLean.WilsonLoop.Core.SymbolBridges

/-!
# Axiom guards: the symbols of the one-loop analysis

`#guard_msgs` checks of `#print axioms` for the results of Supplement `S-sec:symbols` on the
symbols of the one-loop analysis: their second-order vanishing (`S-lem:second-order-vanishing`,
`Core/SecondOrderVanishing.lean`), and the bridges of the symbols to upstream's momenta and signed
permutations (`Core/SymbolBridges.lean`).  The guards are grouped by the module which declares the
result; each fails the build if the list of axioms of the declaration changes.
-/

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
