import CoreLean.WilsonLoop.Core.TermConstruction
import CoreLean.WilsonLoop.Core.TermState

/-!
# Axiom guards: CoreTermState

The guards of the states of the terms of a density:

* the states of the terms, their measurable space and the measurability of their components
  (`Core/TermState.lean`);
* the terms built from the components of their states, or with a replaced or multiplied integrand
  (`Core/TermConstruction.lean`).

The guards are grouped by the module which declares the result; each fails the build if the list
of axioms of the declaration changes.
-/

/-! ### `Core.TermConstruction` -/

/--
info: 'CoreLean.WilsonLoop.CoreTerm.withIntegrand_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.withIntegrand_congr

/--
info: 'CoreLean.WilsonLoop.CoreTerm.mulIntegrand_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.mulIntegrand_congr

/--
info: 'CoreLean.WilsonLoop.CoreTerm.mulIntegrand_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.mulIntegrand_one

/--
info: 'CoreLean.WilsonLoop.CoreTerm.mulIntegrand_mulIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.mulIntegrand_mulIntegrand

/--
info: 'CoreLean.WilsonLoop.CoreTerm.isPositive_mulIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.isPositive_mulIntegrand

/-! ### `Core.TermState` -/

/--
info: 'Measurable.termStateMk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Measurable.termStateMk

/--
info: 'CoreLean.WilsonLoop.TermState.isGField_backgroundConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermState.isGField_backgroundConfig

/--
info: 'CoreLean.WilsonLoop.TermState.measurable_toProd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermState.measurable_toProd

/--
info: 'CoreLean.WilsonLoop.TermState.measurable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermState.measurable_iff

/--
info: 'CoreLean.WilsonLoop.TermState.measurable_ofProd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermState.measurable_ofProd

/--
info: 'CoreLean.WilsonLoop.TermState.measurable_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermState.measurable_data

/--
info: 'CoreLean.WilsonLoop.TermState.measurable_background' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermState.measurable_background

/--
info: 'CoreLean.WilsonLoop.TermState.measurable_fluct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermState.measurable_fluct

/--
info: 'CoreLean.WilsonLoop.TermState.measurable_pending' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermState.measurable_pending

/--
info: 'CoreLean.WilsonLoop.TermState.measurable_boundaryField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermState.measurable_boundaryField

/--
info: 'CoreLean.WilsonLoop.TermState.measurable_backgroundField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermState.measurable_backgroundField

/--
info: 'CoreLean.WilsonLoop.TermState.measurable_backgroundConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermState.measurable_backgroundConfig
