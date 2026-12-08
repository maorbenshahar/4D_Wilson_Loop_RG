import CoreLean.WilsonLoop.Core.HistoryFactor
import CoreLean.WilsonLoop.Core.TermConstruction
import CoreLean.WilsonLoop.Core.TermState

/-!
# Axiom guards: CoreTermState

The guards of the states of the terms of a density and of the factors read off them:

* the states of the terms, their measurable space and the measurability of their components
  (`Core/TermState.lean`);
* the terms built from the components of their states, or with a replaced or multiplied integrand
  (`Core/TermConstruction.lean`);
* the factor `exp(c A(φ_n, U_n))` of a history ([WL] `eq:history-factor`), the terms and the
  densities multiplied by it (`Core/HistoryFactor.lean`).

The guards are grouped by the module which declares the result; each fails the build if the list
of axioms of the declaration changes.
-/

/-! ### `Core.HistoryFactor` -/

/--
info: 'CoreLean.WilsonLoop.CoreTerm.measurable_historyFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.measurable_historyFactor

/--
info: 'CoreLean.WilsonLoop.CoreTerm.historyFactor_eq_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.historyFactor_eq_ofReal

/--
info: 'CoreLean.WilsonLoop.CoreTerm.historyFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.historyFactor_pos

/--
info: 'CoreLean.WilsonLoop.CoreTerm.historyFactor_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.historyFactor_zero

/--
info: 'CoreLean.WilsonLoop.CoreTerm.historyFactor_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.historyFactor_add

/--
info: 'CoreLean.WilsonLoop.CoreTerm.mulFactor_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.mulFactor_zero

/--
info: 'CoreLean.WilsonLoop.CoreTerm.mulFactor_mulFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.mulFactor_mulFactor

/--
info: 'CoreLean.WilsonLoop.CoreTerm.isPositive_mulFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.isPositive_mulFactor

/--
info: 'CoreLean.WilsonLoop.Density.mulFactor_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Density.mulFactor_zero

/--
info: 'CoreLean.WilsonLoop.Density.mulFactor_mulFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Density.mulFactor_mulFactor

/--
info: 'CoreLean.WilsonLoop.Density.isPositive_mulFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Density.isPositive_mulFactor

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

/--
info: 'CoreLean.WilsonLoop.CoreTerm.history_withIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.history_withIntegrand

/--
info: 'CoreLean.WilsonLoop.CoreTerm.history_mulIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.history_mulIntegrand

/--
info: 'CoreLean.WilsonLoop.CoreTerm.formation_withIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.formation_withIntegrand

/--
info: 'CoreLean.WilsonLoop.CoreTerm.formation_mulIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.formation_mulIntegrand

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
