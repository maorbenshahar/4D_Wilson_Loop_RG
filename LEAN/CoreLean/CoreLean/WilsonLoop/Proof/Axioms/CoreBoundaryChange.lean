import CoreLean.WilsonLoop.Core.BoundaryChange
import CoreLean.WilsonLoop.Core.BoundaryChangeDomain
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Function.Jacobian

/-!
# Axiom guards: CoreBoundaryChange

The guards of the change of variables near the boundary of the new region of a step of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:boundary-field`(iv), `Core/BoundaryChange.lean`):
the cut-off `φ₁`, the exponent `p` and the function `ρ`, the weights `ω_b`, the maps `ψ_b` and
`Ψ_{n+1}`, the elementary parts of `prop:boundary-change` (the dichotomy at the bonds of `𝖳`
and its consequences for the tests of the fluctuation and the region), the domains `𝒜`, `𝒜'` of
(ii) (`Core/BoundaryChangeDomain.lean`), the proposition for a step and
`eq:boundary-change-identity` (`Core/BoundaryChangeProp.lean`), and the change of variables under
a diffeomorphism of open sets (`ForMathlib/MeasureTheory/Function/Jacobian.lean`).  The guards are
grouped by the module which declares the result; each fails the build if the list of axioms of
the declaration changes.
-/

/-! ### `Core.BoundaryChange` -/

/--
info: 'CoreLean.WilsonLoop.boundaryCutoff_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryCutoff_nonneg

/--
info: 'CoreLean.WilsonLoop.boundaryCutoff_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryCutoff_le_one

/--
info: 'CoreLean.WilsonLoop.boundaryCutoff_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryCutoff_eq_zero_iff

/--
info: 'CoreLean.WilsonLoop.boundaryCutoff_eq_zero_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryCutoff_eq_zero_of_le

/--
info: 'CoreLean.WilsonLoop.boundaryCutoff_eq_one_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryCutoff_eq_one_of_le

/--
info: 'CoreLean.WilsonLoop.contDiff_boundaryCutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.contDiff_boundaryCutoff

/--
info: 'CoreLean.WilsonLoop.continuous_boundaryCutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuous_boundaryCutoff

/--
info: 'CoreLean.WilsonLoop.exists_boundaryExponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_boundaryExponent

/--
info: 'CoreLean.WilsonLoop.even_boundaryExponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.even_boundaryExponent

/--
info: 'CoreLean.WilsonLoop.boundaryExponent_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryExponent_ne_zero

/--
info: 'CoreLean.WilsonLoop.rpow_boundaryExponent_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.rpow_boundaryExponent_le

/--
info: 'CoreLean.WilsonLoop.boundaryExponent_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryExponent_le

/--
info: 'CoreLean.WilsonLoop.norm_val_le_boundaryRho' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_val_le_boundaryRho

/--
info: 'CoreLean.WilsonLoop.boundaryRho_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryRho_le

/--
info: 'CoreLean.WilsonLoop.boundaryRho_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryRho_nonneg

/--
info: 'CoreLean.WilsonLoop.contDiffAt_boundaryRho' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.contDiffAt_boundaryRho

/--
info: 'CoreLean.WilsonLoop.continuous_boundaryRho' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuous_boundaryRho

/--
info: 'CoreLean.WilsonLoop.boundaryWeight_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryWeight_of_mem

/--
info: 'CoreLean.WilsonLoop.boundaryWeight_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryWeight_of_notMem

/--
info: 'CoreLean.WilsonLoop.boundaryWeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryWeight_nonneg

/--
info: 'CoreLean.WilsonLoop.boundaryWeight_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryWeight_le_one

/--
info: 'CoreLean.WilsonLoop.boundaryWeight_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryWeight_eq_zero

/--
info: 'CoreLean.WilsonLoop.continuous_boundaryWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuous_boundaryWeight

/--
info: 'CoreLean.WilsonLoop.boundaryWeight_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryWeight_preimage

/--
info: 'CoreLean.WilsonLoop.boundaryShift_zero_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryShift_zero_weight

/--
info: 'CoreLean.WilsonLoop.expChart_smul_boundaryShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.expChart_smul_boundaryShift

/--
info: 'CoreLean.WilsonLoop.norm_val_boundaryShift_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_val_boundaryShift_sub_le

/--
info: 'CoreLean.WilsonLoop.measurable_boundaryShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_boundaryShift

/--
info: 'CoreLean.WilsonLoop.boundaryChange_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryChange_apply

/--
info: 'CoreLean.WilsonLoop.boundaryBondMap_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryBondMap_of_mem

/--
info: 'CoreLean.WilsonLoop.boundaryBondMap_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryBondMap_of_notMem

/--
info: 'CoreLean.WilsonLoop.boundaryChange_apply_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryChange_apply_of_mem

/--
info: 'CoreLean.WilsonLoop.boundaryChange_apply_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryChange_apply_of_notMem

/--
info: 'CoreLean.WilsonLoop.boundaryChange_apply_of_weight_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryChange_apply_of_weight_eq_zero

/--
info: 'CoreLean.WilsonLoop.boundaryChange_apply_of_mul_boundaryRho_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryChange_apply_of_mul_boundaryRho_le

/--
info: 'CoreLean.WilsonLoop.boundaryChange_apply_eq_or' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryChange_apply_eq_or

/--
info: 'CoreLean.WilsonLoop.measurable_boundaryChange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_boundaryChange

/--
info: 'CoreLean.WilsonLoop.Scales.fluctOnBonds_stepBoundaryChange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fluctOnBonds_stepBoundaryChange

/--
info: 'CoreLean.WilsonLoop.Scales.fluctMagnitude_stepBoundaryChange_eq_or' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fluctMagnitude_stepBoundaryChange_eq_or

/--
info: 'CoreLean.WilsonLoop.Scales.measurable_stepBoundaryChange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.measurable_stepBoundaryChange

/--
info: 'CoreLean.WilsonLoop.fluctPassProduct_stepBoundaryChange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPassProduct_stepBoundaryChange

/--
info: 'CoreLean.WilsonLoop.fluctFailProduct_stepBoundaryChange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctFailProduct_stepBoundaryChange

/--
info: 'CoreLean.WilsonLoop.CubeSystem.regionIndicator_stepBoundaryChange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.regionIndicator_stepBoundaryChange

/--
info: 'CoreLean.WilsonLoop.lt_mul_boundaryRho_of_boundaryWeight_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lt_mul_boundaryRho_of_boundaryWeight_ne_zero

/--
info: 'CoreLean.WilsonLoop.fluctMagnitude_stepBoundaryChange_eq_or_of_mem_fluctTestBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctMagnitude_stepBoundaryChange_eq_or_of_mem_fluctTestBonds

/-! ### `Core.BoundaryChangeDomain` -/

/--
info: 'CoreLean.WilsonLoop.mem_boundaryDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_boundaryDomain

/--
info: 'CoreLean.WilsonLoop.mem_boundaryPreDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_boundaryPreDomain

/--
info: 'CoreLean.WilsonLoop.mul_norm_le_of_mem_boundaryPreDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mul_norm_le_of_mem_boundaryPreDomain

/--
info: 'CoreLean.WilsonLoop.mapsTo_boundaryChange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mapsTo_boundaryChange

/--
info: 'CoreLean.WilsonLoop.mem_boundaryDomain_of_forall_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_boundaryDomain_of_forall_le

/--
info: 'CoreLean.WilsonLoop.isOpen_boundaryDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isOpen_boundaryDomain

/--
info: 'CoreLean.WilsonLoop.exists_isDiffeomorphOn_boundaryChange' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_isDiffeomorphOn_boundaryChange

/--
info: 'CoreLean.WilsonLoop.boundaryDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryDomain

/--
info: 'CoreLean.WilsonLoop.boundaryPreDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryPreDomain

/-! ### `ForMathlib.MeasureTheory.Function.Jacobian` -/

/--
info: 'IsDiffeomorphOn.integral_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.integral_image

/--
info: 'IsDiffeomorphOn.integral_eq_setIntegral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.integral_eq_setIntegral

/--
info: 'IsDiffeomorphOn.integral_smul_eq_setIntegral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsDiffeomorphOn.integral_smul_eq_setIntegral
