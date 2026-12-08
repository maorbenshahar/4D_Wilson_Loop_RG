import CoreLean.WilsonLoop.Core.ExactDecomposition

/-!
# Axiom guards: the one-loop analysis at zero coupling

`#guard_msgs` checks of `#print axioms` for the one-loop analysis of the coefficients at zero
coupling (Supplement `S-sec:zero-coupling`): the exact decomposition of the one-loop factor of an
average into the functionals of the levels (`S-sec:exact-decomposition`,
`Core/ExactDecomposition.lean`).  The guards which record `sorryAx` are those of the exact
decomposition, Supplement `S-prop:exact-decomposition` (`IsLinearGaugeSetting.log_oneLoopFactor`),
which remains to be proved, and of the two parts of `S-cor:one-step`, which rest on it.  The guards
are grouped by the module which declares the result; each fails the build if the list of axioms of
the declaration changes.
-/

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
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.log_oneLoopFactor' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.log_oneLoopFactor

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.levelForm_levelForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.levelForm_levelForm

/--
info: 'CoreLean.WilsonLoop.IsLinearGaugeSetting.log_oneLoopFactor_step' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLinearGaugeSetting.log_oneLoopFactor_step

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
info: 'CoreLean.WilsonLoop.sum_log_oneLoopFactor' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_log_oneLoopFactor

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
