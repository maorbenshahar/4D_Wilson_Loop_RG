module

import CoreLean.WilsonLoop.Proof.HistoryJointLaw
import CoreLean.WilsonLoop.Proof.OperationFactorBackground

/-!
# Inputs of the summed loop — Supplement `prop:ensemble-operation`

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments): the comparison of two loops on
sums of terms, tested on the key of a term, its block field and its background. The group is cited
in `exists_isFullyDressedLoop_newLoop_inputs_retained_marks`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Supplement `prop:ensemble-operation`, Core `thm:step-density`, `def:density`(i). The joint law
of a loop with the key, the block field and the background, key by key; the background determines
the live data and the block field on the terms of a run, before and after the operation; the
densities of order `0` agree. Nothing is claimed here on how a step or an operation changes the
law. Where the integrand of a term does not vanish, the products of the operation (Core
`eq:operation-factors`) are functions of its background and its outer variables, and the outer
variables of the terms of a run are `0`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_joint_law : True := by
  have _ := @TermExpansion.sameKeyLaw_iff.{0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @TermExpansion.isSummedLoop_iff_sameKeyLaw.{0, 0, 0, 0, 0}
  have _ := @TermExpansion.SameKeyLaw.refl.{0, 0, 0, 0, 0}
  have _ := @TermExpansion.SameKeyLaw.symm.{0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @TermExpansion.SameKeyLaw.trans.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @CoreTerm.measurable_blockBackground
  have _ := @MarkedDensity.SameJointLaw.sameLabelMasses
  have _ := @MarkedDensity.not_sameJointLaw_one_zero
  -- The live data and the block field from the background, and the converse.
  have _ := @Label.measurable_liveData
  have _ := @CoreTerm.BackgroundHasData.liveData_averages
  have _ := @CoreTerm.BackgroundHasData.fieldAverage_eq
  have _ := @CoreTerm.backgroundField_eq_liveData
  have _ := @RunData.backgroundHasData_fresh
  have _ := @backgroundHasData_historyDensity_of_lt
  have _ := @backgroundHasData_historyDensity_of_isTestedOperationNumbers
  -- The start of the two runs.
  have _ := @key_markedHistory
  have _ := @density_markedHistory
  have _ := @HistoryRun.IsWL.markedHistory_zero
  -- The products of the operation from the background and the outer variables.
  have _ := @CoreTerm.operationFactor_eq_background
  have _ := @CoreTerm.operationGaugeFactor_eq_background
  have _ := @CoreTerm.operationAverageFactor_eq_background
  have _ := @RunData.operationFactor_fresh_eq_background
  have _ := @RunData.operationFactor_run_eq_background
  have _ := @Label.stageOuterTest_zero_eq_one_and_eq_zero
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
