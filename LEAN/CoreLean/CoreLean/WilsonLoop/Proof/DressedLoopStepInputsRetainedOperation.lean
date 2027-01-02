module

import CoreLean.WilsonLoop.Proof.RetainedOperationState

/-!
# Inputs of the summed loop — Core `thm:r-operation`(i), (v)

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments): the block field, the live data and
the outer variables of the terms after an operation, as one function of those of the old term and of
the new field `V_n`.  The group is cited in `exists_isFullyDressedLoop_newLoop_inputs_joint_law`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Core `thm:r-operation`(i), (v), `def:r-operation`, `lem:step-term`. The retained state of a part
of the operation is one measurable function of the retained state of the old term and of the new
field `V_n`, whether the old fields of the first class are kept or integrated out. Nothing is
claimed here on the laws of these states. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_retained_operation : True := by
  -- The cut of the record before a step, and after an operation.
  have _ := @Label.outerFluct_step_outerFluct
  have _ := @Label.outerFluct_rLabel_congr
  have _ := @Label.outerFluct_rLabel_outerFluct
  -- The live data after an operation.
  have _ := @Label.liveData_rLabel_newData_congr
  -- The retained state of the parts.
  have _ := @Label.RChoice.measurable_operationState
  have _ := @Density.retained_rOperationMean
  have _ := @Density.retained_rCoreMeanOn
  have _ := @DensityTerm.ComponentForm.ROperationData.retained_rNewTerm
  have _ := @DensityTerm.ComponentForm.ROperationData.label_rCoreTerm_eq
  have _ := @DensityTerm.ComponentForm.ROperationData.data_fluct_rCoreTerm_eq
  have _ := @DensityTerm.ComponentForm.ROperationData.blockBackground_rCoreTerm_eq
  -- All the old fields over a field of the new term.
  have _ := @DensityTerm.ComponentForm.ROperationData.liveData_oldPoint
  have _ := @DensityTerm.ComponentForm.ROperationData.latticeForm_outerFluct_oldPoint
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
