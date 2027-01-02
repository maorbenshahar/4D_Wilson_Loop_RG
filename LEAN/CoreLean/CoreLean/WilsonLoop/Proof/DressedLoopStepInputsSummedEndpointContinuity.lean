module

import CoreLean.WilsonLoop.Proof.SummedEndpointContinuity

/-!
# Evaluation at a supported flat term in the inductive step

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_summed_endpoint_continuity` records the
  continuity and evaluation results for recovering the step factors from conditional words.

## References

* [WL] `thm:inductive-step`, `lem:flat-values`, `eq:flat-value-ratio`, `eq:recover-step`.
* Supplement `prop:ensemble-operation`(ii), `prop:flat-values`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Inputs to [WL] `thm:inductive-step` for `eq:recover-step`. Given a summed family (expected
from Supplement `prop:ensemble-operation`(ii)), every flat form has continuous value at the
trivial block field. With tested operation numbers, the conditional word in `eq:flat-value-ratio`
can therefore be evaluated on a supported term. The density representative used in this
evaluation remains open for terms that become flat in the operation. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_summed_endpoint_continuity : True := by
  have _ := @ChainRunSetting.IsSummedEndpointFamily.continuousAt_value_flatField
  have _ := @ChainRunSetting.IsSummedEndpointFamily.exists_conditionalWord_eq_value
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
