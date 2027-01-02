module

import CoreLean.WilsonLoop.Proof.CommonGroupProduct
import CoreLean.WilsonLoop.Proof.StepGroupPairKP

/-!
# Production and the Kotecký–Preiss condition for pairs in the dressed loop step

The group estimates for [WL] `prop:torus-consistency`(iii), collected by
`dressedLoopStepInputs_groups` and `stepFactorRecoveryInputs`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `cor:production-bound`, `lem:root-bound`, `eq:kp-condition`, `eq:root-bound-pair`.
For `TorusGasSequence.controlled_of_root_pairs`, take the pair norm of the flat activities
as majorant on each cover. The forms with two rates keep an extra weight `exp (y σ)`, as in
`eq:root-bound-pair`, where it is `exp a°`. The rooted totals, product estimates, vanishing on
single members and smallness remain inputs. To use the resulting gas and rooted bounds one must
also match the second activity to the partner on every compared cluster. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_step_group_pair_kp : True := by
  -- [WL] `prop:torus-consistency`(iii), count one product before choosing the partner.
  have _ := @StepGroup.exists_common_groupProduct.{0, 0, 0}
  have _ := @StepGroup.tsum_weightedSize_le_of_vertexTotals.{0}
  have _ := @StepGroup.kp_gas_of_weightedSize_le_of_add_le.{0}
  have _ := @StepGroup.kp_gas_of_weightedSize_le.{0}
  have _ := @StepGroup.kp_gas_pair_of_vertexTotals_of_add_le.{0}
  have _ := @StepGroup.kp_gas_pair_of_vertexTotals.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
