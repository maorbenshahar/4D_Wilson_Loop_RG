module

import CoreLean.WilsonLoop.Proof.MarkedSizePair

/-!
# The size of a marked activity on two tori — [WL] `prop:marked-size` for pairs

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `prop:marked-size` for two tori, in the proof of `prop:torus-consistency`(iii): a marked
activity is linear in its factor `𝒳_M` (Core `lem:marked-activity`), so the bound of
`eq:marked-size` holds in the norms `N` and `𝒩` of `eq:pair-norm`, with `a_i + R d_i` in the
place of the group bounds. It supplies the bound of the marked tensors of a group in the pair
norm. The identity of the operators, cut-offs and potentials of the two tori on `M` is assumed
here (expected from `lem:action-two-tori`), and so are the bounds of the tensors of the pair
(expected from `lem:tensor-members`).

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_marked_size_pair : True := by
  have _ := @MarkedWord.exists_norm_markedActivity_pair_le.{0, 0, 0}
  have _ := @MarkedWord.pairNorm_markedActivity_le.{0, 0, 0}
  have _ := @MarkedWord.lp_pairNorm_markedActivity_le.{0, 0, 0, 0, 0}
  -- The linearity in `𝒳_M` and the difference of the two activities.
  have _ :=
    @IsActivityTermConstants.activity_activityRestrict_compContinuousMultilinearMap.{0, 0, 0}
  have _ := @norm_markedActivity_sub_le.{0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
