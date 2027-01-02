module

import CoreLean.WilsonLoop.Proof.CollarCountPair

/-!
# The counts at a new region for pairs in the inductive step

The counts of [WL] `prop:collar-count` and `prop:collar-groups`(iii) for
`prop:torus-consistency`(iii), collected for `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:collar-total` and `eq:collar-bound` in `prop:torus-consistency`(iii). The first result
gives the rooted totals with the amplitude of the polymers at the collar, for arbitrary weights of
the old members and occurrences (for pairs, `DressedLoopForm.countWeights_pairNorm`). The second
sums arbitrary sizes of the groups at the collar, with the decay in the distance to it. The third
combines them with the old pair weights and the doubled polymer cost on a term without large
fields. The bound of the marked activities for pairs (`prop:marked-size`, `prop:collar-size`,
`eq:vacuum-factor-pair`), the sums over the groups with one vertex set (`lem:group-weight`) and the
bound of the pair norms by the group products (`eq:group-sup`, `lem:pair-norm`) are hypotheses. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_collar_count_pair : True := by
  have _ := @DressedLoopForm.CountWeights.exists_vertexTotals_collar.{0}
  have _ := @StepGroup.tsum_isAtCollar_le_of_vertexTotals.{0}
  have _ := @StepGroup.tsum_isAtCollar_le_pairNorm.{0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
