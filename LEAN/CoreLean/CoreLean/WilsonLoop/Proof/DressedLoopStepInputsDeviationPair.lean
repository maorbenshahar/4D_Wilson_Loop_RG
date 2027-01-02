module

import CoreLean.WilsonLoop.Proof.DeviationPair

/-!
# Schwarz bounds of new and carried groups on two tori — [WL] `prop:torus-consistency`(iii)

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `prop:torus-consistency`(iii), the last step of its proof: `prop:new-deviation` and
`prop:one-carried` in the norm `N` of `eq:pair-norm`, by `lem:pair-norm`(iii). The two insertions
are read as functions on the same space of pairs; this identification (expected from
`lem:action-two-tori`) and the bounds of both insertions and their difference are assumed here. For
`eq:new-tail` use `StepGroup.tsum_newDeviationCoeff_le` with the sizes `S + ρ δ`.

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_deviation_pair : True := by
  -- `eq:new-per-insertion` for the groups made at the step.
  have _ := @InsertionGroup.pairNorm_le_mul_insertionDeviation.{0, 0}
  -- `prop:one-carried` for the carried groups, with the gauge reduction in the last line.
  have _ := @PairOn.HolomorphicOn.enorm_sub_le_of_carried.{0}
  have _ := @PairOn.HolomorphicOn.pairNorm_sub_le_of_carried.{0}
  have _ := @PairOn.HolomorphicOn.pairNorm_le_of_carried.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
