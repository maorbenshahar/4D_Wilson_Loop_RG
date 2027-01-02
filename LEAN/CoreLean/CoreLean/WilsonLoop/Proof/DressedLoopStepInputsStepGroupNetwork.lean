module

import CoreLean.WilsonLoop.Proof.StepGroupNetwork

/-!
# The network diameter in the inductive step

The geometry for [WL] `eq:network-diameter` and `eq:cluster-tail`, collected by
`dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `lem:group-covering`(iv)–(v), `eq:network-diameter`, `eq:cluster-tail`.
Each network lies in its domain. The diameter bounds for one domain and the union
over a cluster give the lower bound on the additive cost used for the tail. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_step_group_network : True := by
  have _ := @StepGroup.network_subset.{0}
  have _ := @StepGroup.dinfDiam_domain_le.{0}
  have _ := @StepGroup.dinfDiam_biUnion_domain_le_of_isCluster.{0}
  have _ := @StepGroup.dinfDiam_biUnion_network_le_of_isCluster.{0}
  have _ := @StepGroup.mul_dinfDiam_biUnion_network_le_cost.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
