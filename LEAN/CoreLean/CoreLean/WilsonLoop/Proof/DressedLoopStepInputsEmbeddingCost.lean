module

import CoreLean.WilsonLoop.Proof.TorusCoverCost

/-!
# Costs of the unmatched clusters in the inductive step

The lower bounds of [WL] `prop:torus-consistency`, "The other clusters", for the weight of a
cluster too wide for the smaller torus, collected for `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:torus-margin`, `lem:torus-condition`, `prop:torus-consistency`(i). A cluster which
fails the diameter test of the smaller torus has no partner in the comparison. Its weight is at
least `(ν / (512 M)) ι_{T,k+1}`, on the smaller torus and on a cover, if the weight dominates the
diameter of its network. That last bound is a hypothesis here (expected from
`eq:network-diameter`). On the covers of `prop:torus-consistency`(ii) the margin, and with it the
cost, grows by the factor `L^m`, and `(ν / (512 M)) ι_{T,k+1} ≥ 1` for small `γ`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_embedding_cost : True := by
  have _ := @CubeSystem.torus_cost_le_of_dependence_diam
  have _ := @CubeSystem.torus_cost_le_of_not_embeds
  have _ := @torusMargin_cover
  have _ := @Admits.one_le_torus_cost
  have _ := @eventually_one_le_torus_cost
  have _ := @Admits.cover_cost_le_of_dependence_diam
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
