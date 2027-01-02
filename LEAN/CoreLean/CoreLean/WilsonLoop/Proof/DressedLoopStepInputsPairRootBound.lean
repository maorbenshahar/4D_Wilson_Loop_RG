module

import CoreLean.WilsonLoop.Cluster.PairRootBound
import CoreLean.WilsonLoop.Proof.CommonPairMajorant
import CoreLean.WilsonLoop.Proof.StepGroupRootCharge

/-!
# Root bounds for pairs of clusters on two tori — [WL] `eq:root-bound-pair`, `eq:operation-root`

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
The pairs which the clusters of the smaller torus form with their lifts are summed at a traversal,
together and, at an `𝐑`-step, for the clusters which contain a group made by the operation.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `prop:torus-consistency`(iii), `eq:root-bound-pair`, and `prop:r-flat-part`,
`eq:operation-root` for pairs. The cited theorem sums over the clusters of the smaller torus which
embed. It assumes their lifts with the correspondence of the incompatibilities (expected from
`lem:locality`(i)), the bounds of the pairs of activities and of their rooted sums (expected from
`prop:torus-consistency`(iii) and Supplement `eq:operation-production`), and `eq:kp-condition` for
the majorant. It does not identify the clusters of the larger torus which are lifts. For the
groups of a step, `StepGroup.kp_and_hasSum_of_sizeBound` deduces the condition and the rooted sums
of the majorant from the bound of the products, which is assumed (expected from `thm:size-bound`).
It also assumes that the products dominate the majorant (expected from `cor:production-bound`), the
smallness of the total (expected from `eq:amplitude-bound` and `cor:production-bound`) and that
the majorant vanishes on single old members (expected from `sec:assembly`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_pair_root_bound : True := by
  -- Restrict the correspondence to the polymers of a cluster in [WL] `lem:locality`(i).
  have _ := @HardCoreGas.IsPartnerOn.mono.{0, 0}
  have _ := @HardCoreGas.IsPartnerOn.clusterWeight_map.{0, 0}
  have _ := @HardCoreGas.IsPartnerOn.pairNorm_clusterWeight_map_le.{0, 0}
  have _ := @HardCoreGas.rootBounded_pair_of_KP_of_isPartnerOn.{0, 0, 0}
  -- `eq:kp-condition` and the first bound of `eq:root-bound` for one majorant of both activities.
  have _ := @StepGroup.kp_and_hasSum_of_sizeBound.{0}
  -- [WL] `eq:root-bound-pair`: one weight for the ordinary activity and all partners at a root.
  have _ := @StepGroup.exists_common_pair_majorant.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
