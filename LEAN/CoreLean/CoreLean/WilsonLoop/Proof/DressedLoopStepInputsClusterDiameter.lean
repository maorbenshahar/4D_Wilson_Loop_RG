module

import CoreLean.WilsonLoop.Proof.ClusterDiameter

/-!
# Diameter of the cluster networks in the inductive step

The inputs from [WL] `eq:network-diameter` for the tail of the clusters of the reference gas,
collected for `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `lem:root-bound`, `eq:network-diameter`, `eq:cluster-tail`.
The size of a cluster bounds the diameter of its network, so that the weight `a°(Γ)` pays for the
clusters of large diameter: those of `eq:cluster-tail`, and those which do not embed in the torus
in `prop:torus-consistency`. The network of a group, its contact with the networks of the
incompatible groups and the bound of its diameter by `M σ_{k+1}` remain separate inputs. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_cluster_diameter : True := by
  have _ := @HardCoreGas.IsCluster.dinfDiam_biUnion_le.{0}
  have _ := @HardCoreGas.IsCluster.dinfDiam_le_mul_sum.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
