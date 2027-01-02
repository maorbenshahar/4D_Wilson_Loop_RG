module

import CoreLean.WilsonLoop.Proof.PendingReading
import CoreLean.WilsonLoop.Proof.SummedRoute

/-!
# Inputs for the route of summed loops

The joint law group cites this group for [WL] `thm:inductive-step`, `sec:assembly` and
Supplement `prop:ensemble-operation`(ii). It collects the transport lemmas, the induction
along a route and the starting instances for the construction of dressed routes.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `cor:dressed-every-step`, Supplement `prop:ensemble-operation`(ii). The step and the
operation act on loops. Transport of their laws and dressed routes suffice for the summed
families. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_summed_route : True := by
  have _ := @TermExpansion.SameKeyLaw.transport.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @TermExpansion.Transports.id.{0, 0, 0, 0, 0}
  have _ := @TermExpansion.Transports.comp.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @TermExpansion.Transports.of_kernel.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @nextLoop_freshLoop
  have _ := @carriedLoop_succ'
  have _ := @ChainRunSetting.isSummedRoute_ensembleLoop
  have _ := @ChainRunSetting.IsSummedRoute.sameJointLaw
  have _ := @ChainRunSetting.isSummedShape_zero
  have _ := @summedLoopFor_of_summedDressFor
  -- [WL] `sec:old-regions`. Supply the pending fields to bound groups on the summed route.
  have _ := @PendingValue.mergeAbsorbed_data
  have _ := @PendingValue.mergeAbsorbed_outer_of_notMem
  have _ := @RunData.nextPending_of_mem_eq
  have _ := @RunData.nextPending_of_mem_ne
  have _ := @RunData.nextPending_outer_of_absorbed
  have _ := @RunData.pendingReading_succ
  have _ := @RunData.pendingReading_eq_trivial
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
