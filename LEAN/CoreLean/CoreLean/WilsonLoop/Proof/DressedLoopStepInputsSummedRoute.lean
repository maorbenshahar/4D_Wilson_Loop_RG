module

import CoreLean.WilsonLoop.Proof.CollectedLoopLaw
import CoreLean.WilsonLoop.Proof.SummedReadingShape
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
  -- Supplement `prop:ensemble-operation`(ii). Collect on the outer fields first, then
  -- project to the joint law of the route. Flat terms have one key and one reading.
  have _ := @TermExpansion.IsSummedLoop.symm.{0, 0, 0, 0, 0}
  have _ := @TermExpansion.ae_eq_of_isSummedLoop_of_isSummedLoop.{0, 0, 0, 0, 0}
  have _ := @TermExpansion.exists_collected.{0, 0, 0, 0, 0}
  have _ := @ChainRunSetting.exists_isSummedLoop_readingObs
  have _ := @ChainRunSetting.sameJointLaw_of_isSummedLoop_readingObs
  have _ := @ChainRunSetting.retainedKey_eq_of_flatIndex
  have _ := @ChainRunSetting.readingObs_flatField_eq_of_flatIndex
  have _ := @ChainRunSetting.siteNbhd_component_eq_body.{0}
  have _ := @ChainRunSetting.isReadingShape_zero
  have _ := @ChainRunSetting.IsReadingShape.eq_of_readingObs_eq
  have _ := @ChainRunSetting.IsReadingShape.norm_le
  have _ := @ChainRunSetting.IsReadingShape.isEndpointFormOf_onTerm_of_flat
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
