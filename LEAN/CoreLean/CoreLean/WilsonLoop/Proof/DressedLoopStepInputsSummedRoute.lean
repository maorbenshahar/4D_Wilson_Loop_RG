module

import CoreLean.WilsonLoop.Proof.BoundLoopForm
import CoreLean.WilsonLoop.Proof.RecordedGaugeAction
import CoreLean.WilsonLoop.Proof.RecordedStep
import CoreLean.WilsonLoop.Proof.PendingReading
import CoreLean.WilsonLoop.Proof.CollectedLoopLaw
import CoreLean.WilsonLoop.Proof.SummedBoundShape
import CoreLean.WilsonLoop.Proof.SummedLeadingShape
import CoreLean.WilsonLoop.Proof.SummedReadingShape
import CoreLean.WilsonLoop.Proof.SummedRoute
import CoreLean.WilsonLoop.Proof.SummedStep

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
  have _ := @carriedLoop_succ_eq_nextLoop_freshLoop
  have _ := @ChainRunSetting.isSummedRoute_ensembleLoop
  have _ := @ChainRunSetting.IsSummedRoute.sameJointLaw
  have _ := @ChainRunSetting.isSummedReadingFamily_zero
  have _ := @ChainRunSetting.IsSummedRoute.isSummedReadingFamily
  have _ := @ChainRunSetting.IsSummedReadingFamily.isSummedEndpointFamily
  have _ := @summedReadingLoopFor_of_summedReadingDressFor
  have _ := @SummedReadingLoopFor.summedLoopFor
  -- Core `lem:step-term`, `thm:r-operation`. Record the outer fields for the stage tests.
  have _ := @RunData.toDensityExpansion_recordedFresh
  have _ := @RunData.recordedFresh_zero
  have _ := @RunData.hasStageField_recordedFresh
  have _ := @RunData.hasFreshTests_recordedFresh
  have _ := @RunData.isIntegratedOutSetting_recordedFresh
  have _ := @RunData.couplings_recordedNext
  have _ := @RunData.isPositive_recordedNext
  have _ := @RunData.hasHistorySupport_term_recordedNext
  have _ := @RunData.hasAveragedData_term_recordedNext
  have _ := @RunData.stateLocal_recordedNextForm
  have _ := @RunData.componentLocal_recordedNextForm
  have _ := @RunData.hasBoundedWeight_recordedNextForm
  have _ := @RunData.fluct_recordedRun_eq_zero
  -- [WL] `prop:step-identity`, Core `lem:step-term`. The recorded terms are gauge invariant.
  have _ := @DensityTerm.ComponentForm.GaugeAction.StateCovariant.recorded_outerVariables
  have _ := @RunData.exists_isRunInvariant_recordedRun
  -- [WL] `sec:old-regions`. Supply the pending fields to bound groups on the summed route.
  have _ := @RunData.fluct_recordedNext_eq_zero_of_relic
  have _ := @PendingValue.mergeAbsorbedWith_data
  have _ := @RunData.nextPending_outer_of_secondClass
  have _ := @RunData.nextPending_outer_self
  have _ := @PendingValue.mergeAbsorbed_data
  have _ := @PendingValue.mergeAbsorbed_outer_of_notMem
  have _ := @RunData.nextPending_of_mem_eq
  have _ := @RunData.nextPending_of_mem_ne
  have _ := @RunData.nextPending_outer_of_absorbed
  have _ := @RunData.pendingReading_succ
  have _ := @RunData.pendingReading_eq_trivial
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
  -- [WL] `sec:old-regions`, Supplement `prop:operation-groups`(v). With pending values fixed,
  -- preserve the anchors and control the insertion on [WL] `eq:production-space`.
  -- Recover the endpoint form on flat terms and bound the value on the support.
  have _ := @DressedLoopForm.not_isDressed_of_insertion_ne.{0}
  have _ := @BoundLoopForm.admissible_eq_univ.{0, 0}
  have _ := @FullDressedLoopForm.IsFullyDressed.isBoundDressed.{0, 0}
  have _ := @FullDressedLoopForm.IsEndpointFormOf.isBoundFormOf.{0, 0}
  have _ := @BoundLoopForm.IsBoundDressed.holomorphicOn_boundInsertion_productionNbhd.{0, 0}
  have _ := @BoundLoopForm.IsBoundDressed.enorm_boundInsertion_le_madeSize.{0, 0}
  have _ := @BoundLoopForm.IsBoundDressed.isFullyDressed.{0, 0}
  have _ := @BoundLoopForm.IsBoundFormOf.isEndpointFormOf.{0, 0}
  have _ := @BoundLoopForm.value_onTerm_congr.{0, 0}
  have _ := @BoundLoopForm.IsBoundFormOf.norm_le.{0, 0}
  -- [WL] `sec:old-regions`, Supplement `prop:ensemble-operation`(ii). Collect on the pending
  -- variables as well. The forms may have bound groups on the terms and on the fresh terms.
  have _ := @ChainRunSetting.exists_isSummedLoop_boundObs
  have _ := @ChainRunSetting.sameJointLaw_of_isSummedLoop_boundObs
  have _ := @ChainRunSetting.boundObs_flatField_eq_of_flatIndex
  have _ := @ChainRunSetting.IsReadingShape.isBoundReadingShape
  have _ := @ChainRunSetting.isBoundReadingShape_zero
  have _ := @ChainRunSetting.IsBoundReadingShape.eq_of_boundObs_eq
  have _ := @ChainRunSetting.IsBoundReadingShape.norm_le
  have _ := @ChainRunSetting.IsBoundReadingShape.isEndpointFormOf_onTerm_of_flat
  have _ := @ChainRunSetting.IsBoundFreshShape.eq_of_key_eq
  -- The locality in the marks after an operation suffices at the next step. The shapes hold for
  -- the leading words at every order, so they are stated with the law of the loop.
  have _ := @OperationParams.operationRadius_le_seedRadius_succ
  have _ := @BoundFormsLocal.mono.{0, 0, 0}
  have _ := @ChainRunSetting.isBoundReadingShape_leading
  have _ := @ChainRunSetting.isBoundFreshShape_leading
  -- [WL] `cor:dressed-every-step`. Iterate collection with forms reading the outer fields,
  -- which the run stores on its terms before and after the operation.
  have _ := @ChainRunSetting.freshReadingTerm_eq
  have _ := @ChainRunSetting.IsFreshShape.isBoundFreshShape
  have _ := @exists_summedReadingDressFor
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
