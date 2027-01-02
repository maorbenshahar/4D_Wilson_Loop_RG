module

import CoreLean.WilsonLoop.Proof.RecordedGaugeAction
import CoreLean.WilsonLoop.Proof.RecordedStep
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
  have _ := @carriedLoop_succ_eq_nextLoop_freshLoop
  have _ := @ChainRunSetting.isSummedRoute_ensembleLoop
  have _ := @ChainRunSetting.IsSummedRoute.sameJointLaw
  have _ := @ChainRunSetting.isSummedShape_zero
  have _ := @summedLoopFor_of_summedDressFor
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
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
