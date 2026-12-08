import CoreLean.WilsonLoop.Core.StageCascade
import CoreLean.WilsonLoop.Core.StageData
import CoreLean.WilsonLoop.Core.StageInvariance
import CoreLean.WilsonLoop.Core.StageTests

/-!
# Axiom guards: CoreStages

The stages of the operation `𝐑` on small regions of large fields (Core, `sec:preparatory`): the
data of the operation, the bonds of the stages and the successive data (`Core/StageData.lean`,
`def:successive-sequences`, `def:preparatory-tests`), the localised configurations and the cascade
(`Core/StageCascade.lean`, `def:cascade`), the tests and the gauge fixing of a stage
(`Core/StageTests.lean`, `eq:stage-factors`, `def:r-operation`(i)), and the invariance under the
gauge fixings (`Core/StageInvariance.lean`, `lem:stage-invariance`).  The guards are grouped by the
module which declares the result; each fails the build if the list of axioms of the declaration
changes.

The guards which record `sorryAx` are those of the statements of `lem:stage-invariance` which
remain to be proved: `CoreLean.WilsonLoop.Label.IsSmallOld.stageMinimiser_stageGaugeTransform`
((i)), the cases of (iii) which rest on (i),
`CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_cascadeFunction_of_ge`,
`.isStageInvariant_stageFactor_of_gt`, `.isStageInvariant_stageWeight_of_gt`, and the statements of
(iii) for all `j` which use them, `.isStageInvariant_cascadeFunction`,
`.isStageInvariant_stageFactor`, `.isStageInvariant_stageWeight`.
-/

/-! ### `Core.StageCascade` -/

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageLocalData_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageLocalData_of_mem

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageLocalData_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageLocalData_of_notMem

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageLocalData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageLocalData

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.measurableSet_isStageRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.measurableSet_isStageRegular

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageMinimiser_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageMinimiser_eq

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageMinimiser' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageMinimiser

/--
info: 'CoreLean.WilsonLoop.Label.cascadeThreshold_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.cascadeThreshold_eq_top

/--
info: 'CoreLean.WilsonLoop.Label.cascadeThreshold_of_forall_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.cascadeThreshold_of_forall_nonempty

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.cascadeTest_of_not_isStageRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.cascadeTest_of_not_isStageRegular

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.cascadeFunction_mem_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.cascadeFunction_mem_Icc

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.measurable_cascadeTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.measurable_cascadeTest

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.measurable_cascadeFunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.measurable_cascadeFunction

/-! ### `Core.StageData` -/

/--
info: 'CoreLean.WilsonLoop.ROperationParams.cascadeSoftness_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ROperationParams.cascadeSoftness_pos

/--
info: 'CoreLean.WilsonLoop.Label.mem_stageFineBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.mem_stageFineBonds

/--
info: 'CoreLean.WilsonLoop.Label.mem_stageCoarseBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.mem_stageCoarseBonds

/--
info: 'CoreLean.WilsonLoop.Label.mem_stageStarBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.mem_stageStarBonds

/--
info: 'CoreLean.WilsonLoop.Label.stageStarBonds_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageStarBonds_subset

/--
info: 'CoreLean.WilsonLoop.Label.centralBondAt_notMem_stageStarBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.centralBondAt_notMem_stageStarBonds

/--
info: 'CoreLean.WilsonLoop.Label.mem_stageGaugePoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.mem_stageGaugePoints

/--
info: 'CoreLean.WilsonLoop.Label.card_stageGaugeSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.card_stageGaugeSites

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageFineBonds_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageFineBonds_eq

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageCoarseBonds_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageCoarseBonds_eq

/--
info: 'CoreLean.WilsonLoop.Label.stageData_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageData_zero

/--
info: 'CoreLean.WilsonLoop.Label.stageData_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageData_succ

/--
info: 'CoreLean.WilsonLoop.Label.stageData_succ_of_not_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageData_succ_of_not_lt

/--
info: 'CoreLean.WilsonLoop.Label.stageNext_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageNext_of_ne

/--
info: 'CoreLean.WilsonLoop.Label.stageNext_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageNext_of_mem

/--
info: 'CoreLean.WilsonLoop.Label.stageNext_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageNext_of_notMem

/--
info: 'CoreLean.WilsonLoop.Label.measurable_stageNext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.measurable_stageNext

/--
info: 'CoreLean.WilsonLoop.Label.stageData_apply_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageData_apply_of_le

/--
info: 'CoreLean.WilsonLoop.Label.stageData_apply_of_le_oldOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageData_apply_of_le_oldOrder

/--
info: 'CoreLean.WilsonLoop.Label.measurable_stageData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.measurable_stageData

/--
info: 'CoreLean.WilsonLoop.Label.stageNext_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageNext_gauge

/--
info: 'CoreLean.WilsonLoop.Label.stageData_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageData_gauge

/--
info: 'CoreLean.WilsonLoop.StageNumbers.eMc_le_eM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StageNumbers.eMc_le_eM

/-! ### `Core.StageInvariance` -/

/--
info: 'CoreLean.WilsonLoop.Label.isStageInvariant_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.isStageInvariant_const

/--
info: 'CoreLean.WilsonLoop.Label.IsStageInvariant.comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsStageInvariant.comp

/--
info: 'CoreLean.WilsonLoop.Label.IsStageInvariant.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsStageInvariant.mul

/--
info: 'CoreLean.WilsonLoop.Label.IsStageInvariant.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsStageInvariant.add

/--
info: 'CoreLean.WilsonLoop.Label.IsStageInvariant.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsStageInvariant.smul

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.StagesMinimal.of_minimalOrbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.StagesMinimal.of_minimalOrbit

/--
info: 'CoreLean.WilsonLoop.Label.IsStageInvariant.comp₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsStageInvariant.comp₂

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageMinimiser_stageGaugeTransform' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageMinimiser_stageGaugeTransform

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_cascadeFunction' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_cascadeFunction

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_stageFactor' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_stageFactor

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_stageWeight' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_stageWeight

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageBlockGauge_eq_one_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageBlockGauge_eq_one_of_notMem

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageLocalData_stageGaugeTransform_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageLocalData_stageGaugeTransform_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isStageRegular_stageGaugeTransform_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isStageRegular_stageGaugeTransform_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageMinimiser_stageGaugeTransform_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageMinimiser_stageGaugeTransform_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.cascadeFunction_stageGaugeTransform_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.cascadeFunction_stageGaugeTransform_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageFactor_stageGaugeTransform_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageFactor_stageGaugeTransform_of_le

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageReferenceField_stageGaugeTransform_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageReferenceField_stageGaugeTransform_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageDeviationTest_stageGaugeTransform_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageDeviationTest_stageGaugeTransform_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageCoordinateTest_stageGaugeTransform_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageCoordinateTest_stageGaugeTransform_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageWeight_stageGaugeTransform_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageWeight_stageGaugeTransform_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_cascadeFunction_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_cascadeFunction_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_stageFactor_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_stageFactor_of_le

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_stageWeight_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_stageWeight_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_cascadeFunction_of_ge' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_cascadeFunction_of_ge

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_stageFactor_of_gt' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_stageFactor_of_gt

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_stageWeight_of_gt' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_stageWeight_of_gt

/-! ### `Core.StageTests` -/

/--
info: 'CoreLean.WilsonLoop.Label.stageGaugeTransform_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageGaugeTransform_apply_self

/--
info: 'CoreLean.WilsonLoop.Label.stageGaugeTransform_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageGaugeTransform_one

/--
info: 'CoreLean.WilsonLoop.Label.stageGaugeTransform_stageGaugeTransform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageGaugeTransform_stageGaugeTransform

/--
info: 'CoreLean.WilsonLoop.Label.measurable_stageGaugeTransform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.measurable_stageGaugeTransform

/--
info: 'CoreLean.WilsonLoop.Label.stageGaugeFixing_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageGaugeFixing_nonneg

/--
info: 'CoreLean.WilsonLoop.Label.measurable_stageGaugeFixing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.measurable_stageGaugeFixing

/--
info: 'CoreLean.WilsonLoop.Label.integral_stageGaugeFixing_of_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.integral_stageGaugeFixing_of_ne_zero

/--
info: 'CoreLean.WilsonLoop.Label.integral_stageGaugeFixing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.integral_stageGaugeFixing

/--
info: 'CoreLean.WilsonLoop.Label.stageOuterTest_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageOuterTest_mem_Icc

/--
info: 'CoreLean.WilsonLoop.Label.measurable_stageOuterTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.measurable_stageOuterTest

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageReferenceField_eq_evaluationField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageReferenceField_eq_evaluationField

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageRegularIndicator_mem_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageRegularIndicator_mem_Icc

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageFactor_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageFactor_mem_Icc

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageCoordinateTest_mem_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageCoordinateTest_mem_Icc

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageCoordinateTest_of_stageDeviationTest_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageCoordinateTest_of_stageDeviationTest_eq_zero

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageTestFactor_mem_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageTestFactor_mem_Icc

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageGaugeAverage_mem_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageGaugeAverage_mem_Icc

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageFactor

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageReferenceField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageReferenceField

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageDeviation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageDeviation

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageDeviationTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageDeviationTest

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageCoordinateTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageCoordinateTest

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageTestFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageTestFactor

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageWeight

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageGaugeAverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageGaugeAverage

/--
info: 'CoreLean.WilsonLoop.Label.stageBlockGauge_centre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageBlockGauge_centre

/--
info: 'CoreLean.WilsonLoop.Label.stageBlockGauge_centre_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageBlockGauge_centre_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.stageBlockGauge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageBlockGauge_one

/--
info: 'CoreLean.WilsonLoop.Label.stageBlockGauge_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageBlockGauge_mul

/--
info: 'CoreLean.WilsonLoop.Label.measurable_stageBlockGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.measurable_stageBlockGauge

/--
info: 'CoreLean.WilsonLoop.Label.stageGaugeTransform_apply_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageGaugeTransform_apply_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.stageData_stageGaugeTransform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageData_stageGaugeTransform

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageDeviationTest_mem_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageDeviationTest_mem_Icc

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageDeviationTest_of_not_isStageRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageDeviationTest_of_not_isStageRegular

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageTestFactor_of_not_isStageRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageTestFactor_of_not_isStageRegular

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageWeight_of_not_isStageRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageWeight_of_not_isStageRegular

/--
info: 'CoreLean.WilsonLoop.Label.stageNext_stageGaugeTransform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageNext_stageGaugeTransform
