import CoreLean.WilsonLoop.Core.StepBackground
import CoreLean.WilsonLoop.Core.StepSetting
import CoreLean.WilsonLoop.Core.StepTests
import CoreLean.WilsonLoop.Core.UnitAverage
import CoreLean.WilsonLoop.Proof.Haar
import CoreLean.WilsonLoop.Proof.PlaquetteTest
import CoreLean.WilsonLoop.Proof.SoftTestFunction

/-!
# Axiom guards: CoreStep

The guards of the setting of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`): the central bonds and the bonds `𝖻^*(𝒪)` (`Core/StepSetting.lean`), the
average on the unit lattice `Q̃`, `C̃`, `q_c`, `h`, `C` with their algebraic identities
(`Core/UnitAverage.lean`), the field `V^{(n)}` about which a step expands
(`Core/StepBackground.lean`), the tests of the fluctuation, the indicator `𝟏_{Λ_{n+1}}`, the
factors `z^{(n)}_in`, `z^{(n)}_out` and the weight `ζ(Ω^c_{n+1})` (`Core/StepTests.lean`,
`def:step-regions`(v), `def:step-weights`), with the sharp products of the tests
(`Proof/SoftTestFunction.lean`, `Proof/PlaquetteTest.lean`) and the Borel structure of the gauge
fields (`Proof/Haar.lean`).  The regions of a step are guarded in `CoreStepCascade.lean`, the
estimates of the average on the unit lattice at one bond in `CoreUnitAverage.lean`.  The guards
are grouped by the module which declares the result; each fails the build if the list of axioms
of the declaration changes.
-/

/-! ### `Core.StepBackground` -/

/--
info: 'CoreLean.WilsonLoop.isGaugeField_evaluationConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isGaugeField_evaluationConfig

/--
info: 'CoreLean.WilsonLoop.measurable_evaluationField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_evaluationField

/--
info: 'CoreLean.WilsonLoop.stepBackgroundField_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.stepBackgroundField_one

/--
info: 'CoreLean.WilsonLoop.evaluationField_eq_fieldAverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.evaluationField_eq_fieldAverage

/-! ### `Core.StepSetting` -/

/--
info: 'CoreLean.WilsonLoop.unitCentralBond_snd_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCentralBond_snd_eq

/--
info: 'CoreLean.WilsonLoop.unitCentralBond_snd_apply' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCentralBond_snd_apply

/--
info: 'CoreLean.WilsonLoop.blockIdx_unitCentralBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockIdx_unitCentralBond

/--
info: 'CoreLean.WilsonLoop.blockIdx_unitCentralBond_add_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockIdx_unitCentralBond_add_unit

/--
info: 'CoreLean.WilsonLoop.unitCentralBond_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCentralBond_injective

/--
info: 'CoreLean.WilsonLoop.Scales.centralBondAt_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centralBondAt_injective

/--
info: 'CoreLean.WilsonLoop.Scales.fineBond_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fineBond_injective

/--
info: 'CoreLean.WilsonLoop.Scales.starBonds_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.starBonds_empty

/--
info: 'CoreLean.WilsonLoop.Scales.centralBondAt_snd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centralBondAt_snd

/--
info: 'CoreLean.WilsonLoop.Scales.fineBond_centralBondAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fineBond_centralBondAt

/--
info: 'CoreLean.WilsonLoop.Scales.mem_stepStarBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_stepStarBonds

/--
info: 'CoreLean.WilsonLoop.Scales.stepStarBonds_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.stepStarBonds_subset

/--
info: 'CoreLean.WilsonLoop.Scales.centralBondAt_notMem_stepStarBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centralBondAt_notMem_stepStarBonds

/--
info: 'CoreLean.WilsonLoop.Scales.stepStarBonds_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.stepStarBonds_empty

/--
info: 'CoreLean.WilsonLoop.Scales.starBonds_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.starBonds_succ

/--
info: 'CoreLean.WilsonLoop.Scales.preimage_fineBond_starBonds_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.preimage_fineBond_starBonds_succ

/--
info: 'CoreLean.WilsonLoop.Scales.unitBond_apply' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.unitBond_apply

/--
info: 'CoreLean.WilsonLoop.Scales.unitBond_centralBondAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.unitBond_centralBondAt

/--
info: 'CoreLean.WilsonLoop.Scales.mem_unitStarBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_unitStarBonds

/--
info: 'CoreLean.WilsonLoop.Scales.mem_unitStarBondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_unitStarBondsIn

/--
info: 'CoreLean.WilsonLoop.Scales.unitStarBondsIn_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.unitStarBondsIn_subset

/--
info: 'CoreLean.WilsonLoop.Scales.unitGauge_apply' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.unitGauge_apply

/--
info: 'CoreLean.WilsonLoop.Scales.unitStarBondsIn_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.unitStarBondsIn_univ

/--
info: 'CoreLean.WilsonLoop.Scales.unitStarBondsOut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.unitStarBondsOut

/--
info: 'CoreLean.WilsonLoop.Scales.disjoint_unitStarBondsIn_unitStarBondsOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.disjoint_unitStarBondsIn_unitStarBondsOut

/--
info: 'CoreLean.WilsonLoop.Scales.unitStarBondsIn_union_unitStarBondsOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.unitStarBondsIn_union_unitStarBondsOut

/--
info: 'CoreLean.WilsonLoop.Scales.mem_starBondsOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_starBondsOf

/--
info: 'CoreLean.WilsonLoop.Scales.starBondsOf_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.starBondsOf_subset

/--
info: 'CoreLean.WilsonLoop.Scales.centralBondAt_notMem_starBondsOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centralBondAt_notMem_starBondsOf

/-! ### `Core.StepTests` -/

/--
info: 'CoreLean.WilsonLoop.Scales.fluctOnBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fluctOnBonds

/--
info: 'CoreLean.WilsonLoop.Scales.fluctOnBonds_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fluctOnBonds_of_mem

/--
info: 'CoreLean.WilsonLoop.Scales.fluctOnBonds_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fluctOnBonds_of_notMem

/--
info: 'CoreLean.WilsonLoop.Scales.fluctOnBonds_eq_extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fluctOnBonds_eq_extend

/--
info: 'CoreLean.WilsonLoop.Scales.continuous_fluctOnBonds_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.continuous_fluctOnBonds_apply

/--
info: 'CoreLean.WilsonLoop.fluctMagnitude' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctMagnitude

/--
info: 'CoreLean.WilsonLoop.continuous_fluctMagnitude_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuous_fluctMagnitude_apply

/--
info: 'CoreLean.WilsonLoop.measurable_fluctMagnitude_fluctOnBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_fluctMagnitude_fluctOnBonds

/--
info: 'CoreLean.WilsonLoop.fluctuationTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctuationTest

/--
info: 'CoreLean.WilsonLoop.fluctuationTest_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctuationTest_lt_iff

/--
info: 'CoreLean.WilsonLoop.measurable_fluctuationTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_fluctuationTest

/--
info: 'CoreLean.WilsonLoop.fluctPassProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPassProduct

/--
info: 'CoreLean.WilsonLoop.fluctFailProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctFailProduct

/--
info: 'CoreLean.WilsonLoop.sum_powerset_fluctPassProduct_mul_fluctFailProduct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_powerset_fluctPassProduct_mul_fluctFailProduct

/--
info: 'CoreLean.WilsonLoop.measurable_fluctPassProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_fluctPassProduct

/--
info: 'CoreLean.WilsonLoop.measurable_fluctFailProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_fluctFailProduct

/--
info: 'CoreLean.WilsonLoop.CubeSystem.regionIndicator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.regionIndicator

/--
info: 'CoreLean.WilsonLoop.CubeSystem.sum_regionIndicator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.sum_regionIndicator

/--
info: 'CoreLean.WilsonLoop.CubeSystem.measurable_regionIndicator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.measurable_regionIndicator

/--
info: 'CoreLean.WilsonLoop.CubeSystem.measurable_regionIndicator_fluctOnBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.measurable_regionIndicator_fluctOnBonds

/--
info: 'CoreLean.WilsonLoop.Scales.centralFactorIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centralFactorIn

/--
info: 'CoreLean.WilsonLoop.Scales.centralFactorOut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centralFactorOut

/--
info: 'CoreLean.WilsonLoop.Scales.centralFactorIn_mul_centralFactorOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centralFactorIn_mul_centralFactorOut

/--
info: 'CoreLean.WilsonLoop.HistoryTests.zetaTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.zetaTerm

/--
info: 'CoreLean.WilsonLoop.HistoryTests.stepZeta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.stepZeta

/--
info: 'CoreLean.WilsonLoop.HistoryTests.measurable_stepZeta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.measurable_stepZeta

/--
info: 'CoreLean.WilsonLoop.CubeSystem.fluctuationTest_lt_iff_of_forall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.fluctuationTest_lt_iff_of_forall

/--
info: 'CoreLean.WilsonLoop.CubeSystem.fluctPassProduct_eq_of_forall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.fluctPassProduct_eq_of_forall

/--
info: 'CoreLean.WilsonLoop.CubeSystem.fluctFailProduct_eq_of_forall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.fluctFailProduct_eq_of_forall

/--
info: 'CoreLean.WilsonLoop.CubeSystem.regionIndicator_eq_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.regionIndicator_eq_of_forall

/--
info: 'CoreLean.WilsonLoop.Scales.bondOfUnitBond_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.bondOfUnitBond_mk

/--
info: 'CoreLean.WilsonLoop.Scales.unitBond_bondOfUnitBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.unitBond_bondOfUnitBond

/--
info: 'CoreLean.WilsonLoop.Scales.bondOfUnitBond_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.bondOfUnitBond_injective

/--
info: 'CoreLean.WilsonLoop.Scales.fluctOnBonds_bondOfUnitBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fluctOnBonds_bondOfUnitBond

/-! ### `Core.UnitAverage` -/

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_eq_add

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_zero

/--
info: 'CoreLean.WilsonLoop.unitC_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_zero

/--
info: 'CoreLean.WilsonLoop.hasFDerivAt_unitC_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.hasFDerivAt_unitC_apply

/--
info: 'CoreLean.WilsonLoop.unitC2_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC2_smul

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_congr

/--
info: 'CoreLean.WilsonLoop.unitQ_apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_apply_eq_zero

/--
info: 'CoreLean.WilsonLoop.not_blockPair_unitCentralBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.not_blockPair_unitCentralBond

/--
info: 'CoreLean.WilsonLoop.unitQ_single_unitCentralBond_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_single_unitCentralBond_of_ne

/--
info: 'CoreLean.WilsonLoop.unitH_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitH_apply

/--
info: 'CoreLean.WilsonLoop.unitH_apply_unitCentralBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitH_apply_unitCentralBond

/--
info: 'CoreLean.WilsonLoop.unitH_apply_of_forall_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitH_apply_of_forall_ne

/--
info: 'CoreLean.WilsonLoop.unitQ_unitH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_unitH

/--
info: 'CoreLean.WilsonLoop.unitQ_unitProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_unitProj

/--
info: 'CoreLean.WilsonLoop.unitProj_apply_of_forall_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitProj_apply_of_forall_ne

/--
info: 'CoreLean.WilsonLoop.unitQ_apply_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_apply_congr

/--
info: 'CoreLean.WilsonLoop.unitC_apply_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_apply_congr

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_restrictOn

/--
info: 'CoreLean.WilsonLoop.unitQ_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_restrictOn

/--
info: 'CoreLean.WilsonLoop.unitC_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_restrictOn

/--
info: 'CoreLean.WilsonLoop.unitCentralBond_snd_add_nsmul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCentralBond_snd_add_nsmul

/--
info: 'CoreLean.WilsonLoop.blockPair_unitCentralBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockPair_unitCentralBond

/--
info: 'CoreLean.WilsonLoop.blockPair_unitCentralBond_add_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockPair_unitCentralBond_add_unit

/--
info: 'CoreLean.WilsonLoop.unitCentralBond_mem_bondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCentralBond_mem_bondsIn

/--
info: 'CoreLean.WilsonLoop.unitC2_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC2_apply

/-! ### `Proof.Haar` -/

/--
info: 'CoreLean.WilsonLoop.GField.instBorelSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.instBorelSpace

/-! ### `Proof.PlaquetteTest` -/

/--
info: 'CoreLean.WilsonLoop.measurable_sharpProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_sharpProduct

/--
info: 'CoreLean.WilsonLoop.measurable_sharpFailProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_sharpFailProduct

/--
info: 'CoreLean.WilsonLoop.measurable_sharpTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_sharpTerm

/-! ### `Proof.SoftTestFunction` -/

/--
info: 'CoreLean.WilsonLoop.sharpProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sharpProduct

/--
info: 'CoreLean.WilsonLoop.sharpFailProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sharpFailProduct

/--
info: 'CoreLean.WilsonLoop.sharpTerm_eq_sharpProduct_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sharpTerm_eq_sharpProduct_mul

/--
info: 'CoreLean.WilsonLoop.sharpProduct_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sharpProduct_mem_Icc

/--
info: 'CoreLean.WilsonLoop.sharpFailProduct_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sharpFailProduct_mem_Icc

/--
info: 'CoreLean.WilsonLoop.softChi_div_eq_of_max_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.softChi_div_eq_of_max_eq

/--
info: 'CoreLean.WilsonLoop.softChi_sup_div_eq_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.softChi_sup_div_eq_of_forall
