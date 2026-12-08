import CoreLean.WilsonLoop.Core.OldTests

/-!
# Axiom guards: CoreOldTests

The guards of the old test functions on the new region of a step of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:old-tests`, `Core/OldTests.lean`): the plaquette
test at every scale, the numbers `c₈`, `C₁₂`, `δ₂` of the lemma, its hypotheses and its conclusion,
the statement of the lemma (sorried) and its consequences.  The guards are grouped by the module
which declares the result; each fails the build if the list of axioms of the declaration
changes.
-/

/-! ### `Core.OldTests` -/

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.plaquetteTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.plaquetteTest

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.plaquetteTest_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.plaquetteTest_zero

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.plaquetteTest_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.plaquetteTest_of_ne_zero

/--
info: 'CoreLean.WilsonLoop.OldTestsConstants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OldTestsConstants

/--
info: 'CoreLean.WilsonLoop.OldTestsConstants.tailBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OldTestsConstants.tailBound

/--
info: 'CoreLean.WilsonLoop.OldTestsConstants.tailBound_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OldTestsConstants.tailBound_nonneg

/--
info: 'CoreLean.WilsonLoop.OldTestsConstants.tailBound_le_tailBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OldTestsConstants.tailBound_le_tailBound

/--
info: 'CoreLean.WilsonLoop.OldTestsConstants.withδ₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OldTestsConstants.withδ₂

/--
info: 'CoreLean.WilsonLoop.OldTestsConstants.tailBound_le_withδ₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OldTestsConstants.tailBound_le_withδ₂

/--
info: 'CoreLean.WilsonLoop.HistoryTests.OldTestsNumbers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.OldTestsNumbers

/--
info: 'CoreLean.WilsonLoop.HistoryTests.OldTestsNumbers.ε_succ_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.OldTestsNumbers.ε_succ_ne_top

/--
info: 'CoreLean.WilsonLoop.HistoryTests.OldTestsNumbers.ε_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.OldTestsNumbers.ε_ne_top

/--
info: 'CoreLean.WilsonLoop.HistoryTests.OldTestsNumbers.of_withδ₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.OldTestsNumbers.of_withδ₂

/--
info: 'CoreLean.WilsonLoop.HistoryTests.newDataConstant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.newDataConstant

/--
info: 'CoreLean.WilsonLoop.HistoryTests.OldTestsRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.OldTestsRegular

/--
info: 'CoreLean.WilsonLoop.HistoryTests.OldTestsRegular.pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.OldTestsRegular.pos

/--
info: 'CoreLean.WilsonLoop.HistoryTests.OldTestsRegular.of_withδ₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.OldTestsRegular.of_withδ₂

/--
info: 'CoreLean.WilsonLoop.HistoryTests.stepMinimiser' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.stepMinimiser

/--
info: 'CoreLean.WilsonLoop.HistoryTests.stepEvaluationField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.stepEvaluationField

/--
info: 'CoreLean.WilsonLoop.HistoryTests.stepEvaluationField_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.stepEvaluationField_eq

/--
info: 'CoreLean.WilsonLoop.OldTestsConstants.Holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OldTestsConstants.Holds

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.IsOldTestsConstants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.IsOldTestsConstants

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_isOldTestsConstants' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_isOldTestsConstants

/--
info: 'CoreLean.WilsonLoop.OldTestsConstants.Holds.of_δ₂_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OldTestsConstants.Holds.of_δ₂_le

/--
info: 'CoreLean.WilsonLoop.OldTestsConstants.Holds.softChi_plaquetteTest_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OldTestsConstants.Holds.softChi_plaquetteTest_eq_one

/--
info: 'CoreLean.WilsonLoop.OldTestsConstants.Holds.bondDeviation_reference_le_of_mem_refine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OldTestsConstants.Holds.bondDeviation_reference_le_of_mem_refine

/--
info: 'CoreLean.WilsonLoop.OldTestsConstants.Holds.deviation_le_two_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OldTestsConstants.Holds.deviation_le_two_mul

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.IsOldTestsConstants.of_δ₂_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.IsOldTestsConstants.of_δ₂_le
