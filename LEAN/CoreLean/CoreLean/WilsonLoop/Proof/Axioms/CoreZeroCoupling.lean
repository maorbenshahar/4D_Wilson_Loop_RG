import CoreLean.WilsonLoop.Core.OneLoopWindow
import CoreLean.WilsonLoop.Core.TorusChain
import CoreLean.WilsonLoop.Core.ZeroCoupling
import CoreLean.WilsonLoop.Core.ZeroCouplingAnalytic
import CoreLean.WilsonLoop.Core.ZeroCouplingCovariance
import CoreLean.WilsonLoop.Core.ZeroCouplingStep

/-!
# Axiom guards: the coefficients at zero coupling

`#guard_msgs` checks of `#print axioms` for the torus chain `𝔗_∞` and the tori which admit a step
(`Core/TorusChain.lean`), and for the coefficients `b_{k+1}` at zero coupling ([WL]
`eq:beta-split`, `lem:zero-coupling-family`): the data `e^{iB} V₀`, the moved minimiser `U(B)` and
its case `U_{n+1}(e^{iB})` at the trivial base on the torus, the function
`B ↦ log Z^{(n)}(U_{n+1}(e^{iB}))`, the settings and their regime, the moments and their limit
`b_{n+1}` (`Core/ZeroCoupling.lean`), the positivity of `Z^{(n)}(U_{n+1}(e^{iB}))` near `B = 0`
(`Core/ZeroCouplingStep.lean`), the analyticity of the function at `0`
(`Core/ZeroCouplingAnalytic.lean`), the symmetries of the function
(`Core/ZeroCouplingCovariance.lean`), and the one-loop window with the objects of its proof: the
symbol of the action, the Gaussian total and the window momentum (`Core/OneLoopWindow.lean`).  The
guards which record `sorryAx` are those of the results of the Core, [WL] and the Supplement about
these objects which remain to be proved (the analyticity of the moved minimiser, Core
`thm:background-field`(iii), and of the form of the step in the configuration, Core
`thm:unit-lattice`(iii); the invariance of the
function under the lattice symmetries, through its owed step
`gaussianNormalisation_latticeSymm`;
[WL] `lem:infinite-volume`(iii), the independence of the setting, and the two estimates of the
window, Supplement `S-prop:gaussian-total` and Steps 1–3 of `S-prop:one-loop-window`), and of
`analyticAt_chainNormalisation_chainMinimiser`, `analyticAt_zeroCouplingFunction`,
`contDiffAt_zeroCouplingFunction`,
`zeroCouplingFunction_comp_latticeSymm`, `zeroCouplingFunction_comp_translateBond`,
`tendsto_zeroCouplingMoment` and `exists_abs_sum_zeroCouplingCoeff_sub_le` ([WL]
`thm:one-loop-window`), which rest on them.
The guards are grouped by the module which declares the result; each fails
the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.OneLoopWindow` -/

/--
info: 'CoreLean.WilsonLoop.curvatureVector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.curvatureVector

/--
info: 'CoreLean.WilsonLoop.curvatureVector_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.curvatureVector_dotProduct

/--
info: 'CoreLean.WilsonLoop.curvatureNormSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.curvatureNormSq

/--
info: 'CoreLean.WilsonLoop.curvatureNormSq_single_zero_single_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.curvatureNormSq_single_zero_single_one

/--
info: 'CoreLean.WilsonLoop.minimalSymbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalSymbol

/--
info: 'CoreLean.WilsonLoop.minimalSymbol_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalSymbol_form

/--
info: 'CoreLean.WilsonLoop.minimalFormLowerConst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalFormLowerConst

/--
info: 'CoreLean.WilsonLoop.minimalFormUpperConst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalFormUpperConst

/--
info: 'CoreLean.WilsonLoop.minimalFormLowerConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalFormLowerConst_pos

/--
info: 'CoreLean.WilsonLoop.minimalFormUpperConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalFormUpperConst_pos

/--
info: 'CoreLean.WilsonLoop.minimalFormLowerConst_mul_curvatureNormSq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalFormLowerConst_mul_curvatureNormSq_le

/--
info: 'CoreLean.WilsonLoop.re_minimalSymbol_form_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.re_minimalSymbol_form_le

/--
info: 'CoreLean.WilsonLoop.windowAmplitude' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.windowAmplitude

/--
info: 'CoreLean.WilsonLoop.windowMomenta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.windowMomenta

/--
info: 'CoreLean.WilsonLoop.isCompact_windowMomenta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isCompact_windowMomenta

/--
info: 'CoreLean.WilsonLoop.windowMomenta_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.windowMomenta_ne_zero

/--
info: 'CoreLean.WilsonLoop.minimalFormLowerConst_le_re_windowForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalFormLowerConst_le_re_windowForm

/--
info: 'CoreLean.WilsonLoop.momentum_eq_pk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.momentum_eq_pk

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.chainNormalisationAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.chainNormalisationAt

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.chainNormalisationAt_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.chainNormalisationAt_self

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.gaussianTotal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.gaussianTotal

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.gaussianTotal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.gaussianTotal_eq

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.windowIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.windowIndex

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.windowMomentum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.windowMomentum

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.windowLabel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.windowLabel

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.windowMomentum_zero_mem_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.windowMomentum_zero_mem_Icc

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.momentum_windowLabel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.momentum_windowLabel

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.windowLabel_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.windowLabel_ne_zero

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.windowMomentum_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.windowMomentum_mem

/--
info: 'CoreLean.WilsonLoop.abs_sub_le_of_eventually_norm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.abs_sub_le_of_eventually_norm_sub_le

/--
info: 'CoreLean.WilsonLoop.abs_sum_Ico_sub_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.abs_sum_Ico_sub_mul_le

/--
info: 'CoreLean.WilsonLoop.exists_gaussianTotal_symbol_sub_le' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_gaussianTotal_symbol_sub_le

/--
info: 'CoreLean.WilsonLoop.exists_gaussianTotal_symbol_sub_oneLoop_le' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_gaussianTotal_symbol_sub_oneLoop_le

/--
info: 'CoreLean.WilsonLoop.exists_abs_sum_zeroCouplingCoeff_sub_le' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_abs_sum_zeroCouplingCoeff_sub_le

/--
info: 'CoreLean.WilsonLoop.planeWave_apply_eq_ch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.planeWave_apply_eq_ch

/-! ### `Core.TorusChain` -/

/--
info: 'CoreLean.WilsonLoop.Scales.torusChain' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.torusChain

/--
info: 'CoreLean.WilsonLoop.Scales.torusChain_L' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.torusChain_L

/--
info: 'CoreLean.WilsonLoop.Scales.torusChain_k' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.torusChain_k

/--
info: 'CoreLean.WilsonLoop.Scales.torusChain_mT' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.torusChain_mT

/--
info: 'CoreLean.WilsonLoop.Scales.le_mT_torusChain' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.le_mT_torusChain

/--
info: 'CoreLean.WilsonLoop.Scales.cellNum_succ_torusChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.cellNum_succ_torusChain

/--
info: 'CoreLean.WilsonLoop.Scales.AdmitsStep' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.AdmitsStep

/--
info: 'CoreLean.WilsonLoop.Scales.AdmitsStep.of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.AdmitsStep.of_le

/--
info: 'CoreLean.WilsonLoop.Scales.AdmitsStep.mono_blockSize' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.AdmitsStep.mono_blockSize

/--
info: 'CoreLean.WilsonLoop.Scales.AdmitsStep.thirtyTwo_mul_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.AdmitsStep.thirtyTwo_mul_le

/--
info: 'CoreLean.WilsonLoop.Scales.eventually_admitsStep_torusChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.eventually_admitsStep_torusChain

/-! ### `Core.ZeroCoupling` -/

/--
info: 'CoreLean.WilsonLoop.Data.expMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.expMul

/--
info: 'CoreLean.WilsonLoop.Data.expMul_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.expMul_apply

/--
info: 'CoreLean.WilsonLoop.Data.expMul_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.expMul_zero

/--
info: 'CoreLean.WilsonLoop.Data.expLayer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.expLayer

/--
info: 'CoreLean.WilsonLoop.Data.expLayer_eq_ofLayer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.expLayer_eq_ofLayer

/--
info: 'CoreLean.WilsonLoop.Data.expLayer_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.expLayer_zero

/--
info: 'CoreLean.WilsonLoop.DomainSeq.movedMinimiser' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.movedMinimiser

/--
info: 'CoreLean.WilsonLoop.DomainSeq.movedMinimiser_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.movedMinimiser_zero

/--
info: 'CoreLean.WilsonLoop.torusMovedMinimiser' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.torusMovedMinimiser

/--
info: 'CoreLean.WilsonLoop.torusMovedMinimiser_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.torusMovedMinimiser_eq

/--
info: 'CoreLean.WilsonLoop.zeroCouplingFunction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.zeroCouplingFunction

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.chainScales' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.chainScales

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.chainMinimiser' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.chainMinimiser

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.chainNormalisation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.chainNormalisation

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.chainFunction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.chainFunction

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.two_mul_B₃_mul_a₁v_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.two_mul_B₃_mul_a₁v_pos

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.fitsBlock_of_admitsStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.fitsBlock_of_admitsStep

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.regime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.regime

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.hasBasis_regime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.hasBasis_regime

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_regime_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_regime_iff

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.regime_neBot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.regime_neBot

/--
info: 'CoreLean.WilsonLoop.zeroCouplingMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.zeroCouplingMoment

/--
info: 'CoreLean.WilsonLoop.zeroCouplingCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.zeroCouplingCoeff

/--
info: 'CoreLean.WilsonLoop.zeroCouplingCoeff_eq_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.zeroCouplingCoeff_eq_of_tendsto

/--
info: 'CoreLean.WilsonLoop.exists_tendsto_zeroCouplingMoment' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_tendsto_zeroCouplingMoment

/--
info: 'CoreLean.WilsonLoop.tendsto_zeroCouplingMoment' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.tendsto_zeroCouplingMoment

/--
info: 'CoreLean.WilsonLoop.eventuallyConst_zeroCouplingCoeff' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.eventuallyConst_zeroCouplingCoeff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.movedMinimiser_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.movedMinimiser_one_zero

/--
info: 'CoreLean.WilsonLoop.torusMovedMinimiser_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.torusMovedMinimiser_zero

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.chainMinimiser_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.chainMinimiser_zero

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.chainUnitData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.chainUnitData

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.chainSets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.chainSets

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.chainUnitData_sets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.chainUnitData_sets

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.chainNormalisation_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.chainNormalisation_eq

/-! ### `Core.ZeroCouplingAnalytic` -/

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.analyticAt_chainMinimiser' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.analyticAt_chainMinimiser

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.analyticAt_unitRealForm_chainUnitData' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.analyticAt_unitRealForm_chainUnitData

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.analyticAt_unitQcLie_chainUnitData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.analyticAt_unitQcLie_chainUnitData

/--
info: 'CoreLean.WilsonLoop.analyticAt_chainNormalisation_chainMinimiser' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.analyticAt_chainNormalisation_chainMinimiser

/--
info: 'CoreLean.WilsonLoop.analyticAt_zeroCouplingFunction' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.analyticAt_zeroCouplingFunction

/--
info: 'CoreLean.WilsonLoop.contDiffAt_zeroCouplingFunction' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.contDiffAt_zeroCouplingFunction

/-! ### `Core.ZeroCouplingStep` -/

/--
info: 'CoreLean.WilsonLoop.Data.continuous_expMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.continuous_expMul

/--
info: 'CoreLean.WilsonLoop.Data.continuous_expLayer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.continuous_expLayer

/--
info: 'CoreLean.WilsonLoop.Data.eventually_isRegularData_expMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.eventually_isRegularData_expMul

/--
info: 'CoreLean.WilsonLoop.Data.eventually_isRegularData_expLayer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.eventually_isRegularData_expLayer

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.chainPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.chainPoint

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.chainPoint_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.chainPoint_background

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_isStepSetting_chainPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_isStepSetting_chainPoint

/--
info: 'CoreLean.WilsonLoop.exists_eventually_pos_gaussianNormalisation_torusMovedMinimiser' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_eventually_pos_gaussianNormalisation_torusMovedMinimiser

/--
info: 'CoreLean.WilsonLoop.eventually_pos_gaussianNormalisation_torusMovedMinimiser' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.eventually_pos_gaussianNormalisation_torusMovedMinimiser

/--
info: 'CoreLean.WilsonLoop.exists_eventually_isRealUnitAverage_posDef_chainMinimiser' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_eventually_isRealUnitAverage_posDef_chainMinimiser

/--
info: 'CoreLean.WilsonLoop.eventually_isRealUnitAverage_posDef_chainMinimiser' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.eventually_isRealUnitAverage_posDef_chainMinimiser

/-! ### `Core.ZeroCouplingCovariance` -/

/--
info: 'CoreLean.WilsonLoop.Data.expLayer_adField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.expLayer_adField

/--
info: 'CoreLean.WilsonLoop.torusMovedMinimiser_adField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.torusMovedMinimiser_adField

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.chainMinimiser_adField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.chainMinimiser_adField

/--
info: 'CoreLean.WilsonLoop.eventually_hasMeanTransports_torusUnitData_chainMinimiser' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.eventually_hasMeanTransports_torusUnitData_chainMinimiser

/--
info: 'CoreLean.WilsonLoop.zeroCouplingFunction_comp_adField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.zeroCouplingFunction_comp_adField

/--
info: 'CoreLean.WilsonLoop.zeroCouplingFunction_comp_latticeSymm' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.zeroCouplingFunction_comp_latticeSymm

/--
info: 'CoreLean.WilsonLoop.zeroCouplingFunction_comp_translateBond' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.zeroCouplingFunction_comp_translateBond

/--
info: 'CoreLean.WilsonLoop.torusMovedMinimiser_latticeSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.torusMovedMinimiser_latticeSymm

/--
info: 'CoreLean.WilsonLoop.ZeroCouplingSetting.chainMinimiser_latticeSymm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ZeroCouplingSetting.chainMinimiser_latticeSymm

/--
info: 'CoreLean.WilsonLoop.gaussianNormalisation_latticeSymm' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.gaussianNormalisation_latticeSymm

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.val_expChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.val_expChart

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.expChart_fieldEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.expChart_fieldEquiv

/--
info: 'CoreLean.WilsonLoop.Data.expLayer_fieldEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.expLayer_fieldEquiv
