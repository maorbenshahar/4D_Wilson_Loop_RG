import CoreLean.WilsonLoop.Core.PairOperatorsCovariance
import CoreLean.WilsonLoop.Core.SequenceAveragesCovariance

/-!
# Axiom guards: the gauge covariance of the averages and the operators of a pair

The covariance of the iterated averages `M^j`, of `Q'`, `Q` and `𝖢^{(2)}` at the pairs with mean
transports (`Core/SequenceAveragesCovariance.lean`; Core, `lem:average`(iii),
`thm:propagators`(iii)), and of the operators of `def:landau-operators` built on them, up to `H_1`
and `(Q G_1 Q^*)^{-1} - 𝖺` (`Core/PairOperatorsCovariance.lean`).  The guards of the
generalisations of upstream's covariance statements on which they rest are in
`UpstreamGaugeCovariance.lean`.  The guards are grouped by the module which declares the result;
each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.PairOperatorsCovariance` -/

/--
info: 'CoreLean.PairConcrete.symOp_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.symOp_map

/--
info: 'CoreLean.PairConcrete.defect1_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.defect1_gauge

/--
info: 'CoreLean.PairConcrete.defect3_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.defect3_gauge

/--
info: 'CoreLean.PairConcrete.Data.gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant

/--
info: 'CoreLean.PairConcrete.Data.HasMeanTransports.averagesCovariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.HasMeanTransports.averagesCovariant

/--
info: 'CoreLean.PairConcrete.Data.HasMeanTransports.averagesCovariant_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.HasMeanTransports.averagesCovariant_of_mem

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.DA_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.DA_gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.lamL_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.lamL_gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.gaugeDefect_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.gaugeDefect_gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.betaPi_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.betaPi_gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.DeltaPi_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.DeltaPi_gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.Gpi_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.Gpi_gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.QseqStar_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.QseqStar_gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.Hpi_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.Hpi_gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.beta2_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.beta2_gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.Delta2_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.Delta2_gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.Pcal_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.Pcal_gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.PcalT_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.PcalT_gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.Delta2pi_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.Delta2pi_gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.G1_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.G1_gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.H1_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.H1_gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.blockFormInverse_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.blockFormInverse_gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.constraintMul_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.constraintMul_gauge

/--
info: 'CoreLean.PairConcrete.Data.AveragesCovariant.blockOperator_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AveragesCovariant.blockOperator_gauge

/--
info: 'CoreLean.PairConcrete.Data.H1_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.H1_gauge

/--
info: 'CoreLean.PairConcrete.Data.blockOperator_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.blockOperator_gauge

/-! ### `Core.SequenceAveragesCovariance` -/

/--
info: 'CoreLean.MultiscaleAverages.Mpow_gauge_of_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Mpow_gauge_of_conj

/--
info: 'CoreLean.MultiscaleAverages.Mpow_inBall_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Mpow_inBall_gauge

/--
info: 'CoreLean.SFCov.Qpseq_gauge_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.Qpseq_gauge_of_cone

/--
info: 'CoreLean.SFCov.Qseq_gauge_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.Qseq_gauge_of_cone

/--
info: 'CoreLean.PairConcrete.Bseq_succ_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Bseq_succ_apply

/--
info: 'CoreLean.PairConcrete.continuousAt_restrictF_Bseq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.continuousAt_restrictF_Bseq

/--
info: 'CoreLean.PairConcrete.analyticAt_Bseq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.analyticAt_Bseq

/--
info: 'CoreLean.PairConcrete.continuousAt_Bseq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.continuousAt_Bseq

/--
info: 'CoreLean.PairConcrete.Bseq_gauge_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Bseq_gauge_eventually

/--
info: 'CoreLean.PairConcrete.remMap_gauge_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.remMap_gauge_eventually

/--
info: 'CoreLean.PairConcrete.C2_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.C2_gauge
