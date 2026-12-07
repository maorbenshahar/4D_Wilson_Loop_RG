import CoreLean.Algebra
import CoreLean.MultiscaleAverages
import CoreLean.Projection
import CoreLean.SFCovariance
import CoreLean.SFCovarianceLoc
import CoreLean.SFCovarianceLoc1

/-!
# Axiom guards: upstream's gauge covariance of the operators of a sequence, generalised

The generalisations of upstream's statements of `thm:propagators`(iii) and `lem:average`(iii) made
for the covariance of the operators of a pair (`Core/PairOperatorsCovariance.lean`): the
stabiliser of `𝔤^c` and the commutation of `π` with its adjoint action (`Algebra.lean`,
`Projection.lean`), the covariance of the operators of a sequence from that of `Q'` and `Q` for any
averages (`SFCovariance.lean`), and the inductions along the cones with the cone condition as a
parameter (`SFCovarianceLoc.lean`, `SFCovarianceLoc1.lean`).  The guards are grouped by the module
which declares the result; each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `CoreLean.Algebra` -/

/--
info: 'CoreLean.GaugeGroup.Ad_mem_lieC_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.Ad_mem_lieC_of_mem

/--
info: 'CoreLean.GaugeGroup.lieCStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.lieCStabilizer

/--
info: 'CoreLean.GaugeGroup.mem_lieCStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.mem_lieCStabilizer

/--
info: 'CoreLean.GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer

/--
info: 'CoreLean.GaugeGroup.le_lieCStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.le_lieCStabilizer

/--
info: 'CoreLean.GaugeGroup.carrier_le_lieCStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.carrier_le_lieCStabilizer

/--
info: 'CoreLean.GaugeGroup.complexified_le_lieCStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.complexified_le_lieCStabilizer

/-! ### `CoreLean.MultiscaleAverages` -/

/--
info: 'CoreLean.MultiscaleAverages.four_mul_add_two_le_nn' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.four_mul_add_two_le_nn

/-! ### `CoreLean.Projection` -/

/--
info: 'CoreLean.proj_Ad_of_mem_lieCStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.proj_Ad_of_mem_lieCStabilizer

/--
info: 'CoreLean.proj_Ad_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.proj_Ad_of_mem

/-! ### `CoreLean.SFCovariance` -/

/--
info: 'CoreLean.SFCov.cinv_comp_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.cinv_comp_conj

/--
info: 'CoreLean.SFCov.Hop_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.Hop_conj

/--
info: 'CoreLean.SFCov.AdLFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.AdLFun

/--
info: 'CoreLean.SFCov.AdLFun_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.AdLFun_apply

/--
info: 'CoreLean.SFCov.AdLFun_mul_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.AdLFun_mul_inv

/--
info: 'CoreLean.SFCov.AdLFun_inv_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.AdLFun_inv_mul

/--
info: 'CoreLean.SFCov.piFun_AdLFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.piFun_AdLFun

/--
info: 'CoreLean.SFCov.mulW_AdLFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.mulW_AdLFun

/--
info: 'CoreLean.SFCov.AdLB_eq_AdLFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.AdLB_eq_AdLFun

/--
info: 'CoreLean.SFCov.AdL0_eq_AdLFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.AdL0_eq_AdLFun

/--
info: 'CoreLean.SFCov.QpseqStar_gauge_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.QpseqStar_gauge_of

/--
info: 'CoreLean.SFCov.constraintOp0_gauge_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.constraintOp0_gauge_of

/--
info: 'CoreLean.SFCov.DeltaP_gauge_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.DeltaP_gauge_of

/--
info: 'CoreLean.SFCov.piF0_AdL0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.piF0_AdL0

/--
info: 'CoreLean.SFCov.Gp_gauge_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.Gp_gauge_of

/--
info: 'CoreLean.SFCov.Mop_gauge_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.Mop_gauge_of

/--
info: 'CoreLean.SFCov.piFun_AdLB_of_mem_lieCStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.piFun_AdLB_of_mem_lieCStabilizer

/--
info: 'CoreLean.SFCov.blockInv_gauge_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.blockInv_gauge_of

/--
info: 'CoreLean.SFCov.Ps_gauge_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.Ps_gauge_of

/--
info: 'CoreLean.SFCov.Rs_gauge_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.Rs_gauge_of

/--
info: 'CoreLean.SFCov.hessOp'_gauge_of_mem_lieCStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.hessOp'_gauge_of_mem_lieCStabilizer

/--
info: 'CoreLean.SFCov.hessOp_gauge_of_mem_lieCStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.hessOp_gauge_of_mem_lieCStabilizer

/--
info: 'CoreLean.SFCov.QseqStar_gauge_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.QseqStar_gauge_of

/--
info: 'CoreLean.SFCov.constraintOp_gauge_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.constraintOp_gauge_of

/--
info: 'CoreLean.SFCov.DeltaA_gauge_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.DeltaA_gauge_of

/--
info: 'CoreLean.SFCov.piF1_AdL1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.piF1_AdL1

/--
info: 'CoreLean.SFCov.Gs_gauge_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.Gs_gauge_of

/-! ### `CoreLean.SFCovarianceLoc` -/

/--
info: 'CoreLean.SFCov.Qpcomp_gauge_at_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.Qpcomp_gauge_at_of

/-! ### `CoreLean.SFCovarianceLoc1` -/

/--
info: 'CoreLean.SFCov.Qcomp_gauge_at1_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFCov.Qcomp_gauge_at1_of
