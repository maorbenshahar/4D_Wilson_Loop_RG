import CoreLean.WilsonLoop.Core.FluctuationActivities
import CoreLean.WilsonLoop.Core.FluctuationGeometry
import CoreLean.WilsonLoop.Core.FluctuationIntegral

/-!
# Axiom guards: the activities of the fluctuation integral

The cube geometry of the data of a fluctuation integral, with the sets `D^#`, `Y₀(𝐃)`,
`Z₀(𝐃, P)`, `S ∩ X_b` and `Z'₀` and the geometry of the Core's grids
(`def:fluctuation-activities`(ii),(iii), `Core/FluctuationGeometry.lean`); and the first two
operations of the activities, `𝖬_𝐃` and `𝖥(Z₀; A)`, the Mayer step of `lem:fluctuation-identity`,
the locality, measurability and boundedness of `𝖥(Z₀; ·)` and `𝖨 = Σ_{Z₀} ∫ 𝖥(Z₀) dμ_Q`
(`def:fluctuation-activities`(i),(ii), `Core/FluctuationActivities.lean`).  The guards are grouped
by the module which declares the result; each fails the build if the list of axioms of the
declaration changes.
-/

/-! ### `Core.FluctuationActivities` -/

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsMarkedOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsMarkedOn

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsLocal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsLocal

/--
info: 'CoreLean.WilsonLoop.FluctuationData.mayerTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.mayerTerm

/--
info: 'CoreLean.WilsonLoop.FluctuationData.mayerTerm_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.mayerTerm_eq_prod

/--
info: 'CoreLean.WilsonLoop.FluctuationData.exp_sum_potential_eq_sum_mayerTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.exp_sum_potential_eq_sum_mayerTerm

/--
info: 'CoreLean.WilsonLoop.FluctuationData.mayerTerm_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.mayerTerm_congr

/--
info: 'CoreLean.WilsonLoop.FluctuationData.cutoffFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.cutoffFactor

/--
info: 'CoreLean.WilsonLoop.FluctuationData.prod_cutoff_eq_sum_cutoffFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.prod_cutoff_eq_sum_cutoffFactor

/--
info: 'CoreLean.WilsonLoop.FluctuationData.pairTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.pairTerm

/--
info: 'CoreLean.WilsonLoop.FluctuationData.resummedTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.resummedTerm

/--
info: 'CoreLean.WilsonLoop.FluctuationData.resummedTerm_eq_zero_of_not_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.resummedTerm_eq_zero_of_not_subset

/--
info: 'CoreLean.WilsonLoop.FluctuationData.integrand_eq_sum_resummedTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.integrand_eq_sum_resummedTerm

/--
info: 'CoreLean.WilsonLoop.FluctuationData.resummedTerm_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.resummedTerm_empty

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsLocal.pairTerm_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsLocal.pairTerm_congr

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsLocal.resummedTerm_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsLocal.resummedTerm_congr

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.isLocal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.isLocal

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.abs_cutoffFactor_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.abs_cutoffFactor_le_one

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.exists_norm_pairTerm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.exists_norm_pairTerm_le

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.exists_norm_resummedTerm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.exists_norm_resummedTerm_le

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.stronglyMeasurable_pairTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.stronglyMeasurable_pairTerm

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.stronglyMeasurable_resummedTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.stronglyMeasurable_resummedTerm

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.integrable_resummedTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.integrable_resummedTerm

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.integral_integrand_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.integral_integrand_eq_sum

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.integral_eq_sum_integral_resummedTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.integral_eq_sum_integral_resummedTerm

/-! ### `Core.FluctuationGeometry` -/

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.IsProper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.IsProper

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.bondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.bondsIn

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.mem_bondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.mem_bondsIn

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.bondsIn_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.bondsIn_mono

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.toDomainGeometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.toDomainGeometry

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.toDomainGeometry_bonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.toDomainGeometry_bonds

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.markedUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.markedUnion

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.baseUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.baseUnion

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.outerBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.outerBonds

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.pairUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.pairUnion

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.mem_baseUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.mem_baseUnion

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.mem_pairUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.mem_pairUnion

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.baseUnion_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.baseUnion_empty

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.baseUnion_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.baseUnion_mono

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.pairUnion_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.pairUnion_mono

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.mem_outerBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.mem_outerBonds

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.outerBonds_eq_sdiff_bondsIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.outerBonds_eq_sdiff_bondsIn

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.markedUnion_subset_pairUnion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.markedUnion_subset_pairUnion

/--
info: 'CoreLean.WilsonLoop.FluctuationGeometry.subset_bondsIn_pairUnion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationGeometry.subset_bondsIn_pairUnion

/--
info: 'CoreLean.WilsonLoop.CubeGrid.activityCentre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.activityCentre

/--
info: 'CoreLean.WilsonLoop.CubeGrid.subset_refine_activityCentre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.subset_refine_activityCentre

/--
info: 'CoreLean.WilsonLoop.CubeGrid.activityCentre_subset_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.activityCentre_subset_iff

/--
info: 'CoreLean.WilsonLoop.Scales.fluctuationGeometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fluctuationGeometry

/--
info: 'CoreLean.WilsonLoop.Scales.endCubes_fluctuationGeometry_subset_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.endCubes_fluctuationGeometry_subset_iff

/--
info: 'CoreLean.WilsonLoop.Scales.mem_bondsIn_fluctuationGeometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_bondsIn_fluctuationGeometry

/--
info: 'CoreLean.WilsonLoop.Scales.map_bondsIn_fluctuationGeometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.map_bondsIn_fluctuationGeometry

/--
info: 'CoreLean.WilsonLoop.Scales.biUnion_endCubes_fluctuationGeometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.biUnion_endCubes_fluctuationGeometry

/--
info: 'CoreLean.WilsonLoop.Scales.isProper_fluctuationGeometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.isProper_fluctuationGeometry

/--
info: 'CoreLean.WilsonLoop.Scales.fluctuationGeometry_domainCubes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fluctuationGeometry_domainCubes

/--
info: 'CoreLean.WilsonLoop.Scales.fluctuationGeometry_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fluctuationGeometry_size

/--
info: 'CoreLean.WilsonLoop.Scales.fluctuationGeometry_markedCubes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fluctuationGeometry_markedCubes

/--
info: 'CoreLean.WilsonLoop.Scales.fluctuationGeometry_endCubes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fluctuationGeometry_endCubes

/-! ### `Core.FluctuationIntegral` -/

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.prod_cutoff_mem_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.prod_cutoff_mem_Icc

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.prod_one_sub_cutoff_mem_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.prod_one_sub_cutoff_mem_Icc

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.norm_prod_cutoff_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.norm_prod_cutoff_le_one

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.exists_norm_map_marked_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.exists_norm_map_marked_le

/--
info: 'CoreLean.WilsonLoop.FluctuationData.IsData.stronglyMeasurable_map_marked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FluctuationData.IsData.stronglyMeasurable_map_marked
