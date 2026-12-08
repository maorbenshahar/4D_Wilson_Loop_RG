import CoreLean.WilsonLoop.Core.CubeLayers
import CoreLean.WilsonLoop.Core.ReducedRegions
import CoreLean.WilsonLoop.Core.SiteSets
import CoreLean.WilsonLoop.Core.SmallOldComponents
import CoreLean.WilsonLoop.Core.SuccessiveSequences

/-!
# Axiom guards: CoreOperation

The operation `𝐑` on small regions of large fields (Core, `sec:r-operation`): the products of
intervals, layers and inner parts of unions of cubes which its geometry uses
(`Core/CubeLayers.lean`, with the separation of modified domains in `Core/SiteSets.lean`), the data
of the operation and the small and old components (`Core/SmallOldComponents.lean`,
`def:treated-components`), the reduced regions and the box (`Core/ReducedRegions.lean`,
`def:reduced-regions`, `lem:reduced-regions`), and the successive sequences
(`Core/SuccessiveSequences.lean`, `def:successive-sequences`).  The guards are grouped by the
module which declares the result; each fails the build if the list of axioms of the declaration
changes.
-/

/-! ### `Core.CubeLayers` -/

/--
info: 'CoreLean.WilsonLoop.Cubes.arc_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.arc_zero

/--
info: 'CoreLean.WilsonLoop.Cubes.arc_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.arc_succ

/--
info: 'CoreLean.WilsonLoop.Cubes.arc_min' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.arc_min

/--
info: 'CoreLean.WilsonLoop.Cubes.card_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.card_arc

/--
info: 'CoreLean.WilsonLoop.Cubes.isBox_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.isBox_box

/--
info: 'CoreLean.WilsonLoop.Cubes.arc_subset_of_box_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.arc_subset_of_box_subset

/--
info: 'CoreLean.WilsonLoop.Cubes.IsBox.exists_eq_box_of_subset_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.IsBox.exists_eq_box_of_subset_box

/--
info: 'CoreLean.WilsonLoop.Cubes.isBox_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.isBox_empty

/--
info: 'CoreLean.WilsonLoop.Cubes.isBox_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.isBox_univ

/--
info: 'CoreLean.WilsonLoop.Cubes.isSmall_iff_exists_subset_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.isSmall_iff_exists_subset_box

/--
info: 'CoreLean.WilsonLoop.Cubes.mem_arc_iff_exists_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.mem_arc_iff_exists_int

/--
info: 'CoreLean.WilsonLoop.Cubes.cd_sub_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.cd_sub_le_iff

/--
info: 'CoreLean.WilsonLoop.Cubes.exists_mem_arc_cd_sub_le_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.exists_mem_arc_cd_sub_le_one_iff

/--
info: 'CoreLean.WilsonLoop.Cubes.exists_arc_forall_cd_sub_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.exists_arc_forall_cd_sub_le_one

/--
info: 'CoreLean.WilsonLoop.Cubes.IsBox.enlarge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.IsBox.enlarge

/--
info: 'CoreLean.WilsonLoop.Cubes.IsBox.enlargeIter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.IsBox.enlargeIter

/--
info: 'CoreLean.WilsonLoop.Cubes.IsBox.shrink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.IsBox.shrink

/--
info: 'CoreLean.WilsonLoop.image_blockIdx_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.image_blockIdx_arc

/--
info: 'CoreLean.WilsonLoop.exists_arc_blockIdx_mem_arc_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_arc_blockIdx_mem_arc_iff

/--
info: 'CoreLean.WilsonLoop.CubeGrid.isBox_of_isBox_unionSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.isBox_of_isBox_unionSites

/--
info: 'CoreLean.WilsonLoop.CubeGrid.isBox_unionSites_of_isBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.isBox_unionSites_of_isBox

/--
info: 'CoreLean.WilsonLoop.CubeGrid.isBox_unionSites_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.isBox_unionSites_iff

/--
info: 'CoreLean.WilsonLoop.Cubes.IsBox.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.IsBox.cover

/--
info: 'CoreLean.WilsonLoop.Cubes.IsBox.meet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.IsBox.meet

/--
info: 'CoreLean.WilsonLoop.CubeGrid.distGE_unionSites_enlargeIter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.distGE_unionSites_enlargeIter

/--
info: 'CoreLean.WilsonLoop.CubeGrid.distGE_unionSites_shrink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.distGE_unionSites_shrink

/--
info: 'CoreLean.WilsonLoop.CubeGrid.shrink_inner_eq_deepCubes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.shrink_inner_eq_deepCubes

/--
info: 'CoreLean.WilsonLoop.DistGE.compl_unionSites_shrink_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DistGE.compl_unionSites_shrink_inner

/--
info: 'CoreLean.WilsonLoop.Cubes.InShortBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.InShortBox

/--
info: 'CoreLean.WilsonLoop.Cubes.inShortBox_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.inShortBox_box

/--
info: 'CoreLean.WilsonLoop.Cubes.InShortBox.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.InShortBox.mono

/--
info: 'CoreLean.WilsonLoop.Cubes.inShortBox_iff_isSmall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.inShortBox_iff_isSmall

/--
info: 'CoreLean.WilsonLoop.CubeGrid.exists_unionSites_box_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.exists_unionSites_box_eq

/--
info: 'CoreLean.WilsonLoop.CubeGrid.inShortBox_unionSites_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.inShortBox_unionSites_box

/--
info: 'CoreLean.WilsonLoop.CubeGrid.IsUnion.shrinkSites_one_eq_deep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.IsUnion.shrinkSites_one_eq_deep

/-! ### `Core.ReducedRegions` -/

/--
info: 'CoreLean.WilsonLoop.Label.reducedRegion_of_le_oldOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.reducedRegion_of_le_oldOrder

/--
info: 'CoreLean.WilsonLoop.Label.reducedRegion_of_le_baseOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.reducedRegion_of_le_baseOrder

/--
info: 'CoreLean.WilsonLoop.Label.reducedRegion_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.reducedRegion_of_gt

/--
info: 'CoreLean.WilsonLoop.Label.reducedΩ_of_le_oldOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.reducedΩ_of_le_oldOrder

/--
info: 'CoreLean.WilsonLoop.Label.reducedΩ_of_oldOrder_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.reducedΩ_of_oldOrder_lt

/--
info: 'CoreLean.WilsonLoop.Label.reducedΩ_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.reducedΩ_of_gt

/--
info: 'CoreLean.WilsonLoop.Label.reducedΩ_inter_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.reducedΩ_inter_compl

/--
info: 'CoreLean.WilsonLoop.Label.shrunkRegion_succ_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.shrunkRegion_succ_subset

/--
info: 'CoreLean.WilsonLoop.Label.shrunkRegion_succ_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.shrunkRegion_succ_of_eq

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.M_mul_R_mul_pow_baseOrder_succ_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.M_mul_R_mul_pow_baseOrder_succ_eq

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_baseOrder_add_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_baseOrder_add_one

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_of_baseOrder_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_of_baseOrder_lt

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_self

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.oldNbhd_subset_unionSites' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.oldNbhd_subset_unionSites

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.oldNbhd_subset_oldNbhd_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.oldNbhd_subset_oldNbhd_succ

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.oldNbhd_subset_oldNbhd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.oldNbhd_subset_oldNbhd

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_subset_oldNbhd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_subset_oldNbhd

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.sdiff_Ω_oldOrder_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.sdiff_Ω_oldOrder_subset

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.oldNbhd_one_subset_reducedRegion_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.oldNbhd_one_subset_reducedRegion_succ

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.distGE_oldNbhd_reducedRegion_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.distGE_oldNbhd_reducedRegion_succ

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isUnion_shrunkRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isUnion_shrunkRegion

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.distGE_shrunkRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.distGE_shrunkRegion

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_subset_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_subset_succ

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_mono

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_subset_unionSites' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_subset_unionSites

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_subset_oldNbhd_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_subset_oldNbhd_last

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.distGE_oldNbhd_last_compl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.distGE_oldNbhd_last_compl

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_subset_sdiff_Ω' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_subset_sdiff_Ω

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.Ω_subset_reducedΩ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.Ω_subset_reducedΩ

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isUnion_reducedRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isUnion_reducedRegion

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.distGE_reducedRegion_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.distGE_reducedRegion_succ

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.reducedΩ_succ_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.reducedΩ_succ_subset

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isUnion_reducedΩ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isUnion_reducedΩ

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.distGE_reducedΩ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.distGE_reducedΩ

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.reducedSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.reducedSeq

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.reducedSeq_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.reducedSeq_Ω

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_self_subset_treatedBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.reducedRegion_self_subset_treatedBox

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.treatedBox_subset_inter_Z' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.treatedBox_subset_inter_Z

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.treatedBox_subset_unionSites' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.treatedBox_subset_unionSites

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isUnion_treatedBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isUnion_treatedBox

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.inCube_treatedBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.inCube_treatedBox

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.distGE_treatedBox_compl_inter_Z' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.distGE_treatedBox_compl_inter_Z

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.distGE_treatedBox_compl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.distGE_treatedBox_compl

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.distGE_treatedBox_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.distGE_treatedBox_Ω

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isBox_oldNbhd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isBox_oldNbhd

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isBox_shrunkRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isBox_shrunkRegion

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isBox_reducedRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isBox_reducedRegion

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isBox_treatedBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isBox_treatedBox

/-! ### `Core.SiteSets` -/

/--
info: 'CoreLean.WilsonLoop.DistGE.sdiff_union_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DistGE.sdiff_union_sdiff

/-! ### `Core.SmallOldComponents` -/

/--
info: 'CoreLean.WilsonLoop.OperationParams.IsActive.isStartDepth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OperationParams.IsActive.isStartDepth

/--
info: 'CoreLean.WilsonLoop.OperationParams.startDepth_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OperationParams.startDepth_le

/--
info: 'CoreLean.WilsonLoop.OperationParams.IsActive.depth_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OperationParams.IsActive.depth_lt

/--
info: 'CoreLean.WilsonLoop.OperationParams.IsActive.oldOrder_lt_baseOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OperationParams.IsActive.oldOrder_lt_baseOrder

/--
info: 'CoreLean.WilsonLoop.OperationParams.IsActive.baseOrder_add_one_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OperationParams.IsActive.baseOrder_add_one_lt

/--
info: 'CoreLean.WilsonLoop.OperationParams.IsActive.one_le_oldOrder' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OperationParams.IsActive.one_le_oldOrder

/--
info: 'CoreLean.WilsonLoop.OperationParams.IsActive.r_side_baseOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.OperationParams.IsActive.r_side_baseOrder

/--
info: 'CoreLean.WilsonLoop.CubeSystem.InCube.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.InCube.mono

/--
info: 'CoreLean.WilsonLoop.CubeSystem.inCube_iff_isSmall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.inCube_iff_isSmall

/--
info: 'CoreLean.WilsonLoop.CubeSystem.isRelicBox_of_isBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.isRelicBox_of_isBox

/--
info: 'CoreLean.WilsonLoop.Label.oldNbhd_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.oldNbhd_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.oldNbhd_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.oldNbhd_mono

/--
info: 'CoreLean.WilsonLoop.Label.isUnion_oldNbhd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.isUnion_oldNbhd

/--
info: 'CoreLean.WilsonLoop.Label.unionSites_largeCubes_inter_refine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.unionSites_largeCubes_inter_refine

/--
info: 'CoreLean.WilsonLoop.Label.inter_Z_subset_oldNbhd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.inter_Z_subset_oldNbhd

/--
info: 'CoreLean.WilsonLoop.Label.distGE_oldNbhd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.distGE_oldNbhd

/--
info: 'CoreLean.WilsonLoop.Label.mem_smallOldComponents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.mem_smallOldComponents

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.oldOrder_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.oldOrder_lt

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.unionSites_subset_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.unionSites_subset_Z

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.unionSites_eq_oldNbhd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.unionSites_eq_oldNbhd

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isUnion_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isUnion_r

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.distGE_Z_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.distGE_Z_sdiff

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.isRelicBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.isRelicBox

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.ofSmallOld' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.ofSmallOld

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.treatsSmallOld_ofSmallOld' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.treatsSmallOld_ofSmallOld

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.eq_ofSmallOld' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.eq_ofSmallOld

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.TreatsSmallOld.treated_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.TreatsSmallOld.treated_subset

/--
info: 'CoreLean.WilsonLoop.CubeSystem.InCube.inShortBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.InCube.inShortBox

/-! ### `Core.SuccessiveSequences` -/

/--
info: 'CoreLean.WilsonLoop.Label.stageΩ_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageΩ_of_le

/--
info: 'CoreLean.WilsonLoop.Label.stageΩ_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageΩ_of_gt

/--
info: 'CoreLean.WilsonLoop.Label.stageΩ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageΩ_zero

/--
info: 'CoreLean.WilsonLoop.Label.stageΩ_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageΩ_depth

/--
info: 'CoreLean.WilsonLoop.Label.stageΩ_succ_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageΩ_succ_of_ne

/--
info: 'CoreLean.WilsonLoop.Label.stageΩ_succ_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stageΩ_succ_self

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageSeq

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.stageSeq_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.stageSeq_Ω

/--
info: 'CoreLean.WilsonLoop.Label.IsSmallOld.reducedΩ_eq_union_stageDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsSmallOld.reducedΩ_eq_union_stageDomain
