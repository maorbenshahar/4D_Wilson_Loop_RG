import CoreLean.WilsonLoop.Core.CubeLayers
import CoreLean.WilsonLoop.Core.SiteSets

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

/-! ### `Core.SiteSets` -/

/--
info: 'CoreLean.WilsonLoop.DistGE.sdiff_union_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DistGE.sdiff_union_sdiff
