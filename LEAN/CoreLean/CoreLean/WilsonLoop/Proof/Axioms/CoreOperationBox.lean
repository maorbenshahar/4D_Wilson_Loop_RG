import CoreLean.WilsonLoop.Core.AxialTree

/-!
# Axiom guards: CoreOperationBox

The box of the operation `𝐑` on small regions of large fields (Core, `sec:box`): the tree of
`lem:axial-poincare` of a box and `lem:box-gauges`(i) (`Core/AxialTree.lean`).  The guards are
grouped by the module which declares the result; each fails the build if the list of axioms of
the declaration changes.
-/

/-! ### `Core.AxialTree` -/

/--
info: 'CoreLean.WilsonLoop.axialTree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.axialTree

/--
info: 'CoreLean.WilsonLoop.axialRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.axialRoot

/--
info: 'CoreLean.WilsonLoop.mem_axialTree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_axialTree

/--
info: 'CoreLean.WilsonLoop.mem_axialRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_axialRoot

/--
info: 'CoreLean.WilsonLoop.axialTree_subset_bondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.axialTree_subset_bondsIn

/--
info: 'CoreLean.WilsonLoop.pt_mem_box_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.pt_mem_box_iff

/--
info: 'CoreLean.WilsonLoop.exists_pt_eq_of_mem_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_pt_eq_of_mem_box

/--
info: 'CoreLean.WilsonLoop.pt_sub_unit_mem_box_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.pt_sub_unit_mem_box_iff

/--
info: 'CoreLean.WilsonLoop.isTree_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isTree_iff

/--
info: 'CoreLean.WilsonLoop.pt_add_unit_mem_box_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.pt_add_unit_mem_box_iff

/--
info: 'CoreLean.WilsonLoop.mem_axialTree_box_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_axialTree_box_iff

/--
info: 'CoreLean.WilsonLoop.GField.hs_sub_one_le_of_eq_one_on_axialTree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.hs_sub_one_le_of_eq_one_on_axialTree

/--
info: 'CoreLean.WilsonLoop.GField.norm_sub_one_le_of_eq_one_on_axialTree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.norm_sub_one_le_of_eq_one_on_axialTree
