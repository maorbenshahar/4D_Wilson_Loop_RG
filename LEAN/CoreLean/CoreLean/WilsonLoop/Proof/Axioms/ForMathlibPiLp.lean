import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.CubicLattice
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.PiLp
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.SignedPerm

/-!
# Axiom guards: the spaces `PiLp`

`#guard_msgs` checks of `#print axioms` for the results of `ForMathlib/Analysis/Normed/Lp/` on the
spaces `PiLp p (fun _ : ι ↦ W)`: the single vectors (`PiLp.lean`) and the group of the signed
permutations of the coordinates, acting by linear isometries (`SignedPerm.lean`); and of
`ForMathlib/Analysis/InnerProductSpace/CubicLattice.lean` on the cubic lattices `2a ℤ^ι` of `ℝ^ι`:
the bridge to Mathlib's `ZSpan`, the cube `[-a, a]^ι` as a fundamental domain, and the distance to
the lattice.  The guards are grouped by the module which declares the result; each fails the
build if the list of axioms of the declaration changes.
-/

/-! ### `ForMathlib.Analysis.InnerProductSpace.CubicLattice` -/

/--
info: 'AddSubgroup.infDist_add_left_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddSubgroup.infDist_add_left_of_mem

/--
info: 'EuclideanSpace.cubeIco_subset_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.cubeIco_subset_cube

/--
info: 'EuclideanSpace.cube_eq_preimage_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.cube_eq_preimage_pi

/--
info: 'EuclideanSpace.measurableSet_cubeIco' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.measurableSet_cubeIco

/--
info: 'EuclideanSpace.measurableSet_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.measurableSet_cube

/--
info: 'EuclideanSpace.cubicLatticeBasis_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.cubicLatticeBasis_apply

/--
info: 'EuclideanSpace.cubicLatticeBasis_repr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.cubicLatticeBasis_repr

/--
info: 'EuclideanSpace.norm_le_norm_sub_of_mem_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.norm_le_norm_sub_of_mem_cube

/--
info: 'EuclideanSpace.infDist_cubicLattice_of_mem_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.infDist_cubicLattice_of_mem_cube

/--
info: 'EuclideanSpace.cube_subset_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.cube_subset_closedBall

/--
info: 'EuclideanSpace.isCompact_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.isCompact_cube

/--
info: 'EuclideanSpace.volume_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.volume_cube

/--
info: 'EuclideanSpace.cubicLattice_eq_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.cubicLattice_eq_span

/--
info: 'EuclideanSpace.isClosed_cubicLattice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.isClosed_cubicLattice

/--
info: 'EuclideanSpace.exists_add_mem_cubeIco' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.exists_add_mem_cubeIco

/--
info: 'EuclideanSpace.infDist_cubicLattice_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.infDist_cubicLattice_le

/--
info: 'EuclideanSpace.cubeIco_eq_vadd_fundamentalDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.cubeIco_eq_vadd_fundamentalDomain

/--
info: 'EuclideanSpace.isAddFundamentalDomain_cubeIco' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.isAddFundamentalDomain_cubeIco

/--
info: 'EuclideanSpace.cubeIco_ae_eq_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.cubeIco_ae_eq_cube

/--
info: 'EuclideanSpace.restrict_cubeIco' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.restrict_cubeIco

/--
info: 'EuclideanSpace.setIntegral_cube_comp_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.setIntegral_cube_comp_add

/--
info: 'EuclideanSpace.integrableOn_cube_comp_add_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.integrableOn_cube_comp_add_iff

/--
info: 'EuclideanSpace.ae_restrict_cube_comp_add_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.ae_restrict_cube_comp_add_iff

/-! ### `ForMathlib.Analysis.Normed.Lp.PiLp` -/

/--
info: 'PiLp.sum_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PiLp.sum_single

/--
info: 'PiLp.addMonoidHom_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PiLp.addMonoidHom_ext

/--
info: 'PiLp.continuousLinearMap_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PiLp.continuousLinearMap_ext

/-! ### `ForMathlib.Analysis.Normed.Lp.SignedPerm` -/

/--
info: 'SignedPerm.card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SignedPerm.card

/--
info: 'SignedPerm.reflection_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SignedPerm.reflection_mul_self

/--
info: 'SignedPerm.reflection_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SignedPerm.reflection_inv

/--
info: 'SignedPerm.linearIsometryEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SignedPerm.linearIsometryEquiv_apply

/--
info: 'SignedPerm.linearIsometryEquiv_apply_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SignedPerm.linearIsometryEquiv_apply_perm

/--
info: 'SignedPerm.linearIsometryEquiv_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SignedPerm.linearIsometryEquiv_mul

/--
info: 'SignedPerm.linearIsometryEquiv_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SignedPerm.linearIsometryEquiv_one

/--
info: 'SignedPerm.linearIsometryEquiv_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SignedPerm.linearIsometryEquiv_inv

/--
info: 'SignedPerm.linearIsometryEquiv_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SignedPerm.linearIsometryEquiv_symm

/--
info: 'SignedPerm.linearIsometryEquiv_reflection_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SignedPerm.linearIsometryEquiv_reflection_apply

/--
info: 'SignedPerm.linearIsometryEquiv_reflection_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SignedPerm.linearIsometryEquiv_reflection_single

/--
info: 'SignedPerm.linearIsometryEquiv_reflection_reflection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SignedPerm.linearIsometryEquiv_reflection_reflection
