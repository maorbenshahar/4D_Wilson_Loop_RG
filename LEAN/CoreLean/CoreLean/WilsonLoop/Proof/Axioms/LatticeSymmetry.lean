import CoreLean.WilsonLoop.Proof.LatticeSymmetry

/-!
# Axiom guards: the symmetries of the lattice

`#guard_msgs` checks of `#print axioms` for the symmetries `h(x) = O x + t` of the lattice
([WL], before `cor:symmetries`): their action on the sites and on the bonds, their group
structure and signs, and the pull-back of the gauge fields (`Proof/LatticeSymmetry.lean`).  Each
guard fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Proof.LatticeSymmetry` -/

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.image_translation_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.image_translation_site

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.mem_image_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.mem_image_site

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.site_mem_image_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.site_mem_image_site

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.instOne' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.instOne

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.instMul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.instMul

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.instInv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.instInv

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.instGroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.instGroup

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.instMulActionSite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.instMulActionSite

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.perm_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.perm_one

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.sign_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.sign_one

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.shift_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.shift_one

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.perm_mul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.perm_mul

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.sign_mul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.sign_mul

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.shift_mul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.shift_mul

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.perm_inv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.perm_inv

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.sign_inv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.sign_inv

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.shift_inv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.shift_inv

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.translation_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.translation_zero

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.site_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.site_zero

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.one_site' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.one_site

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.site_inv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.site_inv

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.smul_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.smul_def

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.toPerm_eq_siteEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.toPerm_eq_siteEquiv

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.one_bond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.one_bond

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.site_invSite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.site_invSite

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.invSite_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.invSite_site

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.invSite_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.invSite_injective

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.eps_mul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.eps_mul

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.mul_site' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.mul_site

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.mul_bond' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.mul_bond

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.signUnit' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.signUnit

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.signUnit_mul_self' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.signUnit_mul_self

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.signUnit_eq_signUnit_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.signUnit_eq_signUnit_iff

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.eps_eq_signUnit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.eps_eq_signUnit

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.eps_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.eps_mul_self

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.signUnit_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.signUnit_one

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.signUnit_mul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.signUnit_mul

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.signUnit_inv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.signUnit_inv

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.translation_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.translation_add

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.image_site_eq_smul_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.image_site_eq_smul_finset

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.instMulActionBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.instMulActionBond

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.smul_bond_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.smul_bond_def

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.inv_bond_bond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.inv_bond_bond

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.bond_inv_bond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.bond_inv_bond

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.pullback_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.pullback_mul

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.pullback_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.pullback_one
