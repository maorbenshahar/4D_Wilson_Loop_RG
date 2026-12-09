import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.PiLp
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.SignedPerm

/-!
# Axiom guards: the spaces `PiLp`

`#guard_msgs` checks of `#print axioms` for the results of `ForMathlib/Analysis/Normed/Lp/` on the
spaces `PiLp p (fun _ : ι ↦ W)`: the single vectors (`PiLp.lean`) and the group of the signed
permutations of the coordinates, acting by linear isometries (`SignedPerm.lean`).  The guards are
grouped by the module which declares the result; each fails the build if the list of axioms of
the declaration changes.
-/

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
