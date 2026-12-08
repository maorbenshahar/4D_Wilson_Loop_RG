import CoreLean.WilsonLoop.Lattice.ConfigAnalytic
import CoreLean.WilsonLoop.Lattice.Form1Single
import CoreLean.WilsonLoop.Lattice.Form1SupNorm

/-!
# Axiom guards: forms on the lattice (`Lattice/Form1*`, `Lattice/ConfigAnalytic`)

`#guard_msgs` checks of `#print axioms` for the results of
`CoreLean/WilsonLoop/Lattice/Form1Single.lean`, `CoreLean/WilsonLoop/Lattice/Form1SupNorm.lean`
and `CoreLean/WilsonLoop/Lattice/ConfigAnalytic.lean`: single-bond forms, sup norms of forms on a
set of sites, forms with values in a set on the bonds of a set of sites, and the configurations
as matrix valued forms, with the passage from holomorphy in the configuration to real
analyticity along real families.  The guards are grouped by the module which declares the
result; each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Lattice.ConfigAnalytic` -/

/--
info: 'CoreLean.Config.toForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.toForm

/--
info: 'CoreLean.Config.toForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.toForm_apply

/--
info: 'CoreLean.Config.ofForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.ofForm

/--
info: 'CoreLean.Config.ofForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.ofForm_apply

/--
info: 'CoreLean.Config.ofForm_toForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.ofForm_toForm

/--
info: 'CoreLean.Config.toForm_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.toForm_one

/--
info: 'CoreLean.Config.analyticAt_ofForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.analyticAt_ofForm_apply

/--
info: 'CoreLean.Config.analyticAt_ofForm_apply_toForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.analyticAt_ofForm_apply_toForm

/--
info: 'CoreLean.Config.analyticAt_toForm_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.analyticAt_toForm_comp

/--
info: 'CoreLean.Config.analyticAt_comp_of_analyticAt_ofForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.analyticAt_comp_of_analyticAt_ofForm

/--
info: 'CoreLean.Config.analyticAt_comp_of_forall_analyticAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.analyticAt_comp_of_forall_analyticAt

/--
info: 'CoreLean.Config.toForm_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.toForm_injective

/--
info: 'CoreLean.Config.toForm_ofForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.toForm_ofForm

/-! ### `Lattice.Form1Single` -/

/--
info: 'CoreLean.Form1.single_apply_eq_piSingle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.single_apply_eq_piSingle

/--
info: 'CoreLean.Form1.single_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.single_apply

/--
info: 'CoreLean.Form1.single_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.single_apply_self

/--
info: 'CoreLean.Form1.single_apply_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.single_apply_of_ne

/--
info: 'CoreLean.Form1.eval_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.eval_apply

/--
info: 'CoreLean.Form1.eval_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.eval_single

/--
info: 'CoreLean.Form1.eval_single_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.eval_single_of_ne

/--
info: 'CoreLean.Form1.cast_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.cast_single

/-! ### `Lattice.Form1SupNorm` -/

/--
info: 'CoreLean.Form1.mem_bondsIn' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.mem_bondsIn

/--
info: 'CoreLean.Form1.bondsIn_mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.bondsIn_mono

/--
info: 'CoreLean.Form1.restrictOn_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_apply

/--
info: 'CoreLean.Form1.restrictOn_apply_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_apply_of_mem

/--
info: 'CoreLean.Form1.restrictOn_apply_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_apply_of_notMem

/--
info: 'CoreLean.Form1.restrictOn_eq_restrictOn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_eq_restrictOn_iff

/--
info: 'CoreLean.Form1.restrictOn_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_restrictOn

/--
info: 'CoreLean.Form1.restrictOn_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_eq_self

/--
info: 'CoreLean.Form1.restrictOn_single_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_single_of_mem

/--
info: 'CoreLean.Form1.norm_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.norm_single

/--
info: 'CoreLean.Form1.supNormOn_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_apply

/--
info: 'CoreLean.Form1.norm_apply_le_supNormOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.norm_apply_le_supNormOn

/--
info: 'CoreLean.Form1.supNormOn_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_le_iff

/--
info: 'CoreLean.Form1.supNormOn_eq_iSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_eq_iSup

/--
info: 'CoreLean.Form1.supNormOn_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_congr

/--
info: 'CoreLean.Form1.supNormOn_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_restrictOn

/--
info: 'CoreLean.Form1.supNormOn_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_mono

/--
info: 'CoreLean.Form1.supNormOn_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_le_norm

/--
info: 'CoreLean.Form1.continuous_supNormOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.continuous_supNormOn

/--
info: 'CoreLean.Form1.supNormOn_single_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_single_le

/--
info: 'CoreLean.Form1.supNormOn_single_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_single_of_mem

/--
info: 'CoreLean.Form1.isIdempotentElem_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.isIdempotentElem_restrictOn

/--
info: 'CoreLean.Form1.restrictOn_restrictOn_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_restrictOn_of_le

/--
info: 'CoreLean.Form1.restrictOn_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_of_forall

/--
info: 'CoreLean.Form1.restrictOn_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_top

/--
info: 'CoreLean.Form1.mem_supportedOn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.mem_supportedOn_iff

/--
info: 'CoreLean.Form1.mem_supportedOn_iff_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.mem_supportedOn_iff_forall

/--
info: 'CoreLean.Form1.restrictOn_mem_supportedOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_mem_supportedOn

/--
info: 'CoreLean.Form1.isClosed_supportedOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.isClosed_supportedOn

/--
info: 'CoreLean.Form1.supNormOn_of_mem_supportedOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_of_mem_supportedOn

/--
info: 'CoreLean.Form1.supNormOn_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_of_forall

/--
info: 'CoreLean.Form1.supNormOn_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_top

/--
info: 'CoreLean.Form1.norm_single_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.norm_single_le_one

/--
info: 'CoreLean.Form1.ValuedIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn

/--
info: 'CoreLean.Form1.valuedIn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.valuedIn_iff

/--
info: 'CoreLean.Form1.ValuedIn.mono_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.mono_right

/--
info: 'CoreLean.Form1.ValuedIn.mono_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.mono_left

/--
info: 'CoreLean.Form1.ValuedIn.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.congr

/--
info: 'CoreLean.Form1.valuedIn_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.valuedIn_zero

/--
info: 'CoreLean.Form1.ValuedIn.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.add

/--
info: 'CoreLean.Form1.ValuedIn.neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.neg

/--
info: 'CoreLean.Form1.ValuedIn.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.sub

/--
info: 'CoreLean.Form1.ValuedIn.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.smul

/--
info: 'CoreLean.Form1.valuedIn_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.valuedIn_single

/--
info: 'CoreLean.Form1.ValuedIn.ofReal_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.ofReal_smul

/--
info: 'CoreLean.Form1.supNormOn_le_of_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_le_of_norm_le

/--
info: 'CoreLean.Form1.supNormOn_realPart_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_realPart_le

/--
info: 'CoreLean.Form1.supNormOn_imaginaryPart_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_imaginaryPart_le

/--
info: 'CoreLean.Form1.norm_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.norm_apply_le
