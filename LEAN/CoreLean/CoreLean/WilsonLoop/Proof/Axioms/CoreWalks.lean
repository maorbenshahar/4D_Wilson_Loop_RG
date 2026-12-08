import CoreLean.WilsonLoop.Core.StepData
import CoreLean.WilsonLoop.Core.WalkTermFamily

/-!
# Axiom guards: CoreWalks

The guards of the families of walk terms as data of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:walk-expansion`, `lem:real-walk-families`;
`Core/WalkTermFamily.lean`, `Core/StepData.lean`): the unions of families and of expansions, the
real version, and the adjoint, the block seminorm and the norm of the data.  The guards are grouped by the module which declares the
result; each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.StepData` -/

/--
info: 'CoreLean.WilsonLoop.mem_lieData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_lieData

/--
info: 'CoreLean.WilsonLoop.mem_lieCData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_lieCData

/--
info: 'CoreLean.WilsonLoop.lieData_subset_lieCData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieData_subset_lieCData

/--
info: 'CoreLean.WilsonLoop.dataKind_isBlockSeminorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.dataKind_isBlockSeminorm

/--
info: 'CoreLean.WilsonLoop.dataKindConjStr_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.dataKindConjStr_star

/--
info: 'CoreLean.WilsonLoop.dataKindConjStr_lieC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.dataKindConjStr_lieC

/--
info: 'CoreLean.WilsonLoop.dataNorm₂_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.dataNorm₂_nonneg

/--
info: 'CoreLean.WilsonLoop.dataNorm₂_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.dataNorm₂_sq

/--
info: 'CoreLean.WilsonLoop.restrS_isIdempotentElem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.restrS_isIdempotentElem

/-! ### `Core.WalkTermFamily` -/

/--
info: 'CoreLean.WilsonLoop.WalkTermFamily.opParam_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.WalkTermFamily.opParam_def

/--
info: 'CoreLean.WilsonLoop.WalkTermFamily.IsExpansion.opParamWith_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.WalkTermFamily.IsExpansion.opParamWith_one

/--
info: 'CoreLean.WilsonLoop.WalkTermFamily.IsFamily.union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.WalkTermFamily.IsFamily.union

/--
info: 'CoreLean.WilsonLoop.WalkTermFamily.IsExpansion.union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.WalkTermFamily.IsExpansion.union

/--
info: 'CoreLean.WilsonLoop.WalkTermFamily.IsCompressedBy.union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.WalkTermFamily.IsCompressedBy.union

/--
info: 'CoreLean.WilsonLoop.WalkTermFamily.MapsToOn.union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.WalkTermFamily.MapsToOn.union

/--
info: 'CoreLean.WilsonLoop.WalkTermFamily.conjOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.WalkTermFamily.conjOp_apply

/--
info: 'CoreLean.WilsonLoop.WalkTermFamily.realPartOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.WalkTermFamily.realPartOp_apply

/--
info: 'CoreLean.WilsonLoop.WalkTermFamily.realPartOp_apply_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.WalkTermFamily.realPartOp_apply_of_mem

/--
info: 'CoreLean.WilsonLoop.WalkTermFamily.IsFamily.realVersion' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.WalkTermFamily.IsFamily.realVersion

/--
info: 'CoreLean.WilsonLoop.WalkTermFamily.MapsToOn.realVersion_term_isReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.WalkTermFamily.MapsToOn.realVersion_term_isReal

/--
info: 'CoreLean.WilsonLoop.WalkTermFamily.IsExpansion.realVersion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.WalkTermFamily.IsExpansion.realVersion

/--
info: 'CoreLean.WilsonLoop.WalkTermFamily.IsPairFunction.union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.WalkTermFamily.IsPairFunction.union
