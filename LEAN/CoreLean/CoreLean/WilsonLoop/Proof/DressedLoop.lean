module

public import CoreLean.WilsonLoop.Cluster.Ursell
public import CoreLean.WilsonLoop.Core.CovariantInsertion
public import CoreLean.WilsonLoop.Core.FamilyInsertions
public import CoreLean.WilsonLoop.Core.LabelNoLargeFields
public import CoreLean.WilsonLoop.Core.OuterVariables
public import CoreLean.WilsonLoop.Core.TouchComponents
public import CoreLean.WilsonLoop.Proof.DressedLoopBounds

/-!
# Dressed loops — [WL] `def:dressed-loop`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:dressed-loops`) carries
the loops of an ensemble through the construction in the form of a *dressed loop*: on a labelled
term of `ϱ_k` (Core `def:density`(iv)), a function of the block field `V_k` and of the outer
variables of the term of the form (`eq:dressed-loop`)

`𝒲_k = Π_i κ^{(k)}(C_i, χ_i) · e^{𝓔_k} [Π_i f^{(i)}_k + Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)]`,

with the objects (a)–(e) of `sec:dressed-loops`: the *groups* of the term, made at the steps
`j ≤ k`, with their *insertions*; the *words* `w_k(𝔅)` of the families `𝔅` of pairwise compatible
groups with disjoint intervals; the *interactions* `Q_k(𝔅) = exp(-Σ_Γ φ_k(Γ))`, the sum over the
clusters `Γ` of the reference gas of the step incompatible with a member of `𝔅`; and the *scalar
exponent* `𝓔_k = E_const,k + Σ_{j ≤ k} Σ_X e^{(j)}_X`.  The class is existential in [WL]: a
function is a dressed loop if it has this form with objects which satisfy the clauses (i)–(vii)
of the definition.

## Main definitions

* `CoreLean.WilsonLoop.Cubes.IsTouchConn`: a union of cubes connected through cubes which touch.
* `CoreLean.WilsonLoop.CubeSystem.groupGrid`, `CoreLean.WilsonLoop.TermGroup`: the grid `π_{j+1}`
  of the step `j + 1 ≤ k`, and a group made at one of the steps `1, …, k` (`InsertionGroup`).
* `CoreLean.WilsonLoop.GField.leadingWord`: the product `Π_c χ_c(U(γ_c))` of the leading words at
  a gauge field.
* `CoreTerm.loopTransport`, `CoreTerm.leadingWord`: the transports `π_c(U_k(b))` of the background
  of a term along the fine bonds of the loops, and the leading words `Π_i f^{(i)}_k`.
* `CoreLean.WilsonLoop.DressedLoopForm`: the objects (a)–(e) on a term `t` of the order `k`
  (`CoreTerm`): the groups with their compatibility, insertions and domains, the numbers of the
  clusters of the reference gas and the weights `θ(W)`, the constant `E_const,k` and the local
  terms.
* `DressedLoopForm.insertionAt`: the insertions at the pair of the background and the outer
  variables at a field of the term.
* `DressedLoopForm.boundGroups`, `DressedLoopForm.insertionWeight`: the regular groups which are not
  cross groups with a traversal `𝔫` of the step in an interval, and
  `ν^{(k)}_𝔫 = Σ_{W ∋ 𝔫} e^{θ(W)} ‖Y_W‖` ([WL] (ii)).
* `DressedLoopForm.IsDeviationSpecies`, `DressedLoopForm.IsWrappingSpecies`,
  `DressedLoopForm.IsCrossSpecies`: the species of the regular groups ([WL] (ii)), with the groups
  `deviationGroups 𝔫`, `wrappingGroups 𝔫` at a traversal and `crossGroups j` made at a step.
* `DressedLoopForm.wrappingWeight`, `DressedLoopForm.crossWeight`: the weighted norms
  `e^{θ + ν σ + ν_e ext} ‖Y_W‖` and `e^{θ + (15/16) ν σ} ‖Y_W‖` of the wrapping and the cross
  species.
* `DressedLoopForm.insertionSup`, `DressedLoopForm.stepNorm`: the supremum of an insertion over a
  set of pairs, and `‖Y_W‖_{(k)}`, that over the space of the step ([WL] (vii)).
* `DressedLoopForm.IsFamily`, `DressedLoopForm.word`, `DressedLoopForm.interaction`,
  `DressedLoopForm.exponent`: the families, `w_k(𝔅)` (`IsArcFamily.word` with the normalised
  traces), `Q_k(𝔅)` and `𝓔_k`.
* `DressedLoopForm.familySum`, `DressedLoopForm.value`: `Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)` and the right
  side of `eq:dressed-loop`.
* `DressedLoopForm.IsDressed`: the clauses of `def:dressed-loop` which are formalised, with the
  constants `DressedLoopConstants` and the bounds at the step `DressedLoopBounds` of
  `Proof/DressedLoopBounds.lean`.
* `CoreLean.WilsonLoop.IsDressedLoop`: a function on the fields of a term is a dressed loop of
  the step `k`: it is the value of a form with the clauses on the support of the term.
* `DressedLoopForm.leading`: the form without groups.

## Main statements

* `DressedLoopForm.interaction_empty`, `DressedLoopForm.word_empty`: `Q_k(∅) = 1`, and the word of
  the empty family is the product of the leading words (`w_k(∅) = Π_i f^{(i)}_k`).
* `DressedLoopForm.value_eq_tsum`: the value is the sum over all the families.
* `DressedLoopForm.IsDressed.norm_interaction_le`: **[WL] `def:dressed-loop`(i)**,
  `|Q_k(𝔅)| ≤ Π_{W ∈ 𝔅} e^{θ(W)}`, from the bound of the clusters incompatible with each member.
* `TermGroup.exists_stepReachIndex_le`: **[WL] `prop:carried-real`(ii)**, the reach of a group
  decreases from a step to the next.
* `DressedLoopForm.IsDressed.enorm_insertionAt_le_stepNorm`: the supremum over the space of the
  step bounds the insertions at the backgrounds.
* `CoreLean.WilsonLoop.isDressedLoop_leadingWord`: the normalised product of the leading words is a
  dressed loop ([WL], the remark after `def:dressed-loop`, at the step `0`).

## Implementation notes

* **What is formalised of the clauses.**  `IsDressed` holds the absolute convergence of the sum
  over the families, clause (i) (the interactions), the part of clause (iii) which does not refer to
  the space of the step (the insertion of `W` is a function of the pair `(U, J(U))` on the
  dependence set `X^+_W` and of the outer variables, defined on a gauge invariant set `𝒟_W` which
  contains the pairs of the backgrounds of the term and the reference data, and covariant there,
  `eq:covariance-law`), clause (iv) with the bounds `eq:scalar-bounds` (`|E_const,k|` and the local
  terms, for the numbers `DressedLoopBounds` which the statements about the run form from
  `eq:step-remainder` and `eq:class-parameters`, `Proof/StepRemainder.lean`), and the geometric part
  of clause (vii) (connected domains; incompatible groups have domains which meet).  Of clause
  (ii) it holds `eq:insertion-bound` for the regular groups which are not cross groups (the
  deviation and the wrapping species) and the atoms first attached in the ordinary step `k`, with
  the four terms of [WL] (`insertionBound`), that there are no attached groups on the term
  without large-field regions, and, for the deviation species, the per-insertion bound
  `eq:per-insertion` by the deviation `eq:insertion-deviation` of the background in the comparison
  regions (`InsertionGroup.comparisonRegion`, `Proof/ComparisonRegion.lean`) with the tails
  `eq:tail-clause`, from which `lem:tail-to-sum` gives the first term of `eq:insertion-bound` with
  its weights (`Proof/DressedLoopTail.lean`), the weighted bound of the wrapping species by the
  last term of `eq:insertion-bound`, and the cross bound `eq:cross-bound` of the cross species made
  at each step `j ≤ k` (with the rate `λ = 15/16`, `crossSizeRate`).  Of (vii) it holds
  `eq:sup-clause` for the deviation species on the term without large-field regions, with the
  supremum over a space of the step which is data of the form (`DressedLoopForm.stepSpace`),
  required to contain the backgrounds of the term and the reference data.  Not yet formalised,
  each a debt (ledger): of (ii), the definition of the regular, attached and atom groups (interior
  groups, `𝒩_j`, the members of a group), of which the form records only the sets, the descent of
  the groups (the cross bound is stated for the cross groups made at the step `j`, which [WL]
  states for those which descend from them), and the summed bounds of the attached groups; the
  definition of the space of the step (the points of the constructions of the term), the
  holomorphy of (iii) on it and on the sets `𝒮_n(U)`, and `eq:insertion-bound` there; the torus
  consistency (vi); and the bounds `eq:production-clause`, `eq:species-production` of (vii).  The
  class formalised here is therefore larger than [WL]'s: an attached group on a term with a
  large-field region whose domain holds every pair absorbs any gauge covariant function, so that
  the class does not yet bound the size of the dressed loop.  Clause (v) (uniformity) is the order
  of the quantifiers in the statements which use the class (`Proof/DressedLoopRun.lean`).  The
  bound `#_j(X_W) + n_j(W)/M ≤ u_⋆ σ(W)` of (vii) holds with `u_⋆ = 1` by the definition of the
  size (`InsertionGroup.size`), a fortiori with [WL]'s `u_⋆ = 2⁸ K_D Λ_* ≥ 1` (`unitConstant`), and
  is not a clause.
* **Clause (ii).**  A traversal `𝔫 = (c, m)` of the step `k` is the run of `L^k` fine bonds of the
  loop `γ_c` at the positions `p` with `⌊p / L^k⌋ = m`, and `W ∋ 𝔫` if `𝔫` is one of the traversals
  of the step `k` of the positions of the intervals of `W` (`InsertionGroup.traversalsAt`).  The
  distances are fine `ℓ^∞`-distances divided by `L^k` (`Proof/DeviationQuantity.lean`).  The sum
  `ν_𝔫` runs over the regular groups which are not cross groups (a regular cross group belongs to
  the cross species; [WL]: a cross group one of whose constituents is attached is itself
  attached) and over the atoms of the step `k` (`DressedLoopForm.atoms`).  The atoms and the
  attached groups are data of the form: [WL] defines them from the regions of the term and the
  members of the groups, which `InsertionGroup` does not record; the clause constrains them only
  by the fields of `IsDressed` (a debt of the gate).  The collar of the marks has `2𝗊_k` layers,
  with [WL]'s range `𝗊_k` of the step or a bound of it (`DressedLoopBounds.collarRange`; the run
  takes `⌊R_k/8⌋ + 1`, `cubeRange`), a number of the bounds at the step since
  `𝗊_k = ⌈(r_m + R_K + 1)/M⌉` (`stepRange`, `lem:regions`(iii)) grows with the range `r_m` of
  the mean of the step as the coupling tends to `0`.
* **The gate.**  Until the open clauses are formalised (the remaining bounds of (ii), the
  holomorphy of (iii), the torus consistency (vi) and the remaining bounds of (vii)), no
  analytic conclusion (a bound on a dressed loop, on the numerator or on the step factors) may take
  `IsDressedLoop`, `ParameterConstants.TubeSetting.IsDressedAt` or
  `ParameterConstants.TubeSetting.IsEnsembleDressedAt` as a hypothesis: it would rest on a class
  which does not yet carry the bounds which make [WL]'s conclusions true.
* **The local terms** ([WL] (iv)) are indexed by the clusters of the reference gas of the step `j`
  which contain a group that is not interior on the term (`sec:old-regions`: a domain cube in the
  collar `𝒩_m` of `2 q_m` layers of cubes of `π_m` about `Λ_m^c`, or a member of an earlier
  generation not interior at its own step; the regions have lifetimes).  Interior groups are not
  yet defined in Lean, so the clause asks only that there be no local terms on the term without
  large-field regions (`IsDressed.localTerm_eq_zero`); the indexing "near the large-field region"
  is a debt.  The indices are multisets of groups of the step, not tied to the reference gas.
* **The groups** are the `TermGroup`s, groups `InsertionGroup (π_{j+1}) γ` made at the steps
  `j + 1 ∈ {1, …, k}` (at the step `0` no group is made), with the loops `γ_c` read on the fine
  lattice.  The groups of a term are a set of them; a family is a finite subset with pairwise
  compatible members whose intervals are disjoint (`IsInsertionFamily`).  The dependence set is
  `X^+_W`, the closed `ℓ^∞`-neighbourhood of radius `8M` of the domain (`dependenceSet`), and the
  size `σ(W)` that of the step at which `W` was made (`InsertionGroup.size` on the grid of that
  step, with the block size `M`).
* **The reference gas.**  The interactions read numbers `φ_k(Γ)` of the multisets `Γ` of groups of
  the term which vanish off the clusters (`HardCoreGas.IsCluster` for the incompatibility of the
  groups): [WL] gives the clusters "with numbers `φ_k(Γ)`".  The local terms `e^{(j)}_X` are numbers
  of the multisets of groups of the step `j` (the clusters of the reference gas of that step).
* **Insertions.**  The insertion `Y_W` is a function of the pair on `X^+_W` and of the outer
  variables of the term (`CoreTerm.outerVariables`; [WL] (b): "a function of the block field `V_k`
  and of the outer variables of the term"), evaluated at the background of the term
  (`CoreTerm.backgroundConfig`) with its current at the spacing `a`.  The covariance law rotates
  the outer variables by the adjoint action (`CubeSystem.adLatticeForms`), as the fields of a term
  transform (`DensityTerm.ComponentForm.GaugeAction.StateCovariant`).
* **The transports** of the words are `π_i(U(b))` for the background `U` of the term on the torus
  (`CoreTerm.backgroundField`: `U_k` on `W⁺`, continued by the datum `V₀` of the layer `0`, so that
  on a large-field region the transports contain outer variables, as in [WL] (c)).
* **The form holds on the support.**  `IsDressedLoop` asks the identity `eq:dressed-loop` at the
  fields at which the integrand of the term does not vanish, where the factor of a term of the
  numerator is defined (`ParameterConstants.TubeSetting.carriedLoop_eq_div`).

## References

* [WL] `sec:dressed-loops` (a)–(e), `eq:projective-norm`, `lem:word-norm`, `def:dressed-loop`,
  `eq:dressed-loop`, `eq:covariance-law`, `sec:reference-gas`.
* Core `def:density`.
-/

@[expose] public section

open Finset PiTensorProduct

open scoped Matrix.Norms.L2Operator TensorProduct ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {Λ : ℝ}

/-! ### Unions of cubes connected through touching cubes -/

namespace Cubes

variable {m : ℕ}

/-- **A union of cubes connected through touching cubes** ([WL] `def:dressed-loop`(vii)): any two
of its cubes are joined by a chain of its cubes in which consecutive ones have a point in common;
in particular it is nonempty. -/
def IsTouchConn (X : Finset (Fin 4 → ZMod m)) : Prop :=
  ((touchGraph m).induce (X : Set (Fin 4 → ZMod m))).Connected

theorem IsTouchConn.nonempty {X : Finset (Fin 4 → ZMod m)} (h : IsTouchConn X) : X.Nonempty := by
  obtain ⟨c⟩ := SimpleGraph.Connected.nonempty h
  exact ⟨c.1, c.2⟩

end Cubes

/-! ### The groups of a term -/

/-- **The grid `π_{j+1}` of the groups of the step `j + 1`**, for `j < k ≤ k_C` (Core
`def:localisation`(iv); `CubeSystem.pi`): the groups made at the step `j + 1` have their domains in
it ([WL] `sec:dressed-loops`(a)). -/
abbrev CubeSystem.groupGrid (C : CubeSystem) {k : ℕ} (hk : k ≤ C.k) (j : Fin k) :
    CubeGrid C.size :=
  C.pi (j + 1) (by omega)

variable (C) in
/-- **A group of a term of the order `k`** ([WL] `sec:dressed-loops`(a)): a group
`InsertionGroup (π_{j+1}) γ` made at one of the steps `j + 1 = 1, …, k`, on the loops `γ` read on
the fine lattice. -/
abbrev TermGroup {κ : Type*} (γ : κ → List (Bond C.size)) {k : ℕ} (hk : k ≤ C.k) : Type _ :=
  Σ j : Fin k, InsertionGroup (C.groupGrid hk j) γ

/-- **The fine length `L^j` of a traversal of the step of a group**, for a group made at the step
`j = W.1 + 1`. -/
abbrev termGroupScale {κ : Type*} {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k ≤ C.k}
    (W : TermGroup C γ hk) : ℕ :=
  C.L ^ ((W.1 : ℕ) + 1)

/-! ### The leading words -/

namespace GField

variable {κ : Type*} [Fintype κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c)) {n : ℕ}
  (γ : κ → List (Bond n))

/-- **The product of the leading words at a gauge field** ([WL] `sec:dressed-loops`(c)):
`Π_c χ_c(U(γ_c))`, the normalised traces of the transports `π_c(U(b))` of `U` around the paths
`γ_c`. -/
def leadingWord (U : GField G n) : ℂ :=
  ∏ c, ntrL ((γ c).map fun b ↦ (π c (U.val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ)).prod

end GField

/-! ### The transports of the background of a term -/

variable {k : ℕ} (t : CoreTerm C G k) {κ : Type*} [DecidableEq κ] {d : κ → ℕ}
  (π : ∀ c, UnitaryRep G (d c))
  (γ : κ → List (Bond C.size))

namespace CoreTerm

/-- **The transports of the background along the bonds** ([WL] `sec:dressed-loops`(c)): `π_c(U(b))`
for the background `U` of the term on the torus at the field `x` (`CoreTerm.backgroundField`). -/
def loopTransport (x : t.Field) (c : κ) (b : Bond C.size) : Matrix (Fin (d c)) (Fin (d c)) ℂ :=
  (π c ((t.backgroundField x).val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ)

/-- **The leading words** ([WL] `sec:dressed-loops`(c)): `Π_i f^{(i)}_k = Π_i χ_i(U_k(C_i))`, the
product of the leading words at the background of the term on the torus. -/
def leadingWord [Fintype κ] (x : t.Field) : ℂ :=
  (t.backgroundField x).leadingWord π γ

end CoreTerm

/-! ### The form of a dressed loop -/

/-- **The objects of a dressed loop on a term** ([WL] `sec:dressed-loops`(a)–(e)), for a term `t`
of the order `k` and the loops `γ_c` (on the fine lattice) with the representations `π_c`: the
groups of the term, their compatibility (a symmetric relation under which groups whose intervals
share a bond are incompatible), the insertions `Y_W` as functions of the pair on the dependence set
`X^+_W` and of the outer variables of the term, the sets `𝒟_W` of pairs on which they are given,
the numbers `φ_k(Γ)` of the clusters of the reference gas of the step, the weights `θ(W)` of
clause (i), the constant `E_const,k` and the local terms `e^{(j)}_X` of the scalar exponent.

The clauses which the objects of a dressed loop satisfy are `DressedLoopForm.IsDressed`. -/
structure DressedLoopForm where
  /-- The groups of the term ([WL] (a)). -/
  groups : Set (TermGroup C γ t.label.ord_le)
  /-- The incompatibility of the groups of the term ([WL] (a): "The groups of a term carry a
  symmetric relation, their compatibility"). -/
  Incompatible : TermGroup C γ t.label.ord_le → TermGroup C γ t.label.ord_le → Prop
  /-- The incompatibility is symmetric. -/
  incompatible_symm : ∀ W W', Incompatible W W' → Incompatible W' W
  /-- "Two groups whose intervals share a bond are incompatible" ([WL] (a)). -/
  incompatible_of_not_disjoint : ∀ W W', ¬Disjoint W.2.places W'.2.places → Incompatible W W'
  /-- The insertion `Y_W` of a group ([WL] (b)), a tensor over its intervals, as a function of the
  pair `(U, J)` on its dependence set `X^+_W` and of the outer variables of the term. -/
  insertion : ∀ W : TermGroup C γ t.label.ord_le, PairOn N (W.2.dependenceSet (8 * C.M)) →
    ((j : ℕ) → Form1 N (C.cellNum j)) → ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1))
      (Fin (d I.1.1)) ℂ
  /-- The set `𝒟_W` of the pairs on `X^+_W` on which the insertion is given ([WL] (iii),
  `eq:production-space`). -/
  domain : ∀ W : TermGroup C γ t.label.ord_le, Set (PairOn N (W.2.dependenceSet (8 * C.M)))
  /-- The numbers `φ_k(Γ)` of the clusters of the reference gas of the step ([WL] (d)). -/
  clusterNumber : Multiset (TermGroup C γ t.label.ord_le) → ℂ
  /-- The weights `θ(W)` of the groups ([WL] (i)). -/
  θ : TermGroup C γ t.label.ord_le → ℝ
  /-- The constant `E_const,k` of the scalar exponent ([WL] (e)). -/
  constant : ℂ
  /-- The local terms `e^{(j)}_X` of the step `j + 1`, indexed by the clusters `X` of its reference
  gas ([WL] (e), (iv)). -/
  localTerm : (j : Fin k) → Multiset (InsertionGroup (C.groupGrid t.label.ord_le j) γ) → ℂ
  /-- The attached groups ([WL] (ii): the groups attached to a large-field region or to its
  boundary layer, and the cross groups one of whose constituents is attached); the others are the
  *regular* groups. -/
  attached : Set (TermGroup C γ t.label.ord_le)
  /-- The atoms first attached in the ordinary step `m` ([WL] `sec:old-regions`: an attached group
  none of whose members was attached, whose domain had a cube of `𝒩_m` when it was made at the step
  `m`, or one of whose comparison regions left the small-field region of the step `m`) (data of
  the form; see `IsDressed`). -/
  atoms : ℕ → Set (TermGroup C γ t.label.ord_le)
  /-- The coefficients `b_W ≥ 0` of the bounds of the insertions of the deviation species by the
  deviation of the background at the group ([WL] (ii) `eq:per-insertion`).  [WL] fixes `b_W` at
  the step at which `W` was made; here it is free data of the form at the step `k`, constrained
  only by the clauses of `IsDressed` (the carrying of the groups from a step to the next is not
  formalised: a debt). -/
  perInsertionCoeff : TermGroup C γ t.label.ord_le → ℝ
  /-- The space of the step `k` ([WL] (vii), (iii)): the pairs `(𝐔, 𝐉)` on the whole torus, with
  the outer variables, at which the insertions are bounded in `eq:sup-clause`.  [WL] defines it
  as the set of the points of the constructions of the term; here it is data of the form, which
  `IsDressed` requires to contain the backgrounds of the term and its reference data (a debt). -/
  stepSpace : Set (PairOn N (univ : Finset (Site C.size)) × ((j : ℕ) → Form1 N (C.cellNum j)))

namespace DressedLoopForm

variable {t π γ} (F : DressedLoopForm t γ (d := d))

/-- **The incompatibility of the groups as a hard-core gas** (with the activities `0`, which do
not enter): its clusters (`HardCoreGas.IsCluster`) are the clusters of [WL] `sec:reference-gas`.
A group is incompatible with itself, its intervals being nonempty. -/
def incompatibilityGas : HardCoreGas (TermGroup C γ t.label.ord_le) where
  Incompatible := F.Incompatible
  incompatible_refl W := F.incompatible_of_not_disjoint W W fun h ↦
    W.2.places_nonempty.ne_empty (disjoint_self.1 h)
  incompatible_symm := F.incompatible_symm
  activity _ := 0

/-- A group is incompatible with itself ([WL] (a): its intervals share a bond with themselves). -/
theorem incompatible_refl (W : TermGroup C γ t.label.ord_le) : F.Incompatible W W :=
  F.incompatibilityGas.incompatible_refl W

/-- **A family of groups of the term** ([WL] (a)): a finite set of groups of the term, pairwise
compatible, whose intervals are pairwise disjoint. -/
def IsFamily (𝔅 : Finset (TermGroup C γ t.label.ord_le)) : Prop :=
  (𝔅 : Set _) ⊆ F.groups ∧ IsInsertionFamily F.Incompatible (fun W ↦ W.2.places) 𝔅

theorem isFamily_empty : F.IsFamily ∅ :=
  ⟨by simp, isInsertionFamily_empty⟩

/-- The intervals of the members of a family are a family of arcs (`IsArcFamily`). -/
theorem IsFamily.isArcFamily {F : DressedLoopForm t γ (d := d)}
    {𝔅 : Finset (TermGroup C γ t.label.ord_le)} (h : F.IsFamily 𝔅) :
    IsArcFamily (fun W ↦ W.2.intervals) 𝔅 :=
  h.2.isArcFamily

/-- **The insertions at a field of the term** ([WL] (b), (iii)): `Y_W` at the pair
`(U|_{X^+_W}, J(U)|_{X^+_W})` of the background `U` of the term, with its current at the spacing
`a`, and at the outer variables of the term. -/
def insertionAt (a : ℂ) (hG : G.LieInput) (x : t.Field) (W : TermGroup C γ t.label.ord_le) :
    ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ :=
  F.insertion W (PairOn.ofCurrent a hG _ (t.backgroundConfig x)) (t.outerVariables x)

/-- **The groups of the insertion bound at a traversal** ([WL] `def:dressed-loop`(ii)): the regular
groups of the term which are not cross groups (the regular groups other than the cross species:
the deviation and the wrapping species) and the atoms first attached in the ordinary step `k`,
with the traversal `𝔫` of the step `k` (of `L^k` fine bonds) in an interval. -/
def boundGroups (𝔫 : κ × ℕ) : Set (TermGroup C γ t.label.ord_le) :=
  {W | W ∈ F.groups ∧ (W ∉ F.attached ∧ ¬W.2.IsCross ∨ W ∈ F.atoms k) ∧
    𝔫 ∈ W.2.traversalsAt (C.L ^ k)}

theorem boundGroups_subset (𝔫 : κ × ℕ) : F.boundGroups 𝔫 ⊆ F.groups := fun _ h ↦ h.1

/-- **The weighted insertions at a traversal** ([WL] `def:dressed-loop`(ii)):
`ν^{(k)}_𝔫 = Σ_{W ∋ 𝔫} e^{θ(W)} ‖Y_W‖`, the sum over the groups `boundGroups 𝔫`, with the
projective norms of the insertions at the field `x` (`eq:projective-norm`). -/
def insertionWeight (a : ℂ) (hG : G.LieInput) (x : t.Field) (𝔫 : κ × ℕ) : ℝ :=
  ∑' W, (F.boundGroups 𝔫).indicator (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W

/-- **The interaction of a family** ([WL] (d)): `Q_k(𝔅) = exp(-Σ_Γ φ_k(Γ))`, the sum over the
clusters `Γ` incompatible with a member of `𝔅`. -/
def interaction (𝔅 : Finset (TermGroup C γ t.label.ord_le)) : ℂ :=
  Complex.exp (-∑' Γ, {Γ : Multiset _ | ∃ q ∈ Γ, ∃ W ∈ 𝔅, F.Incompatible q W}.indicator
    F.clusterNumber Γ)

/-- **The scalar exponent** ([WL] (e)): `𝓔_k = E_const,k + Σ_{j ≤ k} Σ_X e^{(j)}_X`. -/
def exponent : ℂ :=
  F.constant + ∑ j, ∑' X, F.localTerm j X

/-- **`Q_k(∅) = 1`**: no cluster is incompatible with a member of the empty family. -/
@[simp]
theorem interaction_empty : F.interaction ∅ = 1 := by
  simp [interaction]

variable [Fintype κ]

variable (π) in
/-- **The word of a family** `w_k(𝔅)` ([WL] (c)): [WL]'s word `IsArcFamily.word` of the family,
with the normalised traces, the transports of the background and the insertions at the field. -/
def word (a : ℂ) (hG : G.LieInput) (x : t.Field) {𝔅 : Finset (TermGroup C γ t.label.ord_le)}
    (h : F.IsFamily 𝔅) : ℂ :=
  h.isArcFamily.word (fun _ ↦ ntrL) (t.loopTransport π x) fun W ↦ F.insertionAt a hG x W

variable (π) in
/-- **The term of a family** in `eq:dressed-loop`: `Q_k(𝔅) w_k(𝔅)` for a family, `0` for a set of
groups which is not a family. -/
def familyTerm (a : ℂ) (hG : G.LieInput) (x : t.Field) (𝔅 : Finset (TermGroup C γ t.label.ord_le)) :
    ℂ :=
  open scoped Classical in
  if h : F.IsFamily 𝔅 then F.interaction 𝔅 * F.word π a hG x h else 0

variable (π) in
/-- **The sum over the nonempty families** `Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)` ([WL] `eq:dressed-loop`). -/
def familySum (a : ℂ) (hG : G.LieInput) (x : t.Field) : ℂ :=
  ∑' 𝔅 : Finset (TermGroup C γ t.label.ord_le), {𝔅 | 𝔅.Nonempty}.indicator
    (F.familyTerm π a hG x) 𝔅

variable (π) in
/-- **The value of the form** ([WL] `eq:dressed-loop`):
`κ · e^{𝓔_k} [Π_i f^{(i)}_k + Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)]`, for the normalisation
`κ₀ = Π_i κ^{(k)}(C_i, χ_i)`. -/
def value (a : ℂ) (hG : G.LieInput) (κ₀ : ℂ) (x : t.Field) : ℂ :=
  κ₀ * Complex.exp F.exponent * (t.leadingWord π γ x + F.familySum π a hG x)

/-! #### The empty family -/

/-- **The word of the empty family is the product of the leading words** ([WL] (c):
`w_k(∅) = Π_i f^{(i)}_k`). -/
theorem word_empty (a : ℂ) (hG : G.LieInput) (x : t.Field) :
    F.word π a hG x F.isFamily_empty = t.leadingWord π γ x :=
  F.isFamily_empty.isArcFamily.word_empty _ _ _

/-- The term of the empty family is the product of the leading words. -/
@[simp]
theorem familyTerm_empty (a : ℂ) (hG : G.LieInput) (x : t.Field) :
    F.familyTerm π a hG x ∅ = t.leadingWord π γ x := by
  simp [familyTerm, F.isFamily_empty, word_empty]

/-- **The value as a sum over all the families** ([WL] `eq:dressed-loop`, the empty family carrying
the leading words), when the sum converges. -/
theorem value_eq_tsum (a : ℂ) (hG : G.LieInput) (κ₀ : ℂ) (x : t.Field)
    (hs : Summable (F.familyTerm π a hG x)) :
    F.value π a hG κ₀ x = κ₀ * Complex.exp F.exponent * ∑' 𝔅, F.familyTerm π a hG x 𝔅 := by
  classical
  rw [value, familySum, hs.tsum_eq_add_tsum_ite ∅, familyTerm_empty]
  congr 3
  ext 𝔅
  by_cases h : 𝔅 = ∅
  · simp [h]
  · simp [Set.indicator, Finset.nonempty_iff_ne_empty, h]

end DressedLoopForm

/-! ### The comparison regions of the groups of a term -/

namespace TermGroup

variable {κ : Type*} {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k ≤ C.k} (W : TermGroup C γ hk)

/-- The fine length `L^j` of a traversal of the step of a group is the side `M L^j` of its grid
divided by `M`. -/
theorem termGroupScale_eq_side_div : termGroupScale W = (C.groupGrid hk W.1).side / C.M := by
  rw [CubeSystem.pi_side, CubeSystem.M, Nat.mul_div_cancel_left _ (pow_pos C.L_pos _)]

variable [DecidableEq κ]

/-- The traversals of the step of a group which meet it are those of `L^j` fine bonds. -/
theorem traversals_eq_traversalsAt : W.2.traversals C.M = W.2.traversalsAt (termGroupScale W) := by
  rw [termGroupScale_eq_side_div, InsertionGroup.traversals_eq_traversalsAt]

/-- **The comparison region of a group** at a traversal of its step
(`InsertionGroup.comparisonRegion`), with the radii `R_t = C_box M (t + 1)` of [WL]. -/
def comparisonRegion (𝔪 : κ × ℕ) : Finset (Site C.size) :=
  W.2.comparisonRegion C.M (boxConstant * C.M) 𝔪

/-- **The deviation of the background at a group** `Dev_𝔪(W; U)` ([WL] `eq:insertion-deviation`;
`InsertionGroup.insertionDeviation`). -/
def insertionDeviation (𝔪 : κ × ℕ) (U : GField G C.size) : ℝ :=
  W.2.insertionDeviation C.M (boxConstant * C.M) 𝔪 U

/-- **The reach of a group at a traversal of a later step** `t^{(k)}_𝔫(W)`, for a traversal of
`s'` fine bonds (`InsertionGroup.stepReachIndex`). -/
def stepReachIndex (s' : ℕ) (𝔫 : κ × ℕ) : ℕ :=
  W.2.stepReachIndex C.M (boxConstant * C.M) s' 𝔫

/-- **The extent of a group** `ext(W)` (`InsertionGroup.extent`). -/
def extent : ℝ :=
  W.2.extent C.M (boxConstant * C.M)

/-- **A group embeds in the torus** (`InsertionGroup.Embeds`), with the smallest period `N^{(j)}`
of the torus in the units of the step `j` of the group. -/
def Embeds : Prop :=
  W.2.Embeds C.M (boxConstant * C.M) (C.cellNum ((W.1 : ℕ) + 1))

/-- **The weight of the size and the extent of a group** `ν σ(W) + ν_e ext(W)` ([WL]
`def:dressed-loop`(ii)), with the extent rate `ν_e = ν/(2 C_box Λ_*)`, both taken at the step at
which `W` was made. -/
def sizeWeight (ν Λ : ℝ) : ℝ :=
  ν * W.2.size C.M + extentRate ν Λ * W.extent

/-- **The reach decreases from a step to the next** ([WL] `def:dressed-loop`(ii)): a traversal
`𝔫'` of the step `m + 1` in an interval of `W`, made at a step `j ≤ m`, contains a traversal `𝔫`
of the step `m` in an interval of `W` with `t^{(m+1)}_{𝔫'}(W) ≤ t^{(m)}_𝔫(W)`
(`InsertionGroup.exists_stepReachIndex_le`, which says why the inequality is not claimed for
every `𝔫 ⊂ 𝔫'`). -/
theorem exists_stepReachIndex_le {m : ℕ} (hm : (W.1 : ℕ) + 1 ≤ m) {𝔫' : κ × ℕ}
    (h𝔫' : 𝔫' ∈ W.2.traversalsAt (C.L ^ (m + 1))) :
    ∃ 𝔫 ∈ W.2.traversalsAt (C.L ^ m), TraversalLiesIn (C.L ^ m) (C.L ^ (m + 1)) 𝔫 𝔫' ∧
      W.stepReachIndex (C.L ^ (m + 1)) 𝔫' ≤ W.stepReachIndex (C.L ^ m) 𝔫 := by
  have hR : 0 < boxConstant * C.M := by
    have := C.L_pos
    unfold boxConstant CubeSystem.M
    positivity
  exact W.2.exists_stepReachIndex_le
    (by rw [← termGroupScale_eq_side_div]; exact pow_dvd_pow _ hm)
    (pow_dvd_pow _ m.le_succ) (pow_pos C.L_pos _) hR h𝔫'

end TermGroup

/-! ### The clauses -/

namespace DressedLoopForm

variable {t π γ} (F : DressedLoopForm t γ (d := d))

/-- **A group of the deviation species** ([WL] `def:dressed-loop`(ii)): a regular group of the
term with one interval which embeds in the torus (`InsertionGroup.Embeds`, with the radii
`C_box M (t + 1)` and the smallest period `N^{(j)}` of the torus in the units of the step `j` of
the group). -/
def IsDeviationSpecies (W : TermGroup C γ t.label.ord_le) : Prop :=
  W ∈ F.groups ∧ W ∉ F.attached ∧ W.Embeds

/-- **The groups of the deviation species at a traversal** `𝔫` of the step `k` of the term: those
with `𝔫` in an interval. -/
def deviationGroups (𝔫 : κ × ℕ) : Set (TermGroup C γ t.label.ord_le) :=
  {W | F.IsDeviationSpecies W ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k)}

/-- **The weighted coefficient of a group in the tail clause** ([WL] `eq:tail-clause`):
`e^{ν σ(W) + ν_e ext(W)} β_W` with `β_W = b_W ℓ_W L^{2j}`, the size `σ(W)`, the extent `ext(W)`
and the number `ℓ_W` of the cubes of the domain taken at the step `j` at which `W` was made. -/
def tailCoeff {Λ : ℝ} (c : DressedLoopConstants Λ) (W : TermGroup C γ t.label.ord_le) : ℝ :=
  Real.exp (W.sizeWeight c.ν Λ) *
    (F.perInsertionCoeff W * W.2.domain.card * (termGroupScale W : ℝ) ^ 2)

/-- **A group of the wrapping species** ([WL] `def:dressed-loop`(ii)): a regular group of the term
with one interval which does not embed in the torus. -/
def IsWrappingSpecies (W : TermGroup C γ t.label.ord_le) : Prop :=
  W ∈ F.groups ∧ W ∉ F.attached ∧ ¬W.2.IsCross ∧ ¬W.Embeds

/-- **The groups of the wrapping species at a traversal** `𝔫` of the step `k` of the term: those
with `𝔫` in an interval. -/
def wrappingGroups (𝔫 : κ × ℕ) : Set (TermGroup C γ t.label.ord_le) :=
  {W | F.IsWrappingSpecies W ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k)}

/-- **A regular group with one interval is of the deviation or of the wrapping species** ([WL]
`def:dressed-loop`(ii): "the groups with one interval which are not attached to a large-field
region are of two species"). -/
theorem isDeviationSpecies_or_isWrappingSpecies {W : TermGroup C γ t.label.ord_le}
    (hW : W ∈ F.groups) (ha : W ∉ F.attached) (hc : ¬W.2.IsCross) :
    F.IsDeviationSpecies W ∨ F.IsWrappingSpecies W := by
  by_cases he : W.Embeds
  · exact .inl ⟨hW, ha, he⟩
  · exact .inr ⟨hW, ha, hc, he⟩

/-- **A group of the cross species** ([WL] `def:dressed-loop`(ii)): a regular cross group of the
term (a cross group one of whose constituents is attached is itself attached). -/
def IsCrossSpecies (W : TermGroup C γ t.label.ord_le) : Prop :=
  W ∈ F.groups ∧ W ∉ F.attached ∧ W.2.IsCross

/-- **The groups of the cross species made at the step `j`** ([WL] `eq:cross-bound`; the step of
a group of `π_{i+1}` is `i + 1`). -/
def crossGroups (j : ℕ) : Set (TermGroup C γ t.label.ord_le) :=
  {W | F.IsCrossSpecies W ∧ (W.1 : ℕ) + 1 = j}

/-- **The supremum of an insertion over a set of pairs**, in `ℝ≥0∞` (`⊤` if the insertion is
unbounded there): the supremum of `‖Y_W‖` at the restrictions to `X^+_W` of the pairs of `S` on
the torus, with their outer variables. -/
def insertionSup
    (S : Set (PairOn N (univ : Finset (Site C.size)) × ((j : ℕ) → Form1 N (C.cellNum j))))
    (W : TermGroup C γ t.label.ord_le) : ℝ≥0∞ :=
  ⨆ p ∈ S, ‖F.insertion W (p.1.restrict (subset_univ _)) p.2‖ₑ

/-- The supremum of an insertion grows with the set of pairs. -/
theorem insertionSup_mono {S S' : Set (PairOn N (univ : Finset (Site C.size)) ×
    ((j : ℕ) → Form1 N (C.cellNum j)))} (h : S ⊆ S') (W : TermGroup C γ t.label.ord_le) :
    F.insertionSup S W ≤ F.insertionSup S' W :=
  biSup_mono h

/-- **The supremum of an insertion over the space of the step** `‖Y_W‖_{(k)}` ([WL]
`def:dressed-loop`(vii)): `insertionSup` over the space of the step `F.stepSpace`. -/
def stepNorm (W : TermGroup C γ t.label.ord_le) : ℝ≥0∞ :=
  F.insertionSup F.stepSpace W

/-- **The supremum over a larger set of pairs bounds `‖Y_W‖_{(k)}`** (for the inclusion of the
spaces of two steps, [WL] `lem:space-inclusion`). -/
theorem stepNorm_mono {S} (h : F.stepSpace ⊆ S) (W : TermGroup C γ t.label.ord_le) :
    F.stepNorm W ≤ F.insertionSup S W :=
  F.insertionSup_mono h W

/-- **The weighted norm of a group of the wrapping species** ([WL] `def:dressed-loop`(ii)):
`e^{θ(W) + ν σ(W) + ν_e ext(W)} ‖Y_W‖` at the field `x`, the summand of the weighted bound of the
wrapping species. -/
def wrappingWeight {Λ : ℝ} (c : DressedLoopConstants Λ) (a : ℂ) (hG : G.LieInput) (x : t.Field)
    (W : TermGroup C γ t.label.ord_le) : ℝ :=
  Real.exp (F.θ W + W.sizeWeight c.ν Λ) * ‖F.insertionAt a hG x W‖

/-- **The weighted norm of a group of the cross species** ([WL] `eq:cross-bound`):
`e^{θ(W) + (15/16) ν σ(W)} ‖Y_W‖` at the field `x`. -/
def crossWeight {Λ : ℝ} (c : DressedLoopConstants Λ) (a : ℂ) (hG : G.LieInput) (x : t.Field)
    (W : TermGroup C γ t.label.ord_le) : ℝ :=
  Real.exp (F.θ W + crossSizeRate * c.ν * W.2.size C.M) * ‖F.insertionAt a hG x W‖

variable [Fintype κ]

variable (π) in
/-- **The clauses of [WL] `def:dressed-loop` which are formalised**, for the constants `c`, the
numbers `b` of the bounds at the step and the spacing `a` of the current (see the module docstring
for the clauses not yet formalised):

* the sum over the families converges absolutely at the fields of the support of the term;
* (i) the weights satisfy `0 ≤ θ(W) ≤ ν σ(W)/16`, the numbers of the multisets which are not
  clusters vanish, and `Σ_{Γ ≁ W} |φ_k(Γ)| ≤ θ(W)` for every group `W`, the sum converging;
* (ii) `eq:insertion-bound` for the regular groups which are not cross groups and the atoms first
  attached in the ordinary step `k`: at every field of the support and every traversal `𝔫` of the
  step, `ν^{(k)}_𝔫 = Σ_{W ∋ 𝔫} e^{θ(W)} ‖Y_W‖` converges and is at most `insertionBound` at the
  background of the term; there are no attached groups on the term without large-field regions; an
  atom is attached, first attached at one step, no earlier than the step at which it was made.
  The groups of the deviation species satisfy `eq:per-insertion` and `eq:tail-clause`: their
  comparison regions lie in `Ω_k`, `e^{θ(W)} ‖Y_W‖ ≤ b_W Dev_𝔪(W; U_k)` at every traversal `𝔪`
  of the step of `W` in its interval, with `b_W ≥ 0`, and for every traversal `𝔫` of the step `k`
  and every `t ≥ 1`, `Σ_{W ∋ 𝔫, t^{(k)}_𝔫(W) ≥ t} e^{ν σ(W) + ν_e ext(W)} β_W ≤ C_χ ρ̃_k L^{2k} W_t`
  (`b.devCoeff = C_χ ρ̃_k`), the sum converging.
  The attached groups and the atoms are data of the form, which [WL] defines from the regions of
  the term and the members of the groups: until those are formalised, they are constrained only by
  these fields (a debt of the gate), and the atoms are not required to be attached at an ordinary
  step.  The groups of the wrapping species satisfy the last term of `eq:insertion-bound` with
  weights: `Σ_{W ∋ 𝔫} e^{θ(W) + ν σ(W) + ν_e ext(W)} ‖Y_W‖ ≤ b.wrapBound` (`wrappingWeight`), the
  sum converging.  The groups
  of the cross species made at a step `j ≤ k` satisfy `eq:cross-bound`:
  `Σ_W e^{θ(W) + (15/16) ν σ(W)} ‖Y_W‖ ≤ 2^{k-j+1} A^×_j` (`crossWeight`,
  `b.crossBound j = A^×_j`), and `≤ A^×_j` on the term without large-field regions, the sum
  converging;
* (iii) the domains `𝒟_W` are gauge invariant, contain the pairs of the backgrounds of the term at
  the fields of its support and the reference pair, and the insertions are covariant on them
  (`eq:covariance-law`, with the outer variables rotated by the adjoint action);
* (iv) `eq:scalar-bounds`: `|E_const,k| ≤ Σ_{j ≤ k} ε_j` (`b.constBound`); the local terms of the
  step `j + 1` converge absolutely, there are none on the term without large-field regions, and
  at every traversal `𝔫` of the step those whose index has a member with `𝔫` in an interval sum
  to at most `C_lt τ̂_{j+1}²` (`b.localBound (j + 1)`);
* (vii) the domain of every group is connected through cubes which touch, and the domains of two
  incompatible groups have a point in common (their sites are within distance one); the space of
  the step contains the pairs of the backgrounds of the term, with its outer variables, and the
  reference data, and on the term without large-field regions the groups of the deviation species
  satisfy `eq:sup-clause`:
  `Σ_{W ∋ 𝔫} e^{θ(W) + λ_c ν σ(W) + ν_e ext(W)} ‖Y_W‖_{(k)} ≤ C_c ρ_k` (`b.supBound`). -/
structure IsDressed (c : DressedLoopConstants Λ) (b : DressedLoopBounds) (a : ℂ)
    (hG : G.LieInput) : Prop where
  summable_familyTerm : ∀ x, t.integrand x ≠ 0 → Summable fun 𝔅 ↦ ‖F.familyTerm π a hG x 𝔅‖
  θ_nonneg : ∀ W ∈ F.groups, 0 ≤ F.θ W
  θ_le : ∀ W ∈ F.groups, F.θ W ≤ c.ν * W.2.size C.M / 16
  clusterNumber_eq_zero : ∀ Γ, ¬(F.incompatibilityGas.IsCluster Γ ∧ ∀ q ∈ Γ, q ∈ F.groups) →
    F.clusterNumber Γ = 0
  summable_clusterNumber : Summable fun Γ ↦ ‖F.clusterNumber Γ‖
  tsum_incompatible_le : ∀ W ∈ F.groups,
    ∑' Γ, {Γ : Multiset _ | ∃ q ∈ Γ, F.Incompatible q W}.indicator
      (fun Γ ↦ ‖F.clusterNumber Γ‖) Γ ≤ F.θ W
  summable_insertionWeight : ∀ x, t.integrand x ≠ 0 → ∀ 𝔫 : κ × ℕ,
    Summable ((F.boundGroups 𝔫).indicator fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖)
  insertionWeight_le : ∀ x, t.integrand x ≠ 0 → ∀ 𝔫 : κ × ℕ,
    F.insertionWeight a hG x 𝔫 ≤ insertionBound c b t.label γ (t.backgroundField x) 𝔫
  attached_eq_empty : t.label.NoLargeFields → F.attached = ∅
  atoms_subset_attached : ∀ m, F.atoms m ⊆ F.attached
  made_le_of_mem_atoms : ∀ m, ∀ W ∈ F.atoms m, (W.1 : ℕ) + 1 ≤ m
  eq_of_mem_atoms : ∀ m m', ∀ W ∈ F.atoms m, W ∈ F.atoms m' → m = m'
  perInsertionCoeff_nonneg : ∀ W, F.IsDeviationSpecies W → 0 ≤ F.perInsertionCoeff W
  comparisonRegion_subset : ∀ W, F.IsDeviationSpecies W → ∀ 𝔪 ∈ W.2.traversals C.M,
    W.comparisonRegion 𝔪 ⊆ t.label.Ω k
  perInsertion_le : ∀ x, t.integrand x ≠ 0 → ∀ W, F.IsDeviationSpecies W →
    ∀ 𝔪 ∈ W.2.traversals C.M, Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖ ≤
      F.perInsertionCoeff W * W.insertionDeviation 𝔪 (t.backgroundField x)
  summable_tailCoeff : ∀ 𝔫 : κ × ℕ, Summable ((F.deviationGroups 𝔫).indicator (F.tailCoeff c))
  tsum_tailCoeff_le : ∀ (𝔫 : κ × ℕ) (r : ℕ), 1 ≤ r →
    ∑' W, {W | W ∈ F.deviationGroups 𝔫 ∧
        r ≤ W.stepReachIndex (C.L ^ k) 𝔫}.indicator
      (F.tailCoeff c) W ≤ b.devCoeff * ((C.L ^ k : ℕ) : ℝ) ^ 2 * tailSum c.tailRate r
  summable_wrappingWeight : ∀ x, t.integrand x ≠ 0 → ∀ 𝔫 : κ × ℕ,
    Summable ((F.wrappingGroups 𝔫).indicator (F.wrappingWeight c a hG x))
  tsum_wrappingWeight_le : ∀ x, t.integrand x ≠ 0 → ∀ 𝔫 : κ × ℕ,
    ∑' W, (F.wrappingGroups 𝔫).indicator (F.wrappingWeight c a hG x) W ≤ b.wrapBound
  summable_crossWeight : ∀ x, t.integrand x ≠ 0 → ∀ j : ℕ,
    Summable ((F.crossGroups j).indicator (F.crossWeight c a hG x))
  tsum_crossWeight_le : ∀ x, t.integrand x ≠ 0 → ∀ j ≤ k,
    ∑' W, (F.crossGroups j).indicator (F.crossWeight c a hG x) W ≤
      2 ^ (k - j + 1) * b.crossBound j
  tsum_crossWeight_le_of_noLargeFields : t.label.NoLargeFields → ∀ x, t.integrand x ≠ 0 →
    ∀ j ≤ k, ∑' W, (F.crossGroups j).indicator (F.crossWeight c a hG x) W ≤ b.crossBound j
  isGaugeInvariant_domain : ∀ W ∈ F.groups, PairOn.IsGaugeInvariant G (F.domain W)
  ofCurrent_mem_domain : ∀ W ∈ F.groups, ∀ x, t.integrand x ≠ 0 →
    PairOn.ofCurrent a hG _ (t.backgroundConfig x) ∈ F.domain W
  trivial_mem_domain : ∀ W ∈ F.groups, PairOn.trivial ∈ F.domain W
  insertion_gauge : ∀ W ∈ F.groups, ∀ (v : GaugeTransform G.carrier C.size) q o, q ∈ F.domain W →
    F.insertion W (GaugeTransform.map G.carrier.subtype v • q)
        (C.adLatticeForms (fun y ↦ (v y : (Matrix (Fin N) (Fin N) ℂ)ˣ)) o) =
      insertionConj ℂ γ (v.repUnits fun c ↦ (π c).toGL) W.2.intervals (F.insertion W q o)
  norm_constant_le : ‖F.constant‖ ≤ b.constBound
  summable_localTerm : ∀ j, Summable fun X ↦ ‖F.localTerm j X‖
  localTerm_eq_zero : t.label.NoLargeFields → ∀ j X, F.localTerm j X = 0
  tsum_localTerm_le : ∀ (j : Fin k) (𝔫 : κ × ℕ),
    ∑' X, {X : Multiset _ | ∃ W ∈ X, 𝔫 ∈ W.traversals C.M}.indicator
      (fun X ↦ ‖F.localTerm j X‖) X ≤ b.localBound (j + 1 : ℕ)
  isConnected_domain : ∀ W ∈ F.groups,
    Cubes.IsTouchConn W.2.domain
  domains_meet : ∀ W ∈ F.groups, ∀ W' ∈ F.groups, F.Incompatible W W' →
    ¬Disjoint (siteNbhd ((C.groupGrid t.label.ord_le W.1).unionSites W.2.domain) 1)
      ((C.groupGrid t.label.ord_le W'.1).unionSites W'.2.domain)
  ofCurrent_mem_stepSpace : ∀ x, t.integrand x ≠ 0 →
    (PairOn.ofCurrent a hG univ (t.backgroundConfig x), t.outerVariables x) ∈ F.stepSpace
  reference_mem_stepSpace : (PairOn.trivial, 0) ∈ F.stepSpace
  tsum_stepNorm_le : t.label.NoLargeFields → ∀ 𝔫 : κ × ℕ,
    ∑' W, (F.deviationGroups 𝔫).indicator (fun W ↦ ENNReal.ofReal
      (Real.exp (F.θ W + supSizeRate * c.ν * W.2.size C.M + extentRate c.ν Λ * W.extent)) *
        F.stepNorm W) W ≤ ENNReal.ofReal b.supBound

namespace IsDressed

variable {F} {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- **No atoms without large-field regions**: the atoms are attached, and there are no attached
groups on the term without large-field regions. -/
theorem atoms_eq_empty (h : F.IsDressed π c b a hG) (hZ : t.label.NoLargeFields) (m : ℕ) :
    F.atoms m = ∅ :=
  Set.subset_empty_iff.1 ((h.atoms_subset_attached m).trans (h.attached_eq_empty hZ).le)

/-- **The supremum over the space of the step bounds the insertion at the background**: the pair
of the background of the term at a field of its support, with its outer variables, is a point of
the space of the step. -/
theorem enorm_insertionAt_le_stepNorm (h : F.IsDressed π c b a hG) {x : t.Field}
    (hx : t.integrand x ≠ 0) (W : TermGroup C γ t.label.ord_le) :
    ‖F.insertionAt a hG x W‖ₑ ≤ F.stepNorm W := by
  have := le_iSup₂ (f := fun p (_ : p ∈ F.stepSpace) ↦
    ‖F.insertion W (p.1.restrict (subset_univ _)) p.2‖ₑ) _ (h.ofCurrent_mem_stepSpace x hx)
  rwa [PairOn.restrict_ofCurrent] at this

/-- **The numbers of the clusters incompatible with a set of groups** are bounded by the sum of the
weights of the groups ([WL] `def:dressed-loop`(i)): a cluster incompatible with a member of `𝔅` is
incompatible with one of them, and the clusters incompatible with `W` carry at most `θ(W)`. -/
theorem tsum_incompatible_family_le (h : F.IsDressed π c b a hG)
    {𝔅 : Finset (TermGroup C γ t.label.ord_le)} (h𝔅 : (𝔅 : Set _) ⊆ F.groups) :
    ∑' Γ, {Γ : Multiset _ | ∃ q ∈ Γ, ∃ W ∈ 𝔅, F.Incompatible q W}.indicator
      (fun Γ ↦ ‖F.clusterNumber Γ‖) Γ ≤ ∑ W ∈ 𝔅, F.θ W := by
  have hs W : Summable ({Γ : Multiset _ | ∃ q ∈ Γ, F.Incompatible q W}.indicator
      fun Γ ↦ ‖F.clusterNumber Γ‖) :=
    h.summable_clusterNumber.indicator _
  calc _ ≤ ∑' Γ, ∑ W ∈ 𝔅, {Γ : Multiset _ | ∃ q ∈ Γ, F.Incompatible q W}.indicator
          (fun Γ ↦ ‖F.clusterNumber Γ‖) Γ := by
        refine (h.summable_clusterNumber.indicator _).tsum_le_tsum (fun Γ ↦ ?_)
          (summable_sum fun W _ ↦ hs W)
        by_cases hΓ : ∃ q ∈ Γ, ∃ W ∈ 𝔅, F.Incompatible q W
        · obtain ⟨q, hq, W, hW, hqW⟩ := hΓ
          rw [Set.indicator_of_mem (s := {Γ : Multiset _ | ∃ q ∈ Γ, ∃ W ∈ 𝔅, F.Incompatible q W})
            ⟨q, hq, W, hW, hqW⟩]
          refine le_trans ?_ (Finset.single_le_sum (f := fun W ↦
            {Γ : Multiset _ | ∃ q ∈ Γ, F.Incompatible q W}.indicator
              (fun Γ ↦ ‖F.clusterNumber Γ‖) Γ)
            (fun W _ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _) hW)
          rw [Set.indicator_of_mem (s := {Γ : Multiset _ | ∃ q ∈ Γ, F.Incompatible q W})
            ⟨q, hq, hqW⟩]
        · rw [Set.indicator_of_notMem hΓ]
          exact Finset.sum_nonneg fun W _ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
    _ = ∑ W ∈ 𝔅, ∑' Γ, {Γ : Multiset _ | ∃ q ∈ Γ, F.Incompatible q W}.indicator
          (fun Γ ↦ ‖F.clusterNumber Γ‖) Γ :=
        Summable.tsum_finsetSum fun W _ ↦ hs W
    _ ≤ ∑ W ∈ 𝔅, F.θ W := Finset.sum_le_sum fun W hW ↦ h.tsum_incompatible_le W (h𝔅 hW)

/-- **The bound of the interactions** ([WL] `def:dressed-loop`(i)):
`|Q_k(𝔅)| ≤ Π_{W ∈ 𝔅} e^{θ(W)}` for a set of groups of the term. -/
theorem norm_interaction_le (h : F.IsDressed π c b a hG)
    {𝔅 : Finset (TermGroup C γ t.label.ord_le)} (h𝔅 : (𝔅 : Set _) ⊆ F.groups) :
    ‖F.interaction 𝔅‖ ≤ ∏ W ∈ 𝔅, Real.exp (F.θ W) := by
  rw [interaction, Complex.norm_exp, ← Real.exp_sum]
  refine Real.exp_le_exp.2 (((Complex.re_le_norm _).trans_eq (norm_neg _)).trans ?_)
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · simpa only [norm_indicator_eq_indicator_norm] using h.summable_clusterNumber.indicator _
  · simpa only [norm_indicator_eq_indicator_norm] using h.tsum_incompatible_family_le h𝔅

end IsDressed

end DressedLoopForm

/-! ### The form without groups -/

namespace DressedLoopForm

/-- **The form without groups**: no groups, no clusters, `𝓔_k = 0`.  Its value is the normalised
product of the leading words; it is the form of the observable at the step `0` ([WL], the remark
after `def:dressed-loop`: "At `k = 0` there are no groups, the product `κ^{(0)}` is empty, and
`𝓔_0 = 0`"). -/
def leading : DressedLoopForm t γ (d := d) where
  groups := ∅
  Incompatible _ _ := True
  incompatible_symm _ _ h := h
  incompatible_of_not_disjoint _ _ _ := trivial
  insertion _ _ _ := 0
  domain _ := Set.univ
  clusterNumber _ := 0
  θ _ := 0
  constant := 0
  localTerm _ _ := 0
  attached := ∅
  atoms _ := ∅
  perInsertionCoeff _ := 0
  stepSpace := Set.univ

variable {t γ} [Fintype κ] {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ}
  {hG : G.LieInput}

/-- A nonempty set of groups is not a family of the form without groups. -/
theorem familyTerm_leading_of_nonempty (x : t.Field) {𝔅 : Finset (TermGroup C γ t.label.ord_le)}
    (h𝔅 : 𝔅.Nonempty) : (leading t γ).familyTerm π a hG x 𝔅 = 0 := by
  obtain ⟨W, hW⟩ := h𝔅
  unfold familyTerm
  split_ifs with h
  · exact (Set.notMem_empty W (h.1 hW)).elim
  · rfl

/-- The form without groups has no nonempty families. -/
@[simp]
theorem familySum_leading (x : t.Field) : (leading t γ).familySum π a hG x = 0 := by
  refine (tsum_congr fun 𝔅 ↦ ?_).trans tsum_zero
  by_cases h𝔅 : 𝔅.Nonempty
  · rw [Set.indicator_of_mem h𝔅, familyTerm_leading_of_nonempty π x h𝔅]
  · exact Set.indicator_of_notMem h𝔅 _

/-- **The value of the form without groups** is the normalised product of the leading words. -/
@[simp]
theorem value_leading (κ₀ : ℂ) (x : t.Field) :
    (leading t γ).value π a hG κ₀ x = κ₀ * t.leadingWord π γ x := by
  rw [value, familySum_leading]
  simp [exponent, leading]

/-- **The form without groups satisfies the clauses**, with every constant, nonnegative bounds
(`DressedLoopBounds.Nonneg`) and an insertion bound which is nonnegative on the support (given by
`insertionBound_nonneg`, or `insertionBound_nonneg_of_Z_eq_empty` without large-field region):
all their sums are empty ([WL], the remark after `def:dressed-loop`). -/
theorem isDressed_leading (hb : b.Nonneg)
    (hins : ∀ x, t.integrand x ≠ 0 → ∀ 𝔫,
      0 ≤ insertionBound c b t.label γ (t.backgroundField x) 𝔫) :
    (leading t γ (d := d)).IsDressed π c b a hG where
  summable_familyTerm x _ := summable_of_ne_finset_zero (s := {∅}) fun 𝔅 h𝔅 ↦ by
    rw [familyTerm_leading_of_nonempty π x (Finset.nonempty_iff_ne_empty.2
      (Finset.notMem_singleton.1 h𝔅)), norm_zero]
  θ_nonneg _ h := (Set.notMem_empty _ h).elim
  θ_le _ h := (Set.notMem_empty _ h).elim
  clusterNumber_eq_zero _ _ := rfl
  summable_clusterNumber := by simp [leading]
  tsum_incompatible_le _ h := (Set.notMem_empty _ h).elim
  summable_insertionWeight _ _ _ := by simp [boundGroups, leading]
  insertionWeight_le x hx 𝔫 := by
    simpa [insertionWeight, boundGroups, leading] using hins x hx 𝔫
  attached_eq_empty _ := rfl
  atoms_subset_attached _ := le_rfl
  made_le_of_mem_atoms _ _ h := (Set.notMem_empty _ h).elim
  eq_of_mem_atoms _ _ _ h := (Set.notMem_empty _ h).elim
  perInsertionCoeff_nonneg _ h := (Set.notMem_empty _ h.1).elim
  comparisonRegion_subset _ h := (Set.notMem_empty _ h.1).elim
  perInsertion_le _ _ _ h := (Set.notMem_empty _ h.1).elim
  summable_tailCoeff _ := by simp [deviationGroups, IsDeviationSpecies, leading]
  tsum_tailCoeff_le _ r _ := by
    simpa [deviationGroups, IsDeviationSpecies, leading] using
      mul_nonneg (mul_nonneg hb.devCoeff (sq_nonneg _)) (tailSum_nonneg c.tailRate r)
  isGaugeInvariant_domain _ h := (Set.notMem_empty _ h).elim
  ofCurrent_mem_domain _ h := (Set.notMem_empty _ h).elim
  trivial_mem_domain _ h := (Set.notMem_empty _ h).elim
  insertion_gauge _ h := (Set.notMem_empty _ h).elim
  norm_constant_le := by simpa [leading] using hb.constBound
  summable_localTerm _ := by simp [leading]
  localTerm_eq_zero _ _ _ := rfl
  tsum_localTerm_le j _ := by simpa [leading] using hb.localBound (j + 1 : ℕ)
  isConnected_domain _ h := (Set.notMem_empty _ h).elim
  domains_meet _ h := (Set.notMem_empty _ h).elim
  ofCurrent_mem_stepSpace _ _ := Set.mem_univ _
  reference_mem_stepSpace := Set.mem_univ _
  tsum_stepNorm_le _ _ := by simp [deviationGroups, IsDeviationSpecies, leading]
  summable_wrappingWeight _ _ _ := by simp [wrappingGroups, IsWrappingSpecies, leading]
  tsum_wrappingWeight_le _ _ _ := by
    simpa [wrappingGroups, IsWrappingSpecies, leading] using hb.wrapBound
  summable_crossWeight _ _ _ := by simp [crossGroups, IsCrossSpecies, leading]
  tsum_crossWeight_le _ _ j _ := by
    simpa [crossGroups, IsCrossSpecies, leading] using hb.crossBound j
  tsum_crossWeight_le_of_noLargeFields _ _ _ j _ := by
    simpa [crossGroups, IsCrossSpecies, leading] using hb.crossBound j

end DressedLoopForm

variable [Fintype κ] (c : DressedLoopConstants Λ) (b : DressedLoopBounds) (a : ℂ)
  (hG : G.LieInput) (κ₀ : ℂ)

/-- **A dressed loop of the step `k`** on the term `t` ([WL] `def:dressed-loop`), for the loops
`γ_c` with the representations `π_c`, the constants `c`, the numbers `b` of the bounds at the step,
the spacing `a` of the current and the normalisation `κ₀ = Π_i κ^{(k)}(C_i, χ_i)`: a function of
the fields of the term which, at every field of the support of the term, is the value
`eq:dressed-loop` of objects (a)–(e) satisfying the clauses of the definition
(`DressedLoopForm.IsDressed`, of which the module docstring lists the clauses not yet
formalised). -/
def IsDressedLoop (W : t.Field → ℂ) : Prop :=
  ∃ F : DressedLoopForm t γ (d := d), F.IsDressed π c b a hG ∧
    ∀ x, t.integrand x ≠ 0 → W x = F.value π a hG κ₀ x

/-- **The normalised product of the leading words is a dressed loop of every step**, with every
constant and all nonnegative bounds: it is the value of the form without groups
(`DressedLoopForm.leading`).  At the step `0` this is [WL]'s remark after `def:dressed-loop` that
the observable is a dressed loop. -/
theorem isDressedLoop_leadingWord (hb : b.Nonneg)
    (hins : ∀ x, t.integrand x ≠ 0 → ∀ 𝔫,
      0 ≤ insertionBound c b t.label γ (t.backgroundField x) 𝔫) :
    IsDressedLoop t π γ c b a hG κ₀ fun x ↦ κ₀ * t.leadingWord π γ x :=
  ⟨.leading t γ, DressedLoopForm.isDressed_leading π hb hins,
    fun x _ ↦ by simp⟩

end CoreLean.WilsonLoop
