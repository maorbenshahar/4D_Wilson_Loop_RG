module

public import CoreLean.WilsonLoop.Core.FamilyPlaces

/-!
# Groups with a tag and a size — [WL] `sec:dressed-loops`(a), `def:dressed-loop`(vii)

A group of a term of [WL] (`sec:dressed-loops`(a)) is more than its geometry: a group made at a
step carries the constituents, links and occurrences from which it was made (`def:groups-of-step`),
and two groups with the same localisation domains and intervals may differ in their insertions and
in their compatibility with the other groups.  The groups of a term are countably many: they are
finite sets of constituents, clusters and sequences.  A `TaggedGroup` is a group of insertions
(`InsertionGroup`, its geometry) together with a *tag* in a type `τ`, which tells apart the groups
of equal geometry, and its *size* `σ(W) ≥ 1`.

The size is data, fixed at the step at which the group is made ([WL] `sec:dressed-loops`(a): "fixed
at the step `j`").  For the groups of an ordinary step it is the geometric count
`#_j(X_W) + n_j(W)/M` (`InsertionGroup.size`, here `TaggedGroup.geomSize`); for the groups which
the `𝐑`-operation makes it is the number of Supplement `S-eq:operation-group-size`, which may be
smaller.  The class of dressed loops asks `#_j(X_W) + n_j(W)/M ≤ u_⋆ σ(W)` with a constant
`u_⋆ ≥ 1` (`def:dressed-loop`(vii)); that bound is a clause of the class, not of the group.

## Main definitions

* `CoreLean.WilsonLoop.TaggedGroup g γ τ`: a group of insertions on the grid `g` and the loops `γ`,
  with a tag in `τ` and a size `σ(W) ≥ 1`.
* `TaggedGroup.geomSize`: the geometric count `#(X_W) + n(W)/M` of its geometry.

## Main statements

* `TaggedGroup.size_pos`, `TaggedGroup.one_le_geomSize`, `TaggedGroup.card_domain_le_geomSize`,
  `InsertionGroup.card_domain_le_size`: `σ(W) > 0`, and the domain has at most
  `#_j(X_W) + n_j(W)/M ≥ 1` cubes.
* `CoreLean.WilsonLoop.IsInsertionFamily.isArcFamily_geom`: a family of groups of any type, read
  through their geometry, is a family of arcs.

## Implementation notes

The structure extends `InsertionGroup`, so that the notions of the geometry (`domain`, `places`,
`intervals`, `dependenceSet`, `traversals`, …) apply to a tagged group by the dot notation, through
`TaggedGroup.toInsertionGroup`.  The field `size` shadows `InsertionGroup.size`: for a tagged group
`W.size` is the size `σ(W)` of [WL], and `W.geomSize M` the geometric count.  The groups of a term
take their tags in `ℕ` (`CoreLean.WilsonLoop.TermGroup`): every countable set of tags embeds there.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `sec:dressed-loops`(a),
  `def:dressed-loop`(vii), `def:groups-of-step`; Supplement `S-eq:operation-group-size`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {n : ℕ} (g : CubeGrid n) {κ : Type*} (γ : κ → List (Bond n)) (τ : Type*)

/-- **A group of a term** ([WL] `sec:dressed-loops`(a)): a group of insertions on the grid `g`
(the grid `π_j` of the step `j` at which it is made) and the loops `γ`, its geometry, with a tag
in `τ`, which tells apart groups of equal geometry (in [WL] they differ by their constituents), and
its size `σ(W) ≥ 1`, fixed at the step at which it is made. -/
@[ext]
structure TaggedGroup extends InsertionGroup g γ where
  /-- The tag, which tells apart the groups of equal geometry. -/
  tag : τ
  /-- The size `σ(W)` ([WL] `sec:dressed-loops`(a), `def:dressed-loop`(vii)). -/
  size : ℝ
  one_le_size : 1 ≤ size

namespace TaggedGroup

variable {g γ τ} (W : TaggedGroup g γ τ)

theorem size_pos : 0 < W.size :=
  zero_lt_one.trans_le W.one_le_size

theorem size_nonneg : 0 ≤ W.size :=
  W.size_pos.le

variable [DecidableEq κ]

/-- **The domain of a group has at most `#_j(X_W) + n_j(W)/M` cubes**: its size
`InsertionGroup.size` is at least the number of the cubes of its domain. -/
theorem _root_.CoreLean.WilsonLoop.InsertionGroup.card_domain_le_size (W : InsertionGroup g γ)
    (M : ℕ) : (W.domain.card : ℝ) ≤ W.size M :=
  le_add_of_nonneg_right (by positivity)

/-- **The geometric count of a group** `#_j(X_W) + n_j(W)/M` ([WL] `sec:dressed-loops`(a)), for the
block size `M`: the size `InsertionGroup.size` of its geometry.  [WL] bounds it by `u_⋆ σ(W)`
(`def:dressed-loop`(vii)). -/
noncomputable abbrev geomSize (M : ℕ) : ℝ :=
  W.toInsertionGroup.size M

/-- The geometric count is at least `1` (`InsertionGroup.one_le_size`, for the dot notation on a
tagged group). -/
theorem one_le_geomSize (M : ℕ) : 1 ≤ W.geomSize M :=
  W.toInsertionGroup.one_le_size M

/-- The domain has at most `#_j(X_W) + n_j(W)/M` cubes (`InsertionGroup.card_domain_le_size`,
for the dot notation on a tagged group, whose field `size` shadows `InsertionGroup.size`). -/
theorem card_domain_le_geomSize (M : ℕ) : (W.domain.card : ℝ) ≤ W.geomSize M :=
  W.toInsertionGroup.card_domain_le_size M

end TaggedGroup

/-! ### Families of groups read through their geometry -/

section Family

variable {g γ} {Q : Type*} {grid : Q → CubeGrid n} (geom : ∀ W, InsertionGroup (grid W) γ)
  {Incompatible : Q → Q → Prop}

/-- **A family of groups is a family of arcs** ([WL] `sec:dressed-loops`(a)), for groups of any
type `Q` read through their geometry `geom W`, an `InsertionGroup` on a grid `grid W` (the groups
of a term, `Σ j, TaggedGroup (π j) γ τ`, with `geom W = W.2.toInsertionGroup`): their intervals
are nonempty sets of pairwise disjoint nonempty arcs, and the intervals of a family are pairwise
disjoint. -/
theorem IsInsertionFamily.isArcFamily_geom [DecidableEq κ] {𝔅 : Finset Q}
    (h : IsInsertionFamily Incompatible (fun W ↦ (geom W).places) 𝔅) :
    IsArcFamily (fun W ↦ (geom W).intervals) 𝔅 :=
  isArcFamily_iff.2 ⟨fun W _ ↦ (geom W).intervals_nonempty, fun W _ ↦ (geom W).len_pos, by
    rintro ⟨W, I⟩ hx ⟨W', I'⟩ hx' hne
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at hx hx'
    by_cases hWW : W = W'
    · subst hWW
      exact (geom W).pairwiseDisjoint_places hx.2 hx'.2 fun he ↦ hne (by rw [he])
    · exact (h.pairwiseDisjoint hx.1 hx'.1 hWW).mono ((geom W).places_subset_of_mem hx.2)
        ((geom W').places_subset_of_mem hx'.2)⟩

end Family

end CoreLean.WilsonLoop
