module

public import CoreLean.WilsonLoop.Core.GridCounts
public import CoreLean.WilsonLoop.Core.VacuumClusters
public import CoreLean.WilsonLoop.Proof.GroupExtent
public import CoreLean.WilsonLoop.Proof.OccurrenceVertices
public import CoreLean.WilsonLoop.Proof.PreGroupingRegrouping

/-!
# Groups of the step — [WL] `def:groups-of-step`, `lem:group-covering`

## Main definitions

* `MarkedConstituent.body`, `TermConstituent.bodyCubes`, `TermConstituent.window` and
  `TermConstituent.cubeSet` give the data of the count in `sec:count`.
* `StepGroup` records one class of the existing merger of `prop:regrouping`. Its geometry
  is an insertion group on the next grid.

## Main statements

`StepGroup.connected_pointGraph` gives the chains of (iii). The four conclusions of (iv)
are `isTouchConn_domain`, `card_domain_le`, `traversals_le` and `extent_le`.

## Implementation notes

We use the conventions of `TermConstituent` (deterministic tie breaking and a vertex per
old cluster). For an occurrence vertex take unions over the distinct groups. For a marked
polymer count all neighbours touching a coarse cube, as in `lem:cube-set-sizes`(ii).
The bodies of touched members already occur in the class by tie (i).

## References

[WL] `sec:groups-of-step`, `def:groups-of-step`, `prop:regrouping`, `eq:bodies`,
`lem:group-covering`.
-/

@[expose] public section

open Finset SimpleGraph

noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

namespace MarkedConstituent

variable (M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk))

/-- The polymer and all the clusters it carries ([WL] `eq:bodies`). -/
def support : Finset (C.pi (k + 1) hk').Idx :=
  M.domain ∪ M.vacuum.sup Multiset.sup

/-- The body of a marked polymer in fine sites ([WL] `eq:bodies`). -/
def body : Finset (Site C.size) :=
  (C.pi (k + 1) hk').unionSites M.support ∪ M.touched.biUnion TermGroup.body

/-- The width of the marked body in fine units ([WL] `eq:bodies`). Fine sites label
unit cells on the torus. Including their width accounts for wall contact between polymers. -/
def reach : ℕ := min (C.size / 2) (Blocks.dinfDiam M.body + 1)

/-- The window of a marked polymer, or its pieces if they lie on several loops
([WL] `sec:count`, before `lem:group-covering`). -/
def window [Finite κ] (Λ : ℝ) : Finset (Σ c, Fin (γ c).length) := by
  classical
  exact match M.loopArc with
    | none => (Set.toFinite M.occupied).toFinset
    | some I => CyclicArc.places ⟨I.1, I.2.extend ⌊2 * Λ * M.reach⌋₊⟩

end MarkedConstituent

namespace TermConstituent

open scoped Classical in
/-- Coarse cubes meeting the body ([WL] `eq:bodies`, `lem:group-covering`(i)).
An occurrence vertex represents all the groups of its cluster. -/
def bodyCubes : TermConstituent γ hk hk' → Finset (C.pi (k + 1) hk').Idx
  | .inl (.inl W) => (C.pi (k + 1) hk').meeting W.body
  | .inl (.inr v) => v.1.toFinset.biUnion fun W ↦ (C.pi (k + 1) hk').meeting W.body
  | .inr M => Cubes.enlarge M.support ∪
      M.touched.biUnion fun W ↦ (C.pi (k + 1) hk').meeting W.body

variable [Finite κ] (Λ : ℝ)

open scoped Classical in
/-- Windows or pieces, before adding any gaps ([WL] `lem:group-covering`(iii)). -/
def window : TermConstituent γ hk hk' → Finset (Σ c, Fin (γ c).length)
  | .inl (.inl W) => W.window Λ
  | .inl (.inr v) => v.1.toFinset.biUnion fun W ↦ W.window Λ
  | .inr M => M.window Λ

/-- The cube set `K(c)` of [WL] `sec:count`. -/
def cubeSet : TermConstituent γ hk hk' → Finset (C.pi (k + 1) hk').Idx
  | .inl (.inl W) => W.cubeSet (C.pi (k + 1) hk') Λ
  | .inl (.inr v) => TermGroup.clusterCubeSet v.1 (C.pi (k + 1) hk') Λ
  | .inr M => bodyCubes (.inr M) ∪ placeCubes (C.pi (k + 1) hk') γ (M.window Λ)

/-- The traversals counted by `n(c)` in [WL] `lem:group-covering`(iv). -/
def windowTraversals (c : TermConstituent γ hk hk') : Finset (κ × ℕ) :=
  placeTraversals γ (C.L ^ (k + 1)) (window Λ c)

/-- Every cube meeting the body or the window belongs to `K(c)` ([WL] `sec:count`). -/
theorem cubeSet_eq (c : TermConstituent γ hk hk') :
    cubeSet Λ c = bodyCubes c ∪ placeCubes (C.pi (k + 1) hk') γ (window Λ c) := by
  rcases c with ((W | v) | M)
  · rfl
  · simp only [cubeSet, TermGroup.clusterCubeSet, TermGroup.cubeSet, bodyCubes, window,
      placeCubes, biUnion_union, biUnion_biUnion]
  · rfl

/-- The cube set covers the body ([WL] `lem:group-covering`(iii)). -/
theorem bodyCubes_subset_cubeSet (u : TermConstituent γ hk hk') :
    bodyCubes u ⊆ cubeSet Λ u := by
  rw [cubeSet_eq]
  exact subset_union_left

end TermConstituent

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  (F : DressedLoopForm t γ (d := d)) (hk')
  (P : Finset (Finset (C.pi (k + 1) hk').Idx))

open TermConstituent

/-- A group of the step with its constituents ([WL] `def:groups-of-step`). The singleton
family condition is that of `PreGroupingTerm.groupsEquiv`. Membership in the old form is
separate because pairwise admissibility alone cannot test a singleton member. -/
@[ext]
structure StepGroup where
  /-- The members, occurrence vertices and marked polymers of the class. -/
  constituents : Finset (TermConstituent γ t.label.ord_le hk')
  /-- The class is a valid group in isolation. -/
  isGroup : IsGroupFamily F.Incompatible (fun W W' ↦ ¬F.Incompatible W W')
    (IsTerm F.Incompatible F.IsReferenceCluster (Cubes.IsCluster P)) {constituents}
  /-- The members belong to the old form. -/
  mem_groups : ∀ W, .inl (.inl W) ∈ constituents → W ∈ F.groups

namespace StepGroup

variable {F hk' P} (A : StepGroup hk' F P)

/-- A class of the family in `PreGroupingTerm.groupsEquiv` gives a step group, when
the old members are groups of the form ([WL] `prop:regrouping`). -/
def ofFamily {𝔉 : Finset (Finset (TermConstituent γ t.label.ord_le hk'))}
    (h𝔉 : IsGroupFamily F.Incompatible (fun W W' ↦ ¬F.Incompatible W W')
      (IsTerm F.Incompatible F.IsReferenceCluster (Cubes.IsCluster P)) 𝔉)
    {s} (hs : s ∈ 𝔉) (h : ∀ W, .inl (.inl W) ∈ s → W ∈ F.groups) : StepGroup hk' F P where
  constituents := s
  isGroup := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h𝔉.isMergeConnected s hs
    · simpa using h𝔉.pairwise_admissible s hs
    · simpa using h𝔉.valid s hs
    · simp
  mem_groups := h

/-- An old member on its own gives a step group ([WL] `def:groups-of-step`). -/
theorem nonempty_of_mem_groups {W} (hW : W ∈ F.groups) : Nonempty (StepGroup hk' F P) := by
  refine ⟨⟨{.inl (.inl W)}, ?_, ?_⟩⟩
  · refine ⟨by simp [isMergeConnected_singleton], by simp, ?_, by simp⟩
    simp only [mem_singleton, forall_eq]
    constructor
    · refine ⟨?_, ?_, ?_, ?_⟩
      · constructor <;> simp
      all_goals simp
    · simp [IsValidConstituent]
    · constructor <;> simp
  · simpa using hW

/-- The group is a single merge class ([WL] `def:groups-of-step`). -/
theorem isMergeConnected :
    A.constituents.IsMergeConnected (mergeData F.Incompatible).merging :=
  A.isGroup.isMergeConnected _ (mem_singleton_self _)

/-- A group can be read as a term by itself ([WL] `prop:regrouping`). -/
theorem isTerm :
    IsTerm F.Incompatible F.IsReferenceCluster (Cubes.IsCluster P) A.constituents :=
  A.isGroup.valid _ (mem_singleton_self _)

/-- Distinct constituents of a step group are admissible ([WL] `def:groups-of-step`). -/
theorem pairwise_admissible :
    (A.constituents : Set (TermConstituent γ t.label.ord_le hk')).Pairwise
      (TermConstituent.Admissible fun W W' ↦ ¬F.Incompatible W W') :=
  A.isGroup.pairwise_admissible _ (mem_singleton_self _)

section Geometry

variable [Finite κ]

/-- The filled arc set is partitioned by its maximal arcs, with a single arc in the
one-loop case ([WL] `def:groups-of-step`). Localisation cubes are collected by body. -/
theorem exists_insertionGroup :
    ∃ W : InsertionGroup (C.pi (k + 1) hk') γ,
      W.domains = A.constituents.image bodyCubes ∧
      (W.places : Set _) = (mergeData F.Incompatible).arcSet A.constituents ∧
      ∀ I ∈ W.intervals, ∀ J, CyclicArc.places I ⊆ CyclicArc.places J →
        CyclicArc.places J ⊆ W.places → CyclicArc.places J ⊆ CyclicArc.places I := by
  sorry

/-- The geometry of a group ([WL] `def:groups-of-step`). The group itself retains
the constituents even when another group has the same geometry. -/
def toInsertionGroup : InsertionGroup (C.pi (k + 1) hk') γ :=
  A.exists_insertionGroup.choose

@[simp] theorem domains_toInsertionGroup :
    A.toInsertionGroup.domains = A.constituents.image bodyCubes :=
  A.exists_insertionGroup.choose_spec.1

@[simp] theorem places_toInsertionGroup :
    (A.toInsertionGroup.places : Set _) = (mergeData F.Incompatible).arcSet A.constituents :=
  A.exists_insertionGroup.choose_spec.2.1

/-- The intervals are maximal arcs of the filled set ([WL] `def:groups-of-step`). -/
theorem maximal_interval {I J} (hI : I ∈ A.toInsertionGroup.intervals)
    (hIJ : CyclicArc.places I ⊆ CyclicArc.places J)
    (hJ : CyclicArc.places J ⊆ A.toInsertionGroup.places) :
    CyclicArc.places J ⊆ CyclicArc.places I :=
  A.exists_insertionGroup.choose_spec.2.2 I hI J hIJ hJ

/-- Every body lies in the domain ([WL] `lem:group-covering`(iv)). -/
theorem bodyCubes_subset_domain {u} (hu : u ∈ A.constituents) :
    bodyCubes u ⊆ A.toInsertionGroup.domain :=
  A.toInsertionGroup.subset_domain (by rw [A.domains_toInsertionGroup]; exact mem_image_of_mem _ hu)

end Geometry

variable [Fintype κ] {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r)

include hF hP in
/-- The cubes of each body are connected ([WL] `lem:group-covering`(i)), including the
union over the groups of a single old occurrence. -/
theorem isTouchConn_bodyCubes {u} (hu : u ∈ A.constituents) :
    Cubes.IsTouchConn (bodyCubes u) := by
  sorry

open CubeGrid Cubes in
include hF in
private theorem bodyCubes_meet_of_tie {u v} (hu : u ∈ A.constituents) (hv : v ∈ A.constituents)
    (huv : Tie F.Incompatible u v) : ¬Disjoint (bodyCubes u) (bodyCubes v) := by
  classical
  let g := C.pi (k + 1) hk'
  have marked (M : MarkedConstituent (C.pi k t.label.ord_le) g
      (TermGroup C γ t.label.ord_le)) (W : TermGroup C γ t.label.ord_le)
      (h : M.DomainMeetsSites W.body) :
      ¬Disjoint (enlarge M.support) (g.meeting W.body) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    have hyx : Touch y x :=
      Near.symm (hxy.elim (fun e ↦ by rw [e]; exact near_refl _ _) touch_of_adj)
    have hy' := cubeOf_mem_enlargeIter_of_mem_siteNbhd (g := g) (r := 1)
      (by rw [mul_one]; exact g.side_pos : 1 ≤ g.side * 1)
      (mem_siteNbhd.2 ⟨x, hx, hyx⟩)
    rw [enlargeIter_one] at hy'
    exact not_disjoint_iff.2 ⟨_, enlarge_mono (subset_union_left (s₂ := M.vacuum.sup Multiset.sup))
      hy', mem_meeting_iff_exists_cubeOf_eq.2 ⟨y, hy, rfl⟩⟩
  rcases u with ((W | o) | M) <;> rcases v with ((V | w) | M') <;>
    simp only [Tie] at huv
  · obtain ⟨q, hq, hqV⟩ := huv
    have hq' := (A.isTerm.isValidConstituent_inl_inr hu).2.2 q hq
    obtain ⟨x, hx, hxV⟩ := not_disjoint_iff.1
      (hF.domains_meet q hq'.1 V (A.mem_groups V hv) hqV)
    have h1 : 1 ≤ 8 * C.M := Nat.mul_pos (by decide) (pow_pos C.L_pos _)
    exact not_disjoint_iff.2 ⟨g.cubeOf x, mem_biUnion.2 ⟨q, Multiset.mem_toFinset.2 hq,
      mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, q.2.dependenceSet_mono h1 hx, rfl⟩⟩,
      mem_meeting_iff_exists_cubeOf_eq.2
        ⟨x, V.2.unionSites_domain_subset_dependenceSet _ hxV, rfl⟩⟩
  · rcases huv with h | h
    · have ht := A.isTerm.touchingValid.mem_touched M hu V hv h
      obtain ⟨x, hx⟩ := unionSites_nonempty.2 V.2.domain_nonempty
      have hx' : g.cubeOf x ∈ g.meeting V.body :=
        mem_meeting_iff_exists_cubeOf_eq.2
          ⟨x, V.2.unionSites_domain_subset_dependenceSet _ hx, rfl⟩
      exact not_disjoint_iff.2 ⟨_, mem_union_right _ (mem_biUnion.2 ⟨V, ht, hx'⟩), hx'⟩
    exact fun hd ↦ marked M V h (hd.mono_left subset_union_left)
  · obtain ⟨q, hq, h⟩ := huv
    obtain ⟨x, hx, hxq⟩ := not_disjoint_iff.1 (marked M q h)
    exact not_disjoint_iff.2 ⟨x, mem_union_left _ hx,
      mem_biUnion.2 ⟨q, Multiset.mem_toFinset.2 hq, hxq⟩⟩
  · have key : PolymerGrid.NotSim M.support M'.support := by
      have mono {X Y : Finset g.Idx} (hX : X ⊆ M.support) (hY : Y ⊆ M'.support)
          (h : PolymerGrid.NotSim X Y) : PolymerGrid.NotSim M.support M'.support := by
        obtain ⟨x, hx, y, hy, hxy⟩ := h
        exact ⟨x, hX hx, y, hY hy, hxy⟩
      have hM' : M'.polymer ⊆ M'.support := M'.polymer_subset_domain.trans subset_union_left
      rcases huv with (⟨l, hl, hm⟩ | ⟨o, ho, Z, hZ, h⟩) | h
      · obtain ⟨Z, hZ, h⟩ :=
          (A.isTerm.carriersValid.carriesValidly M hu).notSim_of_mem_links l hl _ hm
        exact mono ((M.subset_domain_of_mem_links hl hZ).trans subset_union_left) hM' h
      · exact mono ((Multiset.le_sup hZ).trans
          ((le_sup (f := Multiset.sup) ho).trans subset_union_right)) hM' h
      · exact mono subset_union_left subset_union_left
          ((M.notSim_domain_iff M').2 (.inr (.inl h)))
    obtain ⟨x, hx, y, hy, hxy⟩ := key
    have h : Touch x y := hxy.elim (fun e ↦ by rw [e]; exact near_refl _ _) touch_of_adj
    exact not_disjoint_iff.2 ⟨y, mem_union_left _ (mem_enlarge.2 ⟨x, hx, h⟩),
      mem_union_left _ (subset_enlarge _ hy)⟩

include hF in
/-- Tied constituents have a common body cube ([WL] `lem:group-covering`(ii)). -/
theorem bodyCubes_meet {u v} (hu : u ∈ A.constituents) (hv : v ∈ A.constituents)
    (huv : (ties F.Incompatible).Adj u v) :
    ¬Disjoint (bodyCubes u) (bodyCubes v) := by
  rcases (ties_adj F.Incompatible).1 huv with ⟨-, h | h⟩
  · exact A.bodyCubes_meet_of_tie hF hu hv h
  · exact fun hd ↦ A.bodyCubes_meet_of_tie hF hv hu h hd.symm

omit [DecidableEq κ] [Fintype κ] in
include hγ in
/-- The cube of a fine bond added in the final filling already meets one of the
original bonds of its traversal ([WL] `lem:group-covering`(iii)). -/
theorem _root_.CoreLean.WilsonLoop.IsStepLoops.exists_mem_bondCubes_of_mem_traversalFill
    {S : Set (Σ c, Fin (γ c).length)} {p}
    (hp : p ∈ traversalFill (γ := γ) (C.L ^ (k + 1)) S)
    {Δ} (hΔ : Δ ∈ (C.pi (k + 1) hk').bondCubes ((γ p.1).get p.2)) :
    ∃ q ∈ S, Δ ∈ (C.pi (k + 1) hk').bondCubes ((γ q.1).get q.2) := by
  sorry

include hF hγ

/-- Every pre-filling place is in a window or a piece of its own set of constituents.
Its cubes are joined to that body in the domain ([WL] `lem:group-covering`(ii)–(iv)). -/
theorem exists_mem_window {S : Set (TermConstituent γ t.label.ord_le hk')}
    (hS : S ⊆ A.constituents) {p} (hp : p ∈ (mergeData F.Incompatible).preArcSet S) :
    ∃ u ∈ S, p ∈ window Λ u ∧ ∀ Δ ∈ (C.pi (k + 1) hk').bondCubes ((γ p.1).get p.2),
      ∃ x ∈ bodyCubes u, (Cubes.touchGraph _).ReachableIn A.toInsertionGroup.domain Δ x := by
  sorry

/-- A cube of the filled arc set is covered by a constituent in the same set and joined
inside the domain to its body ([WL] `lem:group-covering`(iii)–(iv)). -/
theorem exists_reachableIn_bodyCubes {S : Set (TermConstituent γ t.label.ord_le hk')}
    (hS : S ⊆ A.constituents) {p} (hp : p ∈ (mergeData F.Incompatible).arcSet S)
    {Δ} (hΔ : Δ ∈ (C.pi (k + 1) hk').bondCubes ((γ p.1).get p.2)) :
    ∃ u ∈ S, Δ ∈ TermConstituent.cubeSet Λ u ∧ ∃ x ∈ bodyCubes u,
      (Cubes.touchGraph _).ReachableIn A.toInsertionGroup.domain Δ x := by
  rw [ArcMergeData.arcSet_apply, mergeData_fill, C.pi_side, CubeSystem.M,
    Nat.mul_div_cancel_left _ (pow_pos C.L_pos _)] at hp
  obtain ⟨q, hq, hqΔ⟩ := hγ.exists_mem_bondCubes_of_mem_traversalFill hp hΔ
  obtain ⟨u, hu, hw, hr⟩ := A.exists_mem_window hF hγ hS hq
  refine ⟨u, hu, ?_, hr Δ hqΔ⟩
  rw [cubeSet_eq]
  exact mem_union_right _ (mem_biUnion.2 ⟨q, hw, hqΔ⟩)

/-- Each domain cube comes from a body or an arc ([WL] `lem:group-covering`(iii)–(iv)). -/
private theorem exists_reachableIn_of_mem_domain {Δ} (hΔ : Δ ∈ A.toInsertionGroup.domain) :
    ∃ u ∈ A.constituents, Δ ∈ TermConstituent.cubeSet Λ u ∧ ∃ x ∈ bodyCubes u,
      (Cubes.touchGraph _).ReachableIn A.toInsertionGroup.domain Δ x := by
  rcases A.toInsertionGroup.mem_domain.1 hΔ with ⟨Y, hY, hy⟩ | ⟨p, hp, h⟩
  · rw [A.domains_toInsertionGroup] at hY
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hY
    exact ⟨u, hu, bodyCubes_subset_cubeSet Λ u hy, _, hy, .rfl⟩
  · exact A.exists_reachableIn_bodyCubes hF hγ (Set.Subset.refl _)
      (A.places_toInsertionGroup ▸ (show p ∈ (A.toInsertionGroup.places : Set _) from hp)) h

/-- The domain lies in the union of the cube sets ([WL] `lem:group-covering`(iii)). -/
theorem domain_subset :
    A.toInsertionGroup.domain ⊆ A.constituents.biUnion (TermConstituent.cubeSet Λ) := by
  intro Δ hΔ
  obtain ⟨u, hu, h, -⟩ := A.exists_reachableIn_of_mem_domain hF hγ hΔ
  exact mem_biUnion.2 ⟨u, hu, h⟩

include hP in
/-- The two chains of [WL] `lem:group-covering`(iii)–(iv). Intersect the equivalences
"joined by common cube sets" and "bodies in the same component of the domain". Both are
preserved at each merger, including mergers along filled bonds. -/
private theorem connected :
    ((pointGraph (TermConstituent.cubeSet Λ)).induce
      (A.constituents : Set (TermConstituent γ t.label.ord_le hk'))).Connected ∧
      Cubes.IsTouchConn A.toInsertionGroup.domain := by
  classical
  let D := mergeData (hk' := hk') F.Incompatible
  let X := A.toInsertionGroup.domain
  let K := TermConstituent.cubeSet (γ := γ) (hk := t.label.ord_le) (hk' := hk') Λ
  let T := Cubes.touchGraph (C.pi (k + 1) hk').num
  have hb := fun u hu ↦ A.isTouchConn_bodyCubes hF hP (u := u) hu
  let f := fun u ↦ if hu : u ∈ A.constituents then (hb u hu).nonempty.choose else 0
  have hf u (hu : u ∈ A.constituents) : f u ∈ bodyCubes u := by
    simp only [f, dite_eq_left hu]
    exact (hb u hu).nonempty.choose_spec
  have hreach u (hu : u ∈ A.constituents) x (hx : x ∈ bodyCubes u) :
      T.ReachableIn X x (f u) :=
    ((connected_induce_iff_reachableIn.1 (hb u hu)).2 x hx _ (hf u hu)).mono le_rfl
      (coe_subset.2 (A.bodyCubes_subset_domain hu))
  let R := (pointGraph K).reachableInSetoid A.constituents ⊓
    Setoid.comap f (T.reachableInSetoid X)
  have join u (hu : u ∈ A.constituents) v (hv : v ∈ A.constituents) x
      (hxu : x ∈ K u) (hxv : x ∈ K v) (hu' : T.ReachableIn X x (f u))
      (hv' : T.ReachableIn X x (f v)) : R u v := by
    rcases eq_or_ne u v with rfl | hne
    · exact R.refl' _
    exact ⟨(pointGraph_adj.2 ⟨hne, x, hxu, hxv⟩).reachableIn hu hv, hu'.symm.trans hv'⟩
  have closed : A.constituents.IsMergeClosed D.merging R := by
    apply ArcMergeData.isMergeClosed_merging
    · intro u hu v hv huv
      obtain ⟨x, hxu, hxv⟩ := not_disjoint_iff.1 (A.bodyCubes_meet hF hu hv huv)
      exact join u hu v hv x (bodyCubes_subset_cubeSet Λ u hxu)
        (bodyCubes_subset_cubeSet Λ v hxv) (hreach u hu x hxu) (hreach v hv x hxv)
    · intro u hu v hv huv
      obtain ⟨p, hp, hp'⟩ := Set.not_disjoint_iff.1 huv
      obtain ⟨x, hx⟩ := (C.pi (k + 1) hk').bondCubes_nonempty ((γ p.1).get p.2)
      obtain ⟨i, ⟨hi, hui⟩, hxi, y, hy, hxy⟩ :=
        A.exists_reachableIn_bodyCubes hF hγ
          (S := {z | z ∈ A.constituents ∧ R u z}) (fun _ h ↦ h.1) hp hx
      obtain ⟨j, ⟨hj, hvj⟩, hxj, z, hz, hxz⟩ :=
        A.exists_reachableIn_bodyCubes hF hγ
          (S := {z | z ∈ A.constituents ∧ R v z}) (fun _ h ↦ h.1) hp' hx
      exact R.trans' hui (R.trans' (join i hi j hj x hxi hxj
        (hxy.trans (hreach i hi y hy)) (hxz.trans (hreach j hj z hz))) (R.symm' hvj))
  have all u hu v hv : R u v :=
    Setoid.le_def.1 (Finset.mergeSetoid_le closed) (A.isMergeConnected.2 u hu v hv)
  refine ⟨connected_induce_iff_reachableIn.2 ⟨coe_nonempty.2 A.isMergeConnected.1,
    fun u hu v hv ↦ (all u hu v hv).1⟩, connected_induce_iff_reachableIn.2
    ⟨coe_nonempty.2 A.toInsertionGroup.domain_nonempty, ?_⟩⟩
  have key x (hx : x ∈ X) : ∃ u ∈ A.constituents, T.ReachableIn X x (f u) := by
    obtain ⟨u, hu, _, y, hy, hxy⟩ := A.exists_reachableIn_of_mem_domain hF hγ hx
    exact ⟨u, hu, hxy.trans (hreach u hu y hy)⟩
  intro x hx y hy
  obtain ⟨u, hu, hxu⟩ := key x hx
  obtain ⟨v, hv, hyv⟩ := key y hy
  exact hxu.trans (ReachableIn.trans (all u hu v hv).2 hyv.symm)

include hP in
/-- The constituents form a connected set for the graph of overlapping cube sets
([WL] `lem:group-covering`(iii), in the form for `thm:size-bound`). -/
theorem connected_pointGraph :
    ((pointGraph (TermConstituent.cubeSet Λ)).induce
      (A.constituents : Set (TermConstituent γ t.label.ord_le hk'))).Connected :=
  (A.connected hF hP hγ).1

include hP in
/-- The domain is connected through touching cubes ([WL] `lem:group-covering`(iv)). -/
theorem isTouchConn_domain : Cubes.IsTouchConn A.toInsertionGroup.domain :=
  (A.connected hF hP hγ).2

/-- The cube count of [WL] `lem:group-covering`(iv), with overlaps counted only once. -/
theorem card_domain_le :
    #A.toInsertionGroup.domain ≤ #(A.constituents.biUnion (TermConstituent.cubeSet Λ)) :=
  card_le_card (A.domain_subset hF hγ)

/-- Every group traversal comes from a constituent window ([WL] `lem:group-covering`(iv)). -/
theorem traversals_subset :
    A.toInsertionGroup.traversals C.M ⊆ A.constituents.biUnion (windowTraversals Λ) := by
  have hs : (C.pi (k + 1) hk').side / C.M = C.L ^ (k + 1) := by
    rw [C.pi_side, CubeSystem.M, Nat.mul_div_cancel_left _ (pow_pos C.L_pos _)]
  rw [InsertionGroup.traversals_eq_placeTraversals, hs]
  intro z hz
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
  have hp' : p ∈ (mergeData F.Incompatible).arcSet A.constituents := by
    rw [← A.places_toInsertionGroup]
    exact hp
  rw [ArcMergeData.arcSet_apply, mergeData_fill, hs] at hp'
  obtain ⟨q, hq, e⟩ := Set.exists_blk_eq_of_mem_blockFill hp'
  obtain ⟨u, hu, hqu, -⟩ := A.exists_mem_window hF hγ (Set.Subset.refl _) hq
  exact mem_biUnion.2 ⟨u, hu, mem_image.2 ⟨q, hqu, e⟩⟩

/-- The traversal count of [WL] `lem:group-covering`(iv). -/
theorem traversals_le :
    #(A.toInsertionGroup.traversals C.M) ≤
      ∑ u ∈ A.constituents, #(windowTraversals Λ u) :=
  (card_le_card (A.traversals_subset hF hγ)).trans card_biUnion_le

include hP in
/-- The extent bound of [WL] `lem:group-covering`(iv). -/
theorem extent_le :
    A.toInsertionGroup.extent C.M (boxConstant * C.M) ≤
      2 * (#A.toInsertionGroup.domain : ℝ) + 3 * boxConstant + 1 :=
  InsertionGroup.extent_le_of_isTouchConn (C.pi_side hk') hγ
    (A.isTouchConn_domain hF hP hγ)

end StepGroup

end CoreLean.WilsonLoop
