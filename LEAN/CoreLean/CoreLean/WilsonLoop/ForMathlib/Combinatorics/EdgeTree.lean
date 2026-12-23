import CoreLean.WilsonLoop.ForMathlib.Combinatorics.EdgeForest

/-!
# Finite trees of labelled edges

## Main definitions

* `IsEdgeTree e S T` says that the labelled edges `T` form a tree on `S`, without choosing a root.

## Main statements

* `EdgeForest.isEdgeTree` and `IsEdgeTree.nonempty_edgeForest` pass between a tree and a forest
  rooted at a single vertex. The root can be chosen anywhere in the tree.
* `IsEdgeTree.map` transports a tree along an injection of vertices.
* `IsEdgeTree.nonempty_edgeForest_iUnion` joins trees by links into a rooted forest.

## Implementation notes

The ends `e : β → Sym2 V` are fixed and the two sets vary, as for `EdgeForest`. Connectivity
uses the underlying simple graph, but we count the labels in `T`. A loop or an extra parallel edge
therefore counts towards the edge budget even though it adds no connectivity. This is the criterion
in `CoreLean.TreeGraph.tau` for finite sets, expressed here for sets in arbitrary ambient types.
`SimpleGraph.IsTree` alone would forget the labels. A separate `Graph V β` would require converting
between its incidence relation and the end map used by the forest.

## References

The trees of the shells and their images in the fine lattice in the remark after the Core's
`def:box-fluctuation`.
-/

variable {V β V' β' : Type*}

/-- The labelled edges `T` form a finite tree on `S` (Core, remark after `def:box-fluctuation`). -/
structure IsEdgeTree (e : β → Sym2 V) (S : Set V) (T : Set β) : Prop where
  /-- All ends belong to the vertex set. -/
  ends_mem : ∀ b ∈ T, ∀ x ∈ e b, x ∈ S
  /-- Every two vertices are joined by the edges of the tree. -/
  reachable : ∀ ⦃x y⦄, x ∈ S → y ∈ S → (EdgeForest.edgeGraph e T).Reachable x y
  /-- There are finitely many edges. -/
  finite_edges : T.Finite
  /-- There is one fewer edge than vertices. -/
  ncard_eq : T.ncard + 1 = S.ncard

variable {e : β → Sym2 V} {S : Set V} {T : Set β} {r : V}

/-- A forest with just one root in a finite vertex set is a tree, as for the shell in
`def:box-fluctuation`(ii). -/
theorem EdgeForest.isEdgeTree (F : EdgeForest e (S \ {r}) T) (hr : r ∈ S) (hS : S.Finite)
    (hT : ∀ b ∈ T, ∀ x ∈ e b, x ∈ S) : IsEdgeTree e S T where
  ends_mem := hT
  reachable _ _ hx hy := (F.reachable_root hT hx).trans (F.reachable_root hT hy).symm
  finite_edges := F.image_parentEdge ▸ (hS.subset Set.sdiff_subset).image _
  ncard_eq := by rw [F.ncard_eq, Set.ncard_sdiff_singleton_add_one hr hS]

namespace IsEdgeTree

/-- The cardinality condition excludes infinite vertex sets, whose `ncard` is zero. -/
theorem finite_vertices (H : IsEdgeTree e S T) : S.Finite :=
  Set.finite_of_ncard_pos (H.ncard_eq ▸ Nat.succ_pos _)

/-- A tree can be rooted at any vertex (Core, remark after `def:box-fluctuation`). The total
parent edge function needs an edge label even at the root of a singleton tree. -/
theorem nonempty_edgeForest [Nonempty β] (H : IsEdgeTree e S T) (hr : r ∈ S) :
    Nonempty (EdgeForest e (S \ {r}) T) := by
  refine EdgeForest.nonempty_of_reachable H.finite_edges
    (fun x hx ↦ ⟨r, fun h ↦ h.2 rfl, H.reachable hx.1 hr⟩) ?_
  exact (Nat.add_right_cancel
    (H.ncard_eq.trans (Set.ncard_sdiff_singleton_add_one hr H.finite_vertices).symm)).le

/-- Choose a root and parents for a tree (Core, `def:box-fluctuation`(ii)). -/
theorem exists_edgeForest [Nonempty β] (H : IsEdgeTree e S T) :
    ∃ r ∈ S, Nonempty (EdgeForest e (S \ {r}) T) := by
  obtain ⟨r, hr⟩ := Set.nonempty_of_ncard_ne_zero (H.ncard_eq.symm.trans_ne (Nat.succ_ne_zero _))
  exact ⟨r, hr, H.nonempty_edgeForest hr⟩

/-- An injection on vertices carries a tree to a tree (Core, `def:box-fluctuation`(iii)).
Preservation of ends suffices for the map of edge labels. -/
theorem map (H : IsEdgeTree e S T) {e' : β' → Sym2 V'} {f : V → V'} (hf : f.Injective)
    {g : β → β'} (hfg : ∀ b ∈ T, e' (g b) = (e b).map f) :
    IsEdgeTree e' (f '' S) (g '' T) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨b, _⟩
  · obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp (by simpa using H.ncard_eq.symm : S.ncard = 1)
    simp only [Set.image_singleton, Set.image_empty]
    exact ⟨by simp, by simp, Set.finite_empty, by simp⟩
  have : Nonempty β := ⟨b⟩
  obtain ⟨r, hr, ⟨F⟩⟩ := H.exists_edgeForest
  obtain ⟨F'⟩ := F.nonempty_map_sdiff_singleton hf hfg
  refine F'.isEdgeTree (Set.mem_image_of_mem _ hr) (H.finite_vertices.image _) ?_
  rintro _ ⟨b, hb, rfl⟩ y hy
  rw [hfg b hb] at hy
  obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp hy
  exact Set.mem_image_of_mem f (H.ends_mem b hb x hx)

/-- The trees of disjoint layers joined by one link each to a lower rank or to the outside
form a forest (Core, `def:box-fluctuation`(iii)). No choice of roots is required of the caller. -/
theorem nonempty_edgeForest_iUnion [Nonempty β] {ι : Type*} [Finite ι] {S : ι → Set V}
    {T : ι → Set β} (H : ∀ i, IsEdgeTree e (S i) (T i))
    (hdisj : Pairwise (Function.onFun Disjoint S)) (l : ι → β) (rank : ι → ℕ)
    (hl : ∀ i, ∃ x ∈ S i, ∃ y, e (l i) = s(x, y) ∧ ∀ j, y ∈ S j → rank j < rank i) :
    Nonempty (EdgeForest e (⋃ i, S i) (⋃ i, insert (l i) (T i))) := by
  choose r hr F using fun i ↦ (H i).exists_edgeForest
  exact EdgeForest.nonempty_iUnion (fun i ↦ (F i).some) hr (fun i ↦ (H i).finite_vertices)
    hdisj (fun i ↦ (H i).ends_mem) l rank hl

end IsEdgeTree
