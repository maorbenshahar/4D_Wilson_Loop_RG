module

public import CoreLean.WilsonLoop.Core.LayerDomain
public import CoreLean.WilsonLoop.Core.SeqDomBridge

/-!
# The union of the cells of the walk grid inside a set

A Dirichlet domain of the walks is a union of cells of the walk grid (Core `def:dirichlet-domain`).
The second field of the chain (Core `def:chain-fields`) is formed for the outer part of the cut
sequence, on the cells which lie in two such sets.  The intersection of two unions of closed cells
is not a union of cells, since it contains the common faces; so the domain is the union of the cells
inside the intersection.

## Main definitions

* `Lattices.SeqDom.cellInterior`: the union of the cubes of side `Ma₀` inside a set `B`.

## Main statements

* `cellInterior_subset`, `mem_cellInterior`: it lies in `B` and contains the points whose closed
  ball of radius `Ma₀` lies in `B`.
* `gridDirichlet_cellInterior`: it is a union of cells of the walk grid.
* `isWide_cellInterior`: it is a wide Dirichlet domain if `B` contains the points within
  `5a₁ + Ma₀` of `Ω₁`.
* `cellInterior_layerDomain`, `DomainSeq.cellInterior_toTorus`: a union of cells is not changed.
* `DomainSeq.emb_mem_cellInterior_inter_iff`: on the fine sites, the cells inside an intersection
  are those inside both sets.

## References

* Core `def:dirichlet-domain`, `def:walk-cubes`, `def:chain-fields`.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

namespace Lattices.SeqDom

variable (S : SeqDom)

/-- **The union of the cells of side `Ma₀` inside `B`** (Core `def:dirichlet-domain`(i)). -/
def cellInterior (B : Set (Tor (ellT S.L S.mT))) : Set (Tor (ellT S.L S.mT)) :=
  ⋃ c ∈ {c | c ∈ Lat (ellT S.L S.mT) S.collarSide ∧ cell S.collarSide c ⊆ B}, cell S.collarSide c

variable {S} {B B' : Set (Tor (ellT S.L S.mT))}

/-- The union of the cells inside `B` lies in `B`. -/
theorem cellInterior_subset : S.cellInterior B ⊆ B :=
  iUnion₂_subset fun _ hc ↦ hc.2

/-- The union of the cells inside `B` contains the points whose closed ball of radius `Ma₀` lies
in `B`. -/
theorem mem_cellInterior {z : Tor (ellT S.L S.mT)} (h : ∀ v, dist v z ≤ S.collarSide → v ∈ B) :
    z ∈ S.cellInterior B := by
  obtain ⟨c, hc, hz⟩ := cells_cover S.collarSide_pos z
  refine mem_iUnion₂.2 ⟨c, ⟨hc, fun v hv ↦ h v ?_⟩, hz⟩
  have h₁ : dist z c ≤ S.collarSide / 2 := Metric.mem_closedBall.1 hz
  have h₂ : dist v c ≤ S.collarSide / 2 := Metric.mem_closedBall.1 hv
  linarith only [dist_triangle_right v z c, h₁, h₂]

/-- **The union of the cells inside a set is a Dirichlet domain of the walks** (Core
`def:dirichlet-domain`(i)). -/
theorem gridDirichlet_cellInterior (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) :
    WalkBridge.GridDirichlet S hM hR (S.cellInterior B) :=
  gridDirichlet_biUnion_cell hM hR fun _ hc ↦ hc.1

/-- **The union of the cells inside `B` is wide** (Core `def:dirichlet-domain`), if `B` contains the
points within `5a₁ + Ma₀` of `Ω₁`. -/
theorem isWide_cellInterior
    (h : ∀ z, ∀ y ∈ S.Ω 1, dist z y ≤ 5 * sp S.L S.k 1 + S.collarSide → z ∈ B) :
    S.IsWide (S.cellInterior B) :=
  Or.inr fun z ⟨y, hy, hzy⟩ ↦ mem_cellInterior fun v hv ↦ h v y hy
    (by linarith only [dist_triangle v z y, hzy, hv])

/-- The cells inside a union of cells make up the union. -/
theorem cellInterior_biUnion_cell {A : Set (Tor (ellT S.L S.mT))}
    (hA : A ⊆ Lat (ellT S.L S.mT) S.collarSide) :
    S.cellInterior (⋃ c ∈ A, cell S.collarSide c) = ⋃ c ∈ A, cell S.collarSide c :=
  cellInterior_subset.antisymm <| iUnion₂_subset fun _ hc ↦
    subset_biUnion_of_mem (s := {c | c ∈ Lat (ellT S.L S.mT) S.collarSide ∧ _})
      (u := cell S.collarSide) ⟨hA hc, subset_biUnion_of_mem (u := cell S.collarSide) hc⟩

/-- The cells inside a set with some layers of cells adjoined make up this set. -/
theorem cellInterior_layerDomain {k : ℕ} {A : Set (Tor (ellT S.L S.mT))} :
    S.cellInterior (S.layerDomain k A) = S.layerDomain k A :=
  cellInterior_biUnion_cell fun _ hc ↦ hc.1

end Lattices.SeqDom

/-! ### The fine sites of the cells inside a set -/

namespace WilsonLoop

open Lattices WalkLocal

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R}
  {A : Set (Tor (ellT S.L S.mT))} {B B' : Set (Tor (ellT S.L S.mT))} {x : Site S.size}

namespace DomainSeq

/-- The side of the cells of the walks for the sequence read with cubes of side `L^e a₁`. -/
theorem collarSide_toSeqDom (D : DomainSeq S e he R) : D.toSeqDom.collarSide = sp S.L S.k e :=
  (natCast_pow_mul_sp S.L S.k e 0).trans (by rw [add_zero])

/-- **A fine site lies in one cell of the walk grid**, since the side of the cells is an odd
multiple of `a₀`: a union of cells contains the site if and only if it contains the cell of the cube
of the site (Core `def:grids`). -/
theorem emb_mem_biUnion_cell_iff (D : DomainSeq S e he R)
    (hA : A ⊆ Lat (ellT S.L S.mT) D.toSeqDom.collarSide) :
    S.emb x ∈ ⋃ c ∈ A, cell D.toSeqDom.collarSide c ↔
      S.emb ((S.grid e (he.trans (Nat.le_add_right _ _))).centre
        ((S.grid e (he.trans (Nat.le_add_right _ _))).cubeOf x)) ∈ A := by
  have he' : e ≤ S.mT + S.k := he.trans (Nat.le_add_right _ _)
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨c, hc, hx⟩
    have h := hA hc
    rw [D.collarSide_toSeqDom] at h hx
    obtain ⟨i, rfl⟩ := (Scales.mem_lat_iff_exists_centre S he').1 h
    rwa [CubeGrid.mem_sites.1 ((Scales.emb_mem_cell_centre_iff he').1 hx)]
  · refine fun h ↦ ⟨_, h, ?_⟩
    rw [D.collarSide_toSeqDom]
    exact (Scales.emb_mem_cell_centre_iff he').2 (CubeGrid.mem_sites_cubeOf x)

/-- **On the fine sites the cells inside an intersection are those inside both sets.** -/
theorem emb_mem_cellInterior_inter_iff (D : DomainSeq S e he R) :
    S.emb x ∈ D.toSeqDom.cellInterior (B ∩ B') ↔
      S.emb x ∈ D.toSeqDom.cellInterior B ∧ S.emb x ∈ D.toSeqDom.cellInterior B' := by
  have key (B : Set (Tor (ellT S.L S.mT))) :=
    D.emb_mem_biUnion_cell_iff (x := x) (A := {c | c ∈ Lat (ellT S.L S.mT) D.toSeqDom.collarSide ∧
      cell D.toSeqDom.collarSide c ⊆ B}) fun _ hc ↦ hc.1
  refine (key _).trans (Iff.trans ?_ (and_congr (key B) (key B')).symm)
  exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans inter_subset_left⟩, h.1, h.2.trans inter_subset_right⟩,
    fun h ↦ ⟨h.1.1, subset_inter h.1.2 h.2.2⟩⟩

/-- The cells inside a set are the same for two sequences with cubes of the same side. -/
theorem cellInterior_congr {R' : ℕ} [NeZero R'] {he' : e ≤ S.mT} (D : DomainSeq S e he R)
    (D' : DomainSeq S e he' R') : D.toSeqDom.cellInterior B = D'.toSeqDom.cellInterior B :=
  rfl

/-- The cells of a set of sites which is a union of cubes of the side of the cells. -/
theorem cellInterior_toTorus (D : DomainSeq S e he R) {X : Finset (Site S.size)}
    (hX : (S.grid e (he.trans (Nat.le_add_right _ _))).IsUnion X) :
    D.toSeqDom.cellInterior (S.toTorus X) = S.toTorus X := by
  obtain ⟨A, hA, h⟩ := Scales.exists_toTorus_eq_biUnion_cell _ hX
  rw [← D.collarSide_toSeqDom] at hA h
  exact h ▸ Lattices.SeqDom.cellInterior_biUnion_cell hA

end DomainSeq

end WilsonLoop

end CoreLean
