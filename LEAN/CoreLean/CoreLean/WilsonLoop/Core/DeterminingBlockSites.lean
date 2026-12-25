module

public import CoreLean.WilsonLoop.Core.AxialGauge
public import CoreLean.WilsonLoop.Core.RegularDataBridge

/-!
# The sites of the blocks of the determining set

The blocks `Δ(y)`, `y ∈ 𝐁`, of a sequence of domains (Core, `eq:cells`) partition the fine lattice.
Upstream states what is local on a block at the fine sites `x` with `S.ef x ∈ S.Δy p.val`.  Here
these are the sites of a cell of the layer of the block, and a set of sites which is a union of
blocks is described on both lattices.

* `CoreLean.WilsonLoop.DomainSeq.sc_eq_and_mem_sites_of_ef_mem_Δy`: a site of the block of `p` has
  the layer of `p` and lies in its cell.
* `CoreLean.RetainedGauge.IsBlockUnion`: a set of fine sites of upstream's lattice is a union of
  blocks; `CoreLean.WilsonLoop.DomainSeq.IsBlockUnion`: the same for our sequences;
  `DomainSeq.IsBlockUnion.image_cast`: the second gives the first.
* `CoreLean.WilsonLoop.DomainSeq.isBlockUnion_of_isUnion`: a union of cells of `T^{(j)}` which meets
  only layers of index at most `j` is a union of blocks.

## References

* Core, `def:sequence`, `eq:cells`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge

/-- A set of fine sites is a **union of blocks** `Δ(y)` of the determining set (Core, `eq:cells`):
with a site of a block it contains the block. -/
def RetainedGauge.IsBlockUnion (S : SeqDom) (X : Set (Site (SequenceAverages.N0 S))) : Prop :=
  ∀ (p : BPt S) x y, S.ef x ∈ S.Δy p.val → S.ef y ∈ S.Δy p.val → x ∈ X → y ∈ X

namespace WilsonLoop.DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **A site in a determining block lies in the cell of the block**, and the block has the index of
the layer of the site (Core, `eq:cells`). -/
theorem sc_eq_and_mem_sites_of_ef_mem_Δy (p : BPt D.toSeqDom) {x : Site S.size}
    (hx : D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ D.toSeqDom.Δy p.val) :
    D.toDomSeq.sc x = p.val.1 ∧ x ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p) := by
  let z : Site (S.cellNum 0) := (S.cells 0 (Nat.zero_le _)).cubeOf x
  have e : (S.cells 0 (Nat.zero_le _)).centre z = x := S.centre_cubeOf_zero x
  have hz : levelPoint D.toSeqDom 0 (z.cast (D.cellNum_eq_nn (Nat.zero_le _))) ∈
      D.toSeqDom.Δy p.val := by
    rw [ef_eq_emb, Site.cast_cast, Site.cast_rfl] at hx
    rwa [D.levelPoint_cast (Nat.zero_le _), e]
  have h₁ := D.sc_centre_of_levelPoint_mem_Δy p (Nat.zero_le _) z hz
  have h₂ := D.centre_mem_sites_of_levelPoint_mem_Δy p (Nat.zero_le _) z hz
  rw [e] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- A set of sites is a **union of blocks** of the sequence (Core, `eq:cells`): with a site `x` of
the layer `j` it contains the cell of `T^{(j)}` of `x`. -/
def IsBlockUnion (Y : Finset (Site S.size)) : Prop :=
  ∀ x ∈ Y, (S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).sites
    ((S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).cubeOf x) ⊆ Y

variable {D}

/-- A union of blocks of the sequence is one on upstream's lattice. -/
theorem IsBlockUnion.image_cast {Y : Finset (Site S.size)} (hY : D.IsBlockUnion Y) :
    RetainedGauge.IsBlockUnion D.toSeqDom (Site.cast D.size_eq_N0 '' (Y : Set (Site S.size))) := by
  rintro p _ y hx hy ⟨x, hxY, rfl⟩
  obtain ⟨y, rfl⟩ := Site.cast_surjective D.size_eq_N0 y
  obtain ⟨hs, hxp⟩ := D.sc_eq_and_mem_sites_of_ef_mem_Δy p hx
  obtain ⟨-, hyp⟩ := D.sc_eq_and_mem_sites_of_ef_mem_Δy p hy
  have key : ∀ i (hi : i ≤ S.k), i = p.val.1 →
      (S.cells i hi).cubeOf y = (S.cells i hi).cubeOf x := by
    rintro i hi rfl
    rw [CubeGrid.mem_sites.1 hxp, CubeGrid.mem_sites.1 hyp]
  exact ⟨y, hY x hxY (CubeGrid.mem_sites.2 (key _ _ hs)), rfl⟩

omit [NeZero R] in
/-- **A union of cells of `T^{(j)}` which meets only layers of index at most `j` is a union of
blocks** of the sequence. -/
theorem isBlockUnion_of_isUnion {j : ℕ} (hj : j ≤ S.k) {Y : Finset (Site S.size)}
    (hY : (S.cells j hj).IsUnion Y) (hsc : ∀ x ∈ Y, D.toDomSeq.sc x ≤ j) : D.IsBlockUnion Y := by
  intro x hx y hy
  refine hY x hx (CubeGrid.mem_sites.2 ?_)
  have hd := S.cells_side_dvd_cells (D.toDomSeq.sc_le x) hj (hsc x hx)
  rw [← CubeGrid.parent_cubeOf hd, CubeGrid.mem_sites.1 hy, CubeGrid.parent_cubeOf hd]

end WilsonLoop.DomainSeq

end CoreLean
