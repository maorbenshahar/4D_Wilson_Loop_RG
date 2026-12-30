module

public import CoreLean.WilsonLoop.Core.LayerBondBridge

/-!
# The point of `T^{(j)}` of a point of the torus

Upstream reads a point `z` of the lattice `T^{(j)}` of the continuum torus through its coordinates
`crd`; on the lattices `Site (S.cellNum j)` of the scales `S` these are the point `siteAt`.  The
points `DomainSeq.lbondSite` of a bond of the layers and `DomainSeq.bptSite` of a point of the
determining set are this point.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.siteAt D hj z`: the point of `T^{(j)}` of a point `z` of the torus.

## References

* Core `def:grids`, `def:minimal-sequence`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SequenceAverages SequenceIndex Scales

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R] {j : ℕ}

/-- **The point of `T^{(j)}` of a point of the torus** (upstream's coordinates `crd`, on the points
of `T^{(j)}`). -/
def siteAt (hj : j ≤ S.k) (z : Tor (ellT S.L S.mT)) : Site (S.cellNum j) :=
  (crd D.toSeqDom j z).cast (cellNum_eq_nn hj).symm

/-- A point of `T^{(j)}` of the torus is the centre of the cell of its point. -/
theorem emb_centre_siteAt (hj : j ≤ S.k) {z : Tor (ellT S.L S.mT)} (hz : z ∈ T S.L S.k S.mT j) :
    S.emb ((S.cells j hj).centre (D.siteAt hj z)) = z :=
  D.emb_centre_crd hj hz

/-- The point of the centre of a cell is the cell. -/
@[simp]
theorem siteAt_emb_centre (hj : j ≤ S.k) (y : Site (S.cellNum j)) :
    D.siteAt hj (S.emb ((S.cells j hj).centre y)) = y := by
  rw [siteAt, D.crd_emb_centre hj, Site.cast_cast, Site.cast_rfl]

/-- The first end of a bond of the layers is the point of its first end on the torus. -/
theorem lbondSite_eq_siteAt (c : LBond D.toSeqDom) : D.lbondSite c = D.siteAt c.2.1 c.1.2.1 :=
  rfl

/-- The point of a point of `𝐁` is its point as a point of the torus. -/
theorem bptSite_eq_siteAt (y : BPt D.toSeqDom) : D.bptSite y = D.siteAt y.2.1 y.1.2 :=
  rfl

end CoreLean.WilsonLoop.DomainSeq
