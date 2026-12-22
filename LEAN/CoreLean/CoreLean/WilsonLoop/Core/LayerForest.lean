import CoreLean.WilsonLoop.Core.AxialGauge
import CoreLean.WilsonLoop.Core.GridCounts
import CoreLean.WilsonLoop.Core.ShellForest
import CoreLean.WilsonLoop.Core.ShortBox
import CoreLean.WilsonLoop.Core.VariationalCovariance

/-!
# The tree of the layers of nested boxes, and the gauge which it fixes

Boxes `Q_h ⊂ Q_{h+1} ⊂ … ⊂ Q_{n+1}` of the torus carry layers of different scales: for
`h ≤ i ≤ n` the points of the lattice `T^{(i)}` in `Q_{i+1} \ Q_i`.  The Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:box-fluctuation`(iii)) joins the trees of the
layers (`CoreLean.WilsonLoop.shellTree`) by bonds: the bond at the root of the outermost tree, which
leaves `Q_{n+1}`, and for `h < i ≤ n` a bond of `T^{(i)}` which enters `Q_i`.  The remark after the
definition says that the result `T^r_0` is a spanning tree of the points of the layers.  This file
proves it for any nested boxes with sufficient margins, and concludes that a gauge transformation of
these points is determined by the values of the transformed data on the bonds of the tree.

The proof: each layer has a tree with one root (`exists_rootedForest_pullbackBonds_shellTree`).  The
bond which enters `Q_i` joins a point of the layer `i` to the first point of `T^{(i)}` in `Q_i`.
This is also a point of `T^{(i-1)}`, and by the margin it is not in `Q_{i-1}`, so it is a point of
the layer `i - 1`.  So every tree is linked to the next one, the outermost to the outside, and trees
linked in this way form a forest (`EdgeForest.nonempty_iUnion`).  The link does not end at the root
of the layer `i - 1` in general, so that the parents in the whole tree are not those in the trees of
the layers; this is why the criterion by connectedness and the number of bonds is used.

## Main definitions

* `CoreLean.WilsonLoop.Scales.LowBond`, `.LowBond.ends`: the bonds of the scales `i ≤ k`, and
  the fine sites at the centres of their ends.
* `CoreLean.WilsonLoop.Scales.IsLayerBoxes`: nested boxes with the margins of the tree.
* `CoreLean.WilsonLoop.Scales.layer`, `.layerPoints`, `.layerTree`: the points of the layers and
  the bonds of the tree.

## Main statements

* `CoreLean.WilsonLoop.Scales.IsLayerBoxes.nonempty_edgeForest`: the tree of the layers is a tree
  which spans the points of the layers.
* `CoreLean.WilsonLoop.Data.existsUnique_gauge_eq`: a forest of bonds of the scales `i ≤ k` fixes
  the gauge of the data.

## Implementation notes

* The scales of the bonds are `i ≤ k`, unlike in `CoreLean.WilsonLoop.Scales.Bond`: the ends of a
  bond of a scale `i > k` have no centres among the fine sites.
* `IsLayerBoxes.sep` asks of the layer `i` the margin `a_{i+1}`, the length of a bond of the next
  scale.  This is what the link needs; the margin `a_i` which makes `Q_i` lie in the interior of
  `Q_{i+1}` for the points of `T^{(i)}` follows.

## References

* Core, `def:box-fluctuation`(ii)–(iv) and the remark after it.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

/-! ### The points of a lattice in a union of its cells -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {P P' : Finset (Site n)}

/-- The points of the lattice of the cells of `g` in a union of cells are these cells. -/
theorem IsUnion.pointsIn_eq_inner (h : g.IsUnion P) : g.pointsIn P = g.inner P := by
  ext z
  conv_lhs => rw [← h.unionSites_inner]
  rw [mem_pointsIn, mem_unionSites, cubeOf_centre]

/-- The points of the lattice of the cells in a product of intervals which is a union of cells form
a product of intervals. -/
theorem IsUnion.isBox_pointsIn (h : g.IsUnion P) (hP : Cubes.IsBox P) :
    Cubes.IsBox (g.pointsIn P) := by
  rw [h.pointsIn_eq_inner]
  exact isBox_of_isBox_unionSites (by rwa [h.unionSites_inner])

/-- The points of the lattice of the cells in a union of cells which does not wrap around the torus
do not wrap around their torus. -/
theorem IsUnion.inShortBox_pointsIn (h : g.IsUnion P) (hP : Cubes.InShortBox P) :
    Cubes.InShortBox (g.pointsIn P) := by
  rw [h.pointsIn_eq_inner]
  exact inShortBox_of_inShortBox_unionSites (by rwa [h.unionSites_inner])

/-- A nonempty union of cells contains a point of the lattice of the cells. -/
theorem IsUnion.pointsIn_nonempty (h : g.IsUnion P) (hP : P.Nonempty) :
    (g.pointsIn P).Nonempty := by
  rw [h.pointsIn_eq_inner]
  exact h.inner_nonempty hP

/-- The two ends of a bond of a grid lie within the distance of its side. -/
theorem dinf_centre_le_of_mem_bondEnds {b : Fin 4 × g.Idx} {x y : g.Idx} (hx : x ∈ bondEnds b)
    (hy : y ∈ bondEnds b) : Blocks.dinf (g.centre x) (g.centre y) ≤ g.side := by
  have h := g.dinf_centre_add_unit_le b.2 b.1
  rcases mem_bondEnds.1 hx with rfl | rfl <;> rcases mem_bondEnds.1 hy with rfl | rfl
  · simp
  · exact h
  · rwa [Blocks.dinf_comm]
  · simp

/-- If `P'` is farther than the side of the cells from the complement of `P`, then its points of the
lattice of the cells lie in the interior of those of `P`. -/
theorem isInteriorIn_pointsIn (h : DistGE g.side P' Pᶜ) :
    IsInteriorIn (g.pointsIn P') (g.pointsIn P) := by
  intro b y hy hyP x hx
  rw [mem_pointsIn] at hyP ⊢
  exact h.symm.mem_of_dinf_le g.side_pos hyP (dinf_centre_le_of_mem_bondEnds hx hy)

end CubeGrid

/-! ### The gauge of a forest of bonds of all the scales -/

namespace Scales

variable (S : Scales)

/-- **The bonds of the scales `i ≤ k`**: a positive bond of the lattice `T^{(i)}` with its scale.
Its ends have centres among the fine sites (`LowBond.ends`), at which the gauge transformations of
the data act, unlike those of the bonds of the other scales of `Scales.Bond`. -/
abbrev LowBond : Type := Σ i : {i // i ≤ S.k}, Fin 4 × Site (S.cellNum i)

variable {S}

instance : Inhabited S.LowBond := ⟨⟨⟨0, Nat.zero_le _⟩, 0, 0⟩⟩

/-- The centre of the first end of a bond of the scale `i ≤ k`. -/
def LowBond.src (b : S.LowBond) : Site S.size := (S.cells b.1 b.1.2).centre b.2.2

/-- The centre of the second end of a bond of the scale `i ≤ k`. -/
def LowBond.tgt (b : S.LowBond) : Site S.size :=
  (S.cells b.1 b.1.2).centre (b.2.2 + unit _ b.2.1)

/-- The centres of the ends of a bond of the scale `i ≤ k`. -/
def LowBond.ends (b : S.LowBond) : Sym2 (Site S.size) := s(b.src, b.tgt)

theorem LowBond.ends_mk {i : ℕ} (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) :
    LowBond.ends (S := S) ⟨⟨i, hi⟩, b⟩ = (bondEnds b).map (S.cells i hi).centre := rfl

/-- The centres of the ends `x`, `y` of a bond are its ends in the fine sites. -/
theorem LowBond.ends_mk_of_eq {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)}
    {x y : Site (S.cellNum i)} (h : bondEnds b = s(x, y)) :
    LowBond.ends (S := S) ⟨⟨i, hi⟩, b⟩ =
      s((S.cells i hi).centre x, (S.cells i hi).centre y) :=
  congrArg (Sym2.map (S.cells i hi).centre) h

end Scales

/-- The gauge transform of the data at a bond of a scale `i ≤ k`. -/
theorem Data.gauge_apply_lowBond {N : ℕ} {G : GaugeGroup N} {S : Scales} (W : Data G S)
    (u : Site S.size → G.carrier) (b : S.LowBond) :
    W.gauge u b.1 b.2.1 b.2.2 = u b.src * W b.1 b.2.1 b.2.2 * (u b.tgt)⁻¹ := by
  rw [Data.gauge_apply_of_le _ _ b.1.2]
  rfl

/-- **A forest of bonds of the scales `i ≤ k` fixes the gauge of the data**: for data `W₀`, `W`
there is exactly one gauge transformation `u` of the fine sites, trivial outside the set `A` which
the forest spans, after which `W` equals `W₀` on the bonds of the forest. -/
theorem Data.existsUnique_gauge_eq {N : ℕ} {G : GaugeGroup N} {S : Scales} {A : Set (Site S.size)}
    {T : Set S.LowBond} (F : EdgeForest Scales.LowBond.ends A T) (W₀ W : Data G S) :
    ∃! u : Site S.size → G.carrier, (∀ x ∉ A, u x = 1) ∧
      ∀ b ∈ T, W.gauge u b.1 b.2.1 b.2.2 = W₀ b.1 b.2.1 b.2.2 := by
  have F' : EdgeForest (fun b : S.LowBond ↦ s(b.src, b.tgt)) A T := F
  simp only [Data.gauge_apply_lowBond]
  exact F'.existsUnique_mul_mul_inv_eq (fun b ↦ W b.1 b.2.1 b.2.2) (fun b ↦ W₀ b.1 b.2.1 b.2.2)
    fun _ ↦ 1

/-! ### The tree of the layers of nested boxes -/

namespace Scales

variable {S : Scales}

/-- **Nested boxes which carry the layers of the scales `h ≤ i ≤ n`** (Core,
`def:box-fluctuation`): nonempty boxes `Q h ⊂ Q (h + 1) ⊂ … ⊂ Q (n + 1)`, not wrapping around the
torus, which are unions of cells, such that the layer of the scale `i` lies in `Q (i + 1) \ Q i`.
In the notation of the Core `Q i = P_{n-i+1}`. -/
structure IsLayerBoxes (S : Scales) (h n : ℕ) (Q : ℕ → Finset (Site S.size)) : Prop where
  le : h ≤ n
  le_k : n ≤ S.k
  /-- The sets are products of intervals. -/
  isBox : ∀ i, h ≤ i → i ≤ n + 1 → Cubes.IsBox (Q i)
  /-- The innermost box is not empty. -/
  nonempty : (Q h).Nonempty
  /-- The outermost box does not wrap around the torus. -/
  inShortBox : Cubes.InShortBox (Q (n + 1))
  /-- The boundary of the layer of the scale `i` on the side of the smaller scales. -/
  isUnion_inner : ∀ i, h ≤ i → i ≤ n → ∀ hi, (S.cells i hi).IsUnion (Q i)
  /-- The outer boundary of the last layer. -/
  isUnion_last : (S.cells n le_k).IsUnion (Q (n + 1))
  /-- `Q i` is farther than the side of the cells of the scale `i + 1` from the complement of
  `Q (i + 1)`. -/
  sep : ∀ i, h ≤ i → i ≤ n → DistGE (S.L ^ (i + 1)) (Q i) (Q (i + 1))ᶜ

/-- **The points of the layer of the scale `i`**, as fine sites: the centres of the points of
`T^{(i)}` in `Q (i + 1) \ Q i`. -/
def layer (S : Scales) (Q : ℕ → Finset (Site S.size)) (i : ℕ) (hi : i ≤ S.k) :
    Set (Site S.size) :=
  (S.cells i hi).centre '' ↑((S.cells i hi).pointsIn (Q (i + 1)) \ (S.cells i hi).pointsIn (Q i))

/-- The points of the layers of the scales `h ≤ i ≤ n`. -/
def layerPoints (S : Scales) (h n : ℕ) (Q : ℕ → Finset (Site S.size)) : Set (Site S.size) :=
  {x | ∃ i, ∃ hi : i ≤ S.k, h ≤ i ∧ i ≤ n ∧ x ∈ S.layer Q i hi}

/-- **The bonds of the tree of the layers, of the scale `i`** (Core, `def:box-fluctuation`(iii)),
in the coordinates of symmetries `R i` of the lattices: the tree of the pair of boxes of the points
of `T^{(i)}` in `Q (i + 1)` and `Q i` (`shellTree`); for `i = n` the bond at its root
(`axialRoot`); and for `i > h` the bond of the direction `0` which ends at the first point of
`T^{(i)}` in `Q i`, which links the layer to that of the scale `i - 1`. -/
def layerTree (S : Scales) (h n : ℕ) (Q : ℕ → Finset (Site S.size))
    (R : ∀ i, LatticeSymm (S.cellNum i)) (i : ℕ) (hi : i ≤ S.k) :
    Finset (Fin 4 × Site (S.cellNum i)) :=
  let P := ((S.cells i hi).pointsIn (Q (i + 1))).image (R i).site
  let P' := ((S.cells i hi).pointsIn (Q i)).image (R i).site
  (R i).pullbackBonds (shellTree P P' ∪ (if i = n then axialRoot P else ∅) ∪
    (if h < i then axialRoot P' else ∅))

variable {Q : ℕ → Finset (Site S.size)}

theorem mem_layerTree {h n : ℕ} {R : ∀ i, LatticeSymm (S.cellNum i)} {i : ℕ} {hi : i ≤ S.k}
    {b : Fin 4 × Site (S.cellNum i)} :
    b ∈ S.layerTree h n Q R i hi ↔
      b ∈ (R i).pullbackBonds (shellTree (((S.cells i hi).pointsIn (Q (i + 1))).image (R i).site)
        (((S.cells i hi).pointsIn (Q i)).image (R i).site)) ∨
      (i = n ∧ b ∈ (R i).pullbackBonds
        (axialRoot (((S.cells i hi).pointsIn (Q (i + 1))).image (R i).site))) ∨
      (h < i ∧ b ∈ (R i).pullbackBonds
        (axialRoot (((S.cells i hi).pointsIn (Q i)).image (R i).site))) := by
  simp only [layerTree, LatticeSymm.mem_pullbackBonds, mem_union, or_assoc]
  refine or_congr Iff.rfl (or_congr ?_ ?_) <;> split_ifs with h <;> simp [h]

theorem mem_layer {i : ℕ} {hi : i ≤ S.k} {x : Site S.size} : x ∈ S.layer Q i hi ↔
    (S.cells i hi).centre ((S.cells i hi).cubeOf x) = x ∧ x ∈ Q (i + 1) ∧ x ∉ Q i := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [CubeGrid.cubeOf_centre] using hy
  · rintro ⟨hx, hA, hB⟩
    exact ⟨_, by simp [hx, hA, hB], hx⟩

namespace IsLayerBoxes

variable {h n : ℕ} (H : S.IsLayerBoxes h n Q)
include H

/-- The boxes increase with the scale. -/
theorem mono {i j : ℕ} (hi : h ≤ i) (hij : i ≤ j) (hjn : j ≤ n + 1) : Q i ⊆ Q j := by
  induction j, hij using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j hij ih =>
    refine (ih (by omega)).trans fun x hx ↦ ?_
    by_contra hxQ
    exact disjoint_left.1 ((H.sep j (by omega) (by omega)).disjoint (pow_pos S.L_pos _)) hx
      (mem_compl.2 hxQ)

theorem nonempty_of_le {i : ℕ} (hi : h ≤ i) (hin : i ≤ n + 1) : (Q i).Nonempty :=
  H.nonempty.mono (H.mono le_rfl hi hin)

theorem inShortBox_of_le {i : ℕ} (hi : h ≤ i) (hin : i ≤ n + 1) : Cubes.InShortBox (Q i) :=
  H.inShortBox.mono (H.mono hi hin le_rfl)

/-- The outer box of the layer of the scale `i` is a union of cells of this scale too. -/
theorem isUnion_outer {i : ℕ} (hi : h ≤ i) (hin : i ≤ n) (hik : i ≤ S.k) :
    (S.cells i hik).IsUnion (Q (i + 1)) := by
  rcases hin.eq_or_lt with rfl | hlt
  · exact H.isUnion_last
  · exact (H.isUnion_inner (i + 1) (by omega) hlt (hlt.trans_le H.le_k)).of_dvd
      (S.cells_side_dvd_cells _ _ (Nat.le_succ i))

theorem isInteriorIn {i : ℕ} (hi : h ≤ i) (hin : i ≤ n) (hik : i ≤ S.k) :
    IsInteriorIn ((S.cells i hik).pointsIn (Q i)) ((S.cells i hik).pointsIn (Q (i + 1))) :=
  CubeGrid.isInteriorIn_pointsIn ((H.sep i hi hin).mono
    ((S.cells_side i hik).trans_le (Nat.pow_le_pow_right S.L_pos (Nat.le_succ i)))
    Subset.rfl Subset.rfl)

/-- A point of the layer of a scale lies in no layer of a smaller scale. -/
theorem le_of_mem_layer {i j : ℕ} {hi : i ≤ S.k} {hj : j ≤ S.k} (hh : h ≤ j) (hin : i ≤ n)
    {x : Site S.size} (hx : x ∈ S.layer Q i hi) (hx' : x ∈ S.layer Q j hj) : i ≤ j := by
  by_contra! hlt
  exact (mem_layer.1 hx).2.2 (H.mono (by omega) hlt (by omega) (mem_layer.1 hx').2.1)

/-- **The bond at the root of the tree of the outermost layer** leaves the outermost box. -/
theorem exists_root_eq (R : LatticeSymm (S.cellNum n)) :
    ∃ b, R.pullbackBonds
        (axialRoot (((S.cells n H.le_k).pointsIn (Q (n + 1))).image R.site)) = {b} ∧
      ∃ x ∈ S.layer Q n H.le_k, ∃ y ∉ Q (n + 1),
        LowBond.ends (S := S) ⟨⟨n, H.le_k⟩, b⟩ = s(x, y) := by
  have hU := H.isUnion_last
  obtain ⟨b, hb, x, hx, y, hy, hbe⟩ := exists_pullbackBonds_axialRoot_eq R
    (hU.isBox_pointsIn (H.isBox _ (H.le.trans (Nat.le_succ n)) le_rfl))
    (hU.inShortBox_pointsIn H.inShortBox)
    (hU.pointsIn_nonempty (H.nonempty_of_le (H.le.trans (Nat.le_succ n)) le_rfl))
  refine ⟨b, hb, _, ⟨x, mem_coe.2 (mem_sdiff.2 ⟨hx, fun hxB ↦ hy ?_⟩), rfl⟩, _,
    fun h ↦ hy (CubeGrid.mem_pointsIn.2 h), LowBond.ends_mk_of_eq _ hbe⟩
  exact H.isInteriorIn H.le le_rfl H.le_k b x (hbe ▸ Sym2.mem_mk_left _ _) hxB y
    (hbe ▸ Sym2.mem_mk_right _ _)

/-- **The bond which links the tree of the layer of the scale `i` to that of the scale `i + 1`**
(the bonds `e_q` of `def:box-fluctuation`(iii)): it is a bond of the scale `i + 1`, one end of which
is a point of the layer of this scale, and the other end a point of the layer of the scale `i`. -/
theorem exists_link_eq {i : ℕ} (hi : h ≤ i) (hin : i < n) (R : LatticeSymm (S.cellNum (i + 1))) :
    ∃ b, R.pullbackBonds (axialRoot
        (((S.cells (i + 1) (hin.trans_le H.le_k)).pointsIn (Q (i + 1))).image R.site)) = {b} ∧
      ∃ x ∈ S.layer Q i (hin.le.trans H.le_k),
        ∃ y ∈ S.layer Q (i + 1) (hin.trans_le H.le_k),
          LowBond.ends (S := S) ⟨⟨i + 1, hin.trans_le H.le_k⟩, b⟩ = s(x, y) := by
  have hi' : h ≤ i + 1 := by omega
  have hk : i + 1 ≤ S.k := hin.trans_le H.le_k
  have hU := H.isUnion_inner (i + 1) hi' hin hk
  obtain ⟨b, hb, x, hx, y, hy, hbe⟩ := exists_pullbackBonds_axialRoot_eq R
    (hU.isBox_pointsIn (H.isBox _ hi' (by omega)))
    (hU.inShortBox_pointsIn (H.inShortBox_of_le hi' (by omega)))
    (hU.pointsIn_nonempty (H.nonempty_of_le hi' (by omega)))
  have hxb : x ∈ bondEnds b := hbe ▸ Sym2.mem_mk_left _ _
  have hyb : y ∈ bondEnds b := hbe ▸ Sym2.mem_mk_right _ _
  refine ⟨b, hb, _, mem_layer.2 ⟨Scales.centre_cubeOf_centre _ hk (Nat.le_succ i) x, ?_, ?_⟩, _,
    ⟨y, mem_coe.2 (mem_sdiff.2 ⟨H.isInteriorIn hi' hin hk b x hxb hx y hyb, hy⟩), rfl⟩,
    LowBond.ends_mk_of_eq _ hbe⟩
  · exact CubeGrid.mem_pointsIn.1 hx
  · have hyA : (S.cells (i + 1) hk).centre y ∉ Q (i + 1) := fun h ↦
      hy (CubeGrid.mem_pointsIn.2 h)
    refine (H.sep i hi hin.le).notMem_of_dinf_le (mem_compl.2 hyA)
      (fun h ↦ hyA (H.mono hi (Nat.le_succ i) (by omega) h)) ?_
    exact CubeGrid.dinf_centre_le_of_mem_bondEnds hxb hyb

/-- **The tree of one layer**, in the fine sites: the bonds of `shellTree` for the points of
`T^{(i)}` in `Q (i + 1)` and `Q i` form a tree which spans the layer of the scale `i`. -/
theorem exists_edgeForest_layer {i : ℕ} (hi : h ≤ i) (hin : i ≤ n) (hik : i ≤ S.k)
    (R : LatticeSymm (S.cellNum i)) :
    ∃ r ∈ S.layer Q i hik, Nonempty (EdgeForest LowBond.ends (S.layer Q i hik \ {r})
      ((fun b ↦ (⟨⟨i, hik⟩, b⟩ : S.LowBond)) '' ↑(R.pullbackBonds (shellTree
        (((S.cells i hik).pointsIn (Q (i + 1))).image R.site)
        (((S.cells i hik).pointsIn (Q i)).image R.site))))) := by
  have hA := H.isUnion_outer hi hin hik
  have hB := H.isUnion_inner i hi hin hik
  obtain ⟨r, hr, ⟨F⟩⟩ := exists_rootedForest_pullbackBonds_shellTree R
    (hA.isBox_pointsIn (H.isBox (i + 1) (by omega) (by omega)))
    (hA.inShortBox_pointsIn (H.inShortBox_of_le (by omega) (by omega)))
    (hB.isBox_pointsIn (H.isBox i hi (by omega)))
    (hB.pointsIn_nonempty (H.nonempty_of_le hi (by omega)))
    (H.isInteriorIn hi hin hik)
  exact ⟨_, ⟨r, hr, rfl⟩, F.toEdgeForest.nonempty_map_sdiff_singleton
    (S.cells i hik).centre_injective fun b _ ↦ LowBond.ends_mk hik b⟩

/-- **The tree of the layers of nested boxes is a tree** (Core, the remark after
`def:box-fluctuation`): the trees of the layers with the bond at the root of the outermost one and
the bonds which link the consecutive ones form a forest which spans the points of the layers; its
one root is the end of the bond at the root outside the outermost box. -/
theorem nonempty_edgeForest (R : ∀ i, LatticeSymm (S.cellNum i)) :
    Nonempty (EdgeForest LowBond.ends (S.layerPoints h n Q)
      {b : S.LowBond | h ≤ b.1.1 ∧ b.1.1 ≤ n ∧ b.2 ∈ S.layerTree h n Q R b.1 b.1.2}) := by
  let ι := {i // h ≤ i ∧ i ≤ n}
  have : Finite ι := Set.finite_Icc h n
  have hk (i : ι) : i.1 ≤ S.k := i.2.2.trans H.le_k
  choose r hr F using fun i : ι ↦ H.exists_edgeForest_layer i.2.1 i.2.2 (hk i) (R i)
  -- the bond which joins the tree of the layer `i` to the outside or to the layer `i + 1`
  have hlink : ∀ i : ι, ∃ l : S.LowBond,
      (∀ b : S.LowBond, b = l ↔
        (b.1.1 = n ∧ i.1 = n ∧ b.2 ∈ (R b.1).pullbackBonds
          (axialRoot (((S.cells b.1 b.1.2).pointsIn (Q (b.1 + 1))).image (R b.1).site))) ∨
        (b.1.1 = i.1 + 1 ∧ i.1 < n ∧ b.2 ∈ (R b.1).pullbackBonds
          (axialRoot (((S.cells b.1 b.1.2).pointsIn (Q b.1)).image (R b.1).site)))) ∧
      ∃ x ∈ S.layer Q i (hk i), ∃ y, l.ends = s(x, y) ∧
        ∀ j : ι, y ∈ S.layer Q j (hk j) → n - j.1 < n - i.1 := by
    rintro ⟨i, hi, hin⟩
    rcases hin.eq_or_lt with rfl | hlt
    · obtain ⟨b, hb, x, hx, y, hy, hbe⟩ := H.exists_root_eq (R i)
      refine ⟨⟨⟨i, H.le_k⟩, b⟩, ?_, x, hx, y, hbe, fun j hyj ↦ absurd ?_ hy⟩
      · rintro ⟨⟨j, hj⟩, c⟩
        constructor
        · rintro ⟨⟩
          exact Or.inl ⟨rfl, rfl, hb ▸ mem_singleton_self _⟩
        · rintro (⟨h1, -, h3⟩ | ⟨-, h2, -⟩)
          · dsimp only at h1 h3
            subst h1
            rw [hb, mem_singleton] at h3
            rw [h3]
          · exact absurd h2 (lt_irrefl _)
      · exact H.mono (j.2.1.trans (Nat.le_succ _)) (Nat.succ_le_succ j.2.2) le_rfl
          (mem_layer.1 hyj).2.1
    · obtain ⟨b, hb, x, hx, y, hy, hbe⟩ := H.exists_link_eq hi hlt (R (i + 1))
      refine ⟨⟨⟨i + 1, hlt.trans_le H.le_k⟩, b⟩, ?_, x, hx, y, hbe, fun j hyj ↦ ?_⟩
      · rintro ⟨⟨j, hj⟩, c⟩
        constructor
        · rintro ⟨⟩
          exact Or.inr ⟨rfl, hlt, hb ▸ mem_singleton_self _⟩
        · rintro (⟨-, h2, -⟩ | ⟨h1, -, h3⟩)
          · exact absurd h2 hlt.ne
          · dsimp only at h1 h3
            subst h1
            rw [hb, mem_singleton] at h3
            rw [h3]
      · have := H.le_of_mem_layer j.2.1 hlt hy hyj
        dsimp only
        omega
  choose l hl hlends using hlink
  have key := EdgeForest.nonempty_iUnion (e := LowBond.ends) (S := fun i : ι ↦ S.layer Q i (hk i))
    (fun i ↦ (F i).some) hr (fun i ↦ Set.toFinite _) ?_ ?_ l (fun i ↦ n - i.1) hlends
  · convert key using 2
    · ext x
      simp only [layerPoints, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨i, _, hi, hin, hx⟩ ↦ ⟨⟨i, hi, hin⟩, hx⟩,
        fun ⟨i, hx⟩ ↦ ⟨i, hk i, i.2.1, i.2.2, hx⟩⟩
    · ext ⟨⟨i, hik⟩, b⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_insert_iff, hl, mem_layerTree]
      constructor
      · rintro ⟨hi, hin, hb | ⟨rfl, hb⟩ | ⟨hlt, hb⟩⟩
        · exact ⟨⟨i, hi, hin⟩, Or.inr ⟨b, hb, rfl⟩⟩
        · exact ⟨⟨i, hi, hin⟩, Or.inl (Or.inl ⟨rfl, rfl, hb⟩)⟩
        · exact ⟨⟨i - 1, by omega, by omega⟩, Or.inl (Or.inr
            ⟨by dsimp only; omega, by dsimp only; omega, hb⟩)⟩
      · rintro ⟨⟨j, hj, hjn⟩, (⟨rfl, -, hb⟩ | ⟨h1, h2, hb⟩) | ⟨c, hc, hcb⟩⟩
        · exact ⟨H.le, le_rfl, Or.inr (Or.inl ⟨rfl, hb⟩)⟩
        · dsimp only at h1 h2
          exact ⟨by omega, by omega, Or.inr (Or.inr ⟨by omega, hb⟩)⟩
        · cases hcb
          exact ⟨hj, hjn, Or.inl hc⟩
  · intro i j hij
    refine Set.disjoint_left.2 fun x hx hx' ↦ hij (Subtype.ext ?_)
    exact (H.le_of_mem_layer j.2.1 i.2.2 hx hx').antisymm (H.le_of_mem_layer i.2.1 j.2.2 hx' hx)
  · rintro i _ ⟨b, hb, rfl⟩ x hx
    rw [LowBond.ends_mk (hk i)] at hx
    obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hx
    exact ⟨y, mem_sdiff_of_mem_pullbackBonds_shellTree _ (mem_coe.1 hb) hy, rfl⟩

end IsLayerBoxes

end Scales

end WilsonLoop

end CoreLean
