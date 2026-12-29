module

public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.Core.LabelTerms
public import CoreLean.WilsonLoop.Core.LowerScaleDomains

/-!
# The reading sets of the terms of a label

Core `def:term-pieces` gives a term `T` of the effective action of a label its *set*, a set of
sites of which it reads the pair, its *set in `π_n`* `X'`, whose linear size bounds the term, and
its *reading set* `X'_♮`, with which the chain of its pieces is formed.  This file defines the three
sets for every kind of term (`TermIndex`).

## Main definitions

* `TermAction.termSites`: the set of a term.
* `Label.topDomain`: the set in `π_n` of a union `X` of cubes of `π_j`: `X^{(n - j)}` for `j < n`
  and `X` for `j = n`.
* `TermAction.termDomain`: the set in `π_n` of a term, `X'`.
* `TermAction.termExtra`: the cubes of `X'_♮` about the relic regions, the ends of the bonds of the
  boundary fields and the supports of the relic terms, outside the components.
* `TermAction.readingSet`: the reading set `X'_♮`.

## Main statements

* `TermAction.termAt_congr`: a term depends on the pair on its set only.
* `TermAction.termSites_subset_readingSet`: "it contains the set of the term".
* `TermAction.isConn_termDomain`: the set in `π_n` is a domain.
* `TermAction.enlarge_cubeOf_subset_readingSet`: the ends of the bonds of the boundary fields have
  a layer of cubes about them in the reading set.

## Implementation notes

* **The term of the coupling.**  The Core speaks of "its domain for a regular term and a term of the
  coupling" without giving the domain of the term `-β^c_j A(φ_j h_z, ·)`.  Here it is the union of
  the cubes of `π_j` which touch the cube of `z`.  It contains the plaquettes which the term reads.
* **The components** enter through the union `K` of their cubes: the extra part belongs to what lies
  outside.  The Core names the relic regions and bonds "of the support", a set which only the
  boundary terms and the relic terms have, and says that the extra part does not occur for the
  others.

## References

* Core `def:term-pieces`, `def:lower-cells`, `def:other-terms`, `lem:lower-scale-domains`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

noncomputable section

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- **The set in `π_n` of a union `X` of cubes of `π_j`** (Core `def:term-pieces`): the set
`X^{(n - j)}` of `lem:lower-scale-domains` for `j < n`, and the union of the cubes of `π_n` whose
interiors meet `X` for `j = n`. -/
def topDomain {j : ℕ} (hj : j ≤ C.k) (X : Finset (C.pi j hj).Idx) :
    Finset (C.pi n ℓ.ord_le).Idx :=
  if h : j < n then C.scaleDomain h ℓ.ord_le X
  else (C.pi n ℓ.ord_le).meeting ((C.pi j hj).unionSites X)

/-- At the scale `n` the set in `π_n` is the domain itself. -/
@[simp]
theorem topDomain_self (X : Finset (C.pi n ℓ.ord_le).Idx) : ℓ.topDomain ℓ.ord_le X = X := by
  ext c
  rw [topDomain, dite_eq_right (lt_irrefl n), CubeGrid.mem_meeting_iff_exists_cubeOf_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact CubeGrid.mem_unionSites.1 hx
  · exact fun hc ↦ ⟨(C.pi n ℓ.ord_le).centre c, by simpa using hc, by simp⟩

/-- **The set in `π_n` of a domain is a domain** (Core `lem:lower-scale-domains`(i)). -/
theorem isConn_topDomain {j : ℕ} (hj : j ≤ C.k) (hjn : j ≤ n) {X : Finset (C.pi j hj).Idx}
    (hX : Cubes.IsConn X) : Cubes.IsConn (ℓ.topDomain hj X) := by
  obtain h | rfl := hjn.lt_or_eq
  · rw [topDomain, dite_eq_left h]
    exact Cubes.mem_domains.1
      (CubeSystem.scaleDomain_mem_domains h ℓ.ord_le (Cubes.mem_domains.2 hX))
  · rwa [topDomain_self]

/-- **The extra cubes of a support `S`** (Core `def:term-pieces`), of a term which has boundary
fields at the scales `i ≤ j`, outside the union `K` of the components: the cubes of `π_n` which
touch a cube whose interior meets the set `X_r^+` of a relic region of the label in the support and
outside the components, or a cube of the support outside the components which contains an end of a
bond of `𝖲_i`, `i ≤ j`, in the support. -/
def supportExtra {j : ℕ} (hj : j ≤ C.k) (K : Finset (C.pi n ℓ.ord_le).Idx)
    (S : Finset (Site C.size)) : Finset (C.pi n ℓ.ord_le).Idx :=
  open Classical in
  ((ℓ.relics.filter fun r ↦ r.2 ⊆ S ∧ Disjoint r.2 ((C.pi n ℓ.ord_le).unionSites K)).biUnion
    fun r ↦ Cubes.enlarge (C.relicCubes n ℓ.ord_le r)) ∪
  Cubes.enlarge (((C.pi n ℓ.ord_le).meeting S \ K).filter fun c ↦
    ∃ i ≤ j, ∃ b ∈ (ℓ.boundaryGeometry j hj).boundaryBondsIn ℓ.boundaryBonds S i,
      b.2 ∈ (C.pi n ℓ.ord_le).sites c ∨
        b.2 + C.L ^ (i - 1) • unit C.size b.1 ∈ (C.pi n ℓ.ord_le).sites c)

end Label

namespace TermAction

variable {C : CubeSystem} {P : Type*} (T : TermAction N C P) (D : DensityCouplings N C) {n : ℕ}
  (ℓ : Label C n) {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput)

/-- The domain of the term of the coupling of the base point `z`: the cubes of `π_j` which touch
the cube of `z`. -/
def _root_.CoreLean.WilsonLoop.CubeSystem.couplingDomain (C : CubeSystem) {j : ℕ} (hj : j ≤ C.k)
    (z : (C.cells j hj).Idx) : Finset (C.pi j hj).Idx :=
  Cubes.enlarge {C.pointCube j hj (C.pi j hj) z}

/-- **The set of a term** (Core `def:term-pieces`): "its domain for a regular term and a term of
the coupling, the cube `Q_*(□)` for a cell term, the set `X^{∼w}` for an `𝐑`-term of the width `w`,
and the support for a boundary term or a relic term". -/
def termSites : TermIndex C → Finset (Site C.size)
  | .cell _ hj Q => ℓ.lowerCellCube hj Q
  | .regular j hj _ X => (C.pi j hj).unionSites X
  | .second j hj _ X => (C.pi j hj).unionSites X
  | .coupling j hj z => (C.pi j hj).unionSites (C.couplingDomain hj z)
  | .rTerm j hj X => (T.R j hj).sites X
  | .boundary j hj X => (T.B j hj).support X
  | .relic r hr => (T.relic r hr).term.support {(T.relic r hr).cube}

/-- **The set in `π_n` of a term, `X'`** (Core `def:term-pieces`, `def:lower-cells`(i)). -/
def termDomain : TermIndex C → Finset (C.pi n ℓ.ord_le).Idx
  | .cell _ hj Q => ℓ.cellDomain hj Q
  | .regular _ hj _ X => ℓ.topDomain hj X
  | .second _ hj _ X => ℓ.topDomain hj X
  | .coupling _ hj z => ℓ.topDomain hj (C.couplingDomain hj z)
  | .rTerm _ hj X => ℓ.topDomain hj X
  | .boundary _ hj X => ℓ.topDomain hj X
  | .relic r hr => ℓ.topDomain hr {(T.relic r hr).cube}

variable (K : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The cubes which the reading set adds to `X'` and to the cubes of the set of the term** (Core
`def:term-pieces`), `K` the union of the components: for a boundary term and a relic term those of
`Label.supportExtra`, and for the relic term of a relic region outside the components also the cubes
which touch a cube of the support outside the components. -/
def termExtra : TermIndex C → Finset (C.pi n ℓ.ord_le).Idx
  | .cell _ _ _ | .regular _ _ _ _ | .second _ _ _ _ | .coupling _ _ _ | .rTerm _ _ _ => ∅
  | .boundary j hj X => ℓ.supportExtra hj K ((T.B j hj).support X)
  | .relic r hr =>
      ℓ.supportExtra hr K ((T.relic r hr).term.support {(T.relic r hr).cube}) ∪
      open Classical in
      if Disjoint r.2 ((C.pi n ℓ.ord_le).unionSites K) then
        Cubes.enlarge ((C.pi n ℓ.ord_le).meeting
          ((T.relic r hr).term.support {(T.relic r hr).cube}) \ K)
      else ∅

/-- **The reading set `X'_♮` of a term** (Core `def:term-pieces`): the union of its set in `π_n`,
of the cubes of `π_n` whose interiors meet its set, and of the extra cubes. -/
def readingSet (i : TermIndex C) : Finset (C.pi n ℓ.ord_le).Idx :=
  T.termDomain ℓ i ∪ (C.pi n ℓ.ord_le).meeting (T.termSites ℓ i) ∪ T.termExtra ℓ K i

variable {T ℓ K}

theorem termDomain_subset_readingSet (i : TermIndex C) :
    T.termDomain ℓ i ⊆ T.readingSet ℓ K i :=
  subset_union_left.trans subset_union_left

/-- **The reading set contains the set of the term** (Core `def:term-pieces`). -/
theorem termSites_subset_readingSet (i : TermIndex C) :
    T.termSites ℓ i ⊆ (C.pi n ℓ.ord_le).unionSites (T.readingSet ℓ K i) :=
  ((C.pi n ℓ.ord_le).subset_unionSites_meeting _).trans
    (CubeGrid.unionSites_mono (subset_union_right.trans subset_union_left))

/-- **The ends of the bonds of the boundary fields outside the components have their layer of cubes
in the reading set** of a boundary term (Core `def:term-pieces`: they "lie at an `ℓ^∞`-distance of
at least `M a_n` from the complement"). -/
theorem enlarge_cubeOf_subset_readingSet {i j : ℕ} {hj : j ≤ C.k} (hij : i ≤ j)
    {X : Finset (C.pi j hj).Idx} {b : Fin 4 × Site C.size}
    (hb : b ∈ (ℓ.boundaryGeometry j hj).boundaryBondsIn ℓ.boundaryBonds ((T.B j hj).support X) i)
    {x : Site C.size} (hx : x = b.2 ∨ x = b.2 + C.L ^ (i - 1) • unit C.size b.1)
    (hK : (C.pi n ℓ.ord_le).cubeOf x ∉ K) :
    Cubes.enlarge {(C.pi n ℓ.ord_le).cubeOf x} ⊆ T.readingSet ℓ K (.boundary j hj X) := by
  have hxS : x ∈ (T.B j hj).support X := by
    obtain rfl | rfl := hx
    exacts [hb.2.1, hb.2.2]
  classical
  refine Subset.trans (Cubes.enlarge_mono (singleton_subset_iff.2 (mem_filter.2 ⟨mem_sdiff.2
    ⟨CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, hxS, rfl⟩, hK⟩, i, hij, b, hb, ?_⟩)))
    (subset_union_right.trans subset_union_right)
  obtain rfl | rfl := hx
  exacts [.inl (CubeGrid.mem_sites_cubeOf _), .inr (CubeGrid.mem_sites_cubeOf _)]

/-- **The set in `π_n` of a term is a domain** (Core `lem:lower-scale-domains`(i),
`def:lower-cells`(i)), for the terms of an action. -/
theorem isConn_termDomain {i : TermIndex C} (hi : i ∈ T.terms ℓ) :
    Cubes.IsConn (T.termDomain ℓ i) := by
  classical
  obtain hi | hi := mem_union.1 hi
  · obtain ⟨j, -, hj⟩ := mem_biUnion.1 hi
    have hjn : (j : ℕ) + 1 ≤ n := j.2
    unfold scaleTerms regularIndices Label.farDomains Label.baseDomains rDomains
      Label.boundaryDomains at hj
    simp only [mem_union, mem_image, mem_sigma] at hj
    obtain ((((hj | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨z, -, rfl⟩) | ⟨X, hX, rfl⟩) |
      ⟨X, hX, rfl⟩ := hj
    · split_ifs at hj
      · obtain ⟨Q, -, rfl⟩ := mem_image.1 hj
        exact Label.isConn_cellDomain
      · simp at hj
    · refine ℓ.isConn_topDomain _ hjn (Cubes.mem_domains.1 ?_)
      have hq' := hq.2
      split_ifs at hq'
      · exact (mem_filter.1 (mem_filter.1 hq').1).1
      · exact (mem_filter.1 hq').1
    · exact ℓ.isConn_topDomain _ hjn (Cubes.mem_domains.1 (mem_filter.1 hq.2).1)
    · exact ℓ.isConn_topDomain _ hjn (Cubes.isConn_singleton _).enlarge
    · exact ℓ.isConn_topDomain _ hjn (Cubes.mem_domains.1 (mem_filter.1 hX).1)
    · exact ℓ.isConn_topDomain _ hjn (Cubes.mem_domains.1 (mem_filter.1 hX).1)
  · obtain ⟨r, -, rfl⟩ := mem_image.1 hi
    exact ℓ.isConn_topDomain _ (ℓ.relic_scale _ r.2).2 (Cubes.isConn_singleton _)

variable (T ℓ) in
/-- **A term depends on the pair on its set only** (Core `def:term-pieces`, "read … on its set"). -/
theorem termAt_congr {i : TermIndex C} {A A' : TermArgument N C.size P}
    (h : A.pairOn (T.termSites ℓ i) = A'.pairOn (T.termSites ℓ i)) (hF : A.fields = A'.fields)
    (hp : A.pending = A'.pending) (hr : A.rotation = A'.rotation)
    (hb : A.boundary = A'.boundary) : T.termAt D ℓ a hG i A = T.termAt D ℓ a hG i A' := by
  have hU {S : Finset (Site C.size)} (h : A.pairOn S = A'.pairOn S) :
      EqOnBondsIn S A.config A'.config := fun b hb ↦ congrFun (congrArg PairOn.U h) ⟨b, hb⟩
  cases i with
  | cell j hj Q =>
    refine sum_congr rfl fun z hz ↦ ?_
    have hz' := CubeGrid.mem_pointsIn.1 hz
    refine congrArg₂ (· - ·) (if_congr Iff.rfl (sum_congr rfl fun X hX ↦ ?_) rfl)
      (congrArg _ (weightedAction_congr_of_bondsIn (hU h) fun x hx μ ν _ ↦
        Label.plaqCorners_subset_lowerCellCube hz' (right_ne_zero_of_mul hx) μ ν))
    exact congrArg (fun q ↦ D.E j hj X (q.restrict (Label.unionSites_subset_lowerCellCube hz' hX)) z
      - D.E j hj X (PairOn.ofCurrent a hG _ 1) z) h
  | regular j hj z X => exact congrArg (fun q ↦ D.E j hj X q z - _) h
  | second j hj z X => exact congrArg (fun q ↦ D.Ec j hj X q z - _) h
  | coupling j hj z =>
    exact congrArg Neg.neg (congrArg _ (weightedAction_congr_of_bondsIn (hU h)
      fun x hx μ ν hμν ↦ CubeGrid.plaqCorners_subset_of_hat_ne_zero
        (Nat.le_of_dvd (C.pi j hj).side_pos (CubeSystem.cells_side_dvd_pi hj))
        (right_ne_zero_of_mul hx) hμν))
  | rTerm j hj X => exact congrArg (fun q ↦ T.R j hj X q - _) h
  | boundary j hj X =>
    simp only [termAt, hF, hp, hr, hb]
    exact congrArg (fun q ↦ T.B j hj X q _ _ _ _) h
  | relic r hr' =>
    simp only [termAt, hF, hp, hr, hb]
    exact congrArg (fun q ↦ (T.relic r hr').term _ q _ _ _ _) h

end TermAction

end

end CoreLean.WilsonLoop
