module

public import CoreLean.WilsonLoop.Core.OperationPairsGauges
public import CoreLean.WilsonLoop.Core.LabelTermSets

/-!
# The reading of an old action term — domains and labels

## Main statements

* `TermAction.readingScale_mem` includes the marked scale of a relic.
* `ConstructionChain.termSites_subset_readSites` places the set in the retained domain.
* `Reading.atTerm` supplies the full old label to the gauge tests.

## Implementation notes

`TermAction.termSites` already selects the domain, the enlargement by the width or
the boundary or relic support. On the finer grid the set is read in the retained
cubes before passing to the first domain. The reading scale truncates the layer
index, while the sequence for the support comparison remains the full sequence.

## References

Core `prop:membership-operation`, `def:other-terms`, `def:term-pieces`,
`def:chain-pair` and `def:evaluation-pairs`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {n N : ℕ} {Q : Type*} {ℓ : Label C n}

/-- Scale at which a pair is read, Core `def:other-terms`(iii). The index used
for summing the action (`TermIndex.scale`) assigns all relics to zero. -/
def TermIndex.readingScale (i : TermIndex C) : ℕ :=
  match i with
  | .relic r _ => r.1
  | _ => i.scale

/-- Every term in the action, including each marked region, has a positive
reading scale at most the order (`prop:membership-operation`). -/
theorem TermAction.readingScale_mem {T : TermAction N C Q} {i : TermIndex C}
    (hi : i ∈ T.terms ℓ) : i.readingScale ∈ Set.Icc 1 n := by
  classical
  rcases mem_union.1 hi with hi | hi
  · obtain ⟨j, -, hj⟩ := mem_biUnion.1 hi
    have he := T.scale_of_mem_scaleTerms ℓ hj
    have h : i.readingScale = i.scale := by
      cases i <;> try rfl
      exact (Nat.zero_ne_add_one _ he).elim
    rw [h, he]
    exact ⟨Nat.succ_pos _, j.isLt⟩
  · obtain ⟨r, -, rfl⟩ := mem_image.1 hi
    exact ℓ.relic_scale _ r.2

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {A : ConstructionNumbers C G} {P : PairSpaceParams N C G}
  {D : ℕ → Set (Finset (Site C.size))}

/-- On either grid of `def:chain-pair`, the retained cubes are in the first
domain. The fine collar enlarges that domain only. -/
theorem ConstructionChain.readSites_subset_first (d : ConstructionChain A ℓ) :
    d.readSites ⊆ d.regions.first := by
  rcases d.grid with h | ⟨h, -⟩
  · exact h.ge
  · rw [h]
    exact ℓ.unionSites_subset_fineEnlarge _

/-- The set of the term is read on the retained cubes whenever they contain
its reading set (`def:term-pieces`). This includes the ordinary grid. -/
theorem ConstructionChain.termSites_subset_readSites (d : ConstructionChain A ℓ)
    {T : TermAction N C Q} {K : Finset (C.pi n ℓ.ord_le).Idx} {i : TermIndex C}
    (h : T.readingSet ℓ K i ⊆ d.reading) :
    T.termSites ℓ i ⊆ d.readSites :=
  (TermAction.termSites_subset_readingSet i).trans (CubeGrid.unionSites_mono h)

/-- At a piece of an operation, `D_*` contains the reading set by construction
(Core `def:term-pieces`), even when some components have been added. -/
theorem ConstructionChain.termSites_subset_piece (d : ConstructionChain A ℓ)
    (T : TermAction N C Q) (K : Finset (C.pi n ℓ.ord_le).Idx) (i : TermIndex C)
    (h : d.reading = Cubes.pieceBase (fun X : d.components ↦ X.1) (T.readingSet ℓ K i)) :
    T.termSites ℓ i ⊆ d.readSites :=
  d.termSites_subset_readSites (K := K) (by rw [h]; exact Cubes.subset_pieceBase)

namespace OperationPairs

variable {s : Level P D A}

/-- For a label of order equal to the reading scale, the comparisons up to
that scale cover the full sequence (`prop:membership-through`(a)). At order
zero the comparison of supports is exactly the test on the read sites. -/
def Reading.ofScale (L : Label C s.out.j) (he : L.Ω = s.out.Ω)
    (hold : ∀ i ≤ s.out.j, s.out.Ω i ⊆ s.term.Ω i)
    (hz : s.out.j = 0 → s.out.X ⊆ s.term.support)
    (hx : s.out.X ⊆ s.op.readSites) : Reading s where
  order := s.out.j
  label := L
  scale := le_rfl
  eq := he
  contained := fun i ↦ by
    rcases le_or_gt i s.out.j with h | h
    · rw [he]
      exact hold i h
    · rw [L.Ω_of_lt i h]
      exact empty_subset _
  zero := hz
  first := hx.trans s.op.readSites_subset_first

/-- The support comparison at a reading of any order, including zero
(Core `prop:membership-operation`, the verification of (E2)). -/
theorem Reading.support_subset (v : Reading s) :
    s.out.X ∩ v.label.support ⊆ s.term.support := by
  rcases Nat.eq_zero_or_pos v.order with h | h
  · exact inter_subset_left.trans (v.zero h)
  rw [v.label.support_of_one_le h, s.term.support_of_one_le (s.op.positive.trans s.op.lower.le)]
  exact inter_subset_right.trans
    (CubeGrid.unionSites_mono (Cubes.enlarge_mono (CubeGrid.inner_mono (v.contained 1))))

variable (s) (T : TermAction N C Q) (i : TermIndex C)
  (hi : i ∈ T.terms s.term) (hx : T.termSites s.term i ⊆ s.op.readSites)
  (hd : T.termSites s.term i ∈ D i.readingScale)

/-- Re-use the argument and operation at the actual set of a term in the
effective action of the old label (`prop:membership-operation`). -/
def Level.atTerm : Level P D A :=
  Level.ofOperation s.arg s.scaled s.fresh s.op s.new_eq s.pair_eq
    ⟨s.term.Ω, i.readingScale, T.termSites s.term i⟩ (TermAction.readingScale_mem hi).2
    (hx.trans s.op.readSites_subset_first) (fun _ _ ↦ Subset.rfl) hd

/-- **The reading of an effective action term**, Core `prop:membership-operation`.
Its label is that of the term before treatment, including at indices above the
reading scale. The positive scale rules out an order-zero reading label here. -/
def Reading.atTerm : Reading (s.atTerm T i hi hx hd) where
  order := s.arg.place.j
  label := s.term
  scale := (TermAction.readingScale_mem hi).2
  eq := rfl
  contained := fun _ ↦ Subset.rfl
  zero := fun h ↦ False.elim (Nat.ne_of_gt (s.op.positive.trans s.op.lower.le) h)
  first := hx.trans s.op.readSites_subset_first

/-- The set of each piece lies in both the retained domain and the first
domain, and the part read in the support lies in the support before treatment. -/
theorem reading_at_piece (K : Finset (C.pi s.arg.place.j s.term.ord_le).Idx)
    (h : s.op.reading = Cubes.pieceBase (fun X : s.op.components ↦ X.1)
      (T.readingSet s.term K i)) :
    T.termSites s.term i ⊆ s.op.readSites ∧
      ∃ v : Reading (s.atTerm T i hi (s.op.termSites_subset_piece T K i h) hd),
        T.termSites s.term i ⊆ s.op.regions.first ∧
          T.termSites s.term i ∩ v.label.support ⊆ s.term.support := by
  have hr := s.op.termSites_subset_piece T K i h
  exact ⟨hr, Reading.atTerm s T i hi hr hd, hr.trans s.op.readSites_subset_first,
    (Reading.atTerm s T i hi hr hd).support_subset⟩

end OperationPairs

end CoreLean.WilsonLoop
