module

public import CoreLean.WilsonLoop.Core.ConstructionClassChain
public import CoreLean.WilsonLoop.Core.MembershipThroughGeometry

/-!
# Chains in a construction pair

## Main statements

* `exists_history` extracts the chain readings, in chronological order, from the five kinds.
* `Level.formation` appends the operation itself and proves the comparisons of
  Core `prop:membership-through`(a), also between nonadjacent levels.

## Implementation notes

A stage keeps the actual pair and the least chain order. The condition on the argument of
kind (ii) is strict. Membership in the smaller set alone does not encode this condition.
The label in `IsFormedAt` is a sequence of sets, nested only up to the reading scale.
We use the truncated index for such sequences and identify it with the index of a label.

## References

Core `def:evaluation-pairs`, `prop:membership-operation`, `prop:membership-through`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.OperationPairs

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {A : ConstructionNumbers C G} {P : PairSpaceParams N C G}
  {D : ℕ → Set (Finset (Site C.size))}

/-- The domain, reading scale and sequence at a stage of `def:evaluation-pairs`. -/
structure Place (C : CubeSystem) where
  Ω : ℕ → Finset (Site C.size)
  j : ℕ
  X : Finset (Site C.size)

/-- Nesting in `def:evaluation-pairs` up to the smaller scale. -/
structure Place.Below (a b : Place C) : Prop where
  scale : a.j ≤ b.j
  domain : a.X ⊆ b.X
  label : ∀ i ≤ a.j, a.Ω i ⊆ b.Ω i

/-- The truncated index of `def:evaluation-pairs`, also for a stage with no bundled label. -/
def Place.iota (a : Place C) (x : Site C.size) : ℕ :=
  ((range (a.j + 1)).filter fun i ↦ x ∈ a.Ω i).sup id

variable {a b c : Place C}

theorem Place.Below.trans (h : a.Below b) (g : b.Below c) : a.Below c :=
  ⟨h.scale.trans g.scale, h.domain.trans g.domain,
    fun i hi ↦ (h.label i hi).trans (g.label i (hi.trans h.scale))⟩

/-- Core `prop:membership-operation`, monotonicity along any number of formations. -/
theorem Place.Below.iota_le (h : a.Below b) (x : Site C.size) : a.iota x ≤ b.iota x := by
  apply sup_mono
  intro i hi
  obtain ⟨hi, hx⟩ := mem_filter.1 hi
  have hij := Nat.lt_succ_iff.mp (mem_range.1 hi)
  exact mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (hij.trans h.scale)), h.label i hij hx⟩

/-- Agreement with the index of a sequence of domains in `prop:membership-through`. -/
theorem Place.iota_eq {e R : ℕ} {he : e ≤ C.mT} [NeZero R]
    (S : DomainSeq C.toScales e he R) (h : S.Ω = a.Ω) (x : Site C.size) :
    a.iota x = min a.j (S.toDomSeq.sc x) := by
  have hm (i : ℕ) : x ∈ a.Ω i ↔ i ≤ S.toDomSeq.sc x := by
    rw [← h, ← DomainSeq.mem_toDomSeq_Ω, Blocks.DomSeq.mem_iff]
  unfold iota
  apply le_antisymm
  · refine Finset.sup_le fun i hi ↦ ?_
    obtain ⟨hi, hx⟩ := mem_filter.1 hi
    exact le_min (Nat.lt_succ_iff.mp (mem_range.1 hi)) ((hm i).mp hx)
  · exact le_sup (f := id) (mem_filter.2
      ⟨mem_range.2 (Nat.lt_succ_of_le (min_le_left _ _)), (hm _).mpr (min_le_right _ _)⟩)

/-- A stage in the concrete sets of `def:evaluation-pairs`, before forgetting its formation. -/
structure Stage (P : PairSpaceParams N C G) (D : ℕ → Set (Finset (Site C.size)))
    (A : ConstructionNumbers C G) where
  place : Place C
  o : ℕ∞
  kind : ConstructionKind
  q : PairOn N place.X
  U : SupportField G place.X
  B : Form1 N C.size
  formed : IsConstructionPair P D A.radii A.classes o kind place.Ω place.j place.X q U B

/-- The root before any simultaneous transformation, Core `def:evaluation-pairs`(i). -/
def Stage.IsStart (p : Stage P D A) : Prop :=
  p.o = ⊤ ∧ p.kind = .minimiser ∧ p.B = 0 ∧
    ((p.q = PairOn.trivial ∧ p.U = 1) ∨ (p.q, p.U) ∈ A.minimisers p.place.Ω p.place.j p.place.X)

/-- One operation, including the site set on which its result is read. The argument
is in the smaller set and has no earlier chain of this order (`def:evaluation-pairs`(ii)). -/
structure Level (P : PairSpaceParams N C G) (D : ℕ → Set (Finset (Site C.size)))
    (A : ConstructionNumbers C G) where
  arg : Stage P D A
  scaled : HasScaledConditions P arg.place.Ω A.radii arg.kind arg.place.j arg.q arg.U arg.B
  fresh : (arg.place.j : ℕ∞) < arg.o
  term : Label C arg.place.j
  op : ConstructionChain A term
  new_eq : (op.small.chainNewSeq op.hL).Ω = arg.place.Ω
  pair_eq : (C.pi arg.place.j term.ord_le).unionSites op.regions.pair = arg.place.X
  out : Place C
  nested : out.Below arg.place
  dom : out.X ∈ D out.j

variable {p r : Stage P D A} {s t : Level P D A}

/-- Core `prop:membership-through`(a) and the strict order comparison. -/
def Level.Before (s t : Level P D A) : Prop :=
  t.arg.place.j < s.arg.place.j ∧ t.arg.place.Below s.out

/-- The index of the new sequence is the index of the argument (`prop:membership-operation`). -/
theorem Level.iota_eq (s : Level P D A) (x : Site C.size) :
    s.arg.place.iota x = (s.op.small.chainNewSeq s.op.hL).toDomSeq.sc x := by
  rw [Place.iota_eq _ s.new_eq, min_eq_right]
  exact (s.op.small.chainNewSeq s.op.hL).le_of_mem_of_eq_empty
    ((DomainSeq.mem_toDomSeq_Ω _).1 (Blocks.DomSeq.mem_sc _ x))
    Label.AreSmallOld.chainNewSeq_Ω_succ

/-- The comparison in (a) at every site, including sites of the last operation. -/
theorem Level.Before.layer (h : s.Before t) (x : Site C.size) :
    (t.op.small.chainNewSeq t.op.hL).toDomSeq.sc x ≤ s.out.iota x :=
  (t.iota_eq x).symm.trans_le (h.2.iota_le x)


local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The alternatives inside `ConstructionNumbers.chains`, keeping the witness operation
fixed. The frame and plain readings can use different domains (`def:evaluation-pairs`(ii)). -/
def Stage.Reads (p : Stage P D A) {ℓ : Label C p.place.j} (d : ConstructionChain A ℓ)
    {X : Finset (Site C.size)} (q : PairOn N X) (U : SupportField G X) : Prop :=
  (∃ (f : d.Fields) (W₂ W₁ : Config N C.size) (k₁ : Site C.size → GLN),
    f.IsOver p.q p.U p.B W₂ W₁ k₁ ∧ (q, U) ∈ f.readings W₂ W₁ k₁ X) ∨
  ∃ z : d.Plain p.q p.U p.B, X ⊆ d.readSites ∧ Disjoint X (ℓ.treatedRegion d.components) ∧
    (q, U) ∈ currentOrbit (C := C) A.boundary.hG X z.W₁ (SupportField.restrict X z.Z.base)

/-- Every reading of kind (ii) is inside the argument domain, including the two
earlier frames and both grids in `def:chain-pair`. -/
theorem Stage.Reads.subset {ℓ : Label C p.place.j} {d : ConstructionChain A ℓ}
    {X : Finset (Site C.size)} {q : PairOn N X} {U : SupportField G X}
    (h : p.Reads d q U)
    (he : (C.pi p.place.j ℓ.ord_le).unionSites d.regions.pair = p.place.X) :
    X ⊆ p.place.X := by
  have h₁ : d.readSites ⊆ d.regions.first := by
    rcases d.grid with hg | ⟨hg, -⟩
    · exact hg.ge
    · rw [hg]
      exact ℓ.unionSites_subset_fineEnlarge _
  have h₃ := ((C.pi _ ℓ.ord_le).subset_enlargeSites 1 _).trans d.domains.third
  have h₂ := d.domains.subset₂₃.trans h₃
  have hr := h₁.trans (d.domains.subset₁₂.trans h₂)
  rw [← he]
  rcases h with ⟨_, _, _, _, -, h⟩ | ⟨_, hx, -⟩
  · rcases h with ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩
    · exact hx.trans h₃
    · exact hx.trans (inter_subset_left.trans h₂)
    · exact hx.trans hr
    · exact hx.trans hr
  · exact hx.trans hr

/-- A record of the particular formation giving the terminal stage. Only a chain adds
a level. Steps and simultaneous transforms keep the entire prefix (`def:evaluation-pairs`). -/
inductive History (r : Stage P D A) : List (Level P D A) → Stage P D A → Prop
  | start (h : r.IsStart) : History r [] r
  | chain {l} (s : Level P D A) (prev : History r l s.arg)
      {Y : Finset (Site C.size)} {q : PairOn N Y} {U : SupportField G Y}
      (read : s.arg.Reads s.op q U) (hx : s.out.X ⊆ Y)
      (hf : IsFormedAt P D A.radii s.arg.place.Ω s.out.Ω s.arg.place.j s.out.j
        (q.restrict hx) (SupportField.restrict s.out.X (U.extend 1))) :
      History r (l ++ [s]) ⟨s.out, s.arg.place.j, .chain, q.restrict hx,
        SupportField.restrict s.out.X (U.extend 1), 0, .chain s.arg.formed s.scaled s.fresh
          ⟨s.term, s.op, s.new_eq, s.pair_eq, read⟩ hx hf⟩
  | step {l p} (prev : History r l p) {a : Place C} {i : ℕ} {κ : ConstructionKind}
      {q : PairOn N a.X} {B : Form1 N C.size} (F : Form1 N C.size) (ψ : Form0 N C.size)
      (hx : a.X ⊆ p.place.X)
      (hs : (p.q.restrict hx).IsStep P A.radii A.classes p.kind i
        (SupportField.restrict a.X (p.U.extend 1)) F ψ p.place.j κ q)
      (hf : IsStage P D A.radii κ p.place.Ω a.Ω i a.j F p.B B q
        (SupportField.restrict a.X (p.U.extend 1))) :
      History r l ⟨a, p.o, κ, q, SupportField.restrict a.X (p.U.extend 1), B,
        .step F ψ p.formed hx hs hf⟩
  | gauge {l p} (prev : History r l p) (u : Site C.size → G.carrier) :
      History r l ⟨p.place, p.o, p.kind, p.q.gauge (fun x ↦ (u x : GLN)), p.U.gauge u,
        AdF1 (fun x ↦ (u x : GLN)) p.B, .gauge p.formed u⟩

/-- **The formation of a pair**, Core `prop:membership-operation`. Induction on the
construction, without a restriction on the least order or on the final kind. -/
theorem exists_history (p : Stage P D A) : ∃ r l, History r l p := by
  rcases p with ⟨⟨Ω, j, X⟩, o, κ, q, U, B, h⟩
  change IsConstructionPair P D A.radii A.classes o κ Ω j X q U B at h
  induction h with
  | trivial => exact ⟨_, [], .start ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩⟩
  | minimiser _ _ hm => exact ⟨_, [], .start ⟨rfl, rfl, rfl, .inr hm⟩⟩
  | gauge _ u ih =>
    obtain ⟨r, l, hl⟩ := ih
    exact ⟨r, l, .gauge hl u⟩
  | @step o κ' κ Ω' Ω g i j X' X q' U' B' B q F ψ _ hx hs hf ih =>
    obtain ⟨r, l, hl⟩ := ih
    exact ⟨r, l, .step (a := ⟨Ω, j, X⟩) hl F ψ hx hs hf⟩
  | @chain o κ Ω' Ω n j Y Z X q₀ U₀ B q U h hs ho hc hx hf ih =>
    obtain ⟨r, l, hl⟩ := ih
    obtain ⟨ℓ, d, hn, he, hr⟩ := hc
    let p : Stage P D A := ⟨⟨Ω', n, Y⟩, o, κ, q₀, U₀, B, h⟩
    have hd : p.Reads d q U := hr
    let s : Level P D A :=
      { arg := p
        scaled := hs
        fresh := ho
        term := ℓ
        op := d
        new_eq := hn
        pair_eq := he
        out := ⟨Ω, j, X⟩
        nested := ⟨hf.le, hx.trans (hd.subset he), hf.label⟩
        dom := hf.dom }
    exact ⟨r, _, .chain s hl hd hx hf⟩


variable {l : List (Level P D A)}

/-- Comparisons with the root and all earlier levels, Core `prop:membership-through`(a). -/
structure Nested (r : Stage P D A) (l : List (Level P D A)) : Prop where
  root : r.IsStart
  below : ∀ s ∈ l, s.arg.place.Below r.place
  ordered : l.Pairwise Level.Before

/-- The additional comparisons with a pair between operations. The least previous
order may equal the scale until an operation is requested (`def:evaluation-pairs`(ii)). -/
structure Prefix (r : Stage P D A) (l : List (Level P D A)) (p : Stage P D A) : Prop
    extends Nested r l where
  terminal : p.place.Below r.place
  earlier : ∀ s ∈ l, p.o ≤ (s.arg.place.j : ℕ∞) ∧ p.place.Below s.out

/-- Append the last operation at `X'` in Core `prop:membership-operation`. -/
theorem Prefix.append (h : Prefix r l t.arg) : Nested r (l ++ [t]) where
  root := h.root
  below := List.forall_mem_append.2 ⟨h.below, by simpa using h.terminal⟩
  ordered := by
    refine List.pairwise_append.2 ⟨h.ordered, by simp, ?_⟩
    intro s hs u hu
    have he := List.mem_singleton.mp hu
    subst u
    obtain ⟨ho, hd⟩ := h.earlier s hs
    exact ⟨by exact_mod_cast t.fresh.trans_le ho, hd⟩

/-- Core `prop:membership-operation`, nesting along the entire construction. -/
theorem History.prefix (h : History r l p) : Prefix r l p := by
  have refl (a : Place C) : a.Below a := ⟨le_rfl, Subset.rfl, fun _ _ ↦ Subset.rfl⟩
  induction h with
  | start h =>
    exact ⟨⟨h, by simp, by simp⟩, refl _, by simp⟩
  | gauge _ _ ih => exact ⟨ih.toNested, ih.terminal, ih.earlier⟩
  | step _ _ _ hx hs hf ih =>
    have hd : Place.Below _ _ := ⟨hf.le.trans hs.le, hx, hf.label⟩
    exact ⟨ih.toNested, hd.trans ih.terminal, fun s hs ↦
      ⟨(ih.earlier s hs).1, hd.trans (ih.earlier s hs).2⟩⟩
  | chain s _ _ _ _ ih =>
    refine ⟨ih.append, s.nested.trans ih.terminal, ?_⟩
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨ho, hd⟩ := ih.earlier u hu
      exact ⟨s.fresh.le.trans ho, s.nested.trans hd⟩
    · obtain rfl := List.mem_singleton.mp hu
      exact ⟨le_rfl, refl _⟩

/-- **The chains of the formation and the operation**, Core `prop:membership-operation`.
The operation at `t.arg` occupies position `l.length` in zero-based numbering. -/
theorem Level.formation (t : Level P D A) :
    ∃ r l, History r l t.arg ∧ Nested r (l ++ [t]) := by
  obtain ⟨r, l, h⟩ := exists_history t.arg
  exact ⟨r, l, h, h.prefix.append⟩


/-- Putting the operation at the end of the list. Domain and label comparisons
with the new sequence follow from `def:chain-pair` and `lem:chain-sequences`(i). -/
def Level.ofOperation (p : Stage P D A)
    (hs : HasScaledConditions P p.place.Ω A.radii p.kind p.place.j p.q p.U p.B)
    (ho : (p.place.j : ℕ∞) < p.o) {ℓ : Label C p.place.j} (d : ConstructionChain A ℓ)
    (hn : (d.small.chainNewSeq d.hL).Ω = p.place.Ω)
    (he : (C.pi p.place.j ℓ.ord_le).unionSites d.regions.pair = p.place.X)
    (a : Place C) (hj : a.j ≤ p.place.j) (hx : a.X ⊆ d.regions.first)
    (hΩ : ∀ i ≤ a.j, a.Ω i ⊆ ℓ.Ω i) (ha : a.X ∈ D a.j) : Level P D A where
  arg := p
  scaled := hs
  fresh := ho
  term := ℓ
  op := d
  new_eq := hn
  pair_eq := he
  out := a
  nested := by
    refine ⟨hj, ?_, fun i hi ↦ ?_⟩
    · rw [← he]
      exact hx.trans (d.domains.subset₁₂.trans (d.domains.subset₂₃.trans
        (((C.pi _ ℓ.ord_le).subset_enlargeSites 1 _).trans d.domains.third)))
    · rw [← hn]
      exact (hΩ i hi).trans ((d.small.Ω_subset_chainOldΩ i).trans
        (Label.chainOldΩ_subset_chainNewΩ i))
  dom := ha

/-- A reading in the first domain with a label under the old term gives exactly the
geometry of one level of `prop:membership-through`. -/
def Level.toThroughLevel (s : Level P D A) {m : ℕ} (ℓ : Label C m) (he : ℓ.Ω = s.out.Ω)
    (hx : s.out.X ⊆ s.op.regions.first) (hc : ∀ i, s.out.X ∩ s.out.Ω i ⊆ s.term.Ω i) :
    ThroughFormation.Level A.boundary s.arg.place.j s.op.P.toOperationParams where
  term := s.term
  components := s.op.components
  smallOld := s.op.small
  Y₁ := s.op.regions.first
  Y₂ := (C.pi _ s.term.ord_le).unionSites s.op.regions.second
  Y₃ := (C.pi _ s.term.ord_le).unionSites s.op.regions.third
  Y := s.arg.place.X
  collars := by
    rw [← s.pair_eq, ← s.op.boundary_eq]
    exact s.op.domains.toHasChainCollars
  j := s.out.j
  scale_le := s.nested.scale
  X := s.out.X
  subset := hx
  order := m
  label := ℓ
  contained := by rw [he]; exact hc

end CoreLean.WilsonLoop.OperationPairs
