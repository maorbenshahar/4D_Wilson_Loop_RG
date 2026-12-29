module

public import CoreLean.WilsonLoop.Core.OperationPairsBackground
public import CoreLean.WilsonLoop.Core.ConstructionFamilies
public import CoreLean.WilsonLoop.Core.MembershipThroughSum
public import CoreLean.WilsonLoop.Core.PairCurrentAnalytic

/-!
# Reading the third pair of an operation

## Main statements

* `Defined.membership` turns the explicit conditions into kind (ii) in the two sets.
* `membership_operation` specialises the named input `MembershipThrough` to the last level.
* `membership_operation_family` carries the conclusion along a construction family.

## Implementation notes

The input from the induction is the clause on the three configurations and the
explicit bounds on every later domain. The analytic input on the configurations
is separate. The second entries are obtained by applying the current to the
configurations, including to the chosen representative at the third reading.

## References

Core `prop:membership-operation`, `prop:membership-through`, `def:evaluation-pairs`(ii),
`prop:third-pair`, `def:chain-entries`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.OperationPairs

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {A : ConstructionNumbers C G} {P : PairSpaceParams N C G}
  {D : ℕ → Set (Finset (Site C.size))}

open SupportField
open scoped Matrix.Norms.L2Operator

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {r : Stage P D A} {s t : Level P D A} {l : List (Level P D A)}
  {f CQ Cr θc : ℝ}

/-- The three configurations in order of evaluation and the representative and gauge
field for the last reading, Core `def:chain-entries`, `prop:third-pair`. -/
structure Values (C : CubeSystem) (G : GaugeGroup N) where
  config : Fin 3 → Config N C.size
  W : Config N C.size
  U : GField G C.size

/-- The actual three links at the argument, with the frame on a far reading
and the glued representative on a near reading (`def:evaluation-pairs`(ii)).
The fields include the witnesses of definedness of the links. -/
def Defined (s : Level P D A) (v : Values C G) : Prop :=
  ∃ (F : s.op.Fields) (W₂ W₁ : Config N C.size) (k₁ : Site C.size → GLN),
    F.IsOver s.arg.q s.arg.U s.arg.B W₂ W₁ k₁ ∧
    v.config = ![F.c₃, F.c₂, F.c₁] ∧
    ((Disjoint s.out.X s.op.nearSites ∧ v.W = W₁ ∧ v.U = F.centre.chain.base) ∨
      (s.Second ∧ ∃ Z : ThirdPairData N C.toScales,
        F.IsThird W₁ k₁ Z ∧ v.U.toConfig = Z.gaugeField ∧ v.W = Z.config))

/-- The restriction of the third reading with its second entry (`prop:third-pair`). -/
def Level.pair (s : Level P D A) (v : Values C G) : PairOn N s.out.X :=
  PairOn.ofCurrent (C.spacing 0) A.boundary.hG s.out.X v.W

variable {v : Values C G}

/-- Near and far readings both belong to the concrete chain class. On the finer grid
the reading lies in `D_*`, as required at the end of `def:evaluation-pairs`(ii). -/
theorem Defined.reads (h : Defined s v) (hx : s.out.X ⊆ s.op.readSites) :
    s.arg.Reads s.op (s.pair v) (restrict s.out.X v.U) := by
  obtain ⟨F, W₂, W₁, k₁, hf, -, hw⟩ := h
  refine Or.inl ⟨F, W₂, W₁, k₁, hf, Or.inr (Or.inr ?_)⟩
  rcases hw with ⟨hd, he, hu⟩ | ⟨hn, Z, hz, hu, he⟩
  · left
    refine ⟨hx, hd, ?_⟩
    rw [Level.pair, he, hu]
    exact mem_currentOrbit _ _ _
  · right
    refine ⟨hx, hn, Z, v.U, hz, hu, ?_⟩
    rw [Level.pair, he]
    exact mem_currentOrbit _ _ _

/-- The explicit conditions at a later level, with both cases of the radius
encoded by `chainBounds` as in `ThroughFormation.Geometry.MembershipMoves.explicit`. -/
def Explicit (n : ℕ) (s : Level P D A) (v : Values C G) : Prop :=
  HasExplicitConditions P s.out.Ω (A.radii.chainBounds P.β n s.out.j) s.out.j
    (s.pair v) (restrict s.out.X v.U)

/-- Kind (ii) with its actual gauge field, the zero move, and the two set memberships
in `prop:membership-operation`. -/
structure Member (s : Level P D A) (v : Values C G) : Prop where
  chain : IsConstructionPair P D A.radii A.classes s.arg.place.j .chain s.out.Ω s.out.j
    s.out.X (s.pair v) (restrict s.out.X v.U) 0
  lower : s.out.j < s.arg.place.j →
    s.pair v ∈ scaledConstructionPairs P D A.radii A.classes s.out.Ω s.out.j s.out.X
  equal : s.out.j = s.arg.place.j →
    s.pair v ∈ constructionPairs P D A.radii A.classes s.out.Ω s.arg.place.j s.out.X

/-- **The final reading is of kind (ii)**. No base-current test is added at a chain.
The argument retains its original least order, so `fresh` is precisely the strict
test of `IsConstructionPair.chain`. -/
theorem Defined.membership (h : Defined s v) (hx : s.out.X ⊆ s.op.readSites)
    (he : Explicit s.arg.place.j s v) : Member s v := by
  have hh := h.reads hx
  have hc : (s.pair v, restrict s.out.X v.U) ∈ A.classes.chain s.arg.place.Ω s.arg.place.j
      s.arg.place.X s.arg.q s.arg.U s.arg.B s.out.X :=
    ⟨s.term, s.op, s.new_eq, s.pair_eq, hh⟩
  unfold Explicit EvaluationRadii.chainBounds at he
  have hplus : HasExplicitConditions P s.out.Ω (A.radii.plusBounds P.β s.out.j)
      s.out.j (s.pair v) (restrict s.out.X v.U) := by
    split at he
    · exact he.plusBounds_of_scaledBounds
    · exact he
  have hf : IsFormedAt P D A.radii s.arg.place.Ω s.out.Ω s.arg.place.j s.out.j
      (s.pair v) (restrict s.out.X v.U) := ⟨s.nested.scale, s.nested.label, s.dom, hplus⟩
  have hp := IsConstructionPair.chain s.arg.formed s.scaled s.fresh hc
    (Subset.rfl : s.out.X ⊆ s.out.X) (by rwa [PairOn.restrict_self, SupportField.restrict_extend])
  rw [PairOn.restrict_self, SupportField.restrict_extend] at hp
  refine ⟨hp, fun hj ↦ ?_, fun hj ↦ ?_⟩
  · rw [ite_eq_left hj] at he
    exact ⟨_, _, _, _, hp, he, fun hk ↦ by simp [ConstructionKind.ReadsBaseCurrent] at hk⟩
  · rw [← hj]
    exact ⟨_, _, _, _, hp⟩

/-- Named input from `prop:membership-through`, the last clause of its conclusion.
The operations and their values are fixed. At each level obtain definedness, and
the explicit conditions for its third reading at **all** subsequent levels, including
itself. There is no set membership or holomorphy in this input. -/
def MembershipThrough (z : Root r) (l : List (Level P D A)) (t : Level P D A)
    (b : Terms (l ++ [t])) (CQ Cr : ℝ) (w : Level P D A → Values C G) : Prop :=
  Inputs z l t b CQ Cr →
  ∀ i : Fin (l.length + 1), Defined (levelAt l t i) (w (levelAt l t i)) ∧
    ∀ j : Fin (l.length + 1), i ≤ j →
      Explicit (levelAt l t i).arg.place.j (levelAt l t j) (w (levelAt l t i))

/-- The explicit part of the named input follows directly from the local conclusion
of `prop:membership-moves` in the existing induction, for the same representative.
This uses the geometry built from this history, with no choice of new domains. -/
theorem Inputs.explicit_of_moves {z : Root r} {b : Terms (l ++ [t])}
    (h : Inputs z l t b CQ Cr) (T : ThroughFormation) {i j : Fin (l.length + 1)}
    (hij : i ≤ j) {ν K E : ℝ} {source nearSource excess : Site C.size → ℝ}
    (hm : (h.geometry T).MembershipMoves i P A.radii ν K E
      (PairOn.ofCurrent (C.spacing 0) A.boundary.hG ((h.geometry T).level i).Y₁ v.W)
      v.U source nearSource excess) :
    Explicit (levelAt l t i).arg.place.j (levelAt l t j) v := by
  have he := hm.explicit j hij
  rw [PairOn.restrict_ofCurrent] at he
  unfold Explicit
  rw [← (b.reading _ (levelAt_mem j)).eq]
  exact he

/-- The output of the structural induction can always be equipped with its
minimiser root, including when there are no previous chains. The remaining
inputs in `Setting` concern the term readings, constants and analytic results. -/
theorem Level.exists_root_history [ConnectedSpace G.carrier] (t : Level P D A) :
    ∃ r l, History r l t.arg ∧ Nonempty (Root r) ∧ Nested r (l ++ [t]) := by
  obtain ⟨r, l, h, hn⟩ := t.formation
  exact ⟨r, l, h, hn.root.root, hn⟩

/-- The formation and the named inputs at a given operation. The four numerical
and geometric conclusions of the root and background proofs are derived below. -/
structure Setting (t : Level P D A) (v : Values C G) where
  root : Stage P D A
  levels : List (Level P D A)
  history : History root levels t.arg
  z : Root root
  terms : Terms (levels ++ [t])
  f : ℝ
  CQ : ℝ
  Cr : ℝ
  θc : ℝ
  params : Parameters A f CQ Cr
  room : BackgroundRoom P A θc
  positive : 0 < A.Kb
  small : CascadeSmall A
  gauges : ∀ s (hs : s ∈ levels ++ [t]), LayerGaugeCondition z (terms.reading s hs)
  read : t.out.X ⊆ t.op.readSites
  values : Level P D A → Values C G
  last : values t = v
  through : MembershipThrough z levels t terms CQ Cr values

/-- **Core `prop:membership-operation` at a pair**, from the configuration clause
of `prop:membership-through`. -/
theorem membership_operation (H : Setting t v) : Defined t v ∧ Member t v := by
  have hi := H.history.inputs H.z H.terms H.params H.room H.positive H.small H.gauges
  obtain ⟨hd, he⟩ := H.through hi (Fin.last _)
  have he' := he (Fin.last _) le_rfl
  simp only [Fin.val_last, levelAt_last, H.last] at hd he'
  exact ⟨hd, hd.membership H.read he'⟩


variable {ι : Type*} {F : FormationDomain ι}

/-- A fixed operation applied along a family of arguments in the smaller set
(`def:evaluation-pairs`). The parameter domain may include the three polydiscs. -/
structure Family (P : PairSpaceParams N C G) (D : ℕ → Set (Finset (Site C.size)))
    (A : ConstructionNumbers C G) (F : FormationDomain ι) where
  input : Place C
  o : ℕ∞
  kind : ConstructionKind
  roots : A.classes.RealRoots
  q : (ι → ℂ) → PairOn N input.X
  U : SupportField G input.X
  B : (ι → ℂ) → Form1 N C.size
  centre : PairOn N input.X
  family : IsConstructionFamily P D A.radii roots F o kind input.Ω input.j input.X q U B centre
  scaled : ∀ x ∈ F, HasScaledConditions P input.Ω A.radii kind input.j (q x) U (B x)
  fresh : (input.j : ℕ∞) < o
  term : Label C input.j
  op : ConstructionChain A term
  new_eq : (op.small.chainNewSeq op.hL).Ω = input.Ω
  pair_eq : (C.pi input.j term.ord_le).unionSites op.regions.pair = input.X
  out : Place C
  le : out.j ≤ input.j
  first : out.X ⊆ op.regions.first
  old : ∀ i ≤ out.j, out.Ω i ⊆ term.Ω i
  dom : out.X ∈ D out.j

/-- Evaluate at a parameter, retaining the formation and the least order for (ii). -/
def Family.level (a : Family P D A F) (x : ι → ℂ) (hx : x ∈ F) : Level P D A :=
  Level.ofOperation ⟨a.input, a.o, a.kind, a.q x, a.U, a.B x, a.family.isConstructionPair hx⟩
    (a.scaled x hx) a.fresh a.op a.new_eq a.pair_eq a.out a.le a.first a.old a.dom

variable [Fintype ι]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The configuration clauses of `prop:first-configuration`, `prop:second-configuration`,
`prop:third-configuration` and `prop:third-pair` along the given evaluation. This named
input concerns the configurations only, with the continuation used to take currents. -/
def Family.ConfigurationHolomorphy (a : Family P D A F) (w : (ι → ℂ) → Values C G) : Prop :=
  PairOn.IsFormationFamily G F a.q → IsForm1Family G F a.B →
  (∀ x (hx : x ∈ F), Defined (a.level x hx) (w x)) →
  (∀ i μ y, AnalyticOnNhd ℂ (fun x ↦ ((w x).config i μ y : Mat)) F) ∧
  ∀ μ y, AnalyticOnNhd ℂ (fun x ↦ ((w x).W μ y : Mat)) F

/-- **The operation along a family**, Core `prop:membership-operation`. Analyticity
in the ambient space of pairs includes both the configuration and its current.
The three pairs can be restricted to their respective domains in `def:chain-entries`. -/
theorem membership_operation_family (a : Family P D A F) (w : (ι → ℂ) → Values C G)
    (H : ∀ x (hx : x ∈ F), Setting (a.level x hx) (w x))
    (ha : a.ConfigurationHolomorphy w) :
    (∀ x (hx : x ∈ F), Defined (a.level x hx) (w x) ∧ Member (a.level x hx) (w x)) ∧
    (∀ i X, AnalyticOnNhd ℂ (fun x ↦
      (PairOn.ofCurrent (C.spacing 0) A.boundary.hG X ((w x).config i)).toAmbient) F) ∧
    AnalyticOnNhd ℂ (fun x ↦
      (PairOn.ofCurrent (C.spacing 0) A.boundary.hG a.out.X (w x).W).toAmbient) F := by
  have hm := fun x hx ↦ membership_operation (H x hx)
  obtain ⟨hc, hw⟩ := ha a.family.isFormationFamily a.family.isForm1Family
    (fun x hx ↦ (hm x hx).1)
  exact ⟨hm, fun i X x hx ↦ PairOn.analyticAt_toAmbient_ofCurrent _ _ _
    (fun μ y ↦ hc i μ y x hx), fun x hx ↦ PairOn.analyticAt_toAmbient_ofCurrent _ _ _
      (fun μ y ↦ hw μ y x hx)⟩

/-- At an admissible domain a concrete plain reading at the trivial pair can
already have least order equal to the reading scale. Thus the `fresh` test for a
**specified formation** in `prop:membership-operation` cannot be erased merely
because the argument satisfies the smaller bounds. See
`ConstructionNumbers.exists_trivial_mem_chains` for the full-torus instance. -/
theorem same_order_trivial {n : ℕ} {Ω : ℕ → Finset (Site C.size)}
    {Y X : Finset (Site C.size)} (hn : n ≤ C.k) (hy : Y ∈ D n) (hx : X ∈ D n)
    (hc : (PairOn.trivial, 1) ∈ A.chains Ω n Y PairOn.trivial 1 0 X) :
    IsConstructionPair P D A.radii A.classes n .chain Ω n X PairOn.trivial 1 0 ∧
    HasScaledConditions P Ω A.radii .chain n (PairOn.trivial : PairOn N X) 1 0 := by
  have hs (Z : Finset (Site C.size)) :
      HasExplicitConditions P Ω (A.radii.scaledBounds P.β n) n (PairOn.trivial : PairOn N Z) 1 :=
    ⟨0, 0, isLayerPairRep_trivial_scaledBounds P.β_lt_one.le P.Br_nonneg⟩
  have hu : restrict X ((1 : SupportField G X).extend 1) = 1 := SupportField.restrict_extend _ _
  refine ⟨?_, hs X, fun h ↦ by simp [ConstructionKind.ReadsBaseCurrent] at h⟩
  have h₀ : IsConstructionPair P D A.radii A.classes ⊤ .minimiser Ω n Y PairOn.trivial 1 0 :=
    .trivial hy hn
  have h := IsConstructionPair.chain h₀
    ⟨hs Y, fun h ↦ by simp [ConstructionKind.ReadsBaseCurrent] at h⟩ (by simp)
    (q := PairOn.trivial) (U := 1) hc (Subset.rfl : X ⊆ X)
    (Ω := Ω) (j := n) ⟨le_rfl, fun _ _ ↦ Subset.rfl, hx, by
      rw [hu, PairOn.restrict_trivial]
      exact (hs X).plusBounds_of_scaledBounds⟩
  rwa [PairOn.restrict_trivial, hu] at h

end CoreLean.WilsonLoop.OperationPairs
