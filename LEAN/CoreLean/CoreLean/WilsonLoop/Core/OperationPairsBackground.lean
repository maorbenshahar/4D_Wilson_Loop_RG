module

public import CoreLean.WilsonLoop.Core.OperationPairsGauges
public import CoreLean.WilsonLoop.Core.OperationPairsMoves
public import CoreLean.WilsonLoop.Core.DensityAxialBackground

/-!
# The backgrounds of the levels of the second kind

## Main statements

* `Parameters.background` gives both bounds on `α''_{s,r}`.
* `Term.background` uses the history and the axial background of the term.
* `History.inputs` collects the comparisons and estimates at all levels.

## Implementation notes

The fields in `ConstructionChain` include the nonvanishing operation tests.
A history and the nonvanishing label test concern the term of the density and are
separate data. The old sequence can strictly contain the label sequence, so its
plaquette bound is taken from the last sentence of `cor:through-layers`.

## References

Core `prop:membership-operation`, `prop:membership-through`(d), `def:density`(iv),
`prop:history-regular`(ii), `cor:through-layers`(iii), `eq:background-room`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.OperationPairs

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {A : ConstructionNumbers C G} {P : PairSpaceParams N C G}
  {D : ℕ → Set (Finset (Site C.size))}

variable {r : Stage P D A} {s t : Level P D A} {l : List (Level P D A)}
  {f CQ Cr θc : ℝ}

/-- Second kind in `prop:membership-through`, including equality at the boundary. -/
def Level.Second (s : Level P D A) : Prop := (s.out.X ∩ s.op.nearSites).Nonempty

/-- The two numerical tests on a background, `prop:membership-through`(d) and
`cor:through-layers`(iii), at the later order `i`. -/
structure BackgroundBounds (A : ConstructionNumbers C G) (CQ Cr : ℝ) (i : ℕ) : Prop where
  bound : 2 * (C.L : ℝ) ^ 2 * A.K.B₃ * envelope A i ≤
    min (1 / 2 * coefficient A CQ Cr * weight A i) (1 / 2 * A.radii.ρ₀ i)
  small : 2 * (C.L : ℝ) ^ 2 * envelope A i ≤
    min (2 * regAvgSmallConst G A.boundary.r C.L) (A.K.εStar A.Kd A.boundary.eMc)

/-- The half-bounds for backgrounds use the same constants as the root. The remaining
smallness follows already from `eq:background-room`, uniformly for all levels. -/
theorem Parameters.background (h : Parameters A f CQ Cr) (hr : BackgroundRoom P A θc)
    {i : ℕ} (hi : i ≤ C.k) : BackgroundBounds A CQ Cr i := by
  have he : 0 ≤ envelope A i := A.envelope_nonneg i hi
  have h₃ := A.one_le
  have hρ := A.radii.ρ₁_pos i
  obtain ⟨ha, hb⟩ := h.combined hi (le_refl (envelope A i))
    (show 0 ≤ 4 * A.C₃' * A.radii.ρ₁ i by positivity)
  have hx := le_min_iff.mp (hr.small i hi)
  refine ⟨le_min (le_trans ?_ ha) (le_trans ?_ hb), le_min (le_min_iff.mp hx.2).1 hx.1⟩
  · have hk := A.Klr_pos
    have hq := h.nonneg
    rw [add_zero]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hq) (by positivity)) he) (mul_nonneg hk.le he)
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right A.Klr_pos.le) he

/-- A term at the field of this operation (`def:density`(iv)). The test here is
`χ`, in addition to the tests `Π` already stored by the operation. -/
structure Term (s : Level P D A) where
  c : DensityConstants C G
  term : CoreTerm C G s.arg.place.j
  label : term.label = s.term
  x : term.Field
  data : term.data x = s.op.V
  histories : term.HasHistories c
  axial : term.HasAxialBackground c c.𝔱
  mem : x ∈ term.history
  test : c.historyNumbers.labelTest term.label (term.data x s.arg.place.j) ≠ 0

/-- The old-sequence estimate of `cor:through-layers`, on the plaquettes asked for
in (iii), for the background of this density term. -/
def Term.OldPlaquettes (b : Term s) : Prop :=
  ∀ i ≤ s.arg.place.j, ∀ p ∈ plaquettesIn ((s.op.small.chainOldSeq s.op.hL).Ω i),
    (plaqDev (b.term.backgroundField b.x) p : ℝ) ≤ envelope A i * (C.spacing 0 / C.spacing i) ^ 2

/-- Named use of the last sentence of `cor:through-layers` for the background before
an operation. The label estimate alone would not cover the additional sites. -/
def Term.ThroughLayers (b : Term s) : Prop :=
  b.term.formation.HasHistory b.c.historyNumbers (b.term.data b.x) →
  b.c.historyNumbers.labelTest b.term.label (b.term.data b.x s.arg.place.j) ≠ 0 →
  b.term.backgroundField b.x =
    s.term.backgroundField b.c.cubeTest b.c.𝔱 s.op.V → b.OldPlaquettes

/-- The background clause of `prop:membership-through`(d) at a level of the second kind. -/
structure Term.Background (b : Term s) : Prop where
  history : b.term.formation.HasHistory b.c.historyNumbers (b.term.data b.x)
  nonzero : b.c.historyNumbers.labelTest b.term.label (b.term.data b.x s.arg.place.j) ≠ 0
  minimal : b.term.backgroundField b.x = s.term.backgroundField b.c.cubeTest b.c.𝔱 s.op.V
  plaquettes : b.OldPlaquettes

/-- **The background of the term**, `prop:membership-operation`. The positive order
follows from the old order of the chain. -/
theorem Term.background (b : Term s) (h : b.ThroughLayers) : b.Background := by
  have hh := b.histories b.x b.mem
  have he : b.term.backgroundField b.x = s.term.backgroundField b.c.cubeTest b.c.𝔱 s.op.V := by
    rw [CoreTerm.backgroundField_eq, b.axial (s.op.positive.trans s.op.lower.le),
      Label.backgroundField_eq, b.label, b.data]
  exact ⟨hh, b.test, he, h hh b.test he⟩

/-- Data of the operation terms which are not indices of `IsConstructionPair`.
Only the second kind requires a background estimate. -/
structure Terms (l : List (Level P D A)) where
  reading : ∀ s ∈ l, Reading s
  background : ∀ s ∈ l, s.Second → Term s
  old : ∀ s (hs : s ∈ l) (h : s.Second), (background s hs h).ThroughLayers

/-- The root, moves and backgrounds of the formation used in `prop:membership-operation`.
The comparisons hold for all earlier levels, including nonconsecutive ones. -/
structure Inputs (z : Root r) (l : List (Level P D A)) (t : Level P D A)
    (b : Terms (l ++ [t])) (CQ Cr : ℝ) : Prop where
  nested : Nested r (l ++ [t])
  bounds : ∀ s ∈ l ++ [t], z.Bounds CQ Cr s.arg.place.j
  layers : ∀ s ∈ l ++ [t], s.arg.place.X ⊆ z.data.W.sites ∧
    (∀ x ∈ s.arg.place.X, (s.op.small.chainNewSeq s.op.hL).toDomSeq.sc x ≤
      z.data.D.toDomSeq.sc x) ∧
    z.data.D.LayerWeightedLE s.arg.place.X A.Kd.δ₂ z.data.B s.arg.place.j
      (1 / (2 * A.Klr)) z.data.β
  gauges : ∀ s ∈ l ++ [t], z.Gauges s
  moves : Moves r l t.arg
  fields : ∀ s ∈ l ++ [t], ∃ fs,
    IsFormationFields A.radii s.arg.kind s.arg.place.j s.arg.U s.arg.B fs
  background : ∀ s (hs : s ∈ l ++ [t]) (h : s.Second), (b.background s hs h).Background
  mono : MonotoneOn (envelope A) (Set.Iic C.k)
  later : ∀ s ∈ l ++ [t], BackgroundBounds A CQ Cr s.arg.place.j

/-- Collect the comparisons and the numbers for every operation, including the
one at the given pair, as in the proof of `prop:membership-operation`. -/
theorem History.inputs (h : History r l t.arg) (z : Root r) (b : Terms (l ++ [t]))
    (hp : Parameters A f CQ Cr) (hr : BackgroundRoom P A θc) (hk : 0 < A.Kb)
    (hc : CascadeSmall A)
    (hg : ∀ s (hs : s ∈ l ++ [t]), LayerGaugeCondition z (b.reading s hs)) :
    Inputs z l t b CQ Cr := by
  have hn := h.prefix.append (t := t)
  exact {
    nested := hn
    bounds := fun s hs ↦ z.bounds hp (hn.below s hs).scale
    layers := fun s hs ↦ z.layers (hn.below s hs)
    gauges := fun s hs ↦ z.gauges _ (hn.below s hs) hr hp hk hc (hg s hs)
    moves := h.moves
    fields := fun s _ ↦ (s.fields).imp fun _ hf ↦ hf.1
    background := fun s hs h ↦ (b.background s hs h).background (b.old s hs h)
    mono := (hp.envelope_regular hk hc).2
    later := fun s _ ↦ hp.background hr s.arg.formed.le_k }


/-- Zero-based indexing of the nonempty formation in `prop:membership-through`.
The continuation after its last level is immaterial. -/
def levelAt (l : List (Level P D A)) (t : Level P D A) (i : ℕ) : Level P D A :=
  (l ++ [t]).getD i t

theorem levelAt_mem (i : Fin (l.length + 1)) : levelAt l t i ∈ l ++ [t] := by
  rw [levelAt, List.getD_eq_getElem (l ++ [t]) t (by simpa using i.isLt)]
  exact List.getElem_mem _

@[simp] theorem levelAt_last : levelAt l t l.length = t := by
  rw [levelAt, List.getD_eq_getElem (l ++ [t]) t (by simp), List.getElem_append_right (by omega)]
  simp

/-- The order, operations and root constants of `eq:through-constants`. Keep the
errors, gains and sources supplied by the operations in `T`. -/
def Root.formation (z : Root r) (l : List (Level P D A)) (t : Level P D A) (CQ : ℝ)
    (T : ThroughFormation) : ThroughFormation :=
  { T with
    n := fun i ↦ (levelAt l t i).arg.place.j
    P := fun i ↦ (levelAt l t i).op.P.toOperationParams
    second := fun i ↦ (levelAt l t i).Second
    t₁ := 2 * (C.L : ℝ) ^ 2 * CQ * z.data.α (levelAt l t 0).arg.place.j
    α₀ := fun i ↦ 2 * (C.L : ℝ) ^ 2 * A.K.B₃ * z.data.α (levelAt l t i).arg.place.j
    τ₀ := fun i ↦ A.Klr * (z.data.α (levelAt l t i).arg.place.j +
      z.data.β (levelAt l t i).arg.place.j)
    α' := fun _ i ↦ 2 * (C.L : ℝ) ^ 2 * A.K.B₃ * envelope A (levelAt l t i).arg.place.j }

variable {z : Root r} {b : Terms (l ++ [t])}

theorem Inputs.before (h : Inputs z l t b CQ Cr) {i j : Fin (l.length + 1)} (hij : i < j) :
    (levelAt l t i).Before (levelAt l t j) := by
  rw [levelAt, levelAt, List.getD_eq_getElem (l ++ [t]) t (by simpa using i.isLt),
    List.getD_eq_getElem (l ++ [t]) t (by simpa using j.isLt)]
  exact List.pairwise_iff_getElem.mp h.nested.ordered _ _ _ _ hij

/-- **The actual geometry of the formation**, Core `prop:membership-through`(a). -/
def Inputs.geometry (h : Inputs z l t b CQ Cr) (T : ThroughFormation) :
    (z.formation l t CQ T).Geometry A.boundary l.length where
  large := t.op.hL
  level i := (b.reading _ (levelAt_mem i)).level
  kind _ := Iff.rfl
  scale i j hij := (h.before (i := i) (j := j) (by omega)).2.scale
  domain i j hij := (h.before (i := i) (j := j) (by omega)).2.domain
  layer i j hij x _ := by
    have hl := (h.before (i := i) (j := j) (by omega)).layer x
    let v := b.reading _ (levelAt_mem i)
    rw [Place.iota_eq v.label.toDomainSeq v.eq] at hl
    exact hl

end CoreLean.WilsonLoop.OperationPairs
