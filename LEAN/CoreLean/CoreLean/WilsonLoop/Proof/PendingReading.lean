module

public import CoreLean.WilsonLoop.Proof.OuterReading

/-!
# Pending variables of relic regions along a raw run

## Main definitions

* `PendingValue.cut` keeps the data and outer fields on bonds meeting a set of fine sites.
* `pendingUpdate` assigns these values to new relic regions and carries forward the values
  of surviving regions.
* `RunData.pendingReading` reads the resulting family measurably on each term of the run.

## Main statements

`RunData.pendingReading_of_notMem` gives the trivial value at each absent region. In particular,
`RunData.pendingReading_eq_trivial` gives the constant family when the label has no relic regions.

## Implementation notes

The raw operation `ROperationData.rCoreTerm` reads the old pending state at `basePoint`.
We keep a separate reading on the same field spaces, as for `RunData.outerReading`. For a
second-class component we store the fresh data and outer fields before cutting the outer
fields to the new label. We use a common value space at every region. Recovering the box
fluctuation `B'` and stage coordinates `B_j` and relating this reading to the choice-dependent
`ROperationData.RPending` are separate questions.

## References

* [WL] `sec:old-regions`, the components of the second class.
* Core `def:r-operation`, `thm:r-operation`(ii)–(v).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N}

variable (G) in
/-- Data and outer fields for a relic region of [WL] `sec:old-regions`, in full field spaces
so the type is independent of the component and the order of the operation. -/
abbrev PendingValue (C : CubeSystem) : Type := Data G C.toScales × ScaleForms N C.size

variable (G) in
/-- A value at each pair of an order and a set of sites, indexed as in `Label.relics`
([WL] `sec:old-regions`). -/
abbrev PendingFamily (C : CubeSystem) : Type := ℕ × Finset (Site C.size) → PendingValue G C

/-- The family in [WL] `sec:old-regions` has measurable singletons. There are countably
many possible regions and each coordinate is a pair of fields with measurable singletons. -/
instance PendingFamily.instMeasurableSingletonClass :
    MeasurableSingletonClass (PendingFamily G C) :=
  haveI : MeasurableSingletonClass (PendingValue G C) :=
    Prod.instMeasurableSingletonClass (α := Data G C.toScales) (β := ScaleForms N C.size)
  inferInstance

namespace PendingValue

/-- The value assigned outside the relic regions of [WL] `sec:old-regions`. -/
def trivial : PendingValue G C := (fun _ _ _ ↦ 1, 0)

/-- Restrict both fields to the bonds meeting `Y` ([WL] `sec:old-regions`). Data use the
cells of scale `j ≤ k`. The outer coordinate at index `i` uses fine sites and bonds of
length `L ^ (i - 1)`, as in `RunData.freshReading`. -/
def cut (Y : Finset (Site C.size)) (p : PendingValue G C) : PendingValue G C :=
  (fun j μ x ↦ if h : j ≤ C.k then if (μ, x) ∈ C.bondsMeeting j h Y then p.1 j μ x else 1 else 1,
    fun i μ x ↦ if x ∈ Y ∨ x + C.L ^ (i - 1) • unit _ μ ∈ Y then p.2 i μ x else 0)

/-- A data bond meeting the region retains its value ([WL] `sec:old-regions`). -/
theorem cut_data_of_mem (p : PendingValue G C) {Y : Finset (Site C.size)} {j : ℕ} {hj : j ≤ C.k}
    {μ : Fin 4} {x : Site (C.cellNum j)} (hx : (μ, x) ∈ C.bondsMeeting j hj Y) :
    (p.cut Y).1 j μ x = p.1 j μ x := by
  simp [cut, hj, hx]

/-- An outer bond with either end in the region retains its value ([WL] `sec:old-regions`). -/
theorem cut_outer_of_mem (p : PendingValue G C) {Y : Finset (Site C.size)} {i : ℕ}
    {μ : Fin 4} {x : Site C.size} (hx : x ∈ Y ∨ x + C.L ^ (i - 1) • unit _ μ ∈ Y) :
    (p.cut Y).2 i μ x = p.2 i μ x := by
  simp only [cut, ite_eq_left hx]

/-- Cutting to a fixed region of [WL] `sec:old-regions` is measurable. -/
theorem measurable_cut (Y : Finset (Site C.size)) :
    Measurable (PendingValue.cut Y : PendingValue G C → PendingValue G C) := by
  refine Measurable.prodMk ?_ ?_ <;>
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun μ ↦ Measurable.of_eval fun x ↦ ?_
  all_goals split_ifs <;> fun_prop

end PendingValue

/-- Update at order `m` with the relic set `S` of the new label (Core `thm:r-operation`(v)).
A region of this order receives the fresh fields cut to it. A surviving region of another
order keeps its value. All other entries are trivial. -/
def pendingUpdate (S : Finset (ℕ × Finset (Site C.size))) (m : ℕ) (now : PendingValue G C)
    (old : PendingFamily G C) : PendingFamily G C :=
  fun r ↦ if r ∈ S then if r.1 = m then now.cut r.2 else old r else .trivial

section Update

variable {S : Finset (ℕ × Finset (Site C.size))} {m : ℕ} (now : PendingValue G C)
  (old : PendingFamily G C) {r : ℕ × Finset (Site C.size)}

/-- The fields recorded at a new relic region (Core `thm:r-operation`(v)). -/
@[simp]
theorem pendingUpdate_of_mem_eq (hr : r ∈ S) (hm : r.1 = m) :
    pendingUpdate S m now old r = now.cut r.2 := by
  simp [pendingUpdate, hr, hm]

/-- The value carried over at a retained relic region (Core `thm:r-operation`(v)). -/
@[simp]
theorem pendingUpdate_of_mem_ne (hr : r ∈ S) (hm : r.1 ≠ m) :
    pendingUpdate S m now old r = old r := by
  simp [pendingUpdate, hr, hm]

/-- An absent region has the trivial value ([WL] `sec:old-regions`). -/
@[simp]
theorem pendingUpdate_of_notMem (m : ℕ) (hr : r ∉ S) :
    pendingUpdate S m now old r = .trivial := by
  simp [pendingUpdate, hr]

end Update

/-- The update of [WL] `sec:old-regions` is jointly measurable in the fresh fields and
the previous family. -/
theorem measurable_pendingUpdate (S : Finset (ℕ × Finset (Site C.size))) (m : ℕ) :
    Measurable fun q : PendingValue G C × PendingFamily G C ↦ pendingUpdate S m q.1 q.2 := by
  refine Measurable.of_eval fun r ↦ ?_
  by_cases hr : r ∈ S
  · by_cases hm : r.1 = m
    · simp only [pendingUpdate_of_mem_eq _ _ hr hm]
      exact (PendingValue.measurable_cut _).comp measurable_fst
    · simp only [pendingUpdate_of_mem_ne _ _ hr hm]
      exact (measurable_pi_apply r).comp measurable_snd
  · simp only [pendingUpdate_of_notMem _ _ _ hr]
    exact measurable_const

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} {ϱ : Density C G n}

section Step

variable {c : DensityConstants C G} {hk : n < C.k}

/-- The step keeps the relic regions ([WL] `sec:old-regions`). Read the old family at the
base point of Core `def:step-operation`. Without step data there are no terms. -/
def Density.stepOptPending (A : ∀ i, (ϱ.term i).Field → PendingFamily G C) :
    (σ : Option (ϱ.StepData c hk)) → (p : (ϱ.stepOpt σ).Index) →
      ((ϱ.stepOpt σ).term p).Field → PendingFamily G C
  | none => fun p ↦ p.elim
  | some σ => fun p y ↦ A p.1 ((ϱ.term p.1).stepTermBase c (σ.componentForm p.1) (σ.setting p.1)
      p.2.region p.2.R p.2.newΛ y)

/-- Transport along the step in [WL] `sec:old-regions` preserves measurability. -/
theorem Density.measurable_stepOptPending {A : ∀ i, (ϱ.term i).Field → PendingFamily G C}
    (hA : ∀ i, Measurable (A i)) (σ : Option (ϱ.StepData c hk)) :
    ∀ p, Measurable (Density.stepOptPending A σ p) :=
  Density.forall_stepOpt (p := fun σ p ↦ Measurable (Density.stepOptPending A σ p)) fun σ _ p ↦
    (hA p.1).comp ((ϱ.term p.1).measurable_stepTermBase c (σ.componentForm p.1)
      (σ.setting p.1) p.2.region p.2.R p.2.newΛ)

end Step

namespace RunData

variable (𝔇 : RunData C G)

/-- The pending family after one step and operation (Core `def:r-operation`,
`thm:r-operation`(v)). At the base point of the operation read the data of the fresh term,
its outer fields `B` and the previous family transported through the step. -/
def nextPending (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (B : ∀ p, ((𝔇.fresh f hk a).term p).Field → ScaleForms N C.size)
    (A : ∀ i, (ϱ.term i).Field → PendingFamily G C) (p : (𝔇.next f hk 𝔥 a).Index)
    (y : ((𝔇.next f hk 𝔥 a).term p).Field) : PendingFamily G C :=
  let x := (𝔇.nextData f hk 𝔥 a p.1).basePoint y
  pendingUpdate ((𝔇.next f hk 𝔥 a).term p).label.relics (n + 1)
    (((𝔇.fresh f hk a).term p.1.1).data x, B p.1.1 x)
    (Density.stepOptPending A (𝔇.stepData f hk) p.1.1 x)

/-- Measurable readings of the outer fields and the old family yield a measurable family
after Core `def:r-operation`. -/
theorem measurable_nextPending (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    {B : ∀ p, ((𝔇.fresh f hk a).term p).Field → ScaleForms N C.size} (hB : ∀ p, Measurable (B p))
    {A : ∀ i, (ϱ.term i).Field → PendingFamily G C} (hA : ∀ i, Measurable (A i)) (p) :
    Measurable (𝔇.nextPending f hk 𝔥 a B A p) := by
  have hb := (𝔇.nextData f hk 𝔥 a p.1).measurable_basePoint 𝔇.hL p.2.2.choice
  have hold := Density.measurable_stepOptPending hA (𝔇.stepData f hk) p.1.1
  have hnow := ((𝔇.fresh f hk a).term p.1.1).measurable_data.prodMk (hB p.1.1)
  exact (measurable_pendingUpdate _ _).comp ((hnow.prodMk hold).comp hb)

/-- Outside the new label's relic set the update gives the trivial value
([WL] `sec:old-regions`). -/
theorem nextPending_of_notMem (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (B A) (p : (𝔇.next f hk 𝔥 a).Index)
    {r : ℕ × Finset (Site C.size)} (hr : r ∉ ((𝔇.next f hk 𝔥 a).term p).label.relics) (y) :
    𝔇.nextPending f hk 𝔥 a B A p y r = .trivial :=
  pendingUpdate_of_notMem _ _ _ hr

variable {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)

/-- The measurable pending family of [WL] `sec:old-regions` along the raw run. Start with
the trivial family. At each successor use the fresh outer reading before the operation,
so the new region receives the fields of the steps in it. -/
def pendingReading : (n : ℕ) → (h : n ≤ C.k) →
    {A : ∀ i, ((𝔇.run f₀ a n h).term i).Field → PendingFamily G C // ∀ i, Measurable (A i)}
  | 0, _ => ⟨fun _ _ _ ↦ .trivial, fun _ ↦ measurable_const⟩
  | n + 1, h =>
    ⟨𝔇.nextPending _ h _ (a n)
        (𝔇.freshReading _ h (a n) (𝔇.outerReading f₀ a n (Nat.le_of_succ_le h)).1)
        (pendingReading n (Nat.le_of_succ_le h)).1,
      𝔇.measurable_nextPending _ h _ (a n)
        (Density.measurable_stepOptReading (𝔇.outerReading f₀ a n (Nat.le_of_succ_le h)).2 _)
        (pendingReading n (Nat.le_of_succ_le h)).2⟩

/-- The reading is trivial at each region absent from the label ([WL] `sec:old-regions`). -/
theorem pendingReading_of_notMem (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index)
    {r : ℕ × Finset (Site C.size)} (hr : r ∉ ((𝔇.run f₀ a n h).term i).label.relics) (y) :
    (𝔇.pendingReading f₀ a n h).1 i y r = .trivial := by
  cases n with
  | zero => rfl
  | succ n => exact 𝔇.nextPending_of_notMem _ h _ _ _ _ i hr y

/-- A term without relic regions has the constant trivial family ([WL] `sec:old-regions`). -/
theorem pendingReading_eq_trivial (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index)
    (hi : ((𝔇.run f₀ a n h).term i).label.relics = ∅) (y) :
    (𝔇.pendingReading f₀ a n h).1 i y = fun _ ↦ .trivial := by
  funext r
  exact 𝔇.pendingReading_of_notMem f₀ a n h i (by simp [hi]) y

end RunData

end CoreLean.WilsonLoop
