module

public import CoreLean.WilsonLoop.Core.ReplayedTerms
public import CoreLean.WilsonLoop.Core.StepGluing
public import CoreLean.WilsonLoop.Proof.RunMarks

/-!
# Birth scales for replaying a history — [WL] `lem:matched-decomposition`

## Main definitions

`CubeSystem.birthMap` assigns a scale to each site of a replay with trivial first step.
The default is two. An operation at order `j` of old order below two postpones birth on
its marked components to `j + 1`, except that a remaining component which fuses at the
next step must already be born at `j`. Later actions take precedence.

## Main statements

* `CubeSystem.lt_birthMap_iff` describes the sites still unborn at a given step.
* `ParameterConstants.TubeSetting.birthMap_collar` gives the free collar for gluing that step.

## Implementation notes

This is a construction for the last sentence of [WL] `lem:matched-decomposition` (#81).
These scales prescribe choices for the twin, independently of the birth scale of a
component in Supplement `S-def:matched-terms`(iii). The marks record the step before
treatment. Only the first class disappears at that order. All its components can be
grouped together since they prescribe the same birth.

## References

Core `def:treated-components`, `lem:operation-gluing`, `lem:step-gluing`, the new label
after `lem:r-integrals`. [WL] `lem:matched-decomposition`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Density

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k}

namespace CubeSystem

variable (𝔥 : C.HistorySlot n hn → HistoryMark)

/-- Read the mark over a site at order `j` (Core `def:local-density`), trivial off `[1,n]`. -/
def markAt : ℕ → Site C.size → HistoryMark
  | 0, _ => .trivial
  | j + 1, x => if h : j < n then 𝔥 ⟨⟨j, h⟩, (C.s (j + 1) (h.trans_le hn)).cubeOf x⟩
    else .trivial

/-- The large fields of a step, from its answer about `Λ` (Core `lem:step-gluing`). -/
def stepSites (j : ℕ) : Finset (Site C.size) :=
  univ.filter fun x ↦ (markAt 𝔥 j x).1.2.2 = false

/-- Sites marked first class by the operation (Core `lem:operation-gluing`). -/
def firstSites (j : ℕ) : Finset (Site C.size) :=
  univ.filter fun x ↦ (markAt 𝔥 j x).2.map (·.2.1) = some true

/-- A region assigned one birth by an operation ([WL] `lem:matched-decomposition`):
the first class together, or a single remaining component (left or second class). -/
def BirthRegion (j : ℕ) (E : Finset (Site C.size)) : Prop :=
  E = firstSites 𝔥 j ∨ ∃ (hj : j ≤ C.k) (Y : Finset (C.r j hj).Idx),
    Y ∈ touchComponents (C.remainingCubes .historyMark 𝔥 j hj) ∧ E = (C.r j hj).unionSites Y

/-- One component at the next step meets the surviving large fields both in and outside
`E` ([WL] `lem:matched-decomposition`). The next operation has yet to act. -/
def Fuses (j : ℕ) (E : Finset (Site C.size)) : Prop :=
  ∃ (hj : j + 1 ≤ C.k) (Y : Finset (C.r (j + 1) hj).Idx),
    Y ∈ touchComponents ((C.r (j + 1) hj).meeting (stepSites 𝔥 (j + 1))) ∧
    ¬Disjoint ((C.r (j + 1) hj).unionSites Y) ((stepSites 𝔥 j \ firstSites 𝔥 j) ∩ E) ∧
    ¬Disjoint ((C.r (j + 1) hj).unionSites Y) ((stepSites 𝔥 j \ firstSites 𝔥 j) \ E)

open Classical in
/-- The scale prescribed by one action ([WL] `lem:matched-decomposition`). -/
noncomputable def birthOrder (j : ℕ) (E : Finset (Site C.size)) : ℕ :=
  if Fuses 𝔥 j E then j else j + 1

open Classical in
/-- Birth in the twin, using the operations at orders in `O` ([WL] `lem:matched-decomposition`).
Taking the maximum implements the last action rule since each order gives `j` or `j + 1`. -/
noncomputable def birthMap (O : Set ℕ) (x : Site C.size) : ℕ :=
  max 2 (((range (n + 2)).filter fun b ↦
    ∃ j ≤ n, j ∈ O ∧ ∃ E, BirthRegion 𝔥 j E ∧ x ∈ E ∧ birthOrder 𝔥 j E = b).sup id)

variable {𝔥} {E : Finset (Site C.size)} {i j : ℕ} {O : Set ℕ} {x : Site C.size}

theorem birthOrder_of_fuses (h : Fuses 𝔥 j E) : birthOrder 𝔥 j E = j := by
  exact ite_eq_left h

theorem birthOrder_of_not_fuses (h : ¬Fuses 𝔥 j E) : birthOrder 𝔥 j E = j + 1 := by
  exact ite_eq_right h

/-- The first class is erased at once (Core, the label after `lem:r-integrals`). -/
@[simp]
theorem birthOrder_firstSites : birthOrder 𝔥 j (firstSites 𝔥 j) = j + 1 := by
  apply birthOrder_of_not_fuses
  rintro ⟨_, _, _, h, -⟩
  obtain ⟨x, -, hx⟩ := not_disjoint_iff.1 h
  obtain ⟨hx, hx'⟩ := mem_inter.1 hx
  exact (mem_sdiff.1 hx).2 hx'

theorem birthOrder_bounds : j ≤ birthOrder 𝔥 j E ∧ birthOrder 𝔥 j E ≤ j + 1 := by
  by_cases h : Fuses 𝔥 j E
  · simp [birthOrder_of_fuses h]
  · simp [birthOrder_of_not_fuses h]

/-- The unborn sites at step `i` ([WL] `lem:matched-decomposition`): all sites below two,
and the sites on which some action prescribes a later birth. -/
theorem lt_birthMap_iff : i < birthMap 𝔥 O x ↔ i < 2 ∨
    ∃ j ≤ n, j ∈ O ∧ ∃ E, BirthRegion 𝔥 j E ∧ x ∈ E ∧ i < birthOrder 𝔥 j E := by
  classical
  rw [birthMap, lt_max_iff, Finset.lt_sup_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨b, hb, hib⟩
    obtain ⟨j, hj, ho, E, hE, hx, rfl⟩ := (mem_filter.1 hb).2
    exact ⟨j, hj, ho, E, hE, hx, hib⟩
  · rintro ⟨j, hj, ho, E, hE, hx, hi⟩
    exact ⟨_, mem_filter.2 ⟨mem_range.2 (birthOrder_bounds.2.trans_lt (by omega)),
      j, hj, ho, E, hE, hx, rfl⟩, hi⟩

theorem two_le_birthMap : 2 ≤ birthMap 𝔥 O x := by
  exact lt_birthMap_iff.2 (.inl one_lt_two)

theorem BirthRegion.birthOrder_le_birthMap (hE : BirthRegion 𝔥 j E) (hj : j ≤ n)
    (ho : j ∈ O) (hx : x ∈ E) : birthOrder 𝔥 j E ≤ birthMap 𝔥 O x := by
  exact le_of_not_gt fun h ↦
    (lt_irrefl _) (lt_birthMap_iff.2 (.inr ⟨j, hj, ho, E, hE, hx, h⟩))

/-- At the last action on a site, use exactly its prescription
([WL] `lem:matched-decomposition`). -/
theorem BirthRegion.birthMap_eq (hE : BirthRegion 𝔥 j E) (hj : j ≤ n) (ho : j ∈ O)
    (hx : x ∈ E) (h2 : 2 ≤ j)
    (hlast : ∀ k ≤ n, k ∈ O → ∀ F, BirthRegion 𝔥 k F → x ∈ F → k < j ∨ k = j ∧ F = E) :
    birthMap 𝔥 O x = birthOrder 𝔥 j E := by
  refine le_antisymm (le_of_not_gt ?_) (hE.birthOrder_le_birthMap hj ho hx)
  rintro h
  rcases lt_birthMap_iff.1 h with h | ⟨k, hk, hkO, F, hF, hxF, hlt⟩
  · exact (h2.trans birthOrder_bounds.1).not_gt h
  rcases hlast k hk hkO F hF hxF with hkj | ⟨rfl, rfl⟩
  · exact hlt.not_ge (birthOrder_bounds.2.trans (hkj.trans_le birthOrder_bounds.1))
  · exact (lt_irrefl _) hlt

/-- Off the actions the twin starts at two ([WL] `lem:matched-decomposition`). -/
theorem birthMap_eq_two (hx : ∀ j ≤ n, j ∈ O → ∀ E, BirthRegion 𝔥 j E → x ∉ E) :
    birthMap 𝔥 O x = 2 := by
  refine le_antisymm (le_of_not_gt fun h ↦ ?_) two_le_birthMap
  rcases lt_birthMap_iff.1 h with h | ⟨j, hj, ho, E, hE, hxE, -⟩
  · exact (lt_irrefl _) h
  · exact hx j hj ho E hE hxE

/-- The mark read at a site is that of its slot (Core `def:local-density`). -/
theorem markAt_of_mem {q : C.HistorySlot n hn} (hq : (q.1 : ℕ) + 1 = j) (hx : x ∈ q.sites) :
    markAt 𝔥 j x = 𝔥 q := by
  subst j
  rcases q with ⟨⟨i, hi⟩, c⟩
  have hx : (C.s (i + 1) (hi.trans_le hn)).cubeOf x = c := mem_sites.1 hx
  subst c
  rw [markAt, dite_eq_left hi]

/-! ### Reading the marks of a run -/

/-- Facts about the marks used for the collar ([WL] `lem:matched-decomposition`).
The surviving sites grow into the next step. At an action, two layers around a marked
region contain no other large field, by Core `def:treated-components`(v). -/
structure RecordsBirths (P : ℕ → OperationParams) (𝔥 : C.HistorySlot n hn → HistoryMark)
    (Z : Finset (Site C.size)) : Prop where
  last : stepSites 𝔥 n \ firstSites 𝔥 n = Z
  grow : ∀ i < n, stepSites 𝔥 i \ firstSites 𝔥 i ⊆ stepSites 𝔥 (i + 1)
  free : ∀ j (hj : j ≤ n), ∀ E, BirthRegion 𝔥 j E → ∀ x ∈ E,
    (P j).IsActive C j ∧ ∀ y ∈ stepSites 𝔥 j,
      Near 2 ((C.r j (hj.trans hn)).cubeOf x) ((C.r j (hj.trans hn)).cubeOf y) → y ∈ E

variable {P : ℕ → OperationParams} {hk : n < C.k} {ℓ : Label C n}

/-- The answer for `Λ` recovers the large fields of the step (Core `lem:step-gluing`). -/
theorem stepSites_index (p : ℓ.StepTermIndex hk) (𝔥 : C.HistorySlot n hk.le → HistoryMark) :
    stepSites (p.index .historyMark 𝔥) (n + 1) = (C.r (n + 1) hk).unionSites p.newΛᶜ := by
  ext x
  let q := HistorySlot.last hk ((C.s (n + 1) hk).cubeOf x)
  have hx : x ∈ q.sites := mem_sites_cubeOf x
  rw [stepSites, mem_filter, markAt_of_mem (j := n + 1) (q := q) rfl hx, mem_unionSites, mem_compl]
  dsimp only [q]
  rw [p.index_last]
  change _ ∧ (p.answers _).2.2 = false ↔ _
  simp [Label.StepTermIndex.answers, parent_cubeOf (C.s_side_dvd_r hk)]

/-- Earlier scales of an extended index (Core `def:local-density`). -/
theorem markAt_castSucc {𝔥 : C.HistorySlot n hk.le → HistoryMark}
    {𝔥' : C.HistorySlot (n + 1) hk → HistoryMark}
    (h : ∀ q, 𝔥' (HistorySlot.castSucc q) = 𝔥 q) (hj : j ≤ n) :
    markAt 𝔥' j = markAt 𝔥 j := by
  funext x
  cases j with
  | zero => rfl
  | succ j =>
    rw [markAt, markAt, dite_eq_left (show j < n + 1 by omega), dite_eq_left (show j < n by omega)]
    exact h ⟨⟨j, hj⟩, _⟩

private theorem mem_of_near {Q : OperationParams} {X : Finset (C.pi n hn).Idx}
    (hX : ℓ.IsSmallOld Q X) (hx : x ∈ (C.pi n hn).unionSites X) {y : Site C.size}
    (hy : y ∈ ℓ.Z n) (h : Near 2 ((C.r n hn).cubeOf x) ((C.r n hn).cubeOf y)) :
    y ∈ (C.pi n hn).unionSites X := by
  have hy' := Label.mem_unionSites_compAt hy
  by_cases he : ℓ.compAt y = X
  · exact he ▸ hy'
  have hd := hX.free _ (Label.compAt_mem_largeComponents hy) he
  exact (disjoint_left.1 hd (mem_enlargeIter.2
    ⟨_, mem_unionSites.1 (unionSites_subset_cover (C.pi_side_dvd_r hn) X hx), h.mono (by omega)⟩)
    (subset_enlargeIter _ _ (mem_unionSites.1
      (unionSites_subset_cover (C.pi_side_dvd_r hn) _ hy')))).elim

section Operation

variable {S : Finset (Finset (C.pi n hn).Idx)} {Q : OperationParams}
  (hS : S ⊆ ℓ.smallOldComponents Q) (hp : OperationMarks.historyMark.PlainAt 𝔥)
  (p : ℓ.Orientations S × ℓ.SmallOldChoice Q S)

include hS hp in
/-- First-class marks recover precisely the erased sites (Core `lem:operation-gluing`). -/
theorem firstSites_operationIndex :
    firstSites (ℓ.operationIndex .historyMark 𝔥 p) n = p.2.choice.firstRegion := by
  ext x
  rw [firstSites, mem_filter, and_iff_right (mem_univ x), p.2.choice.mem_firstRegion]
  constructor
  · intro hx
    have h1 : 1 ≤ n := by
      by_contra! h
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      simp [markAt, HistoryMark.trivial] at hx
    obtain ⟨q, hq, hxq⟩ := C.exists_slot_of_site hn h1 x
    rw [markAt_of_mem hq hxq] at hx
    by_cases h : ∃ X ∈ S, q.sites ⊆ (C.pi n hn).unionSites X
    · obtain ⟨X, hX, hqX⟩ := h
      rw [Label.operationIndex_of_mem hS hq hX hqX] at hx
      exact ⟨X, by simpa [OperationMarks.historyMark, Label.operationAnswers] using hx, hqX hxq⟩
    · rw [Label.operationIndex_of_forall_not fun X hX _ hqX ↦ h ⟨X, hX, hqX⟩,
        show (𝔥 q).2 = none from hp q hq] at hx
      contradiction
  · rintro ⟨X, hX, hx⟩
    have hXS := p.2.treated_subset (p.2.choice.first_subset hX)
    have hu := Label.mem_smallOldComponents.1 (hS hXS)
    obtain ⟨q, hq, hxq⟩ := C.exists_slot_of_site hn hu.one_le x
    rw [markAt_of_mem hq hxq, Label.operationIndex_of_mem hS hq hXS
      ((q.sites_subset_iff_of_mem hxq hu.isUnion_r).2 hx)]
    simp [OperationMarks.historyMark, Label.operationAnswers, hX]

/-- A treatment preserves all step answers (Core `lem:operation-gluing`). -/
theorem stepSites_operationIndex (j : ℕ) :
    stepSites (ℓ.operationIndex .historyMark 𝔥 p) j = stepSites 𝔥 j := by
  have h (q) : (ℓ.operationIndex .historyMark 𝔥 p q).1 = (𝔥 q).1 := by
    rw [Label.operationIndex, Function.map_piecewiseFamily Prod.fst]
    exact Function.piecewiseFamily_eq (fun _ _ ↦ rfl) fun _ ↦ rfl
  ext x
  rw [stepSites, stepSites, mem_filter, mem_filter]
  cases j with
  | zero => rfl
  | succ j =>
    by_cases hj : j < n
    · rw [markAt, markAt, dite_eq_left hj, dite_eq_left hj, h]
    · rw [markAt, markAt, dite_eq_right hj, dite_eq_right hj]

include hS hp in
private theorem free_operationIndex (hE : BirthRegion (ℓ.operationIndex .historyMark 𝔥 p) n E)
    (hx : x ∈ E) :
    Q.IsActive C n ∧ ∀ y ∈ ℓ.Z n,
      Near 2 ((C.r n hn).cubeOf x) ((C.r n hn).cubeOf y) → y ∈ E := by
  rcases hE with rfl | ⟨_, Y, hY, rfl⟩
  · rw [firstSites_operationIndex hS hp] at hx ⊢
    obtain ⟨X, hX, hx⟩ := p.2.choice.mem_firstRegion.1 hx
    have hu := p.2.treatsSmallOld X (p.2.choice.first_subset hX)
    exact ⟨hu.isActive, fun y hy h ↦ p.2.choice.mem_firstRegion.2
      ⟨X, hX, mem_of_near hu hx hy h⟩⟩
  · obtain ⟨X, hX, -, rfl⟩ := (Label.mem_touchComponents_remainingCubes_operationIndex hS hp).1 hY
    have hu := Label.mem_smallOldComponents.1 (hS hX)
    rw [hu.unionSites_cover] at hx ⊢
    exact ⟨hu.isActive, fun _ hy h ↦ mem_of_near hu hx hy h⟩

end Operation

private theorem recordsBirths_succ {𝔥 : C.HistorySlot n hk.le → HistoryMark}
    {Z : Finset (Site C.size)} (h : RecordsBirths P 𝔥 Z)
    {ℓ : Label C (n + 1)} {𝔥' : C.HistorySlot (n + 1) hk → HistoryMark}
    (hc : ∀ q, 𝔥' (HistorySlot.castSucc q) = 𝔥 q)
    (hr : ∀ j (hj : j ≤ C.k), C.remainingCubes .historyMark 𝔥' j hj =
      C.remainingCubes .historyMark 𝔥 j hj)
    (hs : stepSites 𝔥' (n + 1) = ℓ.Z (n + 1)) (hg : Z ⊆ ℓ.Z (n + 1))
    {S : Finset (Finset (C.pi (n + 1) hk).Idx)} (hS : S ⊆ ℓ.smallOldComponents (P (n + 1)))
    (hp : OperationMarks.historyMark.PlainAt 𝔥')
    (p : ℓ.Orientations S × ℓ.SmallOldChoice (P (n + 1)) S)
    (hLR : 27 < C.L * C.R (n + 1)) :
    RecordsBirths P (ℓ.operationIndex .historyMark 𝔥' p)
      ((ℓ.rLabel p.2.choice hLR).Z (n + 1)) := by
  have hc' : ∀ q, ℓ.operationIndex .historyMark 𝔥' p (HistorySlot.castSucc q) = 𝔥 q := by
    intro q
    rw [Label.operationIndex_of_forall_not, hc]
    intro X _ he
    exact absurd he (Nat.ne_of_lt (Nat.succ_lt_succ q.1.isLt))
  have hs' := (stepSites_operationIndex (𝔥 := 𝔥') p _).trans hs
  refine ⟨by rw [hs', firstSites_operationIndex hS hp, Label.rLabel_Z_self], ?_, ?_⟩
  · intro i hi
    have hi' := markAt_castSucc hc' (Nat.le_of_lt_succ hi)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
    · rw [hs']
      simpa only [stepSites, firstSites, hi'] using
        (h.last.subset.trans hg)
    · simpa only [stepSites, firstSites, hi', markAt_castSucc hc' hi] using h.grow i hi
  · intro j hj E hE x hx
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · rw [hs']
      exact free_operationIndex hS hp p hE hx
    · have hj' := markAt_castSucc hc' (Nat.le_of_lt_succ hj)
      simp only [BirthRegion, firstSites, hj', Label.remainingCubes_operationIndex_of_lt hj,
        hr] at hE
      simpa only [stepSites, hj'] using h.free j (Nat.le_of_lt_succ hj) E hE x hx

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

private theorem recordsBirths_stepOpt {ϱ : Density C G n} {𝔥 : ϱ.TermMarks hk.le}
    (h : ∀ t, RecordsBirths P (𝔥 t) ((ϱ.term t).label.Z n))
    {c : DensityConstants C G} (σ : Option (ϱ.StepData c hk)) (a : ℝ)
    (i : ((ϱ.stepOpt σ).mulFactor a).Index)
    {S : Finset (Finset (C.pi (n + 1) hk).Idx)}
    (hS : S ⊆ (((ϱ.stepOpt σ).mulFactor a).term i).label.smallOldComponents (P (n + 1)))
    (p : (((ϱ.stepOpt σ).mulFactor a).term i).label.Orientations S ×
      (((ϱ.stepOpt σ).mulFactor a).term i).label.SmallOldChoice (P (n + 1)) S)
    (hLR : 27 < C.L * C.R (n + 1)) :
    RecordsBirths P ((((ϱ.stepOpt σ).mulFactor a).term i).label.operationIndex .historyMark
      (stepOptIndex .historyMark 𝔥 a σ i) p)
      (((((ϱ.stepOpt σ).mulFactor a).term i).label.rLabel p.2.choice hLR).Z (n + 1)) := by
  cases σ with
  | none => exact i.elim
  | some σ =>
    obtain ⟨t, q⟩ := i
    refine recordsBirths_succ (h t) (q.index_castSucc .historyMark (𝔥 t))
      (fun _ _ ↦ Label.StepTermIndex.remainingCubes_index StepMarks.historyMark_mem_plain)
      ?_ ?_ hS (plainAt_stepOptIndex (a := a) StepMarks.historyMark_mem_plain (some σ) ⟨t, q⟩) p hLR
    · rw [stepSites_index, label_term_mulFactor_stepOpt_some, Label.Z, Label.step_Λ_succ,
        Label.StepTermIndex.newΛ_choice, unionSites_compl]
    · rw [label_term_mulFactor_stepOpt_some]
      exact Label.Z_subset_Z_step _ _

/-- Every term of the run satisfies the growth and freeness conditions, including
when first-class treatments occur (Core `def:treated-components`, `lem:r-integrals`). -/
theorem _root_.CoreLean.WilsonLoop.RunData.recordsBirths_run (𝔇 : RunData C G)
    {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ) :
    ∀ (n : ℕ) (hn : n ≤ C.k) (t : (𝔇.run f₀ a n hn).Index),
      RecordsBirths (fun j ↦ (𝔇.op j).toOperationParams) (𝔇.runMarks f₀ a n hn t)
        (((𝔇.run f₀ a n hn).term t).label.Z n) := by
  intro n hn
  induction n with
  | zero =>
    intro t
    refine ⟨by simp [stepSites, markAt, HistoryMark.trivial], by simp, ?_⟩
    intro j hj E hE x hx
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rcases hE with rfl | ⟨_, Y, hY, rfl⟩
    · simp [firstSites, markAt, HistoryMark.trivial] at hx
    · obtain ⟨c, hc, -⟩ := mem_touchComponents.1 hY
      obtain ⟨q, -⟩ := mem_remainingCubes.1 hc
      exact q.1.elim0
  | succ n ih =>
    rintro ⟨⟨i, _⟩, p⟩
    exact recordsBirths_stepOpt (ih (Nat.le_of_succ_le hn))
      (𝔇.stepData (𝔇.runForm f₀ a n _) hn) (a n) i
      (Density.markedOldComponents_subset i) p (C.lt_L_mul_R_of_le_L 𝔇.hL _)

/-! ### The collar of the unborn region -/

variable {Z : Finset (Site C.size)} (h : RecordsBirths P 𝔥 Z)
  (hP : ∀ i j, i ≤ j → j ≤ n → (P i).IsActive C i → (P j).IsActive C j →
    (P i).oldOrder i ≤ (P j).oldOrder j)

include h hP in
/-- No already born large field can be within two cubes of an unborn site
([WL] `lem:matched-decomposition`). An intervening erasure would itself postpone birth. -/
theorem RecordsBirths.lt_birthMap_of_near (hi : i ≤ n) {y : Site C.size}
    (hx : i < birthMap 𝔥 {k | (P k).oldOrder k < 2} x) (hy : y ∈ stepSites 𝔥 i)
    (hxy : Near 2 ((C.r i (hi.trans hn)).cubeOf x) ((C.r i (hi.trans hn)).cubeOf y)) :
    i < birthMap 𝔥 {k | (P k).oldOrder k < 2} y := by
  rcases lt_birthMap_iff.1 hx with hi2 | ⟨j, hj, ho, E, hE, hxE, hb⟩
  · exact hi2.trans_le two_le_birthMap
  have hij : i ≤ j := Nat.le_of_lt_succ (hb.trans_le birthOrder_bounds.2)
  obtain ⟨ha, hf⟩ := h.free j hj E hE x hxE
  by_contra hborn
  -- Outside the unborn region, the site survives until the action on E.
  have hyj : y ∈ stepSites 𝔥 j := by
    suffices ∀ k, i ≤ k → k ≤ j → y ∈ stepSites 𝔥 k from this j hij le_rfl
    intro k hik
    induction k, hik using Nat.le_induction with
    | base => exact fun _ ↦ hy
    | succ k hik ih =>
      intro hkj
      have hk := Nat.lt_of_succ_le hkj
      refine h.grow k (hk.trans_le hj) (mem_sdiff.2 ⟨ih hk.le, fun hyk ↦ ?_⟩)
      have hF : BirthRegion 𝔥 k (firstSites 𝔥 k) := .inl rfl
      have hak := (h.free k (hk.le.trans hj) _ hF y hyk).1
      exact hborn (lt_birthMap_iff.2 (.inr ⟨k, hk.le.trans hj,
        (hP k j hk.le hj hak ha).trans_lt ho, _, hF, hyk, by
          rw [birthOrder_firstSites]
          exact Nat.lt_succ_of_le hik⟩))
  have hd := C.r_side_dvd_r_of_le hij (hj.trans hn)
  have hnear := CubeGrid.Near.parent hd hxy
  rw [parent_cubeOf hd, parent_cubeOf hd] at hnear
  exact hborn (hb.trans_le (hE.birthOrder_le_birthMap hj ho (hf y hyj hnear)))

include h hP in
/-- **The free collar for replay** ([WL] `lem:matched-decomposition`, Core `lem:step-gluing`):
enlarge the cubes meeting the unborn region by one layer. -/
theorem RecordsBirths.birthMap_collar (hi : i ≤ n) :
    HasFreeCollar (enlarge ((C.r i (hi.trans hn)).meeting
      {x | i < birthMap 𝔥 {k | (P k).oldOrder k < 2} x}))
      ((C.r i (hi.trans hn)).meeting (stepSites 𝔥 i)) := by
  refine disjoint_left.2 fun c hc hc' ↦ ?_
  obtain ⟨y, hy, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 hc
  obtain ⟨hc, hnot⟩ := mem_sdiff.1 hc'
  obtain ⟨d, hd, hdy⟩ := mem_enlarge.1 hc
  obtain ⟨e, he, hed⟩ := mem_enlarge.1 hd
  obtain ⟨x, hx, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 he
  have hy' := h.lt_birthMap_of_near hP hi (mem_filter.1 hx).2 hy (Cubes.Near.trans hed hdy)
  exact hnot (mem_shrink.2 fun _ hnear ↦ mem_enlarge.2
    ⟨_, mem_meeting_iff_exists_cubeOf_eq.2 ⟨y, mem_filter.2 ⟨mem_univ _, hy'⟩, rfl⟩, hnear⟩)

end CubeSystem

open CubeSystem

/-- **The collar at every step of a history of the tube** ([WL] `lem:matched-decomposition`,
last sentence, #81). Only monotonicity at active orders is needed. -/
theorem ParameterConstants.TubeSetting.birthMap_collar {L : ℕ} {PC : ParameterConstants L}
    {S : PC.TubeSetting} {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
    {𝔇 : RunData S.cubeSystem G} (hR : S.IsRunData 𝔇) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
    (hn : n ≤ S.k) (t : (S.historyDensity 𝔇 β x n hn).Index) {i : ℕ} (hi : i ≤ n) :
    HasFreeCollar (enlarge ((S.cubeSystem.r i (hi.trans hn)).meeting
      {y | i < birthMap (S.historyMarks 𝔇 β x n hn t) {k | (𝔇.op k).oldOrder k < 2} y}))
      ((S.cubeSystem.r i (hi.trans hn)).meeting (stepSites (S.historyMarks 𝔇 β x n hn t) i)) := by
  have h := 𝔇.recordsBirths_run (Density.initialForm (S.parameterSystem x).coupling)
    (historyCoeff β x) n hn t
  exact h.birthMap_collar (fun _ _ hij hj ↦ hR.oldOrder_mono hij (hj.trans hn)) hi

end CoreLean.WilsonLoop
