module

public import CoreLean.WilsonLoop.Proof.DensityWithFluct
public import CoreLean.WilsonLoop.Proof.HistoryCoreRun

/-!
# The retained state of a term and the joint law of a history

## Main definitions

* `CoreTerm.retainedState` records the block field, the live data and the fluctuations
  on the outer bonds of the label.
* `MarkedDensity.SameRetainedLaw` compares these states key by key, summing the terms
  with the same label and marks as in Core `eq:r-exponentiation`.

## Main statements

* `MarkedDensity.SameRetainedLaw.sameJointLaw` recovers the joint law of the block field
  and the background when both densities use the same background rule.
* `HistoryRun.hasJointLaws_of_sameRetainedLaw` applies this to the concrete history and a
  run of the Core with the same history numbers.

## Implementation notes

The label in the key determines how to read the live data in Core `def:density`(i).
Pulling back a bounded measurable test at each key avoids any choice of a matching
between the terms of the two densities. We prove the comparison at order zero and
leave preservation of the retained law under Core `thm:step-density` and
`eq:r-exponentiation` to the comparison of the respective operations.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ}

section State

variable {C : CubeSystem} {hn : n ≤ C.k}

/-- The block field, the data on the bonds of the label and the outer fluctuations
(Core `def:density`, `thm:step-density`). Off the retained bonds the data are extended
by the identity and the fluctuations by zero. -/
@[simps -fullyApplied fst snd_fst snd_snd]
def CoreTerm.retainedState (t : CoreTerm C G n) (y : t.Field) :
    GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size :=
  (t.toBlock y, t.label.liveData (t.data y), t.label.outerFluct (t.fluct y))

/-- All three fields retained from a term of Core `def:density` are measurable. -/
@[fun_prop]
theorem CoreTerm.measurable_retainedState (t : CoreTerm C G n) :
    Measurable t.retainedState :=
  t.measurable_toBlock.prodMk
    (((Label.measurable_liveData t.label).comp t.measurable_data).prodMk
      (t.label.measurable_outerFluct.comp t.measurable_fluct))

namespace MarkedDensity

/-- Equality of the laws of the retained state at each key (Core `thm:step-density`,
`eq:r-exponentiation`). We test the constant loop `1` on the two densities against
all bounded measurable functions of the state, with a separate test at each key. -/
def SameRetainedLaw (s s' : MarkedDensity C G n hn) : Prop :=
  s.density.toDensityExpansion.toTermExpansion.SameKeyLaw s.key
    (fun i ↦ (s.density.term i).retainedState) (fun _ _ ↦ 1)
    s'.density.toDensityExpansion.toTermExpansion s'.key
    (fun i ↦ (s'.density.term i).retainedState) fun _ _ ↦ 1

namespace SameRetainedLaw

variable {s s' s'' : MarkedDensity C G n hn}

@[refl]
theorem refl : s.SameRetainedLaw s :=
  TermExpansion.SameKeyLaw.refl

@[symm]
theorem symm (h : s.SameRetainedLaw s') : s'.SameRetainedLaw s :=
  TermExpansion.SameKeyLaw.symm h

theorem trans (h : s.SameRetainedLaw s') (h' : s'.SameRetainedLaw s'') :
    s.SameRetainedLaw s'' :=
  TermExpansion.SameKeyLaw.trans h h'

/-- For terms whose backgrounds are those of their labels at their data with common
test parameters and transport rule (Core `def:density`(i)), equality of retained laws
implies equality of joint laws of the block field and background. -/
theorem sameJointLaw [CompactSpace G.carrier] (h : s.SameRetainedLaw s')
    (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales)
    (hs : ∀ i y, (s.density.term i).background y =
      (s.density.term i).label.background P 𝔱 ((s.density.term i).data y))
    (hs' : ∀ i y, (s'.density.term i).background y =
      (s'.density.term i).label.background P 𝔱 ((s'.density.term i).data y)) :
    s.SameJointLaw (fun _ _ ↦ 1) s' fun _ _ ↦ 1 := by
  intro p f hf
  have htest := h p (fun k ω ↦ f k (ω.1, k.1.backgroundField P 𝔱 ω.2.1)) fun k ↦ by
    obtain ⟨hm, B, hB⟩ := hf k
    exact ⟨hm.comp (measurable_fst.prodMk ((k.1.measurable_backgroundField P 𝔱).comp
      (measurable_fst.comp measurable_snd))), B, fun _ ↦ hB _⟩
  refine Eq.trans (finsum_congr fun i ↦ MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_))
    (htest.trans (finsum_congr fun i ↦ MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_)))
  · dsimp only [CoreTerm.blockBackground, CoreTerm.retainedState, key]
    rw [CoreTerm.backgroundField_eq_liveData (hs i.1 y)]
  · dsimp only [CoreTerm.blockBackground, CoreTerm.retainedState, key]
    rw [CoreTerm.backgroundField_eq_liveData (hs' i.1 y)]

end SameRetainedLaw

end MarkedDensity

end State

namespace ParameterConstants.TubeSetting

variable [NeZero N] [CompactSpace G.carrier] {L : ℕ} {PC : ParameterConstants L}
  {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G} {R : S.HistoryRun G}
  {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {K : DensityConstructionConstants}

/-- The concrete history uses the background of Core `def:density`(i) at every field.
At positive orders this follows directly from the operation forming the terms. -/
theorem background_term_historyDensity (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) (y : ((S.historyDensity 𝔇 β x n hn).term i).Field) :
    ((S.historyDensity 𝔇 β x n hn).term i).background y =
      ((S.historyDensity 𝔇 β x n hn).term i).label.background 𝔇.c.cubeTest 𝔇.c.𝔱
        (((S.historyDensity 𝔇 β x n hn).term i).data y) := by
  cases n with
  | zero =>
    rw [Label.background_of_ord_eq_zero _ _ rfl]
    rfl
  | succ n =>
    exact 𝔇.hasAxialBackground_term_run (Density.initialForm (S.parameterSystem x).coupling)
      (historyCoeff β x) _ hn i n.succ_pos y

/-- Equality of the numbers of Core `def:history` identifies both arguments of the
background rule in Core `def:density`(i) for the selected run. -/
theorem HistoryRun.background_eq_of_historyNumbers_eq
    (h : R.Φ.c.historyNumbers = 𝔇.c.historyNumbers) (hn : n ≤ S.k)
    (i : (R.density n hn).density.Index) (y : ((R.density n hn).density.term i).Field) :
    ((R.density n hn).density.term i).background y =
      ((R.density n hn).density.term i).label.background 𝔇.c.cubeTest 𝔇.c.𝔱
        (((R.density n hn).density.term i).data y) := by
  have hd := (R.isConstructed n hn).isStepDensity
  have hP : R.Φ.c.cubeTest = 𝔇.c.cubeTest := congrArg (fun u ↦ u.cubeTest) h
  have h𝔱 : R.Φ.c.historyTests.𝔱 = 𝔇.c.𝔱 := congrArg (fun u ↦ u.𝔱) h
  rw [← hP, ← h𝔱]
  exact (hd.axial i).background_eq (hd.isDensity.term i) y

/-- A selected run of [WL] `thm:densities` uses the background rule of the concrete
history (Core `def:density`(i)). -/
theorem IsHistoryCoreRun.background_eq {F : CoreRunNumbers G L} {β₁ βc : ℕ → (ℕ → ℝ) → ℝ}
    (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) (hn : n ≤ S.k)
    (i : (R.density n hn).density.Index) (y : ((R.density n hn).density.term i).Field) :
    ((R.density n hn).density.term i).background y =
      ((R.density n hn).density.term i).label.background 𝔇.c.cubeTest 𝔇.c.𝔱
        (((R.density n hn).density.term i).data y) :=
  R.background_eq_of_historyNumbers_eq h.hasNumbersOf.historyNumbers_eq hn i y

/-- The bare density starts the comparison of retained states in [WL] `thm:densities`. -/
theorem HistoryRun.IsWL.sameRetainedLaw_zero {O : ROperationConstants} (h : R.IsWL x K O)
    (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) :
    (S.markedHistory 𝔇 β x 0 (Nat.zero_le _)).SameRetainedLaw
      (R.density 0 (Nat.zero_le _)).toMarkedDensity := by
  rw [h.markedHistory_zero 𝔇 β]
  exact MarkedDensity.SameRetainedLaw.refl

/-- Reduce the joint laws of [WL] `thm:densities` to equality of retained laws at each
order, with the same numbers for Core `def:history`. The retained law comparison after
the steps and operations (Core `thm:step-density`, `eq:r-exponentiation`) is assumed here. -/
theorem HistoryRun.hasJointLaws_of_sameRetainedLaw
    (h : R.Φ.c.historyNumbers = 𝔇.c.historyNumbers)
    (hlaw : ∀ n (hn : n ≤ S.k), (S.markedHistory 𝔇 β x n hn).SameRetainedLaw
      (R.density n hn).toMarkedDensity) :
    S.HasJointLaws 𝔇 β x R := by
  intro n hn
  exact (hlaw n hn).sameJointLaw 𝔇.c.cubeTest 𝔇.c.𝔱
    (background_term_historyDensity (𝔇 := 𝔇) (β := β) (x := x) hn)
    (R.background_eq_of_historyNumbers_eq h hn)

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
