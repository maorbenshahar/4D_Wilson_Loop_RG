module

public import CoreLean.WilsonLoop.Proof.DensityWithFluct

/-!
# Recording the outer fields of a step — [WL] `def:construction`

## Main definitions

* `RunData.recordedFresh` records the new outer variable before the operation.
* `RunData.recordedNext` restricts the record after the operation to the outer bonds of
  the resulting label. `RunData.recordedRun` iterates this step with its forms and marks.

## Main statements

`RunData.toDensityExpansion_recordedFresh` identifies the fresh expansion before and after
recording. The operation that follows reads the record in the tests of the stages.
`RunData.fluct_recordedNext_eq_zero_of_relic` gives vanishing through each relic's order.
`RunData.fluct_recordedRun_eq_zero` gives vanishing on terms without large fields.

## Implementation notes

The step uses `CoreTerm.stepFluct` on the same fields as `RunData.fresh`. We keep the
component forms of the raw terms. Their splitting groups the old fields and the new
outer variables by component. The cut is made only after integrating out the first class.

## References

* Core `lem:step-term`, `def:preparatory-tests`(iv), `thm:r-operation`(i)–(v).
* [WL] `def:construction`, `eq:history-factor`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}
variable [CompactSpace G.carrier] [NeZero N]

namespace RunData

variable (𝔇 : RunData C G) {ϱ : Density C G n}

/-- Fresh density of Core `lem:step-term` with its outer variable recorded before the tests. -/
def recordedFresh (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (a : ℝ) :
    Density C G (n + 1) :=
  (𝔇.fresh f hk a).withFluct (ϱ.stepOptFluct (𝔇.stepData f hk)) (Density.measurable_stepOptFluct _)

/-- The record available to Core `def:preparatory-tests`(iv) is the fresh reading
with the old terms' own fluctuation fields. -/
theorem fluct_recordedFresh (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (a : ℝ)
    (p : (𝔇.recordedFresh f hk a).Index) :
    ((𝔇.recordedFresh f hk a).term p).fluct =
      𝔇.freshReading f hk a (fun i ↦ (ϱ.term i).fluct) p :=
  congrFun (Density.stepOptReading_eq_stepOptFluct (𝔇.stepData f hk)).symm p

/-- The expansion of Core `lem:step-term` is unchanged before the operation. -/
theorem toDensityExpansion_recordedFresh (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (a : ℝ) : (𝔇.recordedFresh f hk a).toDensityExpansion = (𝔇.fresh f hk a).toDensityExpansion :=
  Density.toDensityExpansion_withFluct

/-- Recording in Core `lem:step-term` preserves positivity of the fresh expansion. -/
theorem isPositive_recordedFresh {f : ∀ i, (ϱ.term i).ComponentForm}
    (h : ϱ.toDensityExpansion.IsPositive) (hk : n < C.k) (a : ℝ) :
    (𝔇.recordedFresh f hk a).toDensityExpansion.IsPositive := by
  rw [toDensityExpansion_recordedFresh]
  exact 𝔇.isPositive_fresh h hk a

/-- With coefficient zero, [WL] `eq:history-factor` leaves just the recorded step. -/
theorem recordedFresh_zero (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) :
    𝔇.recordedFresh f hk 0 = (ϱ.stepOpt (𝔇.stepData f hk)).withFluct
      (ϱ.stepOptFluct (𝔇.stepData f hk)) (Density.measurable_stepOptFluct _) :=
  (Density.withFluct_mulFactor (ϱ := ϱ.stepOpt (𝔇.stepData f hk))
    (A := ϱ.stepOptFluct (𝔇.stepData f hk)) (hA := Density.measurable_stepOptFluct _) 0).trans
      (Density.mulFactor_zero _)

/-- The last stage reads the averaged data of Core `lem:step-term`. -/
theorem hasStageField_recordedFresh {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    (h : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr) (a : ℝ) (P : ROperationParams)
    (g : ℕ → ℝ) (i : (𝔇.recordedFresh f hk a).Index) :
    ((𝔇.recordedFresh f hk a).term i).HasStageField P (𝔇.c.stageNumbers g) :=
  (𝔇.hasStageField_fresh (f := f) (hk := hk) h a P g i).withFluct
    (Density.measurable_stepOptFluct (𝔇.stepData f hk) i)

/-- The fresh tests of Core `lem:box-tests` still bound the integrand after recording. -/
theorem hasFreshTests_recordedFresh {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    (h : ∀ σ ∈ 𝔇.stepData f hk, σ.FactorHyp) (hw : ∀ i, (f i).HasBoundedWeight) (a : ℝ)
    {P : OperationParams} (i : (𝔇.recordedFresh f hk a).Index) :
    ((𝔇.recordedFresh f hk a).term i).HasFreshTests 𝔇.c P :=
  (𝔇.hasFreshTests_fresh h hw a i).withFluct
    (Density.measurable_stepOptFluct (𝔇.stepData f hk) i)

variable {𝔇} in
/-- The fresh density satisfies the hypotheses for integrating out the first class in
Core `thm:r-operation`(v) under the same assumptions as `isIntegratedOutSetting_fresh`. -/
theorem isIntegratedOutSetting_recordedFresh {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k}
    (hN : 𝔇.HasCoreNumbers)
    (hS : 𝔇.c.historyTests.MinimiserSetting 𝔇.c.minimiser 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc)
    (hσ : ∀ σ ∈ 𝔇.stepData f hk, σ.FactorHyp) (hw : ∀ i, (f i).HasBoundedWeight)
    (hd : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr)
    (hint : ∀ i, Integrable (ϱ.term i).integrand (ϱ.term i).measure) (a : ℝ)
    (S : (𝔇.recordedFresh f hk a).ComponentSets) :
    (𝔇.recordedFresh f hk a).IsIntegratedOutSetting (𝔇.op (n + 1)) S
      (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c :=
  (isIntegratedOutSetting_fresh hN hS hσ hw hd hint a S).withFluct

/-- Component forms of Core `lem:step-term` with the original split. -/
def recordedFreshForm (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (a : ℝ) :
    ∀ i, ((𝔇.recordedFresh f hk a).term i).ComponentForm :=
  Density.formWithFluct (𝔇.freshForm f hk a)

/-- Marks of the fresh density for the choices in Core `thm:r-operation`. -/
def recordedFreshMarks (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le)
    (a : ℝ) : (𝔇.recordedFresh f hk a).TermMarks hk := 𝔇.freshMarks f hk 𝔥 a

/-- Fibre locality survives recording the outer variable of Core `lem:step-term`. -/
theorem stateLocal_recordedFreshForm {f : ∀ i, (ϱ.term i).ComponentForm}
    (hs : ∀ i, (f i).StateLocal) (hk : n < C.k) (a : ℝ)
    (p : (𝔇.recordedFresh f hk a).Index) : (𝔇.recordedFreshForm f hk a p).StateLocal :=
  (Density.stateLocal_stepOptComponentForm a (𝔇.stepData f hk)
    (fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hs i) p).withFluct
    (Density.measurable_stepOptFluct _ p)
    (Density.stepOptFluct_eq_of_split_eq a _ p)

/-- The recorded fresh terms are local as required by Core `def:preparatory-tests`(iv). -/
theorem componentLocal_recordedFreshForm {f : ∀ i, (ϱ.term i).ComponentForm}
    (hf : ∀ i, (f i).ComponentLocal) (hk : n < C.k) (a : ℝ)
    (p : (𝔇.recordedFresh f hk a).Index) : (𝔇.recordedFreshForm f hk a p).ComponentLocal := by
  have h : ∀ σ ∈ 𝔇.stepData f hk, ∀ i, (σ.componentForm i).ComponentLocal :=
    fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hf i
  exact (Density.componentLocal_stepOptComponentForm a _ h p).withFluct
    (Density.measurable_stepOptFluct _ p)
    (Density.stepOptFluct_eq_of_agreeAt a _ h p)

/-- Small and old components selected by the marks for Core `thm:r-operation`. -/
abbrev recordedOldComponents (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : (𝔇.recordedFresh f hk a).ComponentSets :=
  (𝔇.recordedFresh f hk a).markedOldComponents .historyMark (𝔇.op (n + 1)).toOperationParams
    (𝔇.recordedFreshMarks f hk 𝔥 a)

/-- Integrals of Core `thm:r-operation`(v). Only indices whose recorded fresh terms have
construction data (`HasROperationData`) are kept. The change-of-variables clause tests
`operationGaugeFactor`, which reads the recorded `outerVariables` through `Label.stageOuterTest`
(Core `def:preparatory-tests`(iv)), so the index set need not be that of `RunData.next`.
Before switching the run, the analogue of `hasROperationData_historyDensity` for the recorded
fresh density is owed (Core `thm:r-operation`(i)). -/
abbrev recordedNextData (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) :=
  Density.constructionROperationData (𝔇.recordedFreshForm f hk a) (𝔇.op (n + 1))
    (𝔇.recordedOldComponents f hk 𝔥 a) 𝔇.hL (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s

/-- Orientation average in Core `thm:r-operation` on the recorded fresh density. -/
def recordedOperation (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : Density C G (n + 1) :=
  Density.rCoreMeanOn (𝔇.recordedNextData f hk 𝔥 a) (𝔇.recordedOldComponents f hk 𝔥 a) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱

/-- One step of [WL] `def:construction`, cutting to the new outer bonds after the
operation of Core `thm:r-operation`(v).

`recordedNextData` keeps only indices whose recorded fresh terms have construction data.
The change-of-variables clause tests `operationGaugeFactor`, which reads the recorded
`outerVariables` through `Label.stageOuterTest`, so the index set need not be that of
`RunData.next`. Before switching the run, the analogue of `hasROperationData_historyDensity`
for the recorded fresh density is owed (Core `thm:r-operation`(i)). -/
def recordedNext (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : Density C G (n + 1) :=
  (𝔇.recordedOperation f hk 𝔥 a).cutOuter

/-- Core `thm:r-operation`(v) leaves the fresh reading at the base point on the
surviving outer bonds. This is the same cut as in `RunData.nextReading`, with the base
point and label taken from the operation on the recorded terms. -/
theorem fluct_recordedNext (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (p : (𝔇.recordedNext f hk 𝔥 a).Index) (y) :
    ((𝔇.recordedNext f hk 𝔥 a).term p).fluct y =
      ((𝔇.recordedNext f hk 𝔥 a).term p).label.outerFluct
        (𝔇.freshReading f hk a (fun i ↦ (ϱ.term i).fluct) p.1.1
          ((𝔇.recordedNextData f hk 𝔥 a p.1).basePoint y)) := by
  refine ((𝔇.recordedOperation f hk 𝔥 a).fluct_term_cutOuter p y).trans ?_
  refine congrArg ((𝔇.recordedNext f hk 𝔥 a).term p).label.outerFluct ?_
  exact ((𝔇.recordedNextData f hk 𝔥 a p.1).fluct_rCoreTerm 𝔇.hL _ _ 𝔇.s 𝔇.c 𝔇.c.𝔱
    p.2.2.choice y).trans (congrFun (𝔇.fluct_recordedFresh f hk a p.1.1) _)

/-- On a bond meeting a relic of the new label, the recorded term has no fluctuation
through the relic's order (Core `thm:r-operation`(v), [WL] `sec:old-regions`). -/
theorem fluct_recordedNext_eq_zero_of_relic (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (p : (𝔇.recordedNext f hk 𝔥 a).Index)
    {r : ℕ × Finset (Site C.size)} (hr : r ∈ ((𝔇.recordedNext f hk 𝔥 a).term p).label.relics)
    {i : ℕ} (hi : i ≤ r.1) {μ : Fin 4} {x : Site C.size}
    (hx : x ∈ r.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ r.2) (y) :
    ((𝔇.recordedNext f hk 𝔥 a).term p).fluct y i μ x = 0 := by
  rw [𝔇.fluct_recordedNext]
  exact ((𝔇.recordedNext f hk 𝔥 a).term p).formation.outerFluct_eq_zero_of_relic _ hr hi hx

/-- Component forms after the operation of Core `thm:r-operation`(v) and the cut. -/
def recordedNextForm (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : ∀ p, ((𝔇.recordedNext f hk 𝔥 a).term p).ComponentForm :=
  Density.rCoreMeanFormOn (𝔇.recordedNextData f hk 𝔥 a)
    (𝔇.recordedOldComponents f hk 𝔥 a) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱

/-- Marks after the choices of Core `thm:r-operation`. -/
def recordedNextMarks (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : (𝔇.recordedNext f hk 𝔥 a).TermMarks hk :=
  Density.rCoreMeanOnIndex (𝔇.recordedNextData f hk 𝔥 a) (𝔇.recordedOldComponents f hk 𝔥 a) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱 .historyMark
    (𝔇.recordedFreshMarks f hk 𝔥 a)

/-- The couplings of [WL] `def:construction` are unchanged by a recorded step. -/
@[simp]
theorem couplings_recordedNext (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) :
    (𝔇.recordedNext f hk 𝔥 a).couplings = ϱ.couplings :=
  (𝔇.recordedOperation f hk 𝔥 a).couplings_cutOuter.trans (ϱ.couplings_stepOpt (𝔇.stepData f hk))

/-- Positivity is preserved by the recorded step and Core `thm:r-operation`. -/
theorem isPositive_recordedNext {f : ∀ i, (ϱ.term i).ComponentForm}
    (h : ϱ.toDensityExpansion.IsPositive) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) :
    (𝔇.recordedNext f hk 𝔥 a).toDensityExpansion.IsPositive := by
  rw [recordedNext, Density.toDensityExpansion_cutOuter]
  exact Density.isPositive_rCoreMeanOn (𝔇.recordedNextData f hk 𝔥 a) _ _ _ _ _ _
    (𝔇.isPositive_recordedFresh h hk a)

/-- History support of the step terms passes through Core `thm:r-operation` and the cut. -/
theorem hasHistorySupport_term_recordedNext {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le}
    (h : ∀ p, ((ϱ.stepOpt (𝔇.stepData f hk)).term p).HasHistorySupport 𝔇.c) (a : ℝ)
    (p : (𝔇.recordedNext f hk 𝔥 a).Index) :
    ((𝔇.recordedNext f hk 𝔥 a).term p).HasHistorySupport 𝔇.c :=
  (Density.hasHistorySupport_term_rCoreMeanOn (ϱ := 𝔇.recordedFresh f hk a)
    (D := 𝔇.recordedNextData f hk 𝔥 a)
    (Density.isConstruction_constructionROperationData _ _ _ _ _ _)
    (fun i ↦ ((h i).mulIntegrand _ (CoreTerm.measurable_historyFactor _ a)).withFluct
      (Density.measurable_stepOptFluct (𝔇.stepData f hk) i))
    (fun i ↦ (Density.hasBoxTests_term_stepOpt _ _ i).mulFactor a) rfl p).cutOuter

/-- Averaged data are preserved through Core `lem:step-term` and `thm:r-operation`. -/
theorem hasAveragedData_term_recordedNext {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le}
    (h : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr) (a : ℝ)
    (p : (𝔇.recordedNext f hk 𝔥 a).Index) :
    ((𝔇.recordedNext f hk 𝔥 a).term p).HasAveragedData 𝔇.c.cubeTest.hr :=
  (Density.hasAveragedData_term_rCoreMeanOn (𝔇.recordedNextData f hk 𝔥 a) _ _ _ _ _ _
    (fun i ↦ (Density.hasAveragedData_term_mulFactor_stepOpt h a
      (𝔇.stepData f hk) i).withFluct
        (Density.measurable_stepOptFluct (𝔇.stepData f hk) i)) p).cutOuter

/-- Fibre locality is preserved through Core `thm:r-operation`(v) and the cut. -/
theorem stateLocal_recordedNextForm {f : ∀ i, (ϱ.term i).ComponentForm}
    (hs : ∀ i, (f i).StateLocal) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (p : (𝔇.recordedNext f hk 𝔥 a).Index) : (𝔇.recordedNextForm f hk 𝔥 a p).StateLocal :=
  (Density.stateLocal_rCoreMeanFormOn (D := 𝔇.recordedNextData f hk 𝔥 a)
    (𝔇.stateLocal_recordedFreshForm hs hk a) p).cutOuter

/-- Component locality is preserved through Core `thm:r-operation`(v) and the cut. -/
theorem componentLocal_recordedNextForm {f : ∀ i, (ϱ.term i).ComponentForm}
    (hf : ∀ i, (f i).ComponentLocal) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (p : (𝔇.recordedNext f hk 𝔥 a).Index) :
    (𝔇.recordedNextForm f hk 𝔥 a p).ComponentLocal :=
  (Density.componentLocal_rCoreMeanFormOn (D := 𝔇.recordedNextData f hk 𝔥 a)
    (𝔇.componentLocal_recordedFreshForm hf hk a) p).cutOuter

/-- The component weights after Core `thm:r-operation` are bounded. -/
theorem hasBoundedWeight_recordedNextForm (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (p : (𝔇.recordedNext f hk 𝔥 a).Index) :
    (𝔇.recordedNextForm f hk 𝔥 a p).HasBoundedWeight :=
  DensityTerm.ComponentForm.hasBoundedWeight_of_weight_le_one fun _ _ _ ↦ le_rfl

/-- After Core `thm:r-operation` a label without large fields has no outer bonds. -/
theorem fluct_recordedNext_eq_zero (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (p : (𝔇.recordedNext f hk 𝔥 a).Index)
    (hp : ((𝔇.recordedNext f hk 𝔥 a).term p).label = Label.top C (n + 1) hk) (y) :
    ((𝔇.recordedNext f hk 𝔥 a).term p).fluct y = 0 :=
  (𝔇.fluct_recordedNext f hk 𝔥 a p y).trans (Label.outerFluct_eq_zero _ hp _)

variable {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)

/-- Iterate the recorded steps of [WL] `def:construction` with their forms and marks,
starting at any density of order zero and using the given history coefficients. -/
def recordedRun : (n : ℕ) → (h : n ≤ C.k) →
    Σ ϱ : Density C G n, (∀ i, (ϱ.term i).ComponentForm) × ϱ.TermMarks h
  | 0, _ => ⟨ϱ₀, f₀, fun _ q ↦ q.1.elim0⟩
  | n + 1, h =>
    have r := recordedRun n (Nat.le_of_succ_le h)
    ⟨𝔇.recordedNext r.2.1 h r.2.2 (a n), 𝔇.recordedNextForm r.2.1 h r.2.2 (a n),
      𝔇.recordedNextMarks r.2.1 h r.2.2 (a n)⟩

/-- On labels without large fields, initially zero records vanish throughout the
run of [WL] `def:construction`. -/
theorem fluct_recordedRun_eq_zero (h₀ : ∀ i x, (ϱ₀.term i).fluct x = 0) (n : ℕ) (h : n ≤ C.k)
    (i : (𝔇.recordedRun f₀ a n h).1.Index)
    (hi : ((𝔇.recordedRun f₀ a n h).1.term i).label = Label.top C n h) (y) :
    ((𝔇.recordedRun f₀ a n h).1.term i).fluct y = 0 := by
  cases n with
  | zero => exact h₀ i y
  | succ n => exact 𝔇.fluct_recordedNext_eq_zero _ h _ _ i hi y

end RunData

end CoreLean.WilsonLoop
