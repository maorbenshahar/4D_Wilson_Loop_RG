module

public import CoreLean.WilsonLoop.Core.AveragedData
public import CoreLean.WilsonLoop.Core.CarriedFactor
public import CoreLean.WilsonLoop.Core.ComponentLocality
public import CoreLean.WilsonLoop.Core.ConstructionROperation
public import CoreLean.WilsonLoop.Core.MarkedOldComponents
public import CoreLean.WilsonLoop.Core.StepTermComponentForm
public import CoreLean.WilsonLoop.Core.LabelValue
public import CoreLean.WilsonLoop.Core.StepState
public import CoreLean.WilsonLoop.Proof.DressedFormTransfer

/-!
# Recording the outer fields of a step — [WL] `def:construction`

## Main definitions

* `Density.withFluct` replaces the fluctuation fields in the states of a density.
* `RunData.recordedFresh` records the new outer variable before the operation.
* `RunData.recordedNext` restricts the record after the operation to the outer bonds of
  the resulting label. `RunData.recordedRun` iterates this step with its forms and marks.

## Main statements

`RunData.toDensityExpansion_recordedFresh` identifies the fresh expansion before and after
recording. The operation that follows reads the record in the tests of the stages.
`RunData.fluct_recordedRun_eq_zero` gives vanishing on terms without large fields.

## Implementation notes

The step uses `CoreTerm.stepFluct` on the fields of `Density.stepOpt`. We keep the
component forms of the raw terms. Their splitting groups the old fields and the new
outer variables by component. The cut is made only after integrating out the first class.

## References

* Core `lem:step-term`, `def:preparatory-tests`(iv), `thm:r-operation`(ii)–(v).
* [WL] `def:construction`, `eq:history-factor`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

section Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ}

/-- Cut the stored fields to the outer bonds of the label ([WL] `sec:collar-groups`).
At index `1 ≤ i ≤ n` keep the bonds with at least one end outside `Λᵢ`. The step field
itself is extended by zero off the bonds of the step by `CoreTerm.fluctForm`. -/
def Label.outerFluct (ℓ : Label C n) (A : ScaleForms N C.size) : ScaleForms N C.size :=
  fun i μ x ↦ if (1 ≤ i ∧ i ≤ n) ∧ ¬ (x ∈ ℓ.Λ i ∧ x + C.L ^ (i - 1) • unit _ μ ∈ ℓ.Λ i)
    then A i μ x else 0

/-- Cutting to the bonds of [WL] `sec:collar-groups` is measurable for a fixed label. -/
theorem Label.measurable_outerFluct (ℓ : Label C n) :
    Measurable (ℓ.outerFluct : ScaleForms N C.size → ScaleForms N C.size) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun μ ↦ Measurable.of_eval fun x ↦ ?_
  unfold Label.outerFluct
  split_ifs
  · fun_prop
  · exact measurable_const

/-- On the label without large fields every bond is cut ([WL] `sec:collar-groups`). -/
theorem Label.outerFluct_eq_zero (ℓ : Label C n) (h : ℓ = Label.top C n ℓ.ord_le)
    (A : ScaleForms N C.size) : ℓ.outerFluct A = 0 := by
  funext i μ x
  refine ite_eq_right fun ⟨hi, hx⟩ ↦ hx ?_
  rw [Label.eq_top_iff.1 h i hi.2]
  exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩

end Label

section Density
variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
variable {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- On the new terms of Core `def:step-operation`, read the old coordinates at the base
point and record the outer variable of the step at index `n + 1`. This is the update
of `CoreTerm.stepFluct` with an arbitrary previous reading. -/
def Density.stepOptReading (A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size) :
    (σ : Option (ϱ.StepData c hk)) → (p : (ϱ.stepOpt σ).Index) →
      ((ϱ.stepOpt σ).term p).Field → ScaleForms N C.size
  | none => fun p ↦ p.elim
  | some σ => fun p (y : (ϱ.term p.1).stepTermField c (σ.componentForm p.1) (σ.setting p.1)
        p.2.region p.2.R p.2.newΛ) ↦
      Function.update (A p.1 ((ϱ.term p.1).stepTermBase c (σ.componentForm p.1) (σ.setting p.1)
        p.2.region p.2.R p.2.newΛ y)) (n + 1) (CoreTerm.fluctForm hk _ (CoreTerm.stepTermAout y))

/-- The update of the outer fields in Core `def:step-operation` preserves measurability. -/
theorem Density.measurable_stepOptReading {A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size}
    (hA : ∀ i, Measurable (A i)) (σ : Option (ϱ.StepData c hk)) :
    ∀ p, Measurable (Density.stepOptReading A σ p) :=
  Density.forall_stepOpt (p := fun σ p ↦ Measurable (Density.stepOptReading A σ p)) fun σ _ p ↦
    (measurable_update' (a := n + 1) (X := fun _ ↦ Form1 N C.size)).comp
      (((hA p.1).comp ((ϱ.term p.1).measurable_stepTermBase c (σ.componentForm p.1)
        (σ.setting p.1) p.2.region p.2.R p.2.newΛ)).prodMk
        ((CoreTerm.measurable_fluctForm hk _).comp CoreTerm.measurable_stepTermAout))

end Density

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

namespace Density

/-- Record measurable fluctuation fields on the terms of Core `lem:step-term`. -/
abbrev withFluct (ϱ : Density C G n) (A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size)
    (hA : ∀ i, Measurable (A i)) : Density C G n where
  Index := ϱ.Index
  term i := (ϱ.term i).withFluct (A i) (hA i)
  couplings := ϱ.couplings

variable {ϱ : Density C G n} {A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size}
  {hA : ∀ i, Measurable (A i)}

@[simp]
theorem couplings_withFluct : (ϱ.withFluct A hA).couplings = ϱ.couplings := rfl

@[simp]
theorem fluct_term_withFluct (i) : ((ϱ.withFluct A hA).term i).fluct = A i := rfl

/-- The factor of [WL] `eq:history-factor` commutes with recording. -/
theorem withFluct_mulFactor (a : ℝ) :
    (ϱ.mulFactor a).withFluct A hA = (ϱ.withFluct A hA).mulFactor a := rfl

/-- Recording leaves the expansion in Core `lem:step-term` unchanged. -/
@[simp]
theorem toDensityExpansion_withFluct :
    (ϱ.withFluct A hA).toDensityExpansion = ϱ.toDensityExpansion := rfl

variable [CompactSpace G.carrier]

/-- The component forms of Core `def:density`(iv) use the unchanged underlying terms. -/
def formWithFluct (f : ∀ i, (ϱ.term i).ComponentForm) :
    ∀ i, ((ϱ.withFluct A hA).term i).ComponentForm := f

variable [NeZero N] {c : DensityConstants C G} {hk : n < C.k}

/-- The hypotheses for integrating out the first class in Core `thm:r-operation`(v)
only read the label, data, block field, measure and integrand. -/
theorem IsIntegratedOutSetting.withFluct {P : ROperationParams} {S : ϱ.ComponentSets}
    {𝔫 : StageNumbers C G} {s : ℝ} (h : ϱ.IsIntegratedOutSetting P S 𝔫 s c) :
    (ϱ.withFluct A hA).IsIntegratedOutSetting P S 𝔫 s c := fun i r ↦
  ⟨(h i r).toHistoryTests_eq, (h i r).hasStageField, (h i r).freshTest_ne_zero,
    (h i r).isBoxWeightMeasurable, (h i r).integrable⟩

/-- The fluctuation fields of Core `lem:step-term` on the terms of the optional step. -/
def stepOptFluct (ϱ : Density C G n) :
    (σ : Option (ϱ.StepData c hk)) → (p : (ϱ.stepOpt σ).Index) →
      ((ϱ.stepOpt σ).term p).Field → ScaleForms N C.size
  | none => fun p ↦ p.elim
  | some σ => fun p ↦ (ϱ.term p.1).stepFluct c (σ.componentForm p.1) (σ.setting p.1)
      p.2.region p.2.R p.2.newΛ

/-- On a term of Core `lem:step-term`, updating the old fluctuation fields gives exactly
`CoreTerm.stepFluct`. -/
theorem stepOptReading_eq_stepFluct (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index) :
    stepOptReading (fun i ↦ (ϱ.term i).fluct) (some σ) p =
      (ϱ.term p.1).stepFluct c (σ.componentForm p.1) (σ.setting p.1)
        p.2.region p.2.R p.2.newΛ := rfl

/-- With the previous term's own fields, the reading is the update of Core `lem:step-term`. -/
theorem stepOptReading_eq_stepOptFluct (σ : Option (ϱ.StepData c hk)) :
    stepOptReading (fun i ↦ (ϱ.term i).fluct) σ = ϱ.stepOptFluct σ := by
  cases σ with
  | none => rfl
  | some σ => exact funext (stepOptReading_eq_stepFluct σ)

/-- The record of Core `lem:step-term` is measurable on each field space. -/
theorem measurable_stepOptFluct (σ : Option (ϱ.StepData c hk)) :
    ∀ p, Measurable (ϱ.stepOptFluct σ p) :=
  forall_stepOpt (p := fun σ p ↦ Measurable (ϱ.stepOptFluct σ p)) fun _ _ _ ↦
    CoreTerm.measurable_stepFluct

/-- The step of Core `lem:step-term` with its outer field, or the empty density when
there are no step data. Packaging the update lets us substitute the optional data. -/
abbrev stepOptWithFluct (ϱ : Density C G n) (σ : Option (ϱ.StepData c hk)) : Density C G (n + 1) :=
  (ϱ.stepOpt σ).withFluct (ϱ.stepOptFluct σ) (measurable_stepOptFluct σ)

section Reading

variable (A) (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index)
  (y : (ϱ.term p.1).stepTermField c (σ.componentForm p.1) (σ.setting p.1)
    p.2.region p.2.R p.2.newΛ)

/-- Core `lem:step-term` records the new outer variable at index `n + 1`. -/
theorem stepOptReading_self :
    stepOptReading A (some σ) p y (n + 1) =
      CoreTerm.fluctForm hk _ (CoreTerm.stepTermAout y) :=
  Function.update_self ..

/-- At every other index the reading in Core `lem:step-term` is inherited at the base point. -/
theorem stepOptReading_of_ne {i : ℕ} (hi : i ≠ n + 1) :
    stepOptReading A (some σ) p y i =
      A p.1 ((ϱ.term p.1).stepTermBase c (σ.componentForm p.1) (σ.setting p.1)
        p.2.region p.2.R p.2.newΛ y) i :=
  Function.update_of_ne hi ..

end Reading

end Density

variable [CompactSpace G.carrier]

section Transfer

variable {t : CoreTerm C G n} {A : t.Field → ScaleForms N C.size}
  {f : t.ComponentForm}

namespace DensityTerm.ComponentForm

/-- Locality on fibres in Core `def:density`(iv) is preserved if the new fields are
constant on each fibre. -/
theorem StateLocal.withFluct (h : f.StateLocal) (hA : Measurable A)
    (hl : ∀ x y, (f.split x).2 = (f.split y).2 → A x = A y) :
    StateLocal (t := t.withFluct A hA) f where
  data_eq := h.data_eq
  data_congr := h.data_congr
  fluct_eq := hl
  pending_eq := h.pending_eq

/-- Component locality for Core `def:preparatory-tests`(iv) is preserved if each bond
reads only the components it meets. -/
theorem ComponentLocal.withFluct (h : f.ComponentLocal) (hA : Measurable A)
    (hl : ∀ x y j (hj : j ≤ C.k) (b : Fin 4 × Site (C.cellNum j)), f.AgreeAt x y hj b →
      C.latticeForm (A x) j b.1 b.2 = C.latticeForm (A y) j b.1 b.2) :
    ComponentLocal (t := t.withFluct A hA) f :=
  ⟨h.data_eq, hl⟩

end DensityTerm.ComponentForm

namespace CoreTerm

/-- Averaging off the domains in Core `lem:step-term` is a condition on data. -/
theorem HasAveragedData.withFluct {κ : ℝ} {hr : G.IsLogRadius κ} (h : t.HasAveragedData hr)
    (hA : Measurable A) : (t.withFluct A hA).HasAveragedData hr :=
  ⟨h.hasAveragedData, h.data_self⟩

/-- The last stage field in Core `thm:r-operation` is formed from the data. -/
theorem HasStageField.withFluct {P : ROperationParams} {𝔫 : StageNumbers C G}
    (h : t.HasStageField P 𝔫) (hA : Measurable A) :
    (t.withFluct A hA).HasStageField P 𝔫 := h

variable [NeZero N] {c : DensityConstants C G}

/-- The history and test support of Core `def:density`(iv) are unchanged. -/
theorem HasHistorySupport.withFluct (h : t.HasHistorySupport c)
    (hA : Measurable A) : (t.withFluct A hA).HasHistorySupport c := h

/-- The tests of the fresh density in Core `lem:box-tests` are unchanged. -/
theorem HasFreshTests.withFluct {P : OperationParams} (h : t.HasFreshTests c P)
    (hA : Measurable A) : (t.withFluct A hA).HasFreshTests c P := h

end CoreTerm

end Transfer

variable [NeZero N]

namespace Density

variable {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- The fields of Core `lem:step-term` are constant on each fibre of the fresh form.
The split stores both the old fibre and the new outer variable. -/
theorem stepOptFluct_eq_of_split_eq (a : ℝ) (σ : Option (ϱ.StepData c hk))
    (p : (ϱ.stepOpt σ).Index) (x y : ((ϱ.stepOpt σ).term p).Field)
    (h : ((stepOptComponentForm a σ p).split x).2 = ((stepOptComponentForm a σ p).split y).2) :
    ϱ.stepOptFluct σ p x = ϱ.stepOptFluct σ p y := by
  cases σ with
  | none => exact p.elim
  | some σ =>
    obtain ⟨hφ, -, hA⟩ := (CoreTerm.stepTermSplit_snd_eq_iff p.2.newΛ_choice.le).1 h
    exact congrArg₂ (fun φ A ↦ Function.update
      ((ϱ.term p.1).fluct ((σ.componentForm p.1).fibrePoint φ 1)) (n + 1)
      (CoreTerm.fluctForm hk _ A)) hφ hA

/-- At scale `n` the split of Core `lem:step-term` assigns each outer variable to the
component its bond meets. Off the outer bonds the variable is extended by zero. -/
theorem stepOptReading_self_eq_of_agreeAt (A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size)
    (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index) (x y : ((ϱ.step σ).term p).Field)
    (b : Fin 4 × Site (C.cellNum n)) (h : (stepComponentForm σ p).AgreeAt x y hk.le b) :
    C.latticeForm (stepOptReading A (some σ) p x) n b.1 b.2 =
      C.latticeForm (stepOptReading A (some σ) p y) n b.1 b.2 := by
  rw [Scales.latticeForm_apply hk.le, Scales.latticeForm_apply hk.le,
    stepOptReading_self A σ p x, stepOptReading_self A σ p y,
    CoreTerm.fluctForm_centre, CoreTerm.fluctForm_centre]
  by_cases hb : C.unitBond n hk b ∈
      (Label.StepChoice.ofCascade p.2.region p.2.R p.2.newΛ).outerBonds p.2.newΛ
  · have hX := (ϱ.term p.1).stepVarComponent_mem_largeComponents c (σ.setting p.1)
      p.2.newΛ_choice.le (.inr (.inr ⟨_, hb⟩))
    have hbX := ((ϱ.term p.1).stepVarComponent_inr_inr_eq_iff c (σ.setting p.1)
      p.2.region p.2.R p.2.newΛ hX).1 rfl
    rw [Equiv.symm_apply_apply] at hbX
    have he := ((CoreTerm.stepTermSplit_snd_apply_eq_iff p.2.newΛ_choice.le
      (X := ⟨_, hX⟩)).1 (h ⟨_, hX⟩ hbX)).2.2 ⟨_, hb⟩ rfl
    rw [Scales.fluctOnBonds_of_mem _ hb, Scales.fluctOnBonds_of_mem _ hb, he]
  · rw [Scales.fluctOnBonds_of_notMem _ hb, Scales.fluctOnBonds_of_notMem _ hb]

/-- At all scales the variables read by Core `def:preparatory-tests`(iv) respect agreement
on the components met by the bond, provided the previous fields did. -/
theorem stepOptFluct_eq_of_agreeAt (a : ℝ) (σ : Option (ϱ.StepData c hk))
    (hf : ∀ τ ∈ σ, ∀ i, (τ.componentForm i).ComponentLocal)
    (p : (ϱ.stepOpt σ).Index) (x y : ((ϱ.stepOpt σ).term p).Field)
    (j : ℕ) (hj : j ≤ C.k) (b : Fin 4 × Site (C.cellNum j))
    (h : (stepOptComponentForm a σ p).AgreeAt x y hj b) :
    C.latticeForm (ϱ.stepOptFluct σ p x) j b.1 b.2 =
      C.latticeForm (ϱ.stepOptFluct σ p y) j b.1 b.2 := by
  rw [← stepOptReading_eq_stepOptFluct]
  cases σ with
  | none => exact p.elim
  | some σ =>
    by_cases hjn : j = n
    · subst j
      exact stepOptReading_self_eq_of_agreeAt _ σ p x y b h
    have hi : j + 1 ≠ n + 1 := Nat.succ_ne_succ_iff.mpr hjn
    have he := (componentLocal_stepComponentForm σ p (hf σ rfl p.1)).outerVariables_eq
      x y j hj b h
    change C.latticeForm (((ϱ.step σ).term p).fluct x) j b.1 b.2 =
      C.latticeForm (((ϱ.step σ).term p).fluct y) j b.1 b.2 at he
    rw [Scales.latticeForm_apply hj, Scales.latticeForm_apply hj] at he
    rw [Scales.latticeForm_apply hj, Scales.latticeForm_apply hj,
      stepOptReading_of_ne _ σ p x hi, stepOptReading_of_ne _ σ p y hi]
    exact he

end Density

omit [NeZero N] in
/-- Cutting the record after Core `thm:r-operation`(v) preserves equality on fibres. -/
theorem DensityTerm.ComponentForm.StateLocal.outerFluct {t : CoreTerm C G n}
    {f : t.ComponentForm} (h : f.StateLocal) :
    StateLocal (t := t.withFluct (fun x ↦ t.label.outerFluct (t.fluct x))
      (t.label.measurable_outerFluct.comp t.measurable_fluct)) f :=
  h.withFluct _ fun x y he ↦ congrArg t.label.outerFluct (h.fluct_eq x y he)

omit [NeZero N] in
/-- Restricting to the outer bonds after Core `thm:r-operation`(v) preserves component
locality since the cut is fixed by the label. -/
theorem DensityTerm.ComponentForm.ComponentLocal.outerFluct {t : CoreTerm C G n}
    {f : t.ComponentForm} (h : f.ComponentLocal) :
    ComponentLocal (t := t.withFluct (fun x ↦ t.label.outerFluct (t.fluct x))
      (t.label.measurable_outerFluct.comp t.measurable_fluct)) f := by
  refine h.withFluct _ fun x y j hj b hb ↦ ?_
  have he := h.outerVariables_eq x y j hj b hb
  rw [CoreTerm.outerVariables_eq_latticeForm, CoreTerm.outerVariables_eq_latticeForm] at he
  simp only [Scales.latticeForm_apply hj, Label.outerFluct] at he ⊢
  rw [he]

/-! ### The run of the operations -/

variable (C G) in
/-- **The data of a run of the construction on a cube system** (Core, `thm:inductive`; [WL]
`def:construction`): the constants of the densities, the constants `δ̄_j` of
`prop:history-regular`, the numbers `O` of `lem:old-tests` and the factor `K_m` of the second
threshold `ϑ_n / K_m` of `def:step-regions`(vi) (with which the step data are chosen,
`RunData.stepData`), and the condition `L ≥ 28` of the operation.  The data of the `𝐑`-operation
of every order (depth, width, thresholds `δ'_j`, `β`, `M₀`, `a_⋆`) and the smallness `s` of the box
measures are those of the constants (`DensityConstants.op`, `DensityConstants.boxSmallness`),
which the histories read (`def:history`(iii)(c)); `RunData.op` and `RunData.s` name them.  For
the run of a tube they are pinned by `ParameterConstants.TubeSetting.IsRunData`, and in the
construction of [WL] the smallness `s`, the numbers `M₀` and the constant `β` of the operation by
`RunData.HasCoreNumbers`. -/
structure RunData where
  /-- The constants of the densities. -/
  c : DensityConstants C G
  /-- The constants `δ̄_j` of `prop:history-regular`. -/
  δ : ℕ → ℝ
  /-- The numbers of `lem:old-tests`. -/
  O : OldTestsConstants
  /-- The factor `K_m` of the second threshold `ϑ_n / K_m` of `def:step-regions`(vi). -/
  Km : ℝ≥0∞
  /-- `L ≥ 28`, the condition of the operation on the blocking factor. -/
  hL : 28 ≤ C.L

namespace RunData

variable (𝔇 : RunData C G)

/-- The data of the `𝐑`-operation of the order `j`: those of the constants. -/
abbrev op (j : ℕ) : ROperationParams := 𝔇.c.op j

/-- The smallness `s` of the critical sets of the box measures: that of the constants. -/
abbrev s : ℝ := 𝔇.c.boxSmallness

/-- **The step data of the construction for a density** (Core, `lem:step-term`; [WL]
`def:construction`): step data with the numbers `O` and `K_m` of the run, the coupling `g_n`, the
supports `Label.stepSupport`, `ε̂ = max {ε_n, δ̄_n}` and the component forms `f` of the terms
(`Density.constructionStepData`), if there are any. -/
def stepData {n : ℕ} {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) : Option (ϱ.StepData 𝔇.c hk) :=
  ϱ.constructionStepData 𝔇.c hk 𝔇.O 𝔇.Km 𝔇.δ f

/-- **The step data chosen by the run are of the construction**, with the numbers `O`, `K_m` and
`δ̄` of the run. -/
theorem isConstruction_of_mem_stepData {n : ℕ} {ϱ : Density C G n}
    {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k}
    {σ : ϱ.StepData 𝔇.c hk} (h : σ ∈ 𝔇.stepData f hk) :
    σ.O = 𝔇.O ∧ σ.Km = 𝔇.Km ∧ σ.IsConstruction 𝔇.δ f :=
  Density.isConstruction_of_mem_constructionStepData h

/-- **The step data chosen by the run carry the given component forms** (Core `def:density`(iv);
`Density.StepData.IsConstruction.componentForm_eq`). -/
theorem componentForm_eq_of_mem_stepData {n : ℕ} {ϱ : Density C G n}
    {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {σ : ϱ.StepData 𝔇.c hk} (h : σ ∈ 𝔇.stepData f hk) (i : ϱ.Index) :
    σ.componentForm i = f i :=
  (𝔇.isConstruction_of_mem_stepData h).2.2.componentForm_eq i

variable {ϱ : Density C G n}

/-- **The fresh density `F T ϱ`** of a step of the construction (Core, `thm:step-density`,
`thm:r-operation`: "the fresh density of the construction"; [WL] `eq:history-factor`): the step `T`
with the step data of the construction (`stepData`) and the factor `F` of the coefficient `a`
(`Density.mulFactor`, which reads the cut-off function `φ_{n+1}` of the new label,
`Density.historyFactor_term_step`). Record the outer fields before the operation. -/
abbrev fresh {n : ℕ} {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (a : ℝ) : Density C G (n + 1) :=
  (ϱ.stepOptWithFluct (𝔇.stepData f hk)).mulFactor a

/-- The outer fields on the fresh terms of the run, before Core `def:r-operation`. -/
def freshReading (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (a : ℝ)
    (A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size) :
    ∀ p, ((𝔇.fresh f hk a).term p).Field → ScaleForms N C.size :=
  Density.stepOptReading A (𝔇.stepData f hk)

/-- Fresh density of Core `lem:step-term` with its outer variable recorded before the tests. -/
def recordedFresh (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (a : ℝ) :
    Density C G (n + 1) :=
  𝔇.fresh f hk a

/-- The record available to Core `def:preparatory-tests`(iv) is the fresh reading
with the old terms' own fluctuation fields. -/
theorem fluct_recordedFresh (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (a : ℝ)
    (p : (𝔇.recordedFresh f hk a).Index) :
    ((𝔇.recordedFresh f hk a).term p).fluct =
      𝔇.freshReading f hk a (fun i ↦ (ϱ.term i).fluct) p :=
  congrFun (Density.stepOptReading_eq_stepOptFluct (𝔇.stepData f hk)).symm p

/-- The expansion of Core `lem:step-term` is unchanged before the operation. -/
theorem toDensityExpansion_recordedFresh (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (a : ℝ) : (𝔇.recordedFresh f hk a).toDensityExpansion =
      ((ϱ.stepOpt (𝔇.stepData f hk)).mulFactor a).toDensityExpansion :=
  rfl

/-- Recording in Core `lem:step-term` preserves positivity of the fresh expansion. -/
theorem isPositive_recordedFresh {f : ∀ i, (ϱ.term i).ComponentForm}
    (h : ϱ.toDensityExpansion.IsPositive) (hk : n < C.k) (a : ℝ) :
    (𝔇.recordedFresh f hk a).toDensityExpansion.IsPositive := by
  rw [toDensityExpansion_recordedFresh]
  refine Density.isPositive_mulFactor ?_ a
  cases 𝔇.stepData f hk with
  | none => exact fun p ↦ p.elim
  | some σ => exact Density.isPositive_step σ h

/-- With coefficient zero, [WL] `eq:history-factor` leaves just the recorded step. -/
theorem recordedFresh_zero (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) :
    𝔇.recordedFresh f hk 0 = (ϱ.stepOpt (𝔇.stepData f hk)).withFluct
      (ϱ.stepOptFluct (𝔇.stepData f hk)) (Density.measurable_stepOptFluct _) :=
  Density.mulFactor_zero (ϱ.stepOptWithFluct (𝔇.stepData f hk))

/-- Recording the outer variable of Core `lem:step-term` preserves the averaged data
of the step, including the field on the last layer. -/
theorem hasAveragedData_term_fresh {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    (h : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr) (a : ℝ) (i : (𝔇.fresh f hk a).Index) :
    ((𝔇.fresh f hk a).term i).HasAveragedData 𝔇.c.cubeTest.hr :=
  (Density.hasAveragedData_term_mulFactor_stepOpt h a (𝔇.stepData f hk) i).withFluct
    (Density.measurable_stepOptFluct (𝔇.stepData f hk) i)

/-- The last stage reads the averaged data of Core `lem:step-term`. -/
theorem hasStageField_recordedFresh {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    (h : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr) (a : ℝ) (P : ROperationParams)
    (g : ℕ → ℝ) (i : (𝔇.recordedFresh f hk a).Index) :
    ((𝔇.recordedFresh f hk a).term i).HasStageField P (𝔇.c.stageNumbers g) :=
  (𝔇.hasAveragedData_term_fresh (f := f) (hk := hk) h a i).hasStageField P

/-- The fresh tests of Core `lem:box-tests` still bound the integrand after recording. -/
theorem hasFreshTests_recordedFresh {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    (h : ∀ σ ∈ 𝔇.stepData f hk, σ.FactorHyp) (hw : ∀ i, (f i).HasBoundedWeight) (a : ℝ)
    {P : OperationParams} (i : (𝔇.recordedFresh f hk a).Index) :
    ((𝔇.recordedFresh f hk a).term i).HasFreshTests 𝔇.c P :=
  ((Density.hasFreshTests_term_stepOpt h
    (fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hw i) P i).mulFactor a).withFluct
    (Density.measurable_stepOptFluct (𝔇.stepData f hk) i)

/-- Component forms of Core `lem:step-term` with the original split. -/
def recordedFreshForm (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (a : ℝ) :
    ∀ i, ((𝔇.recordedFresh f hk a).term i).ComponentForm :=
  Density.stepOptComponentForm a (𝔇.stepData f hk)

/-- Marks of the fresh density for the choices in Core `thm:r-operation`. -/
def recordedFreshMarks (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le)
    (a : ℝ) : (𝔇.recordedFresh f hk a).TermMarks hk :=
  Density.stepOptIndex .historyMark 𝔥 a (𝔇.stepData f hk)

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

/-- Integrals of Core `thm:r-operation`(v) on terms admitting the construction.
The stage tests of `def:preparatory-tests`(iv) read the recorded outer variables. -/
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
operation of Core `thm:r-operation`(v). The operation keeps precisely the fresh terms
with construction data. For a history see `TubeSetting.hasROperationData_historyDensity`. -/
def recordedNext (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : Density C G (n + 1) :=
  (𝔇.recordedOperation f hk 𝔥 a).withFluct
    (fun p y ↦ ((𝔇.recordedOperation f hk 𝔥 a).term p).label.outerFluct
      (((𝔇.recordedOperation f hk 𝔥 a).term p).fluct y))
    fun _ ↦ (Label.measurable_outerFluct _).comp (CoreTerm.measurable_fluct _)

/-- Core `thm:r-operation`(v) leaves the fresh reading at the base point on the
surviving outer bonds. The base point is that of the operation on the recorded terms. -/
theorem fluct_recordedNext (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (p : (𝔇.recordedNext f hk 𝔥 a).Index) (y) :
    ((𝔇.recordedNext f hk 𝔥 a).term p).fluct y =
      ((𝔇.recordedNext f hk 𝔥 a).term p).label.outerFluct
        (𝔇.freshReading f hk a (fun i ↦ (ϱ.term i).fluct) p.1.1
          ((𝔇.recordedNextData f hk 𝔥 a p.1).basePoint y)) := by
  refine congrArg ((𝔇.recordedNext f hk 𝔥 a).term p).label.outerFluct ?_
  exact ((𝔇.recordedNextData f hk 𝔥 a p.1).fluct_rCoreTerm 𝔇.hL _ _ 𝔇.s 𝔇.c 𝔇.c.𝔱
    p.2.2.choice y).trans (congrFun (𝔇.fluct_recordedFresh f hk a p.1.1) _)

/-- Component forms after the operation of Core `thm:r-operation`(v) and the cut. -/
def recordedNextForm (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : ∀ p, ((𝔇.recordedNext f hk 𝔥 a).term p).ComponentForm :=
  Density.formWithFluct (Density.rCoreMeanFormOn (𝔇.recordedNextData f hk 𝔥 a)
    (𝔇.recordedOldComponents f hk 𝔥 a) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱)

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
  ϱ.couplings_stepOpt (𝔇.stepData f hk)

/-- Positivity is preserved by the recorded step and Core `thm:r-operation`. -/
theorem isPositive_recordedNext {f : ∀ i, (ϱ.term i).ComponentForm}
    (h : ϱ.toDensityExpansion.IsPositive) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) :
    (𝔇.recordedNext f hk 𝔥 a).toDensityExpansion.IsPositive :=
  Density.isPositive_rCoreMeanOn (𝔇.recordedNextData f hk 𝔥 a) _ _ _ _ _ _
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
    (fun i ↦ (Density.hasBoxTests_term_stepOpt _ _ i).mulFactor a) rfl p).withFluct
      ((Label.measurable_outerFluct _).comp (CoreTerm.measurable_fluct _))

/-- Averaged data are preserved through Core `lem:step-term` and `thm:r-operation`. -/
theorem hasAveragedData_term_recordedNext {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le}
    (h : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr) (a : ℝ)
    (p : (𝔇.recordedNext f hk 𝔥 a).Index) :
    ((𝔇.recordedNext f hk 𝔥 a).term p).HasAveragedData 𝔇.c.cubeTest.hr :=
  (Density.hasAveragedData_term_rCoreMeanOn (𝔇.recordedNextData f hk 𝔥 a) _ _ _ _ _ _
    (𝔇.hasAveragedData_term_fresh (f := f) (hk := hk) h a) p).withFluct
      ((Label.measurable_outerFluct _).comp (CoreTerm.measurable_fluct _))

/-- Fibre locality is preserved through Core `thm:r-operation`(v) and the cut. -/
theorem stateLocal_recordedNextForm {f : ∀ i, (ϱ.term i).ComponentForm}
    (hs : ∀ i, (f i).StateLocal) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (p : (𝔇.recordedNext f hk 𝔥 a).Index) : (𝔇.recordedNextForm f hk 𝔥 a p).StateLocal :=
  (Density.stateLocal_rCoreMeanFormOn (D := 𝔇.recordedNextData f hk 𝔥 a)
    (𝔇.stateLocal_recordedFreshForm hs hk a) p).outerFluct

/-- Component locality is preserved through Core `thm:r-operation`(v) and the cut. -/
theorem componentLocal_recordedNextForm {f : ∀ i, (ϱ.term i).ComponentForm}
    (hf : ∀ i, (f i).ComponentLocal) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (p : (𝔇.recordedNext f hk 𝔥 a).Index) :
    (𝔇.recordedNextForm f hk 𝔥 a p).ComponentLocal :=
  (Density.componentLocal_rCoreMeanFormOn (D := 𝔇.recordedNextData f hk 𝔥 a)
    (𝔇.componentLocal_recordedFreshForm hf hk a) p).outerFluct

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
