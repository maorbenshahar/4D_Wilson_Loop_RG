module

public import CoreLean.WilsonLoop.Proof.NumeratorIntegral
public import CoreLean.WilsonLoop.Proof.OuterReading

/-!
# Recording fluctuation fields on densities — Core `def:density`

## Main definitions

* `Density.withFluct` replaces the fluctuation fields in the states of a density.
* `Density.stepOptFluct` reads the step with the previous terms' own fields.
* `CoreTerm.cutOuter` and `Density.cutOuter` restrict the record to the label's outer bonds.

## Main statements

Recording preserves the expansion and commutes with the history factor. The step reading
is constant on fibres and preserves component locality for component-local input forms.
Cutting the record preserves both locality properties.

## Implementation notes

The component forms use the original split. Only the fluctuation fields change.

## References

* Core `def:density`(iv), `lem:step-term`, `def:preparatory-tests`(iv), `thm:r-operation`(v).
* [WL] `eq:history-factor`, `sec:collar-groups`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

namespace Density

/-- Record measurable fluctuation fields on each term of a density (Core `def:density`). -/
def withFluct (ϱ : Density C G n) (A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size)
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
abbrev stepOptFluct (ϱ : Density C G n) :
    (σ : Option (ϱ.StepData c hk)) → (p : (ϱ.stepOpt σ).Index) →
      ((ϱ.stepOpt σ).term p).Field → ScaleForms N C.size :=
  stepOptReading (fun i ↦ (ϱ.term i).fluct)

/-- On a term of Core `lem:step-term`, updating the old fluctuation fields gives exactly
`CoreTerm.stepFluct`. -/
theorem stepOptReading_eq_stepFluct (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index) :
    stepOptReading (fun i ↦ (ϱ.term i).fluct) (some σ) p =
      (ϱ.term p.1).stepFluct c (σ.componentForm p.1) (σ.setting p.1)
        p.2.region p.2.R p.2.newΛ := rfl

/-- With the previous term's own fields, the reading is the update of Core `lem:step-term`. -/
theorem stepOptReading_eq_stepOptFluct (σ : Option (ϱ.StepData c hk)) :
    stepOptReading (fun i ↦ (ϱ.term i).fluct) σ = ϱ.stepOptFluct σ := rfl

/-- The record of Core `lem:step-term` is measurable on each field space. -/
theorem measurable_stepOptFluct (σ : Option (ϱ.StepData c hk)) :
    ∀ p, Measurable (ϱ.stepOptFluct σ p) :=
  measurable_stepOptReading (fun i ↦ (ϱ.term i).measurable_fluct) σ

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

section Locality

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
    rw [← stepOptReading_eq_stepOptFluct, stepOptReading_eq_stepFluct σ p]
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

end Locality

section Cut

variable (t : CoreTerm C G n)

/-- Keep only the fluctuation fields on the outer bonds of the label after
Core `thm:r-operation`(v). -/
def CoreTerm.cutOuter : CoreTerm C G n :=
  t.withFluct (fun x ↦ t.label.outerFluct (t.fluct x))
    (t.label.measurable_outerFluct.comp t.measurable_fluct)

@[simp]
theorem CoreTerm.toDensityTerm_cutOuter : t.cutOuter.toDensityTerm = t.toDensityTerm := rfl

@[simp]
theorem CoreTerm.fluct_cutOuter (x : t.Field) :
    t.cutOuter.fluct x = t.label.outerFluct (t.fluct x) := rfl

/-- Apply the cut of Core `thm:r-operation`(v) separately to each term's record. -/
def Density.cutOuter (ϱ : Density C G n) : Density C G n :=
  { ϱ with term i := (ϱ.term i).cutOuter }

@[simp]
theorem Density.couplings_cutOuter (ϱ : Density C G n) :
    ϱ.cutOuter.couplings = ϱ.couplings := rfl

@[simp]
theorem Density.toDensityExpansion_cutOuter (ϱ : Density C G n) :
    ϱ.cutOuter.toDensityExpansion = ϱ.toDensityExpansion := rfl

@[simp]
theorem Density.fluct_term_cutOuter (ϱ : Density C G n) (i : ϱ.Index) (x : (ϱ.term i).Field) :
    (ϱ.cutOuter.term i).fluct x = (ϱ.term i).label.outerFluct ((ϱ.term i).fluct x) :=
  (ϱ.term i).fluct_cutOuter x

end Cut

variable [CompactSpace G.carrier] {t : CoreTerm C G n}

/-- Cutting the record after Core `thm:r-operation`(v) leaves the averaged data unchanged. -/
theorem CoreTerm.HasAveragedData.cutOuter {κ : ℝ} {hr : G.IsLogRadius κ}
    (h : t.HasAveragedData hr) : t.cutOuter.HasAveragedData hr :=
  h.withFluct _

/-- The cut preserves the history and test support of Core `def:density`(iv). -/
theorem CoreTerm.HasHistorySupport.cutOuter [NeZero N] {c : DensityConstants C G}
    (h : t.HasHistorySupport c) : t.cutOuter.HasHistorySupport c :=
  h.withFluct _

namespace DensityTerm.ComponentForm

variable {f : t.ComponentForm}

/-- Cutting the record after Core `thm:r-operation`(v) preserves equality on fibres. -/
theorem StateLocal.cutOuter (h : f.StateLocal) : StateLocal (t := t.cutOuter) f :=
  h.withFluct _ fun x y he ↦ congrArg t.label.outerFluct (h.fluct_eq x y he)

/-- Restricting to the outer bonds after Core `thm:r-operation`(v) preserves component
locality since the cut is fixed by the label. -/
theorem ComponentLocal.cutOuter (h : f.ComponentLocal) :
    ComponentLocal (t := t.cutOuter) f := by
  refine h.withFluct _ fun x y j hj b hb ↦ ?_
  have he := h.outerVariables_eq x y j hj b hb
  rw [CoreTerm.outerVariables_eq_latticeForm, CoreTerm.outerVariables_eq_latticeForm] at he
  simp only [Scales.latticeForm_apply hj, Label.outerFluct] at he ⊢
  rw [he]

/-- Fibre locality for the explicit outer record of Core `thm:r-operation`(v). -/
theorem StateLocal.outerFluct (h : f.StateLocal) :
    StateLocal (t := t.withFluct (fun x ↦ t.label.outerFluct (t.fluct x))
      (t.label.measurable_outerFluct.comp t.measurable_fluct)) f :=
  h.cutOuter

/-- Component locality for the explicit outer record of Core `thm:r-operation`(v). -/
theorem ComponentLocal.outerFluct (h : f.ComponentLocal) :
    ComponentLocal (t := t.withFluct (fun x ↦ t.label.outerFluct (t.fluct x))
      (t.label.measurable_outerFluct.comp t.measurable_fluct)) f :=
  h.cutOuter

end DensityTerm.ComponentForm

end CoreLean.WilsonLoop
