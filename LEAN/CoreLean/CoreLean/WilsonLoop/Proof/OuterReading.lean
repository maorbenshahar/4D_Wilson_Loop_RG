module

public import CoreLean.WilsonLoop.Core.StepState
public import CoreLean.WilsonLoop.Proof.ChainRunSetting
public import CoreLean.WilsonLoop.Proof.DressedFormTransfer
public import CoreLean.WilsonLoop.Proof.DressedLoopRun
import CoreLean.NearDataGeom
import CoreLean.WilsonLoop.Core.BoxWeightLocality
import CoreLean.WilsonLoop.Core.RelicLayer
import CoreLean.WilsonLoop.Proof.RunOuterVariables

/-!
# Reading the outer fields of a raw term — [WL] `sec:collar-groups`

## Main definitions

`RunData.outerReading` records the outer coordinates of the steps on the field space of each
term. Its value and measurability proof are arguments to `CoreTerm.withFluct` for evaluating
forms on a copy of the term. The run itself is unchanged.

## Main statements

* `RunData.outerReading_eq_zero` shows that the reading vanishes on a term without large fields.
* `RunData.fluct_run_eq_zero` shows that initially zero fluctuation fields stay zero
  in the present raw run.
* `ParameterConstants.ChainRunSetting.eq_of_isEndpointFormOf_of_backgroundField_eq` shows
  that on the support of a raw term a loop with an endpoint form takes the same value
  at any two fields with the same background.

The last two statements describe a limitation of the present raw run. They hold only because
the state omits the outer variable `A'^out` of each step. In [WL] `def:dressed-loop` and
`sec:old-regions`, insertions of attached groups read the outer fields. Once the run records
`A'^out`, both statements fail in general on non-flat terms.

## Implementation notes

At step `j → j + 1`, `RunData.outerReading` stores the outer coordinate `A'_j` of that step
at index `j + 1` in `ScaleForms`, on bonds of length `L ^ j`. After the operation we cut the
reading using the new label. Bonds meeting a relic of order `j + 1` are excluded at that
index since their outer variables are pending (Core `thm:r-operation`(v)).
On `𝓑_j`, [WL] `eq:slot-values` evaluates `σ_j` at the current
background using `A'_j`, the boundary field `h_j` and the factor `θ_b`. The reading carries
neither `h_j` nor `θ_b` and does not compute this slot value.

## References

* [WL] `def:dressed-loop`, `sec:collar-groups`, `sec:old-regions`, `eq:slot-values`.
* Core `def:label`, `def:step-operation`, `lem:step-term`, `def:r-operation`, `thm:r-operation`(v).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

section Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ}

/-- Cut the stored fields to the outer bonds of the label ([WL] `sec:collar-groups`).
At index `1 ≤ i ≤ n` keep the bonds with at least one end outside `Λᵢ` and neither end
in any relic of order `i` (Core `def:label`, `thm:r-operation`(v)). The step field itself
is extended by zero off the bonds of the step by `CoreTerm.fluctForm`. -/
def Label.outerFluct (ℓ : Label C n) (A : ScaleForms N C.size) : ScaleForms N C.size :=
  fun i μ x ↦
    if (1 ≤ i ∧ i ≤ n) ∧ ¬ (x ∈ ℓ.Λ i ∧ x + C.L ^ (i - 1) • unit _ μ ∈ ℓ.Λ i) ∧
        ¬ ∃ r ∈ ℓ.relicsAt i, x ∈ r.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ r.2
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
  refine ite_eq_right fun ⟨hi, hx, _⟩ ↦ hx ?_
  rw [Label.eq_top_iff.1 h i hi.2]
  exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩

/-- The outer variable of the step to `i` is cut on every bond meeting a relic of order
`i` (Core `thm:r-operation`(v), [WL] `sec:old-regions`). -/
theorem Label.outerFluct_eq_zero_of_relic {ℓ : Label C n} (A : ScaleForms N C.size)
    {i : ℕ} {Y : Finset (Site C.size)} (hr : (i, Y) ∈ ℓ.relics) {μ : Fin 4} {x : Site C.size}
    (hx : x ∈ Y ∨ x + C.L ^ (i - 1) • unit _ μ ∈ Y) :
    ℓ.outerFluct A i μ x = 0 := by
  exact ite_eq_right fun ⟨_, _, h⟩ ↦ h ⟨(i, Y), Label.mem_relicsAt.mpr ⟨hr, rfl⟩, hx⟩

/-- On a formed label, every bond meeting a relic loses its outer coordinate through
the relic's order (Core `def:label`, `thm:r-operation`(v)). At earlier indices both ends
lie in the small-field region by `lem:relic-reach`(i). -/
theorem Label.Formation.outerFluct_eq_zero_of_relic {ℓ : Label C n} (f : ℓ.Formation)
    (A : ScaleForms N C.size) {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics)
    {i : ℕ} (hi : i ≤ r.1) {μ : Fin 4} {x : Site C.size}
    (hx : x ∈ r.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ r.2) :
    ℓ.outerFluct A i μ x = 0 := by
  rcases hi.eq_or_lt with rfl | hi
  · exact Label.outerFluct_eq_zero_of_relic A hr hx
  refine ite_eq_right fun ⟨_, h, _⟩ ↦ h ?_
  have hΛ : ℓ.Ω r.1 ⊆ ℓ.Λ i :=
    (ℓ.toDomainSeq.Ω_anti hi).trans (ℓ.Ω_succ_subset_Λ i)
  have hnear {a b : Site C.size} (hb : b ∈ r.2)
      (hab : Blocks.dinf a b ≤ C.M * C.R r.1 * C.L ^ r.1) : a ∈ ℓ.Ω r.1 :=
    (f.distGE_relic_compl r hr).mem_of_dinf_le (C.one_le_M_mul_R_mul_pow r.1) hb hab
  have hd := (RetainedSmallField.dinf_add_nsmul_unit_le x (C.L ^ (i - 1)) μ).trans
    ((Nat.pow_le_pow_right C.L_pos (by omega : i - 1 ≤ r.1)).trans (C.pow_le_M_mul_R_mul_pow _))
  rcases hx with hx | hx
  · exact ⟨hΛ (ℓ.relic_subset_Ω r hr hx), hΛ (hnear hx (by rwa [Blocks.dinf_comm]))⟩
  · exact ⟨hΛ (hnear hx hd), hΛ (ℓ.relic_subset_Ω r hr hx)⟩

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

namespace RunData

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
variable (𝔇 : RunData C G) {ϱ : Density C G n}

/-- The outer fields on the fresh terms of the run, before Core `def:r-operation`. -/
def freshReading (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (a : ℝ)
    (A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size) :
    ∀ p, ((𝔇.fresh f hk a).term p).Field → ScaleForms N C.size :=
  Density.stepOptReading A (𝔇.stepData f hk)

/-- Read the fresh fields at the base point of Core `def:r-operation`, then keep only
the outer bonds of the resulting label. In particular the reading vanishes on bonds
with both ends in the new small-field region. -/
def nextReading (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size) (p : (𝔇.next f hk 𝔥 a).Index)
    (y : ((𝔇.next f hk 𝔥 a).term p).Field) : ScaleForms N C.size :=
  ((𝔇.next f hk 𝔥 a).term p).label.outerFluct
    (𝔇.freshReading f hk a A p.1.1 ((𝔇.nextData f hk 𝔥 a p.1).basePoint y))

/-- The reading after Core `def:r-operation` is measurable if the old reading is. -/
theorem measurable_nextReading (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) {A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size}
    (hA : ∀ i, Measurable (A i)) (p) : Measurable (𝔇.nextReading f hk 𝔥 a A p) :=
  (Label.measurable_outerFluct _).comp
    ((Density.measurable_stepOptReading hA (𝔇.stepData f hk) p.1.1).comp
      ((𝔇.nextData f hk 𝔥 a p.1).measurable_basePoint _ _))

variable {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)

/-- The outer coordinates of [WL] `sec:collar-groups` as measurable functions of the
fields along a run. At order zero no step has contributed an outer coordinate. -/
def outerReading : (n : ℕ) → (h : n ≤ C.k) →
    {A : ∀ i, ((𝔇.run f₀ a n h).term i).Field → ScaleForms N C.size // ∀ i, Measurable (A i)}
  | 0, _ => ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const⟩
  | n + 1, h =>
    ⟨𝔇.nextReading _ h _ (a n) (outerReading n (Nat.le_of_succ_le h)).1,
      𝔇.measurable_nextReading _ h _ (a n) (outerReading n (Nat.le_of_succ_le h)).2⟩

/-- On terms without large fields the reading of [WL] `sec:collar-groups` vanishes. -/
theorem outerReading_eq_zero (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index)
    (hi : ((𝔇.run f₀ a n h).term i).label = Label.top C n h) (y) :
    (𝔇.outerReading f₀ a n h).1 i y = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact Label.outerFluct_eq_zero _ hi _

/-- Initially zero fluctuation fields stay zero in the present raw run. Both
`CoreTerm.stepTerm` and `CoreTerm.newStepTerm` copy the old fluctuation fields at
`stepTermBase` without recording `A'^out`. The operation copies them at `basePoint`.

The Core's step (`def:step-operation`, `lem:step-term`) adds `A'^out` at the new scale,
as `CoreTerm.stepNewTerm` does by `CoreTerm.stepFluct_self`. Once the run records this
variable, the conclusion is false in general for non-flat terms. -/
theorem fluct_run_eq_zero (h₀ : ∀ i x, (ϱ₀.term i).fluct x = 0) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index) (x),
      ((𝔇.run f₀ a n h).term i).fluct x = 0
  | 0, _ => h₀
  | n + 1, h => fun i x ↦ by
    have hfresh : ∀ p y,
        ((𝔇.fresh (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h (a n)).term p).fluct y = 0 :=
      fun p ↦ Density.forall_term_stepOpt (p := fun T ↦ ∀ y, T.fluct y = 0)
        (fun σ _ p y ↦ fluct_run_eq_zero h₀ n (Nat.le_of_succ_le h) p.1 _) p
    exact ((𝔇.nextData _ h _ (a n) i.1).fluct_rCoreTerm 𝔇.hL _ _ 𝔇.s 𝔇.c 𝔇.c.𝔱
      i.2.2.choice x).trans (hfresh _ _)

end RunData

namespace ParameterConstants.ChainRunSetting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
  {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Λ : ℝ}
  (Z : PC.ChainRunSetting G P eMc O Hc) (c : DressedRunConstants Λ PC.A₁ PC.p₀)
  {q : ℕ} (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
  (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (hG : G.LieInput)
  (κ₀ : ℂ) (n : ℕ) (hn : n ≤ Z.k)

/-- On the support of a term of the present raw run, a loop with an endpoint form is
constant on each fibre of the background. This restriction holds only because the raw
state omits `A'^out`, so its outer variables vanish.

In [WL] `def:dressed-loop` and `sec:old-regions`, insertions of attached groups read the
outer fields. Once the run records `A'^out`, the conclusion is false in general for
non-flat terms. To let forms read the stored coordinates now, we evaluate them on a copy
of the term made with `CoreTerm.withFluct` and `RunData.outerReading`. -/
theorem eq_of_isEndpointFormOf_of_backgroundField_eq (i : (Z.density n hn).Index)
    {F : FullDressedLoopForm ((Z.density n hn).term i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim)} {W' : ((Z.density n hn).term i).Field → ℂ}
    (h : F.IsEndpointFormOf (fun j ↦ E.loops[j].2.toUnitaryRep)
      c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀ W')
    {x y : ((Z.density n hn).term i).Field}
    (hx : ((Z.density n hn).term i).integrand x ≠ 0)
    (hy : ((Z.density n hn).term i).integrand y ≠ 0)
    (hU : ((Z.density n hn).term i).backgroundField x =
      ((Z.density n hn).term i).backgroundField y) :
    W' x = W' y := by
  rw [h.value_eq x hx, h.value_eq y hy]
  refine DressedLoopForm.value_congr _ _ _ _ _ hU ?_
  have hzero := RunData.outerVariables_run_eq_zero Z.runData
    (Density.initialForm (Z.setting.parameterSystem Z.run.x).coupling)
    (fun _ ↦ Density.outerVariables_initialTerm _)
    (TubeSetting.historyCoeff Z.run.β Z.run.x) n hn i
  exact (hzero x).trans (hzero y).symm

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
