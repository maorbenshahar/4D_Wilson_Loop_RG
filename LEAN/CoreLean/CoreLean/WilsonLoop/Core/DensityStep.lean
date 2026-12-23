import CoreLean.WilsonLoop.Core.FirstStepRegular
import CoreLean.WilsonLoop.Core.StepSupport
import CoreLean.WilsonLoop.Core.StepTermIdentity
import CoreLean.WilsonLoop.Core.StepTermIndex

/-!
# The step on a density, `T ϱ_n` — `thm:step-density`, `lem:step-term`, `eq:step-term`

Core `thm:step-density` (`Continuum Limit Drafts/BALABAN_CORE.tex`) lets `T ϱ_n` be "the image of
`ϱ_n` under the average `V_n ↦ M(V_n)`", and `lem:step-term` writes the image of each term of
`ϱ_n` as a sum of terms of the order `n + 1`, one for each region `Ω_{n+1}`, set `𝖱` and union
`Λ_{n+1}` (`eq:step-term`).  [WL] `thm:densities` and `def:construction` use it in
`ϱ_{n+1} = 𝐑 F_{n+1} T ϱ_n`.  This file defines `T ϱ_n` as a density (`Density`, data), whose terms
are the new terms `CoreTerm.stepTerm` of `Core/StepTermDensity.lean`, and states its
characterising properties: its measure is the image of the measure of `ϱ_n` under the average
(`eq:step-term`), it is positive, and it has the total mass of `ϱ_n`.

## Main definitions

* `CoreTerm.newStepTerm`: the new term of `(Ω_{n+1}, 𝖱, Λ_{n+1})`, defined with no hypothesis;
  it is `CoreTerm.stepTerm` whenever the integrand of the latter is Borel
  (`newStepTerm_eq_stepTerm`), which holds for a term of a density under the hypotheses of
  `prop:boundary-change` (`CoreTerm.measurable_stepTermIntegrand`).
* `CoreTerm.StepTermHyp`: the hypotheses of `lem:step-term` for one term; it extends
  `CoreTerm.StepFactorHyp`, those with which the step carries a bounded factor.
* `Density.StepData`: the data of the step on a density: the numbers `O` of `lem:old-tests`, the
  factor `K_m ≥ 1` of the threshold `ϑ_n / K_m` of the regions `Λ_{n+1}` (`StepData.threshold`),
  and for each term a component form and a setting of `thm:step-identity` with its reference
  families; `Density.StepData.IsConstruction`: the settings of the Core's construction (coupling
  `g_n`, supports `Label.stepSupport`, `ε̂ = max {ε_n, δ̄_n}`); `Density.StepData.Hyp`: the
  hypotheses of `lem:step-term` for every term.
* `Density.step ϱ σ`: **`T ϱ_n`**, the density of the order `n + 1` whose terms are the new terms
  of the terms of `ϱ_n`, with the couplings of `ϱ_n`.

## Main statements

* `CoreTerm.isPositive_newStepTerm`, `Density.isPositive_step`: the new terms of a positive term
  of a density are positive (Core, `thm:inductive`(i), "The positivity of the terms").
* `CoreTerm.isCutoff_newStepTerm`, `Density.isCutoff_term_step`: the new terms carry the cut-off
  function `φ_{n+1} = Label.cutoff` of their label (Core, `def:density`(i), the proof of
  `thm:step-density`, "The weight of the action").
* `CoreTerm.StepTermHyp.complexIntegral_eq_sum`: **`eq:step-term`** for one term, with the new
  terms `newStepTerm` and the sum over `Label.StepTermIndex` (`Core/StepTermIndex.lean`), the
  triples `(Ω_{n+1}, 𝖱, Λ_{n+1})` whose `Λ_{n+1}` is a region of the cascade; the terms of the other
  unions vanish (`CoreTerm.complexIntegral_newStepTerm_eq_zero_of_notMem_cascadeRegions`).
* `CoreTerm.StepTermHyp.map_toMeasure_eq_sum`: the image of the measure of a positive term under
  the average is the sum of the measures of its new terms (`eq:step-term`, measure form).
* `Density.StepData.Hyp.toMeasure_step`: **`T ϱ_n` is the image of `ϱ_n` under the average**
  (Core, `thm:step-density`, "Let `T ϱ_n` be the image of `ϱ_n` under the average", with
  `eq:step-term`).
* `Density.StepData.Hyp.toMeasure_step_apply_univ`: `T ϱ_n` has the total mass of `ϱ_n`.
* `DensityConstants.minimiserSetting`: the setting of `thm:minimiser` for constants of densities.
* `Density.StepData.exists_isConstruction`: the step data of the construction exist under the
  Core's hypotheses on the numbers.
* `Density.StepData.IsConstruction.sites_eq_empty`: at the order `0` the support of the region
  `Ω₁ = ∅` is empty, for all such step data.
* `Density.StepData.IsConstruction.isRegularData_term_step`: the data of the terms of `T ϱ_n` are
  regular on the supports `W⁺` of their labels, at the fields of their history sets.
* `Density.IsDensity.stepData_hyp`, `Density.IsDensity.toMeasure_step`: the same for a density of
  the Core and the step data of the construction, with `Φ` bounded
  (`IsDensity.exists_norm_expExponent_le`) and the regularity of the data (`prop:history-regular`(i)
  at the orders `n ≥ 1`, `lem:old-tests`(i) at the order `0`) discharged; the gauge invariance of
  `Φ` on the fibres is assumed.

## Implementation notes

* **Total definitions.**  `CoreTerm.stepTerm` takes the measurability of its integrand as an
  argument; it holds under the hypotheses of `prop:boundary-change`, not for every term.  The new
  term `newStepTerm` takes the integrand where it is Borel and `0` otherwise
  (`stepTermOfIntegrand`), so that the step is defined for every density and every choice of the
  data.  Its label, fields, measure, block field and state are those of `stepTerm` with no
  hypothesis.
* **What the characterisation reads.**  Users of `T ϱ_n` should use `toMeasure_step` (the image
  measure), `isPositive_step` and the term-level `eq:step-term`
  (`StepTermHyp.complexIntegral_eq_sum`), not the unfolding of `Density.step`.
* **The data of the step.**  The numbers of `thm:minimiser` are those of the density constants;
  the threshold is `ϑ_n / K_m`.  The setting of `thm:step-identity` of a term and the component
  form of its measure are chosen per term, as in `Density.rOperationDensity`; the coupling, the
  supports and `ε̂` of the settings are pinned to the Core's by `StepData.IsConstruction`.  The
  measure of `T ϱ_n` does not depend on these choices (`toMeasure_step`), but its split into terms
  does, and the statements about single terms are about the step with the data of the
  construction.
* **What is still owed** (the same as for `stepTerm`, ledger): the new terms carry the action, the
  fluctuation fields and the pending variables of the old term at the base point of the fibre,
  not the action `𝒩` of `eq:step-exponent` with the local form of `𝐓_{n+1}` (the weights of the
  components, `𝔑`, `𝔚`, `𝗃_b` and the factors `𝗓_c` of `lem:jacobian-factor`), and their history
  set does not ask `def:history`(ii)(b),(c).  So no clause of `IsDensity` is claimed for
  `T ϱ_n` here; the measure is the Core's.
* **The couplings.**  `DensityCouplings` holds the couplings, the coefficients and the families of
  regular terms of all the scales, so the couplings of `T ϱ_n` are those of `ϱ_n`; that its
  families at the scale `n + 1` are `𝐄^{(n+1)}`, `𝐄^{(n+1)}_c` (`thm:step-density`(ii)) is a
  property of the construction which chooses them.

## References

* Core, `thm:step-density`, `lem:step-term` and its proof, `eq:step-term`,
  `def:step-operation`, `thm:inductive`(i).
* [WL] `thm:densities`, `def:construction`, `eq:history-factor`.
-/

open Finset MeasureTheory

open scoped ENNReal ComplexOrder

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The integrand of a new term at a real function -/

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
  (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
  (Λ : Finset (C.r (n + 1) hk).Idx)

/-- `p • 𝟏_s (c • Φ)` commutes with `ℝ → ℂ`. -/
private theorem smul_indicator_smul_ofReal {α : Type*} (p : ℝ) (s : Set α) (c Φ : α → ℝ)
    (x : α) : p • s.indicator (fun A ↦ c A • (Φ A : ℂ)) x =
      ((p • s.indicator (fun A ↦ c A • Φ A) x : ℝ) : ℂ) := by
  by_cases hx : x ∈ s <;> simp [hx, Complex.real_smul]

/-- **The integrand of a new term commutes with `ℝ → ℂ`**: at the complex function `Φ` of a real
function, it is the real integrand at `Φ` (the factors other than `Φ` are real, and the integral
over the inner variable commutes with `Complex.ofReal`, `integral_ofReal`). -/
theorem stepTermIntegrand_ofReal (Φ : GField G (C.cellNum n) → ℝ)
    (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    (Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) :
    T.stepTermIntegrand Ω R t' Λ (fun V ↦ (Φ V : ℂ)) w Vout Aout =
      (T.stepTermIntegrand (E := ℝ) Ω R t' Λ Φ w Vout Aout : ℂ) := by
  simp only [stepTermIntegrand]
  split_ifs
  · simp only [BoundaryChangeStep.regionInnerIntegral, fluctFactor, stepFluctFactor]
    rw [smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
    congr 1
    refine Eq.trans (integral_congr_ae (.of_forall fun Ain ↦ ?_)) integral_ofReal
    exact smul_indicator_smul_ofReal ..
  · simp

/-- **The integrand of a new term at a nonnegative complex function is nonnegative**
(`stepTermIntegrand_nonneg`, through `stepTermIntegrand_ofReal`). -/
theorem stepTermIntegrand_nonneg_of_complex {Φ : GField G (C.cellNum n) → ℂ} (hΦ : ∀ V, 0 ≤ Φ V)
    (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    (Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) :
    0 ≤ T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout := by
  have hre : Φ = fun V ↦ ((Φ V).re : ℂ) :=
    funext fun V ↦ Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hΦ V)
  rw [hre, stepTermIntegrand_ofReal]
  exact Complex.zero_le_real.2
    (stepTermIntegrand_nonneg (fun V ↦ (Complex.nonneg_iff.1 (hΦ V)).1) w Vout Aout)

end HistoryTests.StepIdentitySetting

/-! ### The measure of a positive term on a set -/

namespace ExpansionTerm

variable {V : Type*} [MeasurableSpace V] {u : ExpansionTerm V}

/-- **The integral of an indicator against a positive term is the measure `𝐓[F]` of the set**
(`IsPositive.complexIntegral_eq_integral`, `integral_indicator_one`). -/
theorem IsPositive.complexIntegral_indicator_one (h : u.IsPositive) {s : Set V}
    (hs : MeasurableSet s) :
    u.complexIntegral (fun v ↦ ((s.indicator 1 v : ℝ) : ℂ)) = (u.toMeasure.real s : ℂ) := by
  rw [h.complexIntegral_eq_integral (f := fun v ↦ ((s.indicator (1 : V → ℝ) v : ℝ) : ℂ))
      (Complex.measurable_ofReal.comp (measurable_one.indicator hs)).aestronglyMeasurable,
    integral_complex_ofReal, integral_indicator_one hs]

end ExpansionTerm

/-! ### The new terms of a term -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G)
  (f : t.ComponentForm) {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
  (hT : T.HasReferenceFamilies) (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
  (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx)

open scoped Classical in
/-- **The new term `T^{(n+1)}` of `(Ω_{n+1}, 𝖱, Λ_{n+1})`, with no hypothesis** (Core,
`lem:step-term`, `def:step-operation`): the term `stepTerm` with the integrand
`stepTermIntegrand` where that is Borel, and `0` otherwise (`stepTermOfIntegrand`).  For a term
of a density under the hypotheses of `prop:boundary-change` the integrand is Borel
(`measurable_stepTermIntegrand`), and the new term is `stepTerm` (`newStepTerm_eq_stepTerm`). -/
def newStepTerm : CoreTerm C G (n + 1) :=
  t.stepTermOfIntegrand c f T Ω R Λ
    (if Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ) then
      t.stepTermIntegrand c f T hT Ω R t' Λ else 0)
    (by split_ifs with h; exacts [h, measurable_const])

variable {t c f T hT Ω R t' Λ} in
/-- **The new term is `stepTerm` when the integrand of the latter is Borel.** -/
theorem newStepTerm_eq_stepTerm (hm : Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ)) :
    t.newStepTerm c f T hT Ω R t' Λ = t.stepTerm c f T hT Ω R t' Λ hm :=
  t.stepTermOfIntegrand_congr c f T Ω R Λ _ _ (ite_eq_left hm)

open scoped Classical in
/-- The integrand of the new term: `stepTermIntegrand` where it is Borel, `0` otherwise. -/
theorem integrand_newStepTerm (y : (t.newStepTerm c f T hT Ω R t' Λ).Field) :
    (t.newStepTerm c f T hT Ω R t' Λ).integrand y =
      if Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ) then
        t.stepTermIntegrand c f T hT Ω R t' Λ y else 0 := by
  split_ifs with h
  · exact congrFun (ite_eq_left h) y
  · exact congrFun (ite_eq_right h) y

variable {t c f T hT Ω R t' Λ} in
/-- The integrand of the new term is `stepTermIntegrand` when the latter is Borel. -/
theorem integrand_newStepTerm_of_measurable
    (hm : Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ))
    (y : (t.newStepTerm c f T hT Ω R t' Λ).Field) :
    (t.newStepTerm c f T hT Ω R t' Λ).integrand y = t.stepTermIntegrand c f T hT Ω R t' Λ y :=
  congrFun (ite_eq_left hm) y

variable {t c f T hT Ω R t' Λ} in
/-- The integrand of the new term vanishes when `stepTermIntegrand` is not Borel. -/
theorem integrand_newStepTerm_of_not_measurable
    (hm : ¬Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ))
    (y : (t.newStepTerm c f T hT Ω R t' Λ).Field) :
    (t.newStepTerm c f T hT Ω R t' Λ).integrand y = 0 :=
  congrFun (ite_eq_right hm) y

variable {t c f T hT Ω R t' Λ} in
/-- **The integrand of the new term of a union `Λ` which is not a region of the cascade vanishes**
(Core, `def:step-operation`: its factor `𝟏_Λ` is zero). -/
theorem integrand_newStepTerm_eq_zero_of_notMem_cascadeRegions
    (hΛ : Λ ∉ C.cascadeRegions hk Ω R) (y : (t.newStepTerm c f T hT Ω R t' Λ).Field) :
    (t.newStepTerm c f T hT Ω R t' Λ).integrand y = 0 := by
  rw [integrand_newStepTerm]
  split_ifs
  · exact congrFun (stepTermIntegrand_eq_zero_of_notMem_cascadeRegions hΛ) y
  · rfl

variable {t c f T hT Ω R t' Λ} in
/-- **The new term of a union `Λ` which is not a region of the cascade does not contribute to
`eq:step-term`** (Core, `def:step-operation`): its integrand vanishes. -/
theorem complexIntegral_newStepTerm_eq_zero_of_notMem_cascadeRegions {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hΛ : Λ ∉ C.cascadeRegions hk Ω R) (F : GField G (C.cellNum (n + 1)) → E) :
    (t.newStepTerm c f T hT Ω R t' Λ).complexIntegral F = 0 := by
  simp [ExpansionTerm.complexIntegral, integrand_newStepTerm_eq_zero_of_notMem_cascadeRegions hΛ]

/-- **The label of the new term is the label of the step** of the choice
`ofCascade Ω_{n+1} 𝖱 Λ_{n+1}`, with no hypothesis. -/
@[simp]
theorem label_newStepTerm :
    (t.newStepTerm c f T hT Ω R t' Λ).label = t.label.step (.ofCascade Ω R Λ) T.hLR :=
  rfl

/-- The fields of the new term are `(φ, V^{out}_n, W, A'^{out})`. -/
theorem field_newStepTerm :
    (t.newStepTerm c f T hT Ω R t' Λ).Field = t.stepTermField c f T Ω R Λ :=
  rfl

/-- The measure of the new term is `∏_X τ_X ⊗ Haar ⊗ Haar ⊗ Lebesgue`. -/
theorem measure_newStepTerm :
    (t.newStepTerm c f T hT Ω R t' Λ).measure = t.stepTermMeasure c f T Ω R Λ :=
  rfl

@[simp]
theorem toBlock_newStepTerm (y : (t.newStepTerm c f T hT Ω R t' Λ).Field) :
    (t.newStepTerm c f T hT Ω R t' Λ).toBlock y = t.stepTermToBlock c f T Ω R Λ y :=
  rfl

/-- **The action of the new term** is that of the old term with the cut-off function `φ_{n+1}` of
the new label (`Label.cutoff`; Core, `thm:step-density`, the proof, "The weight of the action");
its other data are not yet the action `𝒩` of `eq:step-exponent` (debt #920). -/
theorem action_newStepTerm :
    (t.newStepTerm c f T hT Ω R t' Λ).action =
      t.action.updateCutoff (n + 1) ((t.label.step (.ofCascade Ω R Λ) T.hLR).cutoff (n + 1)) :=
  rfl

/-- **The cut-off function `φ_{n+1}` of the new term is that of its label** (`Label.cutoff`), the
function which the factor `F_{n+1}` of `thm:step-density` reads (`CoreTerm.historyFactor`). -/
@[simp]
theorem cutoff_newStepTerm_succ :
    (t.newStepTerm c f T hT Ω R t' Λ).action.cutoff (n + 1) =
      (t.newStepTerm c f T hT Ω R t' Λ).label.cutoff (n + 1) :=
  TermAction.cutoff_updateCutoff_self _ _ _

/-- The cut-off functions of the other scales are those of the old term. -/
theorem cutoff_newStepTerm_of_ne {j : ℕ} (hj : j ≠ n + 1) :
    (t.newStepTerm c f T hT Ω R t' Λ).action.cutoff j = t.action.cutoff j :=
  TermAction.cutoff_updateCutoff_of_ne _ _ _ hj

/-- **The cut-off function `φ_{n+1}` of the new term is a cut-off function of its label** (Core,
`def:density`(i) at the scale `n + 1`, as the proof of `thm:step-density` chooses it): values in
`[0, 1]`, `0` outside `Λ_{n+1}`, `1` on `Λ^{∼-1}_{n+1}`. -/
theorem isCutoff_newStepTerm :
    (t.newStepTerm c f T hT Ω R t' Λ).label.IsCutoff (n + 1) hk
      ((t.newStepTerm c f T hT Ω R t' Λ).action.cutoff (n + 1)) := by
  rw [cutoff_newStepTerm_succ]
  exact Label.isCutoff_cutoff _ _ _

/-- The new term is formed from `τ_t` by the step of the choice `ofCascade Ω_{n+1} 𝖱 Λ_{n+1}`. -/
@[simp]
theorem formation_newStepTerm :
    (t.newStepTerm c f T hT Ω R t' Λ).formation =
      t.formation.step hk (.ofCascade Ω R Λ) T.hLR :=
  rfl

@[simp]
theorem history_newStepTerm :
    (t.newStepTerm c f T hT Ω R t' Λ).history = t.stepTermHistory c f T Ω R Λ :=
  rfl

/-- The data of the new term are those of the new sequence at the fibre; with the action, the
fluctuation fields and the pending variables of the old term at the base point of the fibre,
the state is not yet the Core's (debt #920). -/
@[simp]
theorem data_newStepTerm (y : (t.newStepTerm c f T hT Ω R t' Λ).Field) :
    (t.newStepTerm c f T hT Ω R t' Λ).data y = t.stepTermData c f T Ω R Λ y :=
  rfl

/-- **The background of the new term is that of its label at its data**
(`HasAxialBackground`), with no hypothesis. -/
theorem hasAxialBackground_newStepTerm :
    (t.newStepTerm c f T hT Ω R t' Λ).HasAxialBackground c c.historyTests.𝔱 :=
  fun _ _ ↦ rfl

/-! ### Positivity -/

variable {t c f T hT Ω R t' Λ} in
/-- **The new terms of a positive term are positive** (Core, `thm:inductive`(i), "The positivity
of the terms"): the reduced integrand `Φ` of a positive term is nonnegative
(`reducedIntegrand_nonneg`), and the other factors of the integrand are nonnegative
(`stepTermIntegrand_nonneg_of_complex`). -/
theorem isPositive_newStepTerm (hpos : t.IsPositive) :
    (t.newStepTerm c f T hT Ω R t' Λ).IsPositive := by
  intro y
  rw [integrand_newStepTerm]
  split_ifs
  · exact StepIdentitySetting.stepTermIntegrand_nonneg_of_complex _ _ _ _ _
      (fun _ ↦ reducedIntegrand_nonneg hpos _) _ _ _
  · exact le_rfl

/-! ### `eq:step-term` -/

/-- **The hypotheses of `lem:step-term` with which the step carries a bounded factor** ([WL]
`prop:step-identity`, `eq:carried-step`): `Φ` is bounded, the numbers satisfy the hypotheses of
`prop:boundary-change`, `Λ_n ∩ Ω₁^∼ ⊆ W(Ω_{n+1})` for every region, and `ϑ_n ≤ (π/2) C₁₂ ε_n`.
These are the clauses of `StepTermHyp` which the bound `|𝖨⟨F⟩| ≤ sup |F| 𝖨` and the identity
`T(W ϱ) = ⟨F⟩ T ϱ` use (`Core/CarriedFactor.lean`).  They do not ask the regularity of the data
(`StepTermHyp.dataRegular`). -/
structure StepFactorHyp : Prop where
  /-- `Φ` is bounded.  Assumed; the Core proves it (the proof of `lem:step-term`, "The identity of
  the step"; ledger #922; for a density, `IsDensity.exists_norm_reducedIntegrand_le`). -/
  bounded : ∃ M, ∀ x, ‖t.reducedIntegrand c x‖ ≤ M
  /-- The numbers satisfy the hypotheses of `prop:boundary-change`. -/
  boundaryChange : ∃ B : BoundaryChangeConstants,
    K.IsBoundaryChangeConstants hr hG eMc O B ∧ c.historyTests.BoundaryChangeNumbers B O n T.ε
  /-- `Λ_n ∩ Ω₁^∼ ⊆ W(Ω_{n+1})` for every region (`Label.boundaryHull`): the Core's clause
  `Λ_n ⊆ W(Ω_{n+1})` for `n ≥ 1`, and no condition for `n = 0` (`Label.boundaryHull_subset_iff`),
  where `Λ₀ = 𝕋` cannot lie in a support on which a field `V₀` with large plaquettes is regular (see
  `Label.boundaryRegion`). -/
  boundaryHull_subset : ∀ Ω, T.ContainsBoundaryHull Ω
  /-- `ϑ_n ≤ (π/2) C₁₂ ε_n`. -/
  ϑ_le : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)

variable {t c f T t'} in
/-- Under the hypotheses with which the step carries a factor, the integrand of every new term is
Borel (`measurable_stepTermIntegrand`). -/
theorem StepFactorHyp.measurable (h : t.StepFactorHyp c T) (hT : T.HasReferenceFamilies)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) :
    Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ) :=
  have ⟨_, hB, hN⟩ := h.boundaryChange
  t.measurable_stepTermIntegrand c f T hT Ω R t' Λ hB hN (h.boundaryHull_subset Ω)

/-- **The hypotheses of `lem:step-term` for a term** (Core, `lem:step-term`; the hypotheses of
`HasHistorySupport.complexIntegral_eq_sum_complexIntegral_stepTerm`): the integrand of the term is
carried by its history set and the support of `χ_n(Ω_n)` (`HasHistorySupport`: a term of a
density, `IsDensityTerm.hasHistorySupport`, or one with a further factor in its integrand, as the
terms of the numerator of [WL] `eq:carried-step`), its state off the Haar block reads the fields
of the components (`StateLocal`), its integrand is integrable and its reduced integrand `Φ` is
bounded and invariant on the fibres under the gauge transformations of the step; its data are
regular with `ε' = 2 L² (1 + κ_s) ε̂` on the support `W(Ω_{n+1})` of every region whose weight does
not vanish (`StepDataRegular`), the numbers satisfy the hypotheses of `prop:boundary-change` with
`Λ_n ∩ Ω₁^∼ ⊆ W(Ω_{n+1})`, `ϑ_n ≤ (π/2) C₁₂ ε_n`, and the threshold of the regions is at most `ϑ_n`.

For the terms of a density of an order `n ≥ 1`, `Φ` bounded is
`IsDensity.exists_norm_reducedIntegrand_le` and the regularity of the data is
`prop:history-regular`(i), on supports in `W⁺` (`DataRegular.stepDataRegular`,
`IsDensity.complexIntegral_term_eq_integral_regionChangeSum`). -/
structure StepTermHyp : Prop extends t.StepFactorHyp c T where
  /-- The integrand is carried by the history set and the support of `χ_n(Ω_n)` (`def:density`). -/
  hasHistorySupport : t.HasHistorySupport c
  /-- The state off the Haar block reads the fields of the components. -/
  stateLocal : f.StateLocal
  /-- The integrand of the term is integrable. -/
  integrable : Integrable t.integrand t.measure
  /-- `Φ` is invariant on almost every fibre under the gauge transformations of the step.
  Assumed; the Core proves it (the proof of `lem:step-term`; ledger #888). -/
  gaugeInvariant : f.IsStepGaugeInvariant c hk
  /-- The data are regular with `ε' = 2 L² (1 + κ_s) ε̂` on the support `W(Ω_{n+1})` of the setting,
  for every region whose weight does not vanish.  Assumed; the Core proves it from
  `prop:history-regular`(i) (ledger #889; for a density of an order `n ≥ 1`,
  `IsDensityTerm.dataRegular` with `DataRegular.stepDataRegular`; at the order `0`,
  `stepDataRegular_of_ord_zero`). -/
  dataRegular : t.StepDataRegular c T
  /-- The threshold of the regions is at most `ϑ_n`. -/
  threshold_le : t' ≤ c.historyTests.ϑ n

namespace StepTermHyp

variable {t c f T t'} (h : t.StepTermHyp c f T t')
include h

/-- Under the hypotheses of `lem:step-term` every new term is `stepTerm`. -/
theorem newStepTerm_eq (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) :
    t.newStepTerm c f T hT Ω R t' Λ = t.stepTerm c f T hT Ω R t' Λ (h.measurable hT Ω R Λ) :=
  newStepTerm_eq_stepTerm _

/-- **`eq:step-term`: the step of a term of a density is the sum of its new terms** (Core,
`lem:step-term`, `eq:step-term`): under the hypotheses of the lemma, for every bounded Borel
function `F` of the gauge fields of `T^{(n+1)}`,

`∫ F(M(V_n)) d𝐓_n[χ_n(Ω_n) e^{𝒲(U_n) − E}] = Σ_{(Ω_{n+1}, 𝖱, Λ_{n+1})} ∫ F d T^{(n+1)}`,

the sum over `Label.StepTermIndex`, with the new terms `newStepTerm`: the triple sum of
`HasHistorySupport.complexIntegral_eq_sum_complexIntegral_stepTerm` over all the unions `Λ_{n+1}`,
in which the terms of those which are not regions of the cascade vanish
(`complexIntegral_newStepTerm_eq_zero_of_notMem_cascadeRegions`). -/
theorem complexIntegral_eq_sum {F : GField G (C.cellNum (n + 1)) → ℝ} (hF : Measurable F)
    (hFb : ∃ c, ∀ V', |F V'| ≤ c) :
    t.complexIntegral (fun V ↦ (F (stepAverage C.toScales c.hr n hk V) : ℂ)) =
      ∑ q : t.label.StepTermIndex hk,
        (t.newStepTerm c f T hT q.region q.R t' q.newΛ).complexIntegral
          (fun V ↦ (F V : ℂ)) := by
  obtain ⟨B, hB, hN⟩ := h.boundaryChange
  rw [h.hasHistorySupport.complexIntegral_eq_sum_complexIntegral_stepTerm h.stateLocal h.integrable
    h.bounded h.gaugeInvariant T hT h.dataRegular hB hN h.boundaryHull_subset h.ϑ_le
    h.threshold_le hF hFb, Label.sum_stepTermIndex_eq_sum_univ t.label hk
      (g := fun Ω R Λ ↦ (t.newStepTerm c f T hT Ω R t' Λ).complexIntegral (fun V ↦ (F V : ℂ)))
      fun _ _ _ _ hΛ ↦ complexIntegral_newStepTerm_eq_zero_of_notMem_cascadeRegions hΛ _]
  simp_rw [h.newStepTerm_eq hT]

variable (hpos : t.IsPositive)
include hpos

/-- **The new terms have finite masses** under the hypotheses of `lem:step-term`, for a positive
term: they are positive (`isPositive_newStepTerm`) and their integrands are integrable
(`HasHistorySupport.integrable_stepTermIntegrand`). -/
theorem mass_newStepTerm_ne_top (q : t.label.StepTermIndex hk) :
    (t.newStepTerm c f T hT q.region q.R t' q.newΛ).mass ≠ ∞ := by
  obtain ⟨B, hB, hN⟩ := h.boundaryChange
  have hp := isPositive_newStepTerm (c := c) (f := f) (T := T) (hT := hT) (Ω := q.region)
    (R := q.R) (t' := t') (Λ := q.newΛ) hpos
  rw [h.newStepTerm_eq hT] at hp ⊢
  exact hp.integrable_iff.1 (h.hasHistorySupport.integrable_stepTermIntegrand h.stateLocal
    h.integrable h.bounded h.gaugeInvariant T hT h.dataRegular hB hN h.boundaryHull_subset h.ϑ_le
    h.threshold_le q.region (mem_powerset.2 q.R_subset) q.newΛ)

/-- **`eq:step-term`, measure form: the image of a positive term under the average is the sum of
the measures of its new terms** (Core, `lem:step-term`): `M_*(𝐓_n[χ_n(Ω_n) e^{𝒲(U_n) − E}]) =
Σ_{(Ω_{n+1}, 𝖱, Λ_{n+1})} T^{(n+1)}`.  Both sides are finite measures that agree on the integrals
of the indicators of Borel sets (`complexIntegral_eq_sum`). -/
theorem map_toMeasure_eq_sum :
    t.toMeasure.map (stepAverage C.toScales c.hr n hk) =
      ∑ q : t.label.StepTermIndex hk,
        (t.newStepTerm c f T hT q.region q.R t' q.newΛ).toMeasure := by
  ext s hs
  have hπ := measurable_stepAverage C.toScales c.hr n hk
  rw [Measure.map_apply hπ hs, FunLike.coe_sum, Finset.sum_apply]
  have key := h.complexIntegral_eq_sum hT (measurable_one.indicator hs)
    ⟨1, fun V ↦ by by_cases hV : V ∈ s <;> simp [hV]⟩
  have hl : (fun V ↦ ((s.indicator 1 (stepAverage C.toScales c.hr n hk V) : ℝ) : ℂ)) =
      fun V ↦ (((stepAverage C.toScales c.hr n hk ⁻¹' s).indicator 1 V : ℝ) : ℂ) := by
    funext V
    by_cases hV : stepAverage C.toScales c.hr n hk V ∈ s <;> simp [hV]
  rw [hl, hpos.complexIntegral_indicator_one (hπ hs)] at key
  simp_rw [(isPositive_newStepTerm hpos).complexIntegral_indicator_one hs] at key
  rw [← Complex.ofReal_sum, Complex.ofReal_inj] at key
  simp only [Measure.real] at key
  rw [← ENNReal.toReal_sum] at key
  · refine (ENNReal.toReal_eq_toReal_iff' ?_ ?_).1 key
    · exact ne_top_of_le_ne_top (by
        rw [ExpansionTerm.toMeasure_apply_univ]; exact hpos.integrable_iff.1 h.integrable)
        (measure_mono (Set.subset_univ _))
    · exact ENNReal.sum_ne_top.2 fun q _ ↦ ne_top_of_le_ne_top
        (by rw [ExpansionTerm.toMeasure_apply_univ]; exact h.mass_newStepTerm_ne_top hT hpos q)
        (measure_mono (Set.subset_univ _))
  · exact fun q _ ↦ ne_top_of_le_ne_top
      (by rw [ExpansionTerm.toMeasure_apply_univ]; exact h.mass_newStepTerm_ne_top hT hpos q)
      (measure_mono (Set.subset_univ _))

end StepTermHyp

end CoreTerm

/-! ### The step on a density -/

namespace Density

open CoreTerm

variable [NeZero N] {n : ℕ} (ϱ : Density C G n) (c : DensityConstants C G) (hk : n < C.k)

/-- **The setting of `thm:minimiser` for constants of densities** (`HistoryTests.MinimiserSetting`):
if the theorem holds at the numbers of the constants, only `M_c ≤ M₂` (Core `def:parameters`) is to
be asked, since `M_c ≥ L (R₂ + 1) M₁` is a condition of the constants. -/
theorem _root_.CoreLean.WilsonLoop.DensityConstants.minimiserSetting
    (hK : c.minimiser.IsMinimalOrbit c.hr c.hG) (h : c.eMc ≤ C.eM₂) :
    c.historyTests.MinimiserSetting c.minimiser c.hr c.hG c.eMc where
  isMinimalOrbit := hK
  L_eq := rfl
  eMc_le_mT := c.heMc
  cubeTest_eq := c.cubeTest_eq_cubeTestParams
  R₂_mul_M₁_le := c.R₂_mul_M₁_le
  eMc_le_eM₂ := h

/-- **The data of the step on a density** (Core, `thm:step-density`, `lem:step-term`).  The
numbers of `thm:minimiser`, the log radius and `M_c` are those of the density constants `c`.
The data are: the numbers `O` of `lem:old-tests`; the factor `K_m ≥ 1` of the second threshold
`ϑ_n / K_m` of `def:step-regions`(vi) (`StepData.threshold`); and for each term of `ϱ` a component
form of its measure and a setting of `thm:step-identity` for its label, with the reference
families at every data.  The Core's `K_m = max {1, 8 √N B₇² N_δ², 8 C_W}` is formed from numbers
of `thm:unit-lattice` and `lem:mean-admissible` which are not formalised; only `K_m ≥ 1` is
asked.  The couplings, the supports and the number `ε̂` of the settings are pinned to the Core's
by `StepData.IsConstruction`. -/
structure StepData where
  /-- The numbers of `lem:old-tests`. -/
  O : OldTestsConstants
  /-- The factor `K_m` of the second threshold `ϑ_n / K_m` of `def:step-regions`(vi). -/
  Km : ℝ≥0∞
  /-- `K_m ≥ 1`. -/
  one_le_Km : 1 ≤ Km
  /-- A component form of the measure of each term. -/
  componentForm : ∀ i, (ϱ.term i).ComponentForm
  /-- A setting of `thm:step-identity` for the label of each term, with the numbers of `c`. -/
  setting : ∀ i,
    c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc (ϱ.term i).label hk
  /-- The settings have the reference families at every data. -/
  hasReferenceFamilies : ∀ i, (setting i).HasReferenceFamilies

variable {ϱ c hk}

namespace StepData

variable (σ : ϱ.StepData c hk)

/-- **The second threshold `ϑ_n / K_m` of `def:step-regions`(vi)**, at which the regions
`Λ_{n+1}` of the new terms are formed. -/
def threshold : ℝ≥0∞ :=
  c.historyTests.ϑ n / σ.Km

/-- The second threshold is at most `ϑ_n`, as `K_m ≥ 1`. -/
theorem threshold_le : σ.threshold ≤ c.historyTests.ϑ n :=
  ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le σ.one_le_Km)

/-- **The step data of the Core's construction** (Core, `lem:step-term`; [WL] `def:construction`),
for the constants `δ̄_j` of `prop:history-regular`: the coupling of the setting of every term is
`g_n` of the couplings of `ϱ`, its supports `W(Ω_{n+1})` are the sets `Label.stepSupport` (at the
orders `n ≥ 1` the set `W⁺` of the label, the Core's "regular … on the support `W⁺`, which contains
`Ω^∼_{n+1}` and `Λ_n`"; at the order `0` the set `Ω₁^∼`, on which the tests of the step make the
field `V₀` regular, the third remark after `lem:old-tests`), and its number `ε̂` is
`max {ε_n, δ̄_n}`.  The measure of `T ϱ_n` does not depend on these choices (`Hyp.toMeasure_step`);
its split into terms does, and the statements about single terms (`thm:densities`(i), the
conditional words, `thm:stopping-identity`) are about the step with these data.  The component form
of the measure of each term is one whose state off the Haar block reads the fields of the
components (`DensityTerm.ComponentForm.StateLocal`; Core `def:density`(iv), and `lem:step-term`,
whose exponent is formed "the fluctuation fields of the label being fixed"), and otherwise a
choice; the measure of `T ϱ_n` does not depend on it.  Such data exist under the Core's hypotheses
on the numbers (`StepData.exists_isConstruction`). -/
structure IsConstruction (δ : ℕ → ℝ) : Prop where
  /-- The coupling of every setting is `g_n`. -/
  coupling_eq : ∀ i, (σ.setting i).g = ϱ.couplings.coupling n
  /-- The supports of every setting are those of the step: `Ω₁^∼` at the order `0`, and `W⁺` of the
  label at the orders `n ≥ 1`. -/
  support_eq : ∀ i Ω, ((σ.setting i).W Ω).sites = (ϱ.term i).label.stepSupport Ω
  /-- The number `ε̂` of every setting is `max {ε_n, δ̄_n}`. -/
  ε_eq : ∀ i, (σ.setting i).ε = max (c.ε n).toReal (δ n)
  /-- The component form of every term reads the state off the Haar block from the fields of the
  components (Core `def:density`(iv), `lem:step-term`). -/
  stateLocal : ∀ i, (σ.componentForm i).StateLocal

/-- **The supports of the construction contain the boundary hull** required by
`prop:boundary-change` at every order. -/
theorem IsConstruction.containsBoundaryHull {σ : ϱ.StepData c hk} {δ : ℕ → ℝ}
    (hσ : σ.IsConstruction δ) (i : ϱ.Index) (Ω : (ϱ.term i).label.newRegions hk) :
    (σ.setting i).ContainsBoundaryHull Ω := by
  rw [(σ.setting i).containsBoundaryHull_iff, hσ.support_eq]
  exact (ϱ.term i).label.boundaryHull_subset_stepSupport Ω

/-- **At the order `0` the support of the region `Ω₁ = ∅` is empty**
(`Label.stepSupport_zero_eq_empty`), for all step data of the construction: the step reads nothing
of the field `V₀` at the region of the fields none of whose tests need pass. -/
theorem IsConstruction.sites_eq_empty {ϱ : Density C G 0} {hk : 0 < C.k} {σ : ϱ.StepData c hk}
    {δ : ℕ → ℝ} (hσ : σ.IsConstruction δ) (i : ϱ.Index) {Ω : (ϱ.term i).label.newRegions hk}
    (hΩ : (Ω : Finset (C.r (0 + 1) hk).Idx) = ∅) : ((σ.setting i).W Ω).sites = ∅ :=
  (hσ.support_eq i Ω).trans (Label.stepSupport_zero_eq_empty _ hΩ)

end StepData

variable (ϱ c hk) in
/-- **The step data of the construction exist** under the Core's hypotheses on the numbers
(`thm:step-identity`, `lem:old-tests`, `lem:step-term`, with the coupling `g_n` and
`ε̂ = max {ε_n, δ̄_n}`): the setting of `thm:minimiser` and the numbers `O` of `lem:old-tests`,
the hypotheses of `thm:step-identity` at `g_n`, `ε̂ ≤ c₈`, `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`, the
mean transports, and the reference families of `thm:fluctuation-coordinates` on the supports (which
hold for `ε'` small, `HistoryTests.StepIdentitySetting.exists_forall_hasReferenceFamilies`), with a
component form for each term whose state off the Haar block reads the fields of the components
(`DensityTerm.ComponentForm.StateLocal`, which the Core takes tacitly, ledger #877; it holds for
the term of `ϱ₀`, `Density.stateLocal_initialTerm`).  The supports are `Label.stepSupport`
(`Label.exists_support_stepSeq_eq_stepSupport`); `ε_n ≤ ε̂` and
`Ω^∼_{n+1} ⊆ W(Ω_{n+1})` (`Label.unionSites_enlarge_subset_stepSupport`) are proved.  So
`StepData.IsConstruction` is not vacuous; for the run of the construction the hypotheses are the
numbers of the step (`RunData.IsStepNumbers.exists_isConstruction`), at the order `0` with the
empty region included (`RunData.IsStepNumbers.exists_isConstruction_initial`). -/
theorem StepData.exists_isConstruction
    (hcf : ∀ i, ∃ f : (ϱ.term i).ComponentForm, f.StateLocal)
    (O : OldTestsConstants) {Km : ℝ≥0∞} (hKm : 1 ≤ Km) (δ : ℕ → ℝ)
    (hS : c.historyTests.MinimiserSetting c.minimiser c.hr c.hG c.eMc)
    (hO : c.minimiser.IsOldTestsConstants c.hr c.hG c.eMc O) {a₈ : ℝ}
    (hyp : c.historyTests.StepIdentityHyp O n (ϱ.couplings.coupling n) a₈)
    (hc₈ : max (c.ε n).toReal (δ n) ≤ O.c₈)
    (htail : ENNReal.ofReal (O.tailBound C (n + 1) * max (c.ε n).toReal (δ n)) ≤
      c.historyTests.ϑ n)
    (hmean : c.historyTests.UsesMeanTransports)
    (hRef : ∀ i (V : Data G C.toScales) (F : GField G (C.cellNum n))
      (Ω : (ϱ.term i).label.newRegions hk) (Vout : (ϱ.term i).label.stepOutBonds Ω → G.carrier),
      c.historyTests.IsStepReferenceFamily (ϱ.term i).label hyp.numbers.lt_eight_mul_L_mul_R Ω
        ((ϱ.term i).label.stepSupport Ω) V (max (c.ε n).toReal (δ n))
        (GField.glue ((ϱ.term i).label.stepOutBonds Ω) Vout F)) :
    ∃ σ : ϱ.StepData c hk, σ.O = O ∧ σ.Km = Km ∧ σ.IsConstruction δ := by
  classical
  choose W hW using fun i (Ω : (ϱ.term i).label.newRegions hk) ↦
    (ϱ.term i).label.exists_support_stepSeq_eq_stepSupport c hyp.numbers.lt_eight_mul_L_mul_R Ω
  have hεn : c.ε n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_mul_of_one_le_left zero_le one_le_two).trans hyp.numbers.two_mul_ε_le)
  let T : ∀ i, c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc
      (ϱ.term i).label hk := fun i ↦
    { minimiserSetting := hS
      isOldTestsConstants := hO
      g := ϱ.couplings.coupling n
      a₈ := a₈
      hyp := hyp
      W := W i
      V := fun _ _ _ ↦ 1
      F := fun _ _ ↦ 1
      ε := max (c.ε n).toReal (δ n)
      oldTestsParams := fun σ ↦
        { enlarge_subset := by
            rw [DomainSeq.Support.congr_sites, hW]
            exact (ϱ.term i).label.unionSites_enlarge_subset_stepSupport σ.region
          ε_le := by
            rw [DensityConstants.historyTests_ε]
            exact (ENNReal.ofReal_toReal hεn).symm.le.trans
              (ENNReal.ofReal_le_ofReal (le_max_left _ _))
          le_c₈ := hc₈
          tailBound_mul_le := htail
          usesMeanTransports := hmean }
      isStepReferenceFamily := fun Ω Vout ↦ by rw [hW]; exact hRef i _ _ Ω Vout }
  refine ⟨
    { O := O
      Km := Km
      one_le_Km := hKm
      componentForm := fun i ↦ (hcf i).choose
      setting := T
      hasReferenceFamilies := fun i V F Ω Vout ↦ ?_ },
    rfl, rfl, ⟨fun _ ↦ rfl, fun i Ω ↦ hW i Ω, fun _ ↦ rfl, fun i ↦ (hcf i).choose_spec⟩⟩
  change c.historyTests.IsStepReferenceFamily _ _ Ω (W i Ω).sites V _ _
  rw [hW]
  exact hRef i V F Ω Vout

/-- **The step on a density, `T ϱ_n`** (Core, `thm:step-density`: "Let `T ϱ_n` be the image of
`ϱ_n` under the average `V_n ↦ M(V_n)`"; `lem:step-term`, `eq:step-term`; [WL] `thm:densities`):
the density of the order `n + 1` whose terms are the new terms `T^{(n+1)}` of
`(Ω_{n+1}, 𝖱, Λ_{n+1})` of the terms of `ϱ_n` (`CoreTerm.newStepTerm`) at the threshold
`ϑ_n / K_m`, indexed by the terms of `ϱ_n` and `Label.StepTermIndex`, with the couplings of `ϱ_n`.
Under `StepData.Hyp` its measure is the image of that of `ϱ_n` under the average
(`StepData.Hyp.toMeasure_step`, `IsDensity.toMeasure_step`). -/
def step (σ : ϱ.StepData c hk) : Density C G (n + 1) where
  Index := Σ i : ϱ.Index, (ϱ.term i).label.StepTermIndex hk
  term p := (ϱ.term p.1).newStepTerm c (σ.componentForm p.1) (σ.setting p.1)
    (σ.hasReferenceFamilies p.1) p.2.region p.2.R σ.threshold p.2.newΛ
  couplings := ϱ.couplings

variable (σ : ϱ.StepData c hk)

@[simp]
theorem index_step : (ϱ.step σ).Index = Σ i : ϱ.Index, (ϱ.term i).label.StepTermIndex hk :=
  rfl

/-- The terms of `T ϱ_n` are the new terms of the terms of `ϱ_n`. -/
@[simp]
theorem term_step (i : ϱ.Index) (q : (ϱ.term i).label.StepTermIndex hk) :
    (ϱ.step σ).term ⟨i, q⟩ =
      (ϱ.term i).newStepTerm c (σ.componentForm i) (σ.setting i)
        (σ.hasReferenceFamilies i) q.region q.R σ.threshold q.newΛ :=
  rfl

/-- `T ϱ_n` has the couplings of `ϱ_n`. -/
@[simp]
theorem couplings_step : (ϱ.step σ).couplings = ϱ.couplings :=
  rfl

/-- **The labels of `T ϱ_n` are those of `ϱ_n` extended by the step** (Core,
`thm:step-density`(i)): the label of the term `(t, Ω_{n+1}, 𝖱, Λ_{n+1})` is the label of `t`
extended by the step of the choice of the index (`Label.StepTermIndex.choice`). -/
theorem label_term_step (i : ϱ.Index) (q : (ϱ.term i).label.StepTermIndex hk) :
    ((ϱ.step σ).term ⟨i, q⟩).label =
      (ϱ.term i).label.step q.choice (σ.setting i).hLR :=
  rfl

/-- **The cut-off function `φ_{n+1}` of every term of `T ϱ_n` is one of its label** (Core,
`def:density`(i), `thm:step-density`): it is `Label.cutoff` of the new label, the function which
the factor `F_{n+1}` reads (`CoreTerm.historyFactor`). -/
theorem isCutoff_term_step (p : (ϱ.step σ).Index) :
    ((ϱ.step σ).term p).label.IsCutoff (n + 1) hk (((ϱ.step σ).term p).action.cutoff (n + 1)) :=
  CoreTerm.isCutoff_newStepTerm ..

/-- **`T ϱ_n` is positive** (Core, `thm:inductive`(i), "The positivity of the terms"), for a
positive density (`CoreTerm.isPositive_newStepTerm`). -/
theorem isPositive_step (hpos : ϱ.toDensityExpansion.IsPositive) :
    (ϱ.step σ).toDensityExpansion.IsPositive :=
  fun p ↦ CoreTerm.isPositive_newStepTerm (hpos p.1)

/-- **The step on a density is positive** (`isPositive_step`, `IsDensity.isPositive`). -/
theorem IsDensity.isPositive_step {S : DensitySpaces N C} (hϱ : ϱ.IsDensity c S) :
    (ϱ.step σ).toDensityExpansion.IsPositive :=
  Density.isPositive_step σ hϱ.isPositive

/-- **The hypotheses of `lem:step-term` for every term of `ϱ_n`** (`CoreTerm.StepTermHyp`), at
the threshold `ϑ_n / K_m`. -/
def StepData.Hyp : Prop :=
  ∀ i, (ϱ.term i).StepTermHyp c (σ.componentForm i) (σ.setting i) σ.threshold

variable {σ}

/-- **`T ϱ_n` is the image of `ϱ_n` under the average** (Core, `thm:step-density`: "Let `T ϱ_n`
be the image of `ϱ_n` under the average `V_n ↦ M(V_n)`", and `lem:step-term`, `eq:step-term`):
for a positive density under the hypotheses of `lem:step-term`, the measure of the density of
the new terms is `M_* ϱ_n` (`CoreTerm.StepTermHyp.map_toMeasure_eq_sum`, summed over the terms). -/
theorem StepData.Hyp.toMeasure_step (h : σ.Hyp) (hpos : ϱ.toDensityExpansion.IsPositive) :
    (ϱ.step σ).toMeasure = ϱ.toMeasure.map (stepAverage C.toScales c.hr n hk) := by
  ext s hs
  have hπ := measurable_stepAverage C.toScales c.hr n hk
  rw [Measure.map_apply hπ hs]
  simp only [toMeasure, DensityExpansion.toMeasure, TermExpansion.toMeasure_apply _ hs,
    TermExpansion.toMeasure_apply _ (hπ hs)]
  refine (tsum_sigma' (β := fun i ↦ (ϱ.term i).label.StepTermIndex hk)
    fun p ↦ ((ϱ.step σ).term p).toMeasure s).trans (tsum_congr fun i ↦ ?_)
  have hi := congrArg (· s) ((h i).map_toMeasure_eq_sum (σ.hasReferenceFamilies i) (hpos i))
  simp only [Measure.map_apply hπ hs, FunLike.coe_sum, Finset.sum_apply] at hi
  rw [tsum_fintype]
  exact hi.symm

/-- **`T ϱ_n` has the total mass of `ϱ_n`** (Core, `thm:step-density`: `T ϱ_n` is an image of
`ϱ_n`), under the hypotheses of `toMeasure_step`. -/
theorem StepData.Hyp.toMeasure_step_apply_univ (h : σ.Hyp)
    (hpos : ϱ.toDensityExpansion.IsPositive) :
    (ϱ.step σ).toMeasure Set.univ = ϱ.toMeasure Set.univ := by
  rw [h.toMeasure_step hpos, Measure.map_apply (measurable_stepAverage C.toScales c.hr n hk)
    MeasurableSet.univ, Set.preimage_univ]

/-! ### The step on a density of the Core -/

variable {δ : ℕ → ℝ}

/-- **`δ̄_n ≤ ε' = 2 L² (1 + κ_s) ε̂`** for the step data of the construction, whose settings have
`ε̂ = max {ε_n, δ̄_n}` (the Core, the proof of `lem:step-term`: "regular with the constant
`δ̄_n ≤ 2 L² (1 + κ_s) ε̂`"), from `κ_s > 0` and `L ≥ 1`. -/
theorem StepData.IsConstruction.δ_le_newDataConstant (hσ : σ.IsConstruction δ) (i : ϱ.Index) :
    δ n ≤ c.historyTests.newDataConstant (σ.setting i).ε := by
  rw [hσ.ε_eq i]
  have hκ : 0 < c.historyTests.κs := (σ.setting i).hyp.numbers.κs_pos
  have h0 : 0 ≤ max (c.ε n).toReal (δ n) := le_max_of_le_left ENNReal.toReal_nonneg
  exact (le_max_right _ _).trans (c.historyTests.le_newDataConstant hκ.le h0)

/-- **The data of the new terms are regular on the supports `W⁺` of their labels** with the constant
`ε' = 2 L² (1 + κ_s) ε̂`, `ε̂ = max {ε_n, δ̄_n}`, at the fields of their history sets (Core, the
proof of `prop:history-regular`, "The first step"), for the step data of the construction, at every
order. The history set asks the regularity on the support of the step (`CoreTerm.stepTermHistory`),
which contains `W⁺` (`Label.supportPlus_step_subset_stepSupport`; `R_{n+1} ≥ 50` is a hypothesis of
`lem:old-tests`), where the background of the new term lives. -/
theorem StepData.IsConstruction.isRegularData_term_step (hσ : σ.IsConstruction δ)
    (p : (ϱ.step σ).Index) {y : ((ϱ.step σ).term p).Field}
    (hy : y ∈ ((ϱ.step σ).term p).history) :
    IsRegularData c.hr ((ϱ.step σ).term p).label.toDomainSeq
      ((ϱ.step σ).term p).label.supportPlus (((ϱ.step σ).term p).data y)
      (c.historyTests.newDataConstant (max (c.ε n).toReal (δ n))) := by
  obtain ⟨i, q⟩ := p
  have hR : 2 ≤ C.R (n + 1) := le_trans (by norm_num) (σ.setting i).hyp.numbers.fifty_le_R
  rw [← hσ.ε_eq i]
  have hreg : IsRegularData c.hr ((ϱ.step σ).term ⟨i, q⟩).label.toDomainSeq
      ((σ.setting i).W q.region).sites (((ϱ.step σ).term ⟨i, q⟩).data y)
      (c.historyTests.newDataConstant (σ.setting i).ε) := hy
  exact hreg.mono_set <| ((ϱ.term i).label.supportPlus_step_subset_stepSupport
    (hLR := (σ.setting i).hLR) hR (.ofCascade q.region q.R q.newΛ)).trans
      (hσ.support_eq i q.region).superset

/-- **The hypotheses of `lem:step-term` for the step data of the construction whose data are regular
where the step reads them** (Core, `lem:step-term` and its proof), from:
* the clauses with which the step carries a bounded factor (`CoreTerm.StepFactorHyp`: `Φ` bounded,
  the hypotheses of `prop:boundary-change`, `Λ_n ∩ Ω₁^∼ ⊆ W(Ω_{n+1})`, `ϑ_n ≤ (π/2) C₁₂ ε_n`);
* for each term: the integrand is carried by the history set and the support of `χ_n(Ω_n)`, is
  integrable, `Φ` is invariant on the fibres under the gauge transformations of the step (ledger
  #888), and its data are regular on the support of every region whose weight does not vanish
  (`CoreTerm.StepDataRegular`).
The state off the Haar block reads the fields of the components by `IsConstruction.stateLocal`. -/
theorem StepData.IsConstruction.hyp_of_stepDataRegular (hσ : σ.IsConstruction δ)
    (hf : ∀ i, (ϱ.term i).StepFactorHyp c (σ.setting i))
    (hs : ∀ i, (ϱ.term i).HasHistorySupport c)
    (hint : ∀ i, Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    (hΦu : ∀ i, (σ.componentForm i).IsStepGaugeInvariant c hk)
    (hreg : ∀ i, (ϱ.term i).StepDataRegular c (σ.setting i)) : σ.Hyp := fun i ↦
  { hf i with
    hasHistorySupport := hs i
    stateLocal := hσ.stateLocal i
    integrable := hint i
    gaugeInvariant := hΦu i
    dataRegular := hreg i
    threshold_le := σ.threshold_le }

/-- **At the order `0` the data are regular where the step reads them** (Core, `lem:old-tests`(i)),
for the step data of the construction, whose supports are `Ω₁^∼` (`Label.stepSupport_zero`), and any
field `V₀` (`CoreTerm.stepDataRegular_of_ord_zero`). -/
theorem StepData.IsConstruction.stepDataRegular_of_ord_zero {ϱ : Density C G 0} {hk : 0 < C.k}
    {σ : ϱ.StepData c hk} (hσ : σ.IsConstruction δ) (i : ϱ.Index) :
    (ϱ.term i).StepDataRegular c (σ.setting i) :=
  CoreTerm.stepDataRegular_of_ord_zero (hσ.stateLocal i) fun Ω ↦
    ((hσ.support_eq i Ω).trans ((ϱ.term i).label.stepSupport_zero Ω)).subset

/-- **The hypotheses of `lem:step-term` for the step data of the construction** (Core,
`lem:step-term` and its proof), at every order `n`: `hyp_of_stepDataRegular`, with the regularity of
the data
* at the orders `n ≥ 1` from `prop:history-regular`(i) with constants `δ̄_j ≤ δ̄_n` for `j ≤ n`, for
  terms whose data at the history set have a history (`def:density`(iv)): the data are regular on
  `W⁺`, which contains the supports (`CoreTerm.dataRegular_of_hasHistory`,
  `IsConstruction.δ_le_newDataConstant`);
* at the order `0` from `lem:old-tests`(i): the supports are `Ω₁^∼`, on which the data `V₀` are
  regular where the tests of the step pass (`stepDataRegular_of_ord_zero`).  The last three
  hypotheses are not used there. -/
theorem StepData.IsConstruction.hyp (hσ : σ.IsConstruction δ)
    (hf : ∀ i, (ϱ.term i).StepFactorHyp c (σ.setting i))
    (hs : ∀ i, (ϱ.term i).HasHistorySupport c)
    (hint : ∀ i, Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    (hΦu : ∀ i, (σ.componentForm i).IsStepGaugeInvariant c hk)
    (hhist : ∀ i, ∀ x ∈ (ϱ.term i).history,
      (ϱ.term i).formation.HasHistory c.historyNumbers ((ϱ.term i).data x))
    (hH : c.historyNumbers.HistoryRegular δ) (hδ : ∀ j ≤ n, δ j ≤ δ n) :
    σ.Hyp := by
  refine hσ.hyp_of_stepDataRegular hf hs hint hΦu fun i ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hσ.stepDataRegular_of_ord_zero i
  · exact ((CoreTerm.dataRegular_of_hasHistory (hσ.stateLocal i) (hhist i) hH hn hδ).mono
      (hσ.δ_le_newDataConstant i)).stepDataRegular fun Ω ↦
        (hσ.support_eq i Ω).subset.trans ((ϱ.term i).label.stepSupport_subset_supportPlus Ω)

/-- **The hypotheses of `lem:step-term` hold for a density**, of every order `n` (Core,
`lem:step-term` and its proof), for the step data of the construction
(`StepData.IsConstruction.hyp`), given:
* `prop:history-regular`(i) with constants `δ̄_j ≤ δ̄_n` for `j ≤ n`, used at the orders `n ≥ 1`;
* the hypotheses of `prop:boundary-change` on the numbers and `ϑ_n ≤ (π/2) C₁₂ ε_n`
  (`Λ_n ∩ Ω₁^∼ ⊆ W(Ω_{n+1})` holds for every label, `Label.boundaryHull_subset_stepSupport`);
* for each term: the integrand is integrable, and `Φ` is invariant on the fibres under the gauge
  transformations of the step.  The last is assumed (ledger #888); the Core proves it.
`Φ` bounded is `IsDensity.exists_norm_expExponent_le`, and the data have a
history by `IsDensityTerm.hasHistory_of_mem`. -/
theorem IsDensity.stepData_hyp {S : DensitySpaces N C} (hϱ : ϱ.IsDensity c S)
    (hσ : σ.IsConstruction δ)
    (hH : c.historyNumbers.HistoryRegular δ) (hδ : ∀ j ≤ n, δ j ≤ δ n)
    {B : BoundaryChangeConstants} (hB : c.minimiser.IsBoundaryChangeConstants c.hr c.hG c.eMc σ.O B)
    (hN : c.historyTests.BoundaryChangeNumbers B σ.O n (max (c.ε n).toReal (δ n)))
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius σ.O n))
    (hint : ∀ i, Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    (hΦu : ∀ i, (σ.componentForm i).IsStepGaugeInvariant c hk) :
    σ.Hyp :=
  hσ.hyp (fun i ↦ ⟨hϱ.exists_norm_reducedIntegrand_le i, ⟨B, hB, by rwa [hσ.ε_eq i]⟩,
      hσ.containsBoundaryHull i, hϑ⟩)
    (fun i ↦ (hϱ.term i).hasHistorySupport) hint hΦu (fun i ↦ (hϱ.term i).hasHistory_of_mem) hH hδ

/-- **`T ϱ_n` is the image of `ϱ_n` under the average, for a density of the Core** (Core,
`thm:step-density`, `lem:step-term`, `eq:step-term`), for the step data of the construction,
under the hypotheses of `IsDensity.stepData_hyp`; the gauge invariance of `Φ` on the fibres is
assumed (ledger #888). -/
theorem IsDensity.toMeasure_step {S : DensitySpaces N C} (hϱ : ϱ.IsDensity c S)
    (hσ : σ.IsConstruction δ)
    (hH : c.historyNumbers.HistoryRegular δ) (hδ : ∀ j ≤ n, δ j ≤ δ n)
    {B : BoundaryChangeConstants} (hB : c.minimiser.IsBoundaryChangeConstants c.hr c.hG c.eMc σ.O B)
    (hN : c.historyTests.BoundaryChangeNumbers B σ.O n (max (c.ε n).toReal (δ n)))
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius σ.O n))
    (hint : ∀ i, Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    (hΦu : ∀ i, (σ.componentForm i).IsStepGaugeInvariant c hk) :
    (ϱ.step σ).toMeasure = ϱ.toMeasure.map (stepAverage C.toScales c.hr n hk) :=
  (hϱ.stepData_hyp hσ hH hδ hB hN hϑ hint hΦu).toMeasure_step hϱ.isPositive

end Density

end WilsonLoop

end CoreLean
