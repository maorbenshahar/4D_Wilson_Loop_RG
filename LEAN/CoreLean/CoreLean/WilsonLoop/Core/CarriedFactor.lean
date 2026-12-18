import CoreLean.WilsonLoop.Core.BoxTests
import CoreLean.WilsonLoop.Core.HistoryFactor
import CoreLean.WilsonLoop.Core.ROperationMean
import CoreLean.WilsonLoop.Core.StepTermMonotone

/-!
# The factor which the step and the `𝐑`-operation carry — [WL] `eq:carried-step`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:two-integrals`) forms
the numerator `N_k` of `eq:numerator-integral` by the operations of the construction of the Core
from `N₀ = W_𝒞 ϱ₀`, and "the point of the construction is the form of `N_k`, which is that of `ϱ_k`
with one more factor in each term" (`def:dressed-loop`: `N_k = Σ χ_k(Ω_k) 𝐓_k[𝒲_k exp A_k]`).
This file shows how each operation carries such a factor:

* the step `T` (Core `lem:step-term`): the new terms of a term with the factor `W` are the new
  terms of the term times the factor `⟨F⟩` which the step carries, the quotient of the two new
  terms ([WL] `prop:step-identity`, `eq:carried-step`: "the inner integral with the factor `F`
  equals `𝖨⟨F⟩`"; `Density.step_mulIntegrand`);
* the factor `F_{n+1}` of Core `thm:step-density` commutes with the factor
  (`Density.mulIntegrand_mulFactor`, `Core/HistoryFactor.lean`);
* the `𝐑`-operation (Core `def:r-operation`): each `𝐑_X` resamples the fields of a box and
  multiplies by a function of the block field, so it carries the factor through the base point of
  its fields (Supplement `S-prop:ensemble-operation`(ii); `Density.rOperationMean_mulIntegrand`).

It also chooses the step data of the construction for a density, when there are any
(`Density.constructionStepData`, `Density.stepOpt`), so that the operations can be iterated.

## Main definitions

* `ExpansionTerm.divIntegrand`: the quotient of a function of the fields of a term by its
  integrand.
* `Density.empty`, `Density.constructionStepData`, `Density.stepOpt`: the density without terms,
  the step data of the construction chosen for a density, and the step with optional data.
* `Density.stepFactor`, `Density.stepOptFactor`: the factor which the step carries to the new
  terms ([WL] `eq:carried-step`); `Density.rOperationMeanFactor`: the factor which the
  `𝐑`-operation carries, the factor at the base point.
* `CoreTerm.StepFactorHyp`, `Density.StepData.FactorHyp`: the clauses of the hypotheses of
  `lem:step-term` with which the step carries a bounded factor; they do not ask the regularity of
  the data, and hold at the order `0`.
* `CoreTerm.HasBoxTests`: the integrand carries the tests of the cubes of `𝗌_n` outside
  `W_{n-1}^{∼4}` in the small and old components, the premise of Core `lem:box-tests`.

## Main statements

* `DensityTerm.ComponentForm.IsStepGaugeInvariant.mulIntegrand`: the invariance of `Φ W` of the
  step identity follows from those of `Φ` and of `W` ([WL], the proof of `prop:step-identity`).
* `CoreTerm.StepFactorHyp.norm_newStepIntegrandMul_le`, `Density.norm_stepFactor_le`: **[WL]
  `prop:step-identity`, `|𝖨⟨F⟩| ≤ sup |F| · 𝖨`**: the new term of a positive term with a factor
  `‖W‖ ≤ B` is at most `B` times the new term of the term, and the factor which the step carries
  is bounded by `B` (`HistoryTests.StepIdentitySetting.norm_stepTermIntegrand_mul_le`,
  `Core/StepTermMonotone.lean`).
* `CoreTerm.StepFactorHyp.newStepIntegrandMul_eq_zero`: the new terms of a positive term with a
  bounded factor vanish where those of the term do ([WL], the proof of `prop:step-identity`: "the
  inner integral is positive").
* `CoreTerm.newStepTerm_mulIntegrand`, `Density.step_mulIntegrand`: **[WL] `eq:carried-step`**,
  `T(W ϱ) = ⟨F⟩ Tϱ` term by term.
* `Label.rComponentsTerm_mulIntegrand`, `CoreTerm.toExpansionTerm_rOperationCoreTerm_mulIntegrand`,
  `Density.toExpansionTerm_rOperationMean_mulIntegrand`,
  `Density.complexIntegral_rOperationMean_mulIntegrand`: `𝐑(W ϱ) = W(base) 𝐑ϱ` term by term, as
  terms of an expansion and as complex measures.
* `CoreTerm.HasHistorySupport.rOperationCoreTerm`, `Density.hasHistorySupport_term_rOperationMean`:
  the parts of `𝐑` on a term carried by its history set and the support of `χ_n(Ω_n)`, which
  carries the tests of `lem:box-tests` (`CoreTerm.HasBoxTests`), are so carried;
  `Density.hasHistorySupport_term_rOperationMean_mulFactor_stepOpt`: so are the terms of `𝐑 F T ϱ`
  if those of `T ϱ` are.
* `CoreTerm.hasBoxTests_newStepTerm`, `Density.hasBoxTests_term_step`: the new terms of a step
  carry the tests of `lem:box-tests` (`sorry`, tentative).

## Implementation notes

* **The quotient.**  `divIntegrand` is `F/F_ℓ`, which is `0` where `F_ℓ` vanishes (`div_zero`); on
  the support of the term the integrand times the quotient is `F` (`integrand_mul_divIntegrand`),
  and off it `F` vanishes as well for the new terms of a step (`newStepIntegrandMul_eq_zero`).
* **The premise of `lem:box-tests`.**  The new test function `χ_n(Ω'_n)` of a part of `𝐑` tests
  every cube of `𝗌_n` in a component `X` of the first class, and those outside `X^{∼-6}` in one of
  the second class; the cubes of `X \ (Ω_n ∪ X^{∼-6})` are tested by no factor of the integrand of
  a general term.  The Core gets these factors from `ζ(Ω^c_n)` in the integrand of a term of a fresh
  density, which `CoreTerm.HasBoxTests` names and `hasBoxTests_newStepTerm` provides; `F` keeps it.
* **The step data.**  `Density.constructionStepData` takes step data of the construction
  (`Density.StepData.IsConstruction`) with the given numbers `O` and `K_m`, chosen by
  `Classical.choose`, and `none` if there are none; the step without data is the density without
  terms.  That data exist along the run of the construction is
  `ParameterConstants.TubeSetting.exists_isConstruction_historyDensity`
  (`Proof/HistoryDensity.lean`).

## References

* [WL] `sec:two-integrals`, `eq:numerator-integral`, `def:dressed-loop`, `prop:step-identity`,
  `eq:carried-step`.
* Core `lem:step-term`, `thm:step-density`, `def:r-operation`; Supplement
  `S-prop:ensemble-operation`.
-/

open MeasureTheory

open scoped ENNReal ComplexOrder

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The quotient of a function by the integrand -/

namespace ExpansionTerm

variable {V : Type*} [MeasurableSpace V] (u : ExpansionTerm V) (F : u.Field → ℂ)

/-- **The quotient of a function of the fields of a term by its integrand** ([WL], the factor
`⟨F⟩` of `eq:carried-step`, the quotient of the inner integral with the carried factor by the inner
integral): `F/F_ℓ`, which is `0` where the integrand `F_ℓ` vanishes. -/
def divIntegrand (x : u.Field) : ℂ :=
  F x / u.integrand x

variable {u F}

theorem divIntegrand_of_integrand_eq_zero {x : u.Field} (h : u.integrand x = 0) :
    u.divIntegrand F x = 0 := by
  rw [divIntegrand, h, div_zero]

/-- On the support of the term, the integrand times the quotient is `F`. -/
theorem integrand_mul_divIntegrand {x : u.Field} (h : u.integrand x ≠ 0) :
    u.integrand x * u.divIntegrand F x = F x :=
  mul_div_cancel₀ _ h

/-- **The term multiplied by the quotient of `F` by its integrand has the integrand `F`**, if `F`
vanishes where the integrand does. -/
theorem integrand_mul_divIntegrand_eq (h : ∀ x, u.integrand x = 0 → F x = 0) (x : u.Field) :
    u.integrand x * u.divIntegrand F x = F x := by
  by_cases hx : u.integrand x = 0
  · rw [hx, zero_mul, h x hx]
  · exact integrand_mul_divIntegrand hx

theorem measurable_divIntegrand (hF : Measurable F) : Measurable (u.divIntegrand F) :=
  hF.div u.measurable_integrand

end ExpansionTerm

/-! ### The invariance of the step with a factor -/

namespace DensityTerm.ComponentForm

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {t : CoreTerm C G n} {f : t.ComponentForm} {c : DensityConstants C G} {hk : n < C.k}
  {W : t.Field → ℂ} (hW : Measurable W)

/-- **The invariance of `Φ W`** ([WL], the proof of `prop:step-identity`: "We show that
`𝒲_k(V_k^u) = 𝒲_k(V_k)` for these `u`"): if `Φ` is invariant on almost every fibre under the gauge
transformations of the step, and so is the factor `W` read at the fibre point, then so is the
reduced integrand of the term with the factor (`fibreReducedIntegrand_mulIntegrand`). -/
theorem IsStepGaugeInvariant.mulIntegrand (hf : f.IsStepGaugeInvariant c hk)
    (hWu : ∀ᵐ φ ∂f.componentMeasure, t.label.IsStepGaugeInvariant hk (f.rest φ)
      fun V ↦ W (f.fibrePoint φ (GField.restrict t.haarBonds V))) :
    (f.mulIntegrand W hW).IsStepGaugeInvariant c hk := by
  filter_upwards [hf, hWu] with φ hΦ hWφ
  simp only [funext (f.fibreReducedIntegrand_mulIntegrand W hW c φ)]
  exact hΦ.comp₂ hWφ (· * ·)

end DensityTerm.ComponentForm

/-! ### The step of a term with a factor -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {t' : ℝ≥0∞} {W : t.Field → ℂ} (hW : Measurable W)

variable (t c T) in
/-- **The hypotheses of `lem:step-term` with which the step carries a bounded factor** ([WL]
`prop:step-identity`, `eq:carried-step`): `Φ` is bounded, the numbers satisfy the hypotheses of
`prop:boundary-change`, `Λ_n ⊆ W(Ω_{n+1})` for every region, and `ϑ_n ≤ (π/2) C₁₂ ε_n`.  These are
the clauses of `StepTermHyp` which the bound `|𝖨⟨F⟩| ≤ sup |F| 𝖨` and the identity
`T(W ϱ) = ⟨F⟩ T ϱ` use (`StepTermHyp.toStepFactorHyp`).  They do not ask the regularity of the
data (`StepTermHyp.dataRegular`), and so they hold at the order `0` as well, where the data `V₀` of
`ϱ₀` need not be regular (ledger #891). -/
structure StepFactorHyp : Prop where
  /-- `Φ` is bounded. -/
  bounded : ∃ M, ∀ x, ‖t.reducedIntegrand c x‖ ≤ M
  /-- The numbers satisfy the hypotheses of `prop:boundary-change`. -/
  boundaryChange : ∃ B : BoundaryChangeConstants,
    K.IsBoundaryChangeConstants hr hG eMc O B ∧ c.historyTests.BoundaryChangeNumbers B O n T.ε
  /-- `Λ_n ⊆ W(Ω_{n+1})` for every region. -/
  Λ_subset : ∀ Ω : t.label.newRegions hk, t.label.Λ n ⊆ (T.W Ω).sites
  /-- `ϑ_n ≤ (π/2) C₁₂ ε_n`. -/
  ϑ_le : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)

/-- The hypotheses of `lem:step-term` contain those with which the step carries a factor. -/
theorem StepTermHyp.toStepFactorHyp (h : t.StepTermHyp c f T t') : t.StepFactorHyp c T :=
  ⟨h.bounded, h.boundaryChange, h.Λ_subset, h.ϑ_le⟩

/-- Under the hypotheses with which the step carries a factor, the integrand of every new term is
Borel (`measurable_stepTermIntegrand`). -/
theorem StepFactorHyp.measurable (h : t.StepFactorHyp c T) (hT : T.HasReferenceFamilies)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) :
    Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ) :=
  have ⟨_, hB, hN⟩ := h.boundaryChange
  t.measurable_stepTermIntegrand c f T hT Ω R t' Λ hB hN (h.Λ_subset Ω)

/-- **[WL] `prop:step-identity`: the new term of a positive term with a bounded factor is bounded by
the new term of the term times the bound of the factor** ("The inner integral is positive, being
the exponential of the sum of Core, `eq:inner-background`, and by the definition of the expectation
the inner integral with the factor `F` equals `𝖨⟨F⟩`", so that `|𝖨⟨F⟩| ≤ sup |F| · 𝖨`): under the
hypotheses with which the step carries a factor (`StepFactorHyp`), for a factor with `‖W‖ ≤ B`,
the integrand of the new term of the term with the factor is at most `B` times that of the new
term, in norm (`StepIdentitySetting.norm_stepTermIntegrand_mul_le` at the fibre, `Φ` being
nonnegative, `reducedIntegrand_nonneg`, bounded and Borel). -/
theorem StepFactorHyp.norm_newStepIntegrandMul_le (h : t.StepFactorHyp c T)
    (hT : T.HasReferenceFamilies) (ht : t.IsPositive) {B : ℝ} (hWb : ∀ x, ‖W x‖ ≤ B)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (Λ : Finset (C.r (n + 1) hk).Idx)
    (y : t.stepTermField c f T Ω R Λ) :
    ‖t.newStepIntegrandMul c f T hT Ω R t' Λ W y‖ ≤
      B * ‖(t.newStepTerm c f T hT Ω R t' Λ).integrand y‖ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hWb (t.stepTermBase c f T Ω R Λ y))
  unfold newStepIntegrandMul
  split_ifs
  · have e : (t.newStepTerm c f T hT Ω R t' Λ).integrand y =
        t.stepTermIntegrand c f T hT Ω R t' Λ y := by
      exact (integrand_newStepTerm t c f T hT Ω R t' Λ y).trans
        (ite_eq_left (h.measurable hT Ω R Λ))
    rw [e]
    obtain ⟨M, hM⟩ := h.bounded
    exact StepIdentitySetting.norm_stepTermIntegrand_mul_le h.ϑ_le
      (fun _ ↦ reducedIntegrand_nonneg ht _) (f.measurable_fibreReducedIntegrand_right c _)
      ⟨M, fun _ ↦ hM _⟩ fun _ ↦ hWb _
  · rw [norm_zero]
    exact mul_nonneg hB (norm_nonneg _)

/-- **The new terms of a positive term with a bounded factor vanish where those of the term do**
([WL], the proof of `prop:step-identity`; `StepFactorHyp.norm_newStepIntegrandMul_le`): under the
hypotheses with which the step carries a factor, at a field of a new term at which its integrand
vanishes, the integrand of the new term of the term with the factor vanishes. -/
theorem StepFactorHyp.newStepIntegrandMul_eq_zero (h : t.StepFactorHyp c T)
    (hT : T.HasReferenceFamilies) (ht : t.IsPositive) (hWb : ∃ B, ∀ x, ‖W x‖ ≤ B)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (Λ : Finset (C.r (n + 1) hk).Idx)
    {y : t.stepTermField c f T Ω R Λ}
    (hy : (t.newStepTerm c f T hT Ω R t' Λ).integrand y = 0) :
    t.newStepIntegrandMul c f T hT Ω R t' Λ W y = 0 := by
  obtain ⟨B, hB⟩ := hWb
  exact norm_le_zero_iff.1 ((h.norm_newStepIntegrandMul_le hT ht hB Ω R Λ y).trans_eq
    (by rw [hy, norm_zero, mul_zero]))

variable (t c f T)

/-- **The new term of the term with a factor is the new term with the integrand
`newStepIntegrandMul`**: every other component of the new term reads the fields, the label, the
state and the component form of the term, which the factor leaves as they are. -/
theorem newStepTerm_mulIntegrand_eq_withIntegrand (hT : T.HasReferenceFamilies)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) :
    (t.mulIntegrand W hW).newStepTerm c (f.mulIntegrand W hW) T hT Ω R t' Λ =
      (t.newStepTerm c f T hT Ω R t' Λ).withIntegrand (t.newStepIntegrandMul c f T hT Ω R t' Λ W)
        (t.measurable_newStepIntegrandMul c f T hT Ω R t' Λ W) := by
  set u := (t.mulIntegrand W hW).newStepTerm c (f.mulIntegrand W hW) T hT Ω R t' Λ
  have e : u = t.stepTermOfIntegrand c f T Ω R Λ u.integrand u.measurable_integrand := rfl
  rw [e]
  exact t.stepTermOfIntegrand_congr c f T Ω R Λ _ _
    (funext (t.integrand_newStepTerm_mulIntegrand c f T hT Ω R t' Λ W hW))

variable {t c f T} in
/-- **[WL] `eq:carried-step` on a term: the new term of the term with the factor `W` is the new
term times the factor `⟨F⟩` which the step carries** (`ExpansionTerm.divIntegrand`, the quotient
of the two new terms), for a positive term with a bounded factor under the hypotheses with which
the step carries a factor (`StepFactorHyp.newStepIntegrandMul_eq_zero`). -/
theorem newStepTerm_mulIntegrand {t' : ℝ≥0∞} (h : t.StepFactorHyp c T)
    (hT : T.HasReferenceFamilies) (ht : t.IsPositive) (hWb : ∃ B, ∀ x, ‖W x‖ ≤ B)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) :
    (t.mulIntegrand W hW).newStepTerm c (f.mulIntegrand W hW) T hT Ω R t' Λ =
      (t.newStepTerm c f T hT Ω R t' Λ).mulIntegrand
        ((t.newStepTerm c f T hT Ω R t' Λ).divIntegrand
          (t.newStepIntegrandMul c f T hT Ω R t' Λ W))
        (ExpansionTerm.measurable_divIntegrand (t.measurable_newStepIntegrandMul ..)) :=
  (t.newStepTerm_mulIntegrand_eq_withIntegrand c f T hW hT Ω R t' Λ).trans
    ((t.newStepTerm c f T hT Ω R t' Λ).withIntegrand_congr _ _ (funext fun _ ↦
      (ExpansionTerm.integrand_mul_divIntegrand_eq
        (fun _ hy ↦ h.newStepIntegrandMul_eq_zero hT ht hWb Ω R Λ hy) _).symm))

end CoreTerm

/-! ### The step with the data of the construction -/

namespace Density

variable {C : CubeSystem} {G : GaugeGroup N}

/-- **The density without terms** of the order `n`, with the couplings `D`: its measure is `0`. -/
def empty (n : ℕ) (D : DensityCouplings N C) : Density C G n where
  Index := Empty
  term := Empty.elim
  couplings := D

@[simp]
theorem index_empty (n : ℕ) (D : DensityCouplings N C) : (empty (G := G) n D).Index = Empty :=
  rfl

@[simp]
theorem couplings_empty (n : ℕ) (D : DensityCouplings N C) :
    (empty (G := G) n D).couplings = D :=
  rfl

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} (ϱ : Density C G n)
  (c : DensityConstants C G) (hk : n < C.k) (O : OldTestsConstants) (Km : ℝ≥0∞) (δ : ℕ → ℝ)

open Classical in
/-- **The step data of the construction chosen for a density** (Core, `lem:step-term`; [WL]
`def:construction`): step data with the numbers `O` of `lem:old-tests` and the factor `K_m` of the
second threshold, the coupling `g_n`, the supports `W⁺` and `ε̂ = max {ε_n, δ̄_n}`
(`StepData.IsConstruction`), if there are any (`StepData.exists_isConstruction` gives them under
the Core's hypotheses), and none otherwise.  The measure of the step does not depend on the choice
(`StepData.Hyp.toMeasure_step`). -/
def constructionStepData : Option (ϱ.StepData c hk) :=
  if h : ∃ σ : ϱ.StepData c hk, σ.O = O ∧ σ.Km = Km ∧ σ.IsConstruction δ then some h.choose
  else none

variable {ϱ c hk O Km δ} in
/-- **The chosen step data are of the construction, with the given `O` and `K_m`**, whenever there
are any. -/
theorem constructionStepData_eq_some
    (h : ∃ σ : ϱ.StepData c hk, σ.O = O ∧ σ.Km = Km ∧ σ.IsConstruction δ) :
    ∃ σ : ϱ.StepData c hk, (σ.O = O ∧ σ.Km = Km ∧ σ.IsConstruction δ) ∧
      ϱ.constructionStepData c hk O Km δ = some σ :=
  ⟨h.choose, h.choose_spec, by simp [constructionStepData, h]⟩

variable {ϱ c hk O Km δ} in
/-- **The chosen step data are of the construction, with the given `O` and `K_m`.** -/
theorem isConstruction_of_mem_constructionStepData {σ : ϱ.StepData c hk}
    (h : σ ∈ ϱ.constructionStepData c hk O Km δ) :
    σ.O = O ∧ σ.Km = Km ∧ σ.IsConstruction δ := by
  unfold constructionStepData at h
  split_ifs at h with h'
  · exact Option.mem_some_iff.1 h ▸ h'.choose_spec
  · exact absurd h (by simp)

variable {c hk}

/-- **The step with optional step data**: `T ϱ` (`Density.step`) with the data, and the density
without terms if there are none. -/
def stepOpt : Option (ϱ.StepData c hk) → Density C G (n + 1)
  | none => empty (n + 1) ϱ.couplings
  | some σ => ϱ.step σ

@[simp]
theorem stepOpt_some (σ : ϱ.StepData c hk) : ϱ.stepOpt (some σ) = ϱ.step σ :=
  rfl

@[simp]
theorem stepOpt_none : ϱ.stepOpt (c := c) (hk := hk) none = empty (n + 1) ϱ.couplings :=
  rfl

@[simp]
theorem couplings_stepOpt (σ : Option (ϱ.StepData c hk)) :
    (ϱ.stepOpt σ).couplings = ϱ.couplings := by
  cases σ <;> rfl

/-! ### The factor which the step carries -/

variable {ϱ} in
/-- **The hypotheses with which the step carries a bounded factor, at every term**
(`CoreTerm.StepFactorHyp`): the clauses of `StepData.Hyp` which `T(W ϱ) = ⟨F⟩ T ϱ` and
`|⟨F⟩| ≤ sup |F|` use (`StepData.Hyp.factorHyp`). -/
def StepData.FactorHyp (σ : ϱ.StepData c hk) : Prop :=
  ∀ i, (ϱ.term i).StepFactorHyp c (σ.setting i)

variable {ϱ} in
/-- The hypotheses of `lem:step-term` contain those with which the step carries a factor. -/
theorem StepData.Hyp.factorHyp {σ : ϱ.StepData c hk} (h : σ.Hyp) : σ.FactorHyp :=
  fun i ↦ (h i).toStepFactorHyp

variable {ϱ} (W : ∀ i, (ϱ.term i).Field → ℂ)

/-- **The factor which the step carries to the new terms** ([WL] `prop:step-identity`,
`eq:carried-step`: the factor `⟨F⟩` of each new term, the inner integral with the carried factor
divided by the inner integral): the quotient of the integrand of the new term of the term with the
factor `W` (`CoreTerm.newStepIntegrandMul`, the integrand of the new term of
`(ϱ.term i).mulIntegrand W`, `CoreTerm.integrand_newStepTerm_mulIntegrand`) by the integrand of the
new term. -/
def stepFactor (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index) : ((ϱ.step σ).term p).Field → ℂ :=
  ((ϱ.step σ).term p).divIntegrand
    ((ϱ.term p.1).newStepIntegrandMul c (σ.componentForm p.1) (σ.setting p.1)
      (σ.hasReferenceFamilies p.1) p.2.1 p.2.2.1 σ.threshold p.2.2.2 (W p.1))

theorem measurable_stepFactor (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index) :
    Measurable (stepFactor W σ p) :=
  ExpansionTerm.measurable_divIntegrand (CoreTerm.measurable_newStepIntegrandMul ..)

/-- **On its support, a new term times the factor of the step is the new term of the term with
the factor** ([WL] `eq:carried-step`; `CoreTerm.integrand_newStepTerm_mulIntegrand`). -/
theorem integrand_mul_stepFactor (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index)
    {y : ((ϱ.step σ).term p).Field} (hy : ((ϱ.step σ).term p).integrand y ≠ 0) :
    ((ϱ.step σ).term p).integrand y * stepFactor W σ p y =
      (ϱ.term p.1).newStepIntegrandMul c (σ.componentForm p.1) (σ.setting p.1)
        (σ.hasReferenceFamilies p.1) p.2.1 p.2.2.1 σ.threshold p.2.2.2 (W p.1) y :=
  ExpansionTerm.integrand_mul_divIntegrand hy

/-- The factor of the step with optional data (none without data). -/
def stepOptFactor :
    (σ : Option (ϱ.StepData c hk)) → (p : (ϱ.stepOpt σ).Index) → ((ϱ.stepOpt σ).term p).Field → ℂ
  | none => fun p ↦ p.elim
  | some σ => stepFactor W σ

theorem measurable_stepOptFactor :
    (σ : Option (ϱ.StepData c hk)) → ∀ p, Measurable (stepOptFactor W σ p)
  | none => fun p ↦ p.elim
  | some σ => measurable_stepFactor W σ

@[simp]
theorem stepOptFactor_some (σ : ϱ.StepData c hk) : stepOptFactor W (some σ) = stepFactor W σ :=
  rfl

/-- **The factor which the step carries is bounded by the bound of the factor** ([WL]
`prop:step-identity`: `⟨F⟩` is an expectation, `|⟨F⟩| ≤ sup |F|`), for a positive density under the
hypotheses with which the step carries a factor
(`CoreTerm.StepFactorHyp.norm_newStepIntegrandMul_le`; off the support of the new term the factor
is `0`). -/
theorem norm_stepFactor_le {σ : ϱ.StepData c hk} (h : σ.FactorHyp)
    (hpos : ϱ.toDensityExpansion.IsPositive) {B : ϱ.Index → ℝ} (hWb : ∀ i x, ‖W i x‖ ≤ B i)
    (p : (ϱ.step σ).Index) (y : ((ϱ.step σ).term p).Field) : ‖stepFactor W σ p y‖ ≤ B p.1 := by
  by_cases hy : ((ϱ.step σ).term p).integrand y = 0
  · have h0 : stepFactor W σ p y = 0 := ExpansionTerm.divIntegrand_of_integrand_eq_zero hy
    rw [h0, norm_zero]
    exact (norm_nonneg _).trans (hWb p.1 (CoreTerm.stepTermBase (ϱ.term p.1) c
      (σ.componentForm p.1) (σ.setting p.1) p.2.1 p.2.2.1 p.2.2.2 y))
  · have key := (h p.1).norm_newStepIntegrandMul_le (t' := σ.threshold)
      (σ.hasReferenceFamilies p.1) (hpos p.1) (hWb p.1) p.2.1 p.2.2.1 p.2.2.2 y
    rw [← integrand_mul_stepFactor W σ p hy, norm_mul, mul_comm (B p.1)] at key
    exact le_of_mul_le_mul_left key (norm_pos_iff.2 hy)

/-- **The factor of the step with optional data is bounded by the bound of the factor**, if the
data satisfy the hypotheses with which the step carries a factor (`norm_stepFactor_le`). -/
theorem norm_stepOptFactor_le {o : Option (ϱ.StepData c hk)} (h : ∀ σ ∈ o, σ.FactorHyp)
    (hpos : ϱ.toDensityExpansion.IsPositive) {B : ℝ} (hWb : ∀ i x, ‖W i x‖ ≤ B)
    (p : (ϱ.stepOpt o).Index) (y : ((ϱ.stepOpt o).term p).Field) :
    ‖stepOptFactor W o p y‖ ≤ B := by
  cases o with
  | none => exact p.elim
  | some σ => exact norm_stepFactor_le W (h σ rfl) hpos (B := fun _ ↦ B) hWb p y

variable {W} (hW : ∀ i, Measurable (W i))

/-- **[WL] `eq:carried-step`: the step of the density with the factor `W`, with the data of the
density, is the step of the density times the factor `⟨F⟩` which the step carries**
(`CoreTerm.newStepTerm_mulIntegrand` at every term), for a positive density and bounded factors
under the hypotheses with which the step carries a factor. -/
theorem step_mulIntegrand {σ : ϱ.StepData c hk} (h : σ.FactorHyp)
    (hpos : ϱ.toDensityExpansion.IsPositive) (hWb : ∀ i, ∃ B, ∀ x, ‖W i x‖ ≤ B) :
    (ϱ.mulIntegrand W hW).step (σ.mulIntegrand W hW) =
      (ϱ.step σ).mulIntegrand (stepFactor W σ) (measurable_stepFactor W σ) := by
  simp only [step, mulIntegrand]
  congr 1
  funext p
  exact CoreTerm.newStepTerm_mulIntegrand (hW p.1) (h p.1) (σ.hasReferenceFamilies p.1) (hpos p.1)
    (hWb p.1) p.2.1 p.2.2.1 p.2.2.2

end Density

/-! ### The tests of the cubes outside `W_{n-1}^{∼4}`: the premise of `lem:box-tests` -/

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  (t : CoreTerm C G n) (c : DensityConstants C G) (P : OperationParams)

/-- **The integrand of a term carries the tests of the cubes outside `W_{n-1}^{∼4}` in its small and
old components** (Core, `lem:box-tests`, its premise: "the function under the operation of a term
of a fresh density contains the factor `χ̄(f_□(V_n)/ε_n)` of every cube `□` of `𝗌_n` in
`X \ W_{n-1}^{∼4}`"): at every field at which the integrand does not vanish, the test function of
the cubes of `𝗌_n` in `X \ W_{n-1}^{∼4}` does not vanish at the block field, for every small and
old component `X` of the label.  The Core takes the factors of the cubes in `Ω_n` from
`χ_n(Ω_n)` and those of the cubes in `X \ Ω_n = W_{n-1}^{∼8}` from the weight `ζ(Ω^c_n)` of the
step which formed the term (`hasBoxTests_newStepTerm`); a term which has passed through an
operation of its order need not carry them.  The operation `𝐑` needs them to carry the new terms
by their test function (`HasHistorySupport.rOperationCoreTerm`). -/
def HasBoxTests : Prop :=
  ∀ x, t.integrand x ≠ 0 → ∀ X, t.label.IsSmallOld P X →
    c.historyTests.regionTest n t.label.ord_le
      ((C.pi n t.label.ord_le).unionSites X \ t.label.oldNbhd X (n - 1) 4) (t.toBlock x) ≠ 0

variable {t c P}

/-- Multiplying the integrand keeps the tests of `lem:box-tests`. -/
theorem HasBoxTests.mulIntegrand (h : t.HasBoxTests c P) (W : t.Field → ℂ) (hW : Measurable W) :
    (t.mulIntegrand W hW).HasBoxTests c P := fun x hx ↦
  h x (left_ne_zero_of_mul (show t.integrand x * W x ≠ 0 from hx))

/-- The factor of a history keeps the tests of `lem:box-tests`. -/
theorem HasBoxTests.mulFactor (h : t.HasBoxTests c P) (a : ℝ) : (t.mulFactor a).HasBoxTests c P :=
  h.mulIntegrand _ _

/-- At the order `0` every term has the tests of `lem:box-tests`: the test functions are `1`. -/
theorem hasBoxTests_of_ord_zero (t : CoreTerm C G 0) : t.HasBoxTests c P := fun _ _ _ _ ↦ by
  rw [HistoryTests.regionTest_zero]
  exact one_ne_zero

variable (t c) {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}

/-- **The new terms of a step carry the tests of `lem:box-tests`** (Core, `lem:box-tests` and its
proof, for the terms of a fresh density): for a small and old component `X` of the new label of the
order `n + 1`, the step `n → n + 1` has `D₁ ∩ X = X \ W_n^{∼4}` (`def:step-regions`(i),
`def:treated-components`(iii)), and `X \ Ω_{n+1} = W_n^{∼8}` (`eq:old-component`) holds exactly
when no cube of `𝖯` or `𝖰` contributes in `X` (`eq:new-omega`).  So in every term of
`ζ(Ω^c_{n+1})` (`HistoryTests.zetaTerm`) the cubes of `𝗌_{n+1}` in `X \ W_n^{∼4}` outside
`Ω_{n+1}` carry the factor `χ̄(f_□(V_{n+1})/ε_{n+1})`, and those in `Ω_{n+1}` carry it in
`χ_{n+1}(Ω_{n+1})`, both factors of the integrand of the new term (`stepTermIntegrand`), for every
data of the operation.  Both are read at the block field of the new term: the integrand evaluates
`ζ(V, W)` (`stepFieldWeight`) at `V` the field `eq:step-field` of the inner variable `A` and at
`W = (W, M(V^{out}_n))` (`stepNewField`), which does not depend on `A` and is the block field
`stepTermToBlock`; the plaquette tests of `ζ` read `W`, only its deviation tests read `V`.  So a
nonzero integral over `A` has a nonzero term of `ζ` at some `A`, whose plaquette tests are those
of the claim at the block field.  `sorry`: reading these factors off `stepTermIntegrand`, through
the sum `ζ` and the integral over the inner variable, is not yet done. -/
theorem hasBoxTests_newStepTerm (f : t.ComponentForm)
    (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
    (hT : T.HasReferenceFamilies) (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx) (P : OperationParams) :
    (t.newStepTerm c f T hT Ω R t' Λ).HasBoxTests c P := by
  sorry

end CoreTerm

namespace Density

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The terms of `T ϱ` carry the tests of `lem:box-tests`** (`CoreTerm.hasBoxTests_newStepTerm`).
-/
theorem hasBoxTests_term_step (σ : ϱ.StepData c hk) (P : OperationParams) (p : (ϱ.step σ).Index) :
    ((ϱ.step σ).term p).HasBoxTests c P :=
  CoreTerm.hasBoxTests_newStepTerm _ _ _ _ _ _ _ _ _ P

/-- **The terms of the step with optional data carry the tests of `lem:box-tests`**: those of
`T ϱ` (`hasBoxTests_term_step`); the density without terms has none. -/
theorem hasBoxTests_term_stepOpt (σ : Option (ϱ.StepData c hk)) (P : OperationParams)
    (p : (ϱ.stepOpt σ).Index) : ((ϱ.stepOpt σ).term p).HasBoxTests c P := by
  cases σ with
  | none => exact p.elim
  | some σ => exact hasBoxTests_term_step σ P p

end Density

/-! ### The `𝐑`-operation carries a factor through the base point -/

namespace ExpansionTerm

variable {V : Type*} [MeasurableSpace V] (u : ExpansionTerm V) {W : u.Field → ℂ}
  (hW : Measurable W)

/-- Multiplying by a real function of the block field commutes with multiplying the integrand. -/
theorem mulIntegrand_mulBlock {g : V → ℝ} (hg : Measurable g) :
    (u.mulIntegrand W hW).mulBlock hg = (u.mulBlock hg).mulIntegrand W hW :=
  ((u.mulIntegrand_mulIntegrand _ _ hW _).trans (u.withIntegrand_congr _ _
    (funext fun x ↦ congrArg (u.integrand x * ·) (mul_comm _ _)))).trans
    (u.mulIntegrand_mulIntegrand _ _ _ hW).symm

/-- **The resampling of a term with a factor** is the resampling of the term with the factor at
the first component (`integrand_resample`: the resampling reads the integrand at the old field). -/
theorem mulIntegrand_resample {N m : ℕ} {G : GaugeGroup N} (u : ExpansionTerm (GField G m))
    {W : u.Field → ℂ} (hW : Measurable W) (B : Finset (Fin 4 × Site m))
    (κ : ProbabilityTheory.Kernel (GField G m) (B → G.carrier))
    [ProbabilityTheory.IsSFiniteKernel κ] :
    (u.mulIntegrand W hW).resample B κ =
      (u.resample B κ).mulIntegrand (fun p ↦ W p.1) (hW.comp measurable_fst) :=
  rfl

end ExpansionTerm

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier]
  (P : ROperationParams) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)

/-- **The parts of `Π_{X ∈ l} 𝐑_X` on a term with a factor are the parts on the term with the
factor at the base point** (Core, `def:r-operation`(iii); Supplement
`S-prop:ensemble-operation`(ii), "the operation of a component does not depend on the measure on
which it acts beyond its image on the fields outside the box"): each `𝐑_X` resamples the fields of
the box and multiplies by a function of the block field, and so acts on a factor of the integrand
through the base point (`rComponentsTermBase`). -/
theorem rComponentsTerm_mulIntegrand (l : List (Finset (C.pi n ℓ.ord_le).Idx))
    (𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (u : ExpansionTerm (GField G (C.cellNum n)))
    {W : u.Field → ℂ} (hW : Measurable W) :
    ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ (u.mulIntegrand W hW) =
      (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ u).mulIntegrand (W ∘ ℓ.rComponentsTermBase P 𝔫 r s l 𝒳₁ u)
        (hW.comp (measurable_rComponentsTermBase 𝒳₁ u l)) := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    rw [rComponentsTerm_cons, ih]
    simp only [rComponentTerm, boxResampleTerm]
    rw [ExpansionTerm.mulIntegrand_resample, ExpansionTerm.mulIntegrand_mulBlock]
    rfl

variable {P 𝔫 r s} {l : List (Finset (C.pi n ℓ.ord_le).Idx)}
  {𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {u : ExpansionTerm (GField G (C.cellNum n))}
  {x : (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ u).Field}

/-- **Where the integrand of a part of `Π_{X ∈ l} 𝐑_X` does not vanish, that of the term does not
vanish at the base point** (Core, `def:r-operation`(iii)): each `𝐑_X` resamples the field of the
box and multiplies the integrand by a weight. -/
theorem integrand_ne_zero_of_rComponentsTerm
    (hx : (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ u).integrand x ≠ 0) :
    u.integrand (ℓ.rComponentsTermBase P 𝔫 r s l 𝒳₁ u x) ≠ 0 := by
  induction l with
  | nil => exact hx
  | cons X l ih => exact ih (left_ne_zero_of_mul hx)

/-- **Where the integrand of a part of `Π_{X ∈ l} 𝐑_X` does not vanish, the test `χ_n(X^{∼-6})` of
every component `X ∈ l` of the first class does not vanish at its block field** (Core,
`def:r-operation`(iii), `eq:r-component`, `lem:box-tests`), for a list of distinct small and old
components: the part of `𝐑_X` of the first class multiplies the integrand by `χ_n(X^{∼-6})` of the
block field after the resampling of `Λ_X`, and the later resamplings, of the boxes of the other
components, do not change the field in `X`, which `χ_n(X^{∼-6})` reads
(`componentTest_glue_of_disjoint`). -/
theorem componentTest_ne_zero_of_rComponentsTerm
    (hl : ∀ X ∈ l, ℓ.IsSmallOld P.toOperationParams X) (hnd : l.Nodup)
    (hx : (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ u).integrand x ≠ 0) {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hXl : X ∈ l) (hX₁ : X ∈ 𝒳₁) :
    ℓ.componentTest X 𝔫.toHistoryTests ((ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ u).toBlock x) ≠ 0 := by
  induction l with
  | nil => exact absurd hXl List.not_mem_nil
  | cons Y l ih =>
    have hx' := right_ne_zero_of_mul hx
    obtain rfl | hXl := List.mem_cons.1 hXl
    · have h := Complex.ofReal_ne_zero.1 hx'
      rw [decide_eq_true hX₁, componentWeight_true] at h
      exact h
    obtain ⟨hYl, hnd⟩ := List.nodup_cons.1 hnd
    have hXY : X ≠ Y := fun h ↦ hYl (h ▸ hXl)
    change ℓ.componentTest X 𝔫.toHistoryTests (GField.glue (ℓ.treatedBoxBonds P Y) x.2
      ((ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ u).toBlock x.1)) ≠ 0
    have hd := (hl X (List.mem_cons_of_mem _ hXl)).disjoint_treatedBoxBonds_bondsWithin
      (hl Y List.mem_cons_self) hXY
    rw [componentTest_glue_of_disjoint X _ hd]
    exact ih (fun Z hZ ↦ hl Z (List.mem_cons_of_mem _ hZ)) hnd (left_ne_zero_of_mul hx) hXl

end Label

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  (t : CoreTerm C G n) (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (c : DensityConstants C G)
  (𝔱 : TransportRule G C.toScales) (ρ : t.label.RChoice) {W : t.Field → ℂ} (hW : Measurable W)

/-- **The part `ρ` of `𝐑` on a term with a factor is the part on the term with the factor at the
base point** (Core, `def:r-operation`(iii), (iv); Supplement `S-prop:ensemble-operation`(ii)), as
terms of an expansion (fields, measure, block field and integrand): `τ_{t,𝒳}` of the term with the
factor is `τ_{t,𝒳}` with the factor, and the parts of `Π_{X ∈ 𝒳} 𝐑_X` carry it through the base
point (`Label.rComponentsTerm_mulIntegrand`).  The equality is one of expansion terms: the fields
of the two parts are equal types but not by definition (the parts are a fold over the list of the
treated components), so the two new terms with their states are not compared. -/
theorem toExpansionTerm_rOperationCoreTerm_mulIntegrand :
    ((t.mulIntegrand W hW).rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).toExpansionTerm =
      (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).toExpansionTerm.mulIntegrand
        (W ∘ t.rOperationBase P hL 𝔫 r s ρ) (hW.comp (t.measurable_rOperationBase P hL 𝔫 r s ρ)) :=
  (congrArg (t.label.rComponentsTerm P 𝔫 r s ρ.treated.toList ρ.first)
    (t.toExpansionTerm.withIntegrand_congr _ _ (funext fun _ ↦ mul_right_comm _ _ _))).trans
    (t.label.rComponentsTerm_mulIntegrand P 𝔫 r s _ _
      (t.rDecompositionTerm P hL 𝔫 r s ρ.treated).toExpansionTerm hW)

variable {t P hL 𝔫 r s c 𝔱 ρ} in
/-- **The parts of `𝐑` on a term are carried by their history set and the support of their test
function** (Core, `def:density`(iv), `def:history`(iii)(a), `thm:r-operation`(i), `lem:box-tests`),
for a term which is so carried (`HasHistorySupport`) and which carries the tests of the cubes of
`𝗌_n` outside `W_{n-1}^{∼4}` in its small and old components (`HasBoxTests`, the premise of
`lem:box-tests`: a term of a fresh density, `hasBoxTests_newStepTerm`), for a choice which treats
small and old components, the stages reading the tests of the constants.

At a field `x` of the part at which its integrand does not vanish, the integrand of `τ_t` does not
vanish at the base point `y` (`Label.integrand_ne_zero_of_rComponentsTerm`), so `y` lies in the
history set of `τ_t` with `χ_n(Ω_n) ≠ 0` there, which is the history set of the part.  The new test
function `χ_n(Ω'_n)` has the cubes of `χ_n(Ω_n)`, those of `𝗌_n` in `X \ W_{n-1}^{∼4}` for the
treated components `X`, which `τ_t` tests at `y` and which read the field off the boxes, and those
of `X^{∼-6}` for the components of the first class, whose tests the part carries in its integrand
(`Label.componentTest_ne_zero_of_rComponentsTerm`); `HistoryTests.labelTest_rLabel_ne_zero`.

Without `HasBoxTests` the statement fails: the cubes of `X \ (Ω_n ∪ X^{∼-6})` are tested by no
factor of the integrand of a general term.  The components need not lie in short boxes. -/
theorem HasHistorySupport.rOperationCoreTerm (h : t.HasHistorySupport c)
    (hb : t.HasBoxTests c P.toOperationParams) (h𝔫 : 𝔫.toHistoryTests = c.historyTests)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).HasHistorySupport c := by
  intro x hx
  have hx' : (t.label.rComponentsTerm P 𝔫 r s ρ.treated.toList ρ.first
      (t.rDecompositionTerm P hL 𝔫 r s ρ.treated).toExpansionTerm).integrand x ≠ 0 := hx
  have hy : t.integrand (t.rOperationBase P hL 𝔫 r s ρ x) ≠ 0 :=
    left_ne_zero_of_mul (Label.integrand_ne_zero_of_rComponentsTerm hx')
  obtain ⟨hyh, hyχ⟩ := h _ hy
  refine ⟨mem_history_rOperationCoreTerm.2 ⟨hyh, hyχ⟩, ?_⟩
  rw [testFunction, label_rOperationCoreTerm]
  refine c.historyTests.labelTest_rLabel_ne_zero hρ _ (fun b hb ↦
    toBlock_rOperationTerm_of_forall_notMem x fun X hX hbX ↦
      hb (Scales.bondsMeeting_mono (Finset.subset_biUnion_of_mem _ hX) hbX)) hyχ
    (fun X hX ↦ hb _ hy X (hρ X hX)) fun X hX ↦ ?_
  have := Label.componentTest_ne_zero_of_rComponentsTerm (fun X hX ↦ hρ X (Finset.mem_toList.1 hX))
    (Finset.nodup_toList _) hx' (Finset.mem_toList.2 (ρ.first_subset hX)) hX
  rwa [h𝔫] at this

end CoreTerm

namespace Density

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {ϱ : Density C G n} (W : ∀ i, (ϱ.term i).Field → ℂ) (P : ROperationParams) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)

/-- **The factor which the `𝐑`-operation carries to the new terms** (Supplement
`S-prop:ensemble-operation`(ii); Core `def:r-operation`): the factor of the term `τ_t` at the base
point of the field of the new term (`CoreTerm.rOperationBase`).  The parts of `𝐑` act on the
integrand of a term through the base point, so that the new term of the term with the factor is the
new term times this factor (`rOperationMean_mulIntegrand`). -/
def rOperationMeanFactor (p : (ϱ.rOperationMean P hL 𝔫 s c 𝔱).Index)
    (x : ((ϱ.rOperationMean P hL 𝔫 s c 𝔱).term p).Field) : ℂ :=
  W p.1 ((ϱ.term p.1).rOperationBase P hL 𝔫 p.2.1.extend s p.2.2.choice x)

theorem measurable_rOperationMeanFactor (hW : ∀ i, Measurable (W i))
    (p : (ϱ.rOperationMean P hL 𝔫 s c 𝔱).Index) :
    Measurable (rOperationMeanFactor W P hL 𝔫 s c 𝔱 p) :=
  (hW p.1).comp (CoreTerm.measurable_rOperationBase ..)

variable {W} (hW : ∀ i, Measurable (W i))

/-- **`𝐑(W ϱ) = W(base) 𝐑ϱ`, term by term** (Supplement `S-prop:ensemble-operation`(ii); Core
`def:r-operation`): every term of the mean of the `𝐑`-operation on the density with the factor `W`
is, as a term of an expansion, the term of the mean on the density with the factor at the base
point (`CoreTerm.toExpansionTerm_rOperationCoreTerm_mulIntegrand`; the weight of the orientations
commutes with the factor). -/
theorem toExpansionTerm_rOperationMean_mulIntegrand
    (p : ((ϱ.mulIntegrand W hW).rOperationMean P hL 𝔫 s c 𝔱).Index) :
    (((ϱ.mulIntegrand W hW).rOperationMean P hL 𝔫 s c 𝔱).term p).toExpansionTerm =
      (((ϱ.rOperationMean P hL 𝔫 s c 𝔱).mulIntegrand (rOperationMeanFactor W P hL 𝔫 s c 𝔱)
        (measurable_rOperationMeanFactor W P hL 𝔫 s c 𝔱 hW)).term p).toExpansionTerm := by
  obtain ⟨i, r, ρ⟩ := p
  have e := CoreTerm.toExpansionTerm_rOperationCoreTerm_mulIntegrand (ϱ.term i) P hL 𝔫 r.extend s c
    𝔱 ρ.choice (hW i)
  calc _ = ExpansionTerm.mulIntegrand
        (((ϱ.term i).mulIntegrand (W i) (hW i)).rOperationCoreTerm P hL 𝔫 r.extend s c 𝔱
          ρ.choice).toExpansionTerm
        (fun _ ↦ ((ϱ.term i).label.orientationWeight P.toOperationParams : ℂ)) measurable_const :=
        rfl
    _ = ExpansionTerm.mulIntegrand (ExpansionTerm.mulIntegrand
          ((ϱ.term i).rOperationCoreTerm P hL 𝔫 r.extend s c 𝔱 ρ.choice).toExpansionTerm
          (W i ∘ (ϱ.term i).rOperationBase P hL 𝔫 r.extend s ρ.choice)
          ((hW i).comp (CoreTerm.measurable_rOperationBase ..)))
        (fun _ ↦ ((ϱ.term i).label.orientationWeight P.toOperationParams : ℂ))
        measurable_const := by
        rw [e]
    _ = _ := ExpansionTerm.withIntegrand_congr
        ((ϱ.term i).rOperationCoreTerm P hL 𝔫 r.extend s c 𝔱 ρ.choice).toExpansionTerm _ _
        (funext fun _ ↦ mul_right_comm _ _ _)

/-! ### The complex measure of a density -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (ϱ) in
/-- **The integral of a function against the complex measure of a density** ([WL]
`eq:numerator-integral`: `∫ N_k(V_k) dV_k`; Core `lem:r-integrals` for complex measures): the sum
over the terms of the integrals `∫ f d𝐓[F]` (`ExpansionTerm.complexIntegral`).  For a positive
density and `f = 1` it is the total mass (`DensityExpansion.toMeasure_apply_univ`); the sum is
`0` if it does not converge. -/
def complexIntegral (f : GField G (C.cellNum n) → E) : E :=
  ∑' i, (ϱ.term i).complexIntegral f

/-- **`∫ f d𝐑(W ϱ) = ∫ f d(W(base) 𝐑ϱ)`** (`toExpansionTerm_rOperationMean_mulIntegrand`). -/
theorem complexIntegral_rOperationMean_mulIntegrand (f : GField G (C.cellNum n) → E) :
    ((ϱ.mulIntegrand W hW).rOperationMean P hL 𝔫 s c 𝔱).complexIntegral f =
      ((ϱ.rOperationMean P hL 𝔫 s c 𝔱).mulIntegrand (rOperationMeanFactor W P hL 𝔫 s c 𝔱)
        (measurable_rOperationMeanFactor W P hL 𝔫 s c 𝔱 hW)).complexIntegral f :=
  tsum_congr fun p ↦ congrArg (·.complexIntegral f)
    (toExpansionTerm_rOperationMean_mulIntegrand P hL 𝔫 s c 𝔱 hW p)

variable {P hL 𝔫 s c 𝔱}

/-- **The terms of `𝐑ϱ` are carried by their history sets and the supports of their test
functions** (Core, `def:density`(iv), `thm:r-operation`(i), `lem:box-tests`), if the terms of `ϱ`
are and carry the tests of `lem:box-tests`, the stages reading the tests of the constants
(`CoreTerm.HasHistorySupport.rOperationCoreTerm`; the weight of the orientations is a further
factor of the integrand). -/
theorem hasHistorySupport_term_rOperationMean (h : ∀ i, (ϱ.term i).HasHistorySupport c)
    (hb : ∀ i, (ϱ.term i).HasBoxTests c P.toOperationParams)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (p : (ϱ.rOperationMean P hL 𝔫 s c 𝔱).Index) :
    ((ϱ.rOperationMean P hL 𝔫 s c 𝔱).term p).HasHistorySupport c :=
  ((h p.1).rOperationCoreTerm (hb p.1) h𝔫 p.2.2.treatsSmallOld).mulIntegrand _ measurable_const

/-- **The terms of `𝐑 F T ϱ` are carried by their history sets and the supports of their test
functions if those of `T ϱ` are** (Core, `thm:inductive`, `def:density`(iv), `lem:box-tests`):
the terms of `T ϱ` carry the tests of `lem:box-tests` (`hasBoxTests_term_stepOpt`), the factor `F`
keeps both properties, and the operation, with the stages of the constants, carries them
(`hasHistorySupport_term_rOperationMean`).  This is the clause `StepTermHyp.hasHistorySupport` of
the next step. -/
theorem hasHistorySupport_term_rOperationMean_mulFactor_stepOpt {hk : n < C.k}
    {σ : Option (ϱ.StepData c hk)} (h : ∀ p, ((ϱ.stepOpt σ).term p).HasHistorySupport c) (a : ℝ)
    (g : ℕ → ℝ) (p : (((ϱ.stepOpt σ).mulFactor a).rOperationMean P hL (c.stageNumbers g) s c
      𝔱).Index) :
    ((((ϱ.stepOpt σ).mulFactor a).rOperationMean P hL (c.stageNumbers g) s c 𝔱).term
      p).HasHistorySupport c :=
  hasHistorySupport_term_rOperationMean (ϱ := (ϱ.stepOpt σ).mulFactor a)
    (fun i ↦ (h i).mulIntegrand _ (CoreTerm.measurable_historyFactor _ a))
    (fun i ↦ (hasBoxTests_term_stepOpt σ _ i).mulFactor a) rfl p

end Density

end WilsonLoop

end CoreLean
