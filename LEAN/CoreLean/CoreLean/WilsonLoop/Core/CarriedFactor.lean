import CoreLean.WilsonLoop.Core.BoxTests
import CoreLean.WilsonLoop.Core.HistoryFactor
import CoreLean.WilsonLoop.Core.ROperationMean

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

## Main statements

* `DensityTerm.ComponentForm.IsStepGaugeInvariant.mulIntegrand`: the invariance of `Φ W` of the
  step identity follows from those of `Φ` and of `W` ([WL], the proof of `prop:step-identity`).
* `CoreTerm.StepTermHyp.newStepIntegrandMul_eq_zero`: the new terms of a positive term with a
  bounded factor vanish where those of the term do ([WL], the proof of `prop:step-identity`: "the
  inner integral is positive").
* `CoreTerm.newStepTerm_mulIntegrand`, `Density.step_mulIntegrand`: **[WL] `eq:carried-step`**,
  `T(W ϱ) = ⟨F⟩ Tϱ` term by term.
* `Label.rComponentsTerm_mulIntegrand`, `CoreTerm.toExpansionTerm_rOperationCoreTerm_mulIntegrand`,
  `Density.toExpansionTerm_rOperationMean_mulIntegrand`,
  `Density.complexIntegral_rOperationMean_mulIntegrand`: `𝐑(W ϱ) = W(base) 𝐑ϱ` term by term, as
  terms of an expansion and as complex measures.
* `CoreTerm.HasHistorySupport.rOperationCoreTerm`: the parts of `𝐑` on a term carried by its
  history set and the support of `χ_n(Ω_n)` are so carried (`sorry`, tentative).

## Implementation notes

* **The quotient.**  `divIntegrand` is `F/F_ℓ`, which is `0` where `F_ℓ` vanishes (`div_zero`); on
  the support of the term the integrand times the quotient is `F` (`integrand_mul_divIntegrand`),
  and off it `F` vanishes as well for the new terms of a step (`newStepIntegrandMul_eq_zero`).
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

/-- **The new terms of a positive term with a bounded factor vanish where those of the term do**
([WL], the proof of `prop:step-identity`: "The inner integral is positive, being the exponential
of the sum of Core, `eq:inner-background`, and by the definition of the expectation the inner
integral with the factor `F` equals `𝖨⟨F⟩`"): under the hypotheses of `lem:step-term`, at a field
of a new term at which its integrand vanishes, the integrand of the new term of the term with the
factor vanishes.  Either an outer factor of the new term vanishes, which the new term of the term
with the factor carries as well, or the integral over the inner variable of a nonnegative
function, bounded on the bounded domain of the fluctuation field, vanishes; then the function
vanishes almost everywhere, and so does its product with the bounded factor.  `sorry`: the
integrability over the inner variable at a fixed outer variable is not yet stated (the bound of
`integrableOn_fluctFactor` on the compact slice of the domain). -/
theorem StepTermHyp.newStepIntegrandMul_eq_zero (h : t.StepTermHyp c f T t')
    (hT : T.HasReferenceFamilies) (ht : t.IsPositive) (hWb : ∃ B, ∀ x, ‖W x‖ ≤ B)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (Λ : Finset (C.r (n + 1) hk).Idx)
    {y : t.stepTermField c f T Ω R Λ}
    (hy : (t.newStepTerm c f T hT Ω R t' Λ).integrand y = 0) :
    t.newStepIntegrandMul c f T hT Ω R t' Λ W y = 0 := by
  sorry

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
of the two new terms), for a positive term with a bounded factor under the hypotheses of
`lem:step-term` (`StepTermHyp.newStepIntegrandMul_eq_zero`). -/
theorem newStepTerm_mulIntegrand {t' : ℝ≥0∞} (h : t.StepTermHyp c f T t')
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

variable {W} (hW : ∀ i, Measurable (W i))

/-- **[WL] `eq:carried-step`: the step of the density with the factor `W`, with the data of the
density, is the step of the density times the factor `⟨F⟩` which the step carries**
(`CoreTerm.newStepTerm_mulIntegrand` at every term), for a positive density and bounded factors
under the hypotheses of `lem:step-term`. -/
theorem step_mulIntegrand {σ : ϱ.StepData c hk} (h : σ.Hyp)
    (hpos : ϱ.toDensityExpansion.IsPositive) (hWb : ∀ i, ∃ B, ∀ x, ‖W i x‖ ≤ B) :
    (ϱ.mulIntegrand W hW).step (σ.mulIntegrand W hW) =
      (ϱ.step σ).mulIntegrand (stepFactor W σ) (measurable_stepFactor W σ) := by
  simp only [step, mulIntegrand]
  congr 1
  funext p
  exact CoreTerm.newStepTerm_mulIntegrand (hW p.1) (h p.1) (σ.hasReferenceFamilies p.1) (hpos p.1)
    (hWb p.1) p.2.1 p.2.2.1 p.2.2.2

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

variable {t P hL 𝔫 r s ρ} in
/-- **The parts of `𝐑` on a term are carried by their history set and the support of their test
function** (Core, `def:density`(iv), `def:history`(iii)(a), `thm:r-operation`(i)), if the term is
(`HasHistorySupport`), for a choice which treats small and old components, those of the second
class in short boxes (ledger #481).  The history set of the part is the set of the fields whose
base point lies in the history set of `τ_t` with `χ_n(Ω_n) ≠ 0` there, and the integrand of the
part is that of `τ_{t,𝒳}` at the base point times functions of the block field, so the integrand
vanishes off the history set.  The test function `χ_n(Ω'_n)` of the new label has more factors
than that of `τ_t` (`Label.densityTestRegion_subset_densityTestRegion_rLabel`): those of `Ω_n`,
which read the block field off the boxes, where it is that of the base point, and those of the
treated components of the first class off the relic regions, which the part carries in its
integrand (the factors `χ_n(X^{∼-6})` of `Label.rComponentTerm`).  `sorry`: that the new test
region is covered so (the converse of `HistoryTests.labelTest_ne_zero_of_rLabel`) is not yet
stated; tentative.  Iterating the step needs it for the terms of `𝐑ϱ`
(`CoreTerm.StepTermHyp.hasHistorySupport`). -/
theorem HasHistorySupport.rOperationCoreTerm (h : t.HasHistorySupport c)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (hS : ρ.SecondClassInShortBox) :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).HasHistorySupport c := by
  sorry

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

end Density

end WilsonLoop

end CoreLean
