import CoreLean.WilsonLoop.Core.CarriedFactor
import CoreLean.WilsonLoop.ForMathlib.Analysis.Asymptotics.MulBounded
import CoreLean.WilsonLoop.Lattice.ActionBound

/-!
# The integrand of a term is dominated by its tests — `Φ` along the construction

The proof of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "It is bounded")
needs the reduced integrand `Φ = F / χ_n(Ω_n)` of the given term (`CoreTerm.reducedIntegrand`) to
be bounded.  It is as soon as the integrand is dominated by the test function,
`|F| ≤ M χ_n(Ω_n)` (`CoreTerm.exists_norm_reducedIntegrand_le_of_isBigO`).  Domination,
`F =O[⊤] χ_n(Ω_n)` in the sense of `Asymptotics.IsBigO`, is the form of "`Φ` is bounded" which the
operations of the construction carry from one order to the next:

* the factor `F_{n+1} = exp(c A(φ_n, U_n))` of Core `thm:step-density` is bounded, the action of a
  gauge field on the finite torus being bounded (`CoreTerm.norm_historyFactor_le`), and so keeps
  the domination (`CoreTerm.isBigO_integrand_mulFactor`);
* the step `T`: a new term is dominated by the tests which a term of a fresh density carries
  (`CoreTerm.freshTest`), those of `χ_{n+1}(Ω_{n+1})` and, from the weight `ζ(Ω^c_{n+1})`
  (Core `def:step-weights`(i)), those of the cubes of `𝗌_{n+1}` in `X \ W_n^{∼4}` outside
  `Ω_{n+1}` for the small and old components `X` (Core `lem:box-tests`;
  `CoreTerm.StepFactorHyp.isBigO_integrand_newStepTerm`).  It splits into a combinatorial part,
  that `ζ(Ω^c_{n+1})` is at most a constant times these tests
  (`HistoryTests.exists_stepZeta_le_mul_regionTest_freshTestRegion`, `Core/StepBoxTests.lean`),
  and an analytic part, that
  the integrand is dominated by `χ_{n+1}(Ω_{n+1})` times any bound of `ζ(Ω^c_{n+1})`
  (`CoreTerm.StepFactorHyp.isBigO_integrand_newStepTerm_of_stepZeta_le`, `sorry`);
* the operation `𝐑` (Core `def:r-operation`, `lem:box-tests`): a part of `𝐑` on a term dominated
  by these tests is dominated by its test function `χ_n(Ω'_n)`
  (`CoreTerm.isBigO_integrand_rOperationCoreTerm`, in `Core/ROperationTestBound.lean`).

## Main definitions

* `CoreTerm.freshTest`: the tests `χ_n(Ω_n) χ_n(freshTestRegion)` which the integrand of a term of
  a fresh density carries (Core `lem:box-tests`).

## Main statements

* `CoreTerm.exists_norm_reducedIntegrand_le_of_isBigO`: `Φ` is bounded if `F =O[⊤] χ_n(Ω_n)`.
* `CoreTerm.norm_historyFactor_le`, `CoreTerm.isBigO_integrand_mulFactor`: the factor of a history
  is bounded and keeps the domination.
* `CoreTerm.StepFactorHyp.isBigO_integrand_newStepTerm_of_stepZeta_le` (`sorry`, tentative),
  `CoreTerm.StepFactorHyp.isBigO_integrand_newStepTerm`: the new terms of a step are dominated by
  the tests of a fresh density.
* `Density.isBigO_integrand_term_stepOpt`: so are the terms of `T ϱ`, for step data with which the
  step carries a bounded factor.

## Implementation notes

The region of the tests outside `χ_n(Ω_n)` (`Label.freshTestRegion`) and the qualitative form of
the tests, that the integrand vanishes where they do (`CoreTerm.HasBoxTests`, which the support of
the new terms of `𝐑` needs), are in `Core/StepBoxTests.lean`; `Φ` bounded needs the quantitative
form.  The cubes of `X \ W_{n-1}^{∼4}` in `Ω_n` are tested by `χ_n(Ω_n)` and are left out of the
second factor, so that no cube is tested twice.

## References

* Core `lem:step-term`, `thm:step-density`, `def:step-weights`(i), `def:r-operation`,
  `lem:box-tests`, `prop:boundary-change`(i), `lem:change-terms`(i).
-/

open Asymptotics Filter Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open CubeGrid

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}

variable [NeZero N]

namespace CoreTerm

variable {t : CoreTerm C G n} {c : DensityConstants C G}

/-! ### `Φ` bounded from the domination by the test function -/

/-- **`Φ` is bounded if the integrand is dominated by the test function**: where `χ_n(Ω_n)`
vanishes, `Φ = F / χ_n(Ω_n)` is `0`, and elsewhere `|Φ| = |F| / χ_n(Ω_n) ≤ M`. -/
theorem exists_norm_reducedIntegrand_le_of_isBigO
    (h : t.integrand =O[⊤] t.testFunction c) : ∃ M, ∀ x, ‖t.reducedIntegrand c x‖ ≤ M := by
  obtain ⟨M, hM⟩ := isBigO_top.1 h
  refine ⟨max M 0, fun x ↦ ?_⟩
  rw [reducedIntegrand, norm_div, Complex.norm_real]
  rcases eq_or_ne (t.testFunction c x) 0 with h0 | h0
  · simp [h0]
  · exact (div_le_iff₀ (norm_pos_iff.2 h0)).2 ((hM x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))

/-! ### The factor of a history -/

omit [CompactSpace G.carrier] [NeZero N] in
variable (t) in
/-- **The factor of a history is bounded**: `|exp(c A(φ_n, U_n))| ≤ exp(12 |c| ∑_x |φ_n(x)|)`, the
background `U_n` being a gauge field (`norm_weightedAction_le`). -/
theorem norm_historyFactor_le (a : ℝ) (x : t.Field) :
    ‖t.historyFactor a x‖ ≤ Real.exp (|a| * (12 * ∑ y, |t.action.cutoff n y|)) := by
  rw [historyFactor, Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (norm_weightedAction_le _ (t.isGField_backgroundConfig x).gauge) (abs_nonneg a)

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The factor of a history keeps the domination of the integrand** (Core `thm:step-density`;
`norm_historyFactor_le`). -/
theorem isBigO_integrand_mulFactor {f : t.Field → ℝ} (h : t.integrand =O[⊤] f) (a : ℝ) :
    (t.mulFactor a).integrand =O[⊤] f :=
  (h.mul_of_norm_le (t.norm_historyFactor_le a)).congr_left fun _ ↦ rfl

/-! ### The tests which a term of a fresh density carries -/

variable (t c) in
/-- **The tests which a term of a fresh density carries** (Core, `lem:box-tests`: "the function
under the operation of a term of a fresh density contains the factor `χ̄(f_□(V_n)/ε_n)` of every
cube `□` of `𝗌_n` in `X \ W_{n-1}^{∼4}`: for the cubes in `Ω_n` as factors of `χ_n(Ω_n)`, and for
the cubes in `X \ Ω_n = W_{n-1}^{∼8}` outside `W_{n-1}^{∼4}` as factors of `ζ(Ω^c_n)`"), for the
parameters `P` of the operation: the test function `χ_n(Ω_n)` of the term times the test function
of the region `Label.freshTestRegion` of the cubes of `X \ W_{n-1}^{∼4}` outside the region of
`χ_n(Ω_n)`, at the block field.  For a term formed by a step the region of `χ_n(Ω_n)` is `Ω_n`
(`Label.densityTestRegion_step`), as in the Core. -/
def freshTest (P : OperationParams) (x : t.Field) : ℝ :=
  t.testFunction c x * c.historyTests.regionTest n t.label.ord_le (t.label.freshTestRegion P)
    (t.toBlock x)

/-- The tests of a fresh density take their values in `[0, 1]`. -/
theorem freshTest_mem_Icc (P : OperationParams) (x : t.Field) :
    t.freshTest c P x ∈ Set.Icc (0 : ℝ) 1 :=
  have h₁ := c.historyTests.labelTest_mem_Icc t.label (t.toBlock x)
  have h₂ := c.historyTests.regionTest_mem_Icc n t.label.ord_le (t.label.freshTestRegion P)
    (t.toBlock x)
  ⟨mul_nonneg h₁.1 h₂.1, (mul_le_of_le_one_right h₁.1 h₂.2).trans h₁.2⟩

/-- The tests of a fresh density contain the test function of the term. -/
theorem freshTest_le_testFunction (P : OperationParams) (x : t.Field) :
    t.freshTest c P x ≤ t.testFunction c x :=
  mul_le_of_le_one_right (c.historyTests.labelTest_mem_Icc t.label (t.toBlock x)).1
    (c.historyTests.regionTest_mem_Icc ..).2

/-- At the order `0` the tests are `1`. -/
@[simp]
theorem freshTest_of_ord_zero (t : CoreTerm C G 0) (P : OperationParams) (x : t.Field) :
    t.freshTest c P x = 1 := by
  rw [freshTest, testFunction_of_ord_zero, HistoryTests.regionTest_zero, one_mul]

/-- The factor of a history keeps the tests: it changes neither the label nor the fields. -/
@[simp]
theorem freshTest_mulFactor (P : OperationParams) (a : ℝ) :
    (t.mulFactor a).freshTest c P = t.freshTest c P :=
  rfl

/-! ### The step -/

/-- **The new terms of a step are dominated by their test function and by the bounds of the weight
`ζ(Ω^c_{n+1})`** (Core, `lem:step-term`, the proof, "The Gaussian weight";
`prop:boundary-change`(i), `lem:change-terms`(i)): under the hypotheses with which the step
carries a bounded factor (`StepFactorHyp`, among them `Φ` bounded), if
`ζ(Ω^c_{n+1})(V_n, V_{n+1}) ≤ F(V_{n+1})` then the integrand of a new term is at most a constant
times `χ_{n+1}(Ω_{n+1}) F` at the block field.  The integrand is the outer factor (with
`χ_{n+1}(Ω_{n+1})` at the block field, `e^{E₀}`, `z^{(n)}`, `|det DΨ_{n+1}|` and the weight
`regionChangeWeight`) times the integral over the inner variable of
`ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆} (𝒥 / 𝒥|_{A=0}) Φ`, and `ζ` reads the inner
variable only through `V_n`.  The other factors are bounded: `Φ` by the hypothesis, the tests by
`1`, `|det DΨ_{n+1}|`, `𝒥 / 𝒥|_{A=0}` and `z^{(n)}` on the compact closures of the domains of the
inner and outer variables (`prop:boundary-change`(i): `Ψ_{n+1}` is a diffeomorphism near them;
`lem:change-terms`(i)), the fields ranging over the compact set `𝒲`.

The uniform bound of these factors of the measure is ours: the Core keeps them in the operation
`𝐓_{n+1}` of the new term and bounds only `Φ`.  `sorry`.  Tentative. -/
theorem StepFactorHyp.isBigO_integrand_newStepTerm_of_stepZeta_le {r : ℝ} {L : ℕ}
    {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
    {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
    (h : t.StepFactorHyp c T) (f : t.ComponentForm) (hT : T.HasReferenceFamilies)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) {F : GField G (C.cellNum (n + 1)) → ℝ}
    (hF : ∀ V W, c.historyTests.stepZeta t.label hk T.g Ω V W ≤ F W) :
    (t.newStepTerm c f T hT Ω R t' Λ).integrand =O[⊤] fun y ↦
      (t.newStepTerm c f T hT Ω R t' Λ).testFunction c y *
        F ((t.newStepTerm c f T hT Ω R t' Λ).toBlock y) := by
  sorry

/-- **The new terms of a step are dominated by the tests of a fresh density** (Core,
`lem:box-tests`, `def:step-weights`(i)): under the hypotheses with which the step carries a bounded
factor, the integrand of a new term is at most a constant times `χ_{n+1}(Ω_{n+1})` and the tests of
the cubes of `𝗌_{n+1}` in `X \ W_n^{∼4}` outside `Ω_{n+1}` for the small and old components `X` of
the new label (`freshTest`): `ζ(Ω^c_{n+1})` carries these tests
(`HistoryTests.exists_stepZeta_le_mul_regionTest_freshTestRegion`), and the integrand is dominated
by `χ_{n+1}(Ω_{n+1})` times any bound of `ζ` (`isBigO_integrand_newStepTerm_of_stepZeta_le`). -/
theorem StepFactorHyp.isBigO_integrand_newStepTerm {r : ℝ} {L : ℕ} {O : OldTestsConstants}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
    (h : t.StepFactorHyp c T) (f : t.ComponentForm) (hT : T.HasReferenceFamilies)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) (P : OperationParams) :
    (t.newStepTerm c f T hT Ω R t' Λ).integrand =O[⊤]
      (t.newStepTerm c f T hT Ω R t' Λ).freshTest c P := by
  obtain ⟨M, hM⟩ := c.historyTests.exists_stepZeta_le_mul_regionTest_freshTestRegion
    (Label.StepChoice.ofCascade Ω R Λ) T.hLR P T.g
  refine (h.isBigO_integrand_newStepTerm_of_stepZeta_le f hT Ω R t' Λ hM).trans
    (isBigO_of_le' (c := |M|) _ fun y ↦ ?_)
  rw [freshTest, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs M, mul_left_comm]
  rfl

end CoreTerm

namespace Density

variable {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The terms of `T ϱ` are dominated by the tests of a fresh density** when the step carries a
bounded factor (`CoreTerm.StepFactorHyp.isBigO_integrand_newStepTerm`); the density without terms
has none. -/
theorem isBigO_integrand_term_stepOpt {σ : Option (ϱ.StepData c hk)}
    (hσ : ∀ σ' ∈ σ, σ'.FactorHyp) (P : OperationParams) (p : (ϱ.stepOpt σ).Index) :
    ((ϱ.stepOpt σ).term p).integrand =O[⊤] ((ϱ.stepOpt σ).term p).freshTest c P := by
  cases σ with
  | none => exact p.elim
  | some σ => exact (hσ σ rfl p.1).isBigO_integrand_newStepTerm _ _ _ _ _ _ P

end Density

end WilsonLoop

end CoreLean
