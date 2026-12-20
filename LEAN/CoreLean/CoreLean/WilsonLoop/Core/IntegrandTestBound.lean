import CoreLean.WilsonLoop.Core.CarriedFactor
import CoreLean.WilsonLoop.Lattice.ActionBound

/-!
# The integrand of a term is dominated by its tests — `Φ` along the construction

The reduced integrand `Φ = F / χ_n(Ω_n)` of a term (`CoreTerm.reducedIntegrand`) is bounded (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:step-term`: "It is bounded") as soon
as the integrand is dominated by the test function, `|F| ≤ M χ_n(Ω_n)`
(`CoreTerm.exists_norm_reducedIntegrand_le_of_isBigO`).  Domination, `F =O[⊤] χ_n(Ω_n)` in the
sense of `Asymptotics.IsBigO`, is the form of "`Φ` is bounded" which the operations of the
construction carry from one order to the next:

* the factor `F_{n+1} = exp(c A(φ_n, U_n))` of Core `thm:step-density` is bounded, the action of a
  gauge field on the finite torus being bounded (`CoreTerm.norm_historyFactor_le`), and so keeps
  the domination (`CoreTerm.isBigO_integrand_mulFactor`);
* the step `T` (Core `lem:step-term`): a new term is dominated by the tests which a term of a
  fresh density carries (`CoreTerm.freshTest`), those of `χ_{n+1}(Ω_{n+1})` and, from the weight
  `ζ(Ω^c_{n+1})`, those of the cubes of `𝗌_{n+1}` in `X \ W_n^{∼4}` outside `Ω_{n+1}` for the
  small and old components `X` (Core `lem:box-tests`;
  `CoreTerm.StepFactorHyp.isBigO_integrand_newStepTerm`, `sorry`);
* the operation `𝐑` (Core `def:r-operation`, `lem:box-tests`): a part of `𝐑` on a term dominated
  by these tests is dominated by its test function `χ_n(Ω'_n)`
  (`CoreTerm.isBigO_integrand_rOperationCoreTerm`, `sorry`).

## Main definitions

* `CoreTerm.freshTest`: the tests `χ_n(Ω_n) ∏_X χ_n((X \ W_{n-1}^{∼4}) \ Ω_n)` which the
  integrand of a term of a fresh density carries (Core `lem:box-tests`).

## Main statements

* `CoreTerm.exists_norm_reducedIntegrand_le_of_isBigO`: `Φ` is bounded if `F =O[⊤] χ_n(Ω_n)`.
* `CoreTerm.norm_historyFactor_le`, `CoreTerm.isBigO_integrand_mulFactor`: the factor of a history
  is bounded and keeps the domination.
* `CoreTerm.StepFactorHyp.isBigO_integrand_newStepTerm` (`sorry`, tentative),
  `CoreTerm.isBigO_integrand_rOperationCoreTerm` (`sorry`, tentative).
* `Density.isBigO_integrand_term_rOperationMean_mulFactor_stepOpt`: the terms of `𝐑 F T ϱ` are
  dominated by their test functions, for step data with which the step carries a bounded factor.

## Implementation notes

The qualitative form of the tests of `lem:box-tests`, that the integrand vanishes where they do, is
`CoreTerm.HasBoxTests`, which the support of the new terms of `𝐑` needs
(`CoreTerm.HasHistorySupport.rOperationCoreTerm`); `Φ` bounded needs the quantitative form.  The
cubes of `X \ W_{n-1}^{∼4}` in `Ω_n` are tested by `χ_n(Ω_n)` and are left out of the second
factor, so that no cube is tested twice.

## References

* Core `lem:step-term`, `thm:step-density`, `def:r-operation`, `lem:box-tests`,
  `def:step-weights`(i).
-/

open Asymptotics Filter MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}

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
    (t.mulFactor a).integrand =O[⊤] f := by
  have hF : t.historyFactor a =O[⊤] fun _ ↦ (1 : ℝ) :=
    isBigO_top.2 ⟨_, fun x ↦ by simpa using t.norm_historyFactor_le a x⟩
  exact (h.mul hF).congr (fun _ ↦ rfl) fun _ ↦ mul_one _

/-! ### The tests which a term of a fresh density carries -/

variable (t c) in
/-- **The tests which a term of a fresh density carries** (Core, `lem:box-tests`: "the function
under the operation of a term of a fresh density contains the factor `χ̄(f_□(V_n)/ε_n)` of every
cube `□` of `𝗌_n` in `X \ W_{n-1}^{∼4}`: for the cubes in `Ω_n` as factors of `χ_n(Ω_n)`, and for
the cubes in `X \ Ω_n = W_{n-1}^{∼8}` outside `W_{n-1}^{∼4}` as factors of `ζ(Ω^c_n)`"), for the
parameters `P` of the operation: the test function `χ_n(Ω_n)` of the term times, for every small
and old component `X` of its label, the test function of the part of `X \ W_{n-1}^{∼4}` outside
the region of `χ_n(Ω_n)`, at the block field. -/
def freshTest (P : OperationParams) (x : t.Field) : ℝ :=
  t.testFunction c x * ∏ X ∈ t.label.smallOldComponents P,
    c.historyTests.regionTest n t.label.ord_le
      (((C.pi n t.label.ord_le).unionSites X \ t.label.oldNbhd X (n - 1) 4) \
        t.label.densityTestRegion) (t.toBlock x)

/-- The factor of a history keeps the tests: it changes neither the label nor the fields. -/
@[simp]
theorem freshTest_mulFactor (P : OperationParams) (a : ℝ) :
    (t.mulFactor a).freshTest c P = t.freshTest c P :=
  rfl

/-! ### The step and the operation -/

open HistoryTests in
/-- **The new terms of a step are dominated by the tests of a fresh density** (Core,
`lem:step-term`, "It is bounded"; `lem:box-tests` and its proof): under the hypotheses with which
the step carries a bounded factor (`StepFactorHyp`, among them `Φ` bounded), the integrand of a new
term is at most a constant times `χ_{n+1}(Ω_{n+1})` and the tests of the cubes of `𝗌_{n+1}` in
`X \ W_n^{∼4}` outside `Ω_{n+1}` for the small and old components `X` of the new label
(`freshTest`).  The integrand of the new term is the product of the outer factor, with the test
function `χ_{n+1}(Ω_{n+1})` at the block field, and of the integral over the inner variable of
`ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆} (𝒥 / 𝒥|_{A=0}) Φ`; every term of `ζ(Ω^c_{n+1})`
carries the tests of the cubes of `D₁ ∩ X = X \ W_n^{∼4}` which are not in `Ω_{n+1}`
(`def:step-weights`(i), the proof of `lem:box-tests`), and the rest of the integrand is bounded.
`sorry`: the quantitative form of `hasBoxTests_newStepTerm`, with the bound of the integral over the
inner variable and of the outer factor `|det DΨ_{n+1}|`.  Tentative. -/
theorem StepFactorHyp.isBigO_integrand_newStepTerm {r : ℝ} {L : ℕ} {O : OldTestsConstants}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
    (h : t.StepFactorHyp c T) (f : t.ComponentForm) (hT : T.HasReferenceFamilies)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) (P : OperationParams) :
    (t.newStepTerm c f T hT Ω R t' Λ).integrand =O[⊤]
      (t.newStepTerm c f T hT Ω R t' Λ).freshTest c P := by
  sorry

/-- **A part of `𝐑` on a term dominated by the tests of a fresh density is dominated by its test
function** (Core, `def:r-operation`, `lem:box-tests`, `def:density`(iv)), for a choice which
treats small and old components, the stages reading the tests of the constants: the integrand of
the part is that of the term at the base point times the bounded factors of the decomposition and
the weights `χ_n(X^{∼-6})` or `1 - χ_n(X^{∼-6})` of the components; the cubes of the new test
function `χ_n(Ω'_n)` are those of `χ_n(Ω_n)`, those of `X \ W_{n-1}^{∼4}` for the treated
components, whose tests read the field off the boxes, and those of `X^{∼-6}` for the components of
the first class (`Label.inner_densityTestRegion_rLabel_subset`), and the tests take their values in
`[0, 1]`.  This is the quantitative form of `HasHistorySupport.rOperationCoreTerm`.  `sorry`.
Tentative. -/
theorem isBigO_integrand_rOperationCoreTerm {P : ROperationParams} {hL : 28 ≤ C.L}
    {𝔫 : StageNumbers C G} {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {𝔱 : TransportRule G C.toScales} {ρ : t.label.RChoice}
    (h : t.integrand =O[⊤] t.freshTest c P.toOperationParams)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).integrand =O[⊤]
      (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).testFunction c := by
  sorry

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

/-- **The terms of `𝐑 F T ϱ` are dominated by their test functions** (Core, the proof of
`lem:step-term`, "It is bounded", at the next order) when the step carries a bounded factor: the
terms of `T ϱ` are dominated by the tests of a fresh density (`isBigO_integrand_term_stepOpt`),
the factor `F` keeps this (`CoreTerm.isBigO_integrand_mulFactor`), and the operation, with the
stages of the constants, turns it into the domination by the new test functions
(`CoreTerm.isBigO_integrand_rOperationCoreTerm`); the weight of the orientations is a constant. -/
theorem isBigO_integrand_term_rOperationMean_mulFactor_stepOpt {σ : Option (ϱ.StepData c hk)}
    (hσ : ∀ σ' ∈ σ, σ'.FactorHyp) (a : ℝ) (P : ROperationParams) (hL : 28 ≤ C.L) (g : ℕ → ℝ)
    (s : ℝ) (𝔱 : TransportRule G C.toScales)
    (p : (((ϱ.stepOpt σ).mulFactor a).rOperationMean P hL (c.stageNumbers g) s c 𝔱).Index) :
    ((((ϱ.stepOpt σ).mulFactor a).rOperationMean P hL (c.stageNumbers g) s c 𝔱).term
      p).integrand =O[⊤]
      ((((ϱ.stepOpt σ).mulFactor a).rOperationMean P hL (c.stageNumbers g) s c 𝔱).term
        p).testFunction c := by
  have h := CoreTerm.isBigO_integrand_rOperationCoreTerm (𝔱 := 𝔱) (r := p.2.1.extend) (s := s)
    (hL := hL) (𝔫 := c.stageNumbers g) (CoreTerm.isBigO_integrand_mulFactor
      (isBigO_integrand_term_stepOpt hσ P.toOperationParams p.1) a) rfl p.2.2.treatsSmallOld
  exact (h.mul (isBigO_const_const _ (one_ne_zero (α := ℝ)) ⊤)).congr (fun _ ↦ rfl)
    fun _ ↦ mul_one _

end Density

end WilsonLoop

end CoreLean
