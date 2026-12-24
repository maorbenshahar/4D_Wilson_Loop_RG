import CoreLean.WilsonLoop.Core.CarriedRIntegrals
import CoreLean.WilsonLoop.Core.DensityIntegrable
import CoreLean.WilsonLoop.Core.FluctuationCoordinateGauge
import CoreLean.WilsonLoop.Core.ComponentGaugeAction
import CoreLean.WilsonLoop.Core.DensityIntegrable
import CoreLean.WilsonLoop.Core.LabelGaugeGroup
import CoreLean.WilsonLoop.Core.ROperationTestBound
import CoreLean.WilsonLoop.Core.StepTermGauge
import CoreLean.WilsonLoop.Proof.HistoryRegularRun
import CoreLean.WilsonLoop.Proof.RunLabels

/-!
# The integral of the numerator along a flow — [WL] `eq:numerator-integral`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:two-integrals`): "Each
operation of the construction preserves the integral of a density: the block averaging `T` does
… and the `𝐑`-operation does, for complex measures as well, by Core, `lem:r-integrals` … for the
numerator we shall construct densities `N_k` with `Z_K(𝒞) = ∫ N_k(V_k) dV_k`, `N₀ = W_𝒞 ϱ₀`"
(`eq:numerator-integral`); and after `prop:step-identity`: "Since the averaging preserves integrals,
the proposition gives `∫ (T N_k) dV_{k+1} = ∫ N_k dV_k`".

This file proves `eq:numerator-integral` for the numerator `N_n` of a history of a tube
(`ParameterConstants.TubeSetting.numeratorDensity`) which is a flow up to the order `n`, by
induction on `n`: one step is `N_{n+1} = 𝐑 T N_n` (`complexIntegral_numeratorDensity_succ`, the
factor `F_{n+1}` being one along a flow), the operation `𝐑` preserves the integral
(`Density.complexIntegral_rOperationMean`) and so does the step (`eq:step-term` for the density
with the factor: `Density.StepData.Hyp.complexIntegral_step`).  The carried loop stays bounded by
the bound of `W_𝒞` along the run (`RunData.norm_carriedFactor_le`: the factor which a step carries
is an expectation of the factor, `Density.norm_stepFactor_le`), at every order, the order `0`
included (`stepData_factorHyp_historyDensity`).

## Main definitions

* `ParameterConstants.TubeSetting.HasTermHistories`: the terms of the run have their history sets
  (a named hypothesis, ledger #921).
* `ParameterConstants.TubeSetting.HasRIntegralsSteps`: the terms of the steps of the run satisfy
  the hypotheses of `lem:r-integrals` (a named hypothesis, ledger #675).

## Main statements

* `RunData.finite_index_run`: the densities of a run from a density with finitely many terms have
  finitely many terms.
* `RunData.norm_carriedFactor_le`: the factor carried along a run is bounded by the bound of the
  initial factor.
* `RunData.isBigO_integrand_run`, `ParameterConstants.TubeSetting.isBigO_integrand_historyDensity`:
  the integrands of the terms of a run are dominated by their test functions.
* `RunData.integrable_integrand_run`: they are integrable.
* `ParameterConstants.TubeSetting.exists_norm_reducedIntegrand_historyDensity_le`,
  `integrable_historyDensity`, `isStepGaugeInvariant_componentForm_historyDensity`: the clauses of
  `lem:step-term` for the terms of the run (the last `sorry` at the orders `n ≥ 1`; the first two
  proved, from the domination).
* `ParameterConstants.TubeSetting.stepData_factorHyp_historyDensity`,
  `ParameterConstants.TubeSetting.norm_carriedLoop_le`: the step data of the run carry bounded
  factors at every order, and the carried loop is bounded by the bound of `W_𝒞`.
* `ParameterConstants.TubeSetting.stepData_hyp_historyDensity`: the hypotheses of `lem:step-term`
  for the step data of the run at the orders `n ≥ 1`, from the clauses, `HasTermHistories` and
  `prop:history-regular` (`HasRegularHistories`).
* `ParameterConstants.TubeSetting.isStepGaugeInvariant_carriedLoop`,
  `isRIntegralsSetting_step_numeratorDensity`: the hypotheses of `prop:step-identity` and of
  `lem:r-integrals` (from those of the terms of `T ϱ^h_n`) along the run, from the named `sorry`s
  `isStepGaugeInvariant_carriedLoop_of_pos` (the orders `n ≥ 1`) and
  `isStagesGaugeInvariant_step_numeratorDensity_of_isActive` (the orders at which a component can be
  small and old); see the warnings in their docstrings.
* `RunData.IsStepNumbers.stepData_hyp_initial`: the hypotheses of `lem:step-term` for the step data
  of `ϱ₀`, for every field `V₀`.
* `ParameterConstants.TubeSetting.complexIntegral_step_numeratorDensity_zero`,
  `complexIntegral_step_numeratorDensity`: `∫ F d(T N_n) = ∫ F ∘ M dN_n`, at the order `0` and at
  every order.
* `ParameterConstants.TubeSetting.complexIntegral_numeratorDensity_succ_of_isFlow`:
  `∫ N_{n+1} = ∫ N_n` at a step of a flow, given the step and the hypotheses of
  `lem:r-integrals`.
* `ParameterConstants.TubeSetting.complexIntegral_numeratorDensity`: **[WL]
  `eq:numerator-integral`**, `∫ N_n = ∫ W_𝒞 ϱ₀` along a flow.

## Implementation notes

* **The gauge group is connected.**  `lem:r-integrals`
  (`Density.sum_complexIntegral_rOperationMean_term`) asks `[ConnectedSpace G.carrier]`, as the
  main theorem does; [WL] takes `G` compact and connected.
* **The hypotheses along the run.**  The named `sorry`s are the facts which [WL] and the Core
  prove about the terms of the construction and which are not yet derived here: the clauses of
  `lem:step-term` for the terms of the run at the orders `n ≥ 1` (Core `thm:inductive`, [WL]
  `thm:densities`), the invariance of `Φ` times
  the carried loop on the fibres ([WL] `prop:step-identity`, from the form of the dressed loop,
  `thm:inductive-step`), and the
  hypotheses of `lem:r-integrals` for the terms of `T N_n` (Core `thm:inductive`(i),
  `prop:box-denominator`).
* **Three hypotheses on the run.** The first follows from the definition of a run of [WL].
  The other two depend on data still free with the present definitions.
  - the regularity of the data of the terms comes from `prop:history-regular`, with the numbers of
    the run (`HasRegularHistories`, ledger #889), a field of `RunFamily.IsWLRun`;
  - the history sets of the terms (`HasTermHistories`, ledgers #921 and #887): the new terms of a
    step have the history set `{W ∈ 𝒲}`, for which the clauses fail (#921), and the history sets
    of the terms of the operation do not yet carry the tests (iii)(c) of the relic regions, which
    `CoreTerm.hasHistory_of_mem_rOperationCoreTerm` takes at the field (#887);
  - the hypotheses of `lem:r-integrals` for the terms of `T ϱ^h_n` (`HasRIntegralsSteps`, ledger
    #675): they depend on the smallness `s` of the box measures and on the data of the operation,
    which the run data leave free.
* **The order `0`.**  The data of the term of `ϱ₀` are the field `V₀`, which need not be regular,
  and `prop:history-regular` is stated for the orders `m ≥ 1` (ledger #891).  `StepTermHyp` asks the
  regularity on the support `Ω₁^∼` of a region whose weight does not vanish
  (`StepTermHyp.dataRegular`), where `lem:old-tests`(i) gives it
  (`CoreTerm.stepDataRegular_of_ord_zero`).  So at the order `0` the hypotheses of `lem:step-term`
  hold for every field `V₀` (`RunData.IsStepNumbers.stepData_hyp_initial`), and the step is treated
  on its own (`complexIntegral_step_numeratorDensity_zero`), without the hypotheses on the terms of
  the run.  The bound of the carried factor uses only `Density.StepData.FactorHyp`, at every order.

## References

* [WL] `sec:two-integrals`, `eq:two-integrals`, `eq:numerator-integral`, `prop:step-identity`,
  `eq:carried-step`, `def:construction`, `thm:densities`.
* Core `lem:step-term`, `eq:step-term`, `lem:r-integrals`, `thm:inductive`.
-/

open Asymptotics MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### Along a run -/

namespace RunData

variable (𝔇 : RunData C G) (ϱ₀ : Density C G 0) (a : ℕ → ℝ)

/-- **The densities of a run from a density with finitely many terms have finitely many terms**
(`Density.instFiniteIndexROperationMean` and the instances of the other operations). -/
theorem finite_index_run [Finite ϱ₀.Index] :
    ∀ (n : ℕ) (h : n ≤ C.k), Finite (𝔇.run ϱ₀ a n h).Index
  | 0, _ => ‹_›
  | n + 1, h =>
    have := finite_index_run n (Nat.le_of_succ_le h)
    Density.instFiniteIndexROperationMean _ _ _ _ _ _ _

variable {ϱ₀} in
/-- **The factor carried along a run is bounded by the bound of the initial factor** ([WL]
`prop:step-identity`: `⟨F⟩` is an expectation of `F`), for a positive `ϱ₀`, as long as the step
data of the run carry bounded factors (`Density.StepData.FactorHyp`; `Density.norm_stepOptFactor_le`
at every step; the operation carries the factor through the base point). -/
theorem norm_carriedFactor_le (h₀ : ϱ₀.toDensityExpansion.IsPositive)
    {W₀ : ∀ i, (ϱ₀.term i).Field → ℂ} (hW₀ : ∀ i, Measurable (W₀ i)) {B : ℝ}
    (hB : ∀ i x, ‖W₀ i x‖ ≤ B) :
    ∀ (n : ℕ) (h : n ≤ C.k),
      (∀ j (hj : j < n), ∀ σ ∈ 𝔇.stepData (𝔇.run ϱ₀ a j (hj.le.trans h)) (hj.trans_le h),
        σ.FactorHyp) →
      ∀ i x, ‖(𝔇.carriedFactor ϱ₀ a W₀ hW₀ n h).1 i x‖ ≤ B
  | 0, _, _ => hB
  | n + 1, _, hyp => fun p _ ↦
    Density.norm_stepOptFactor_le _ (hyp n n.lt_succ_self) (𝔇.isPositive_run ϱ₀ a h₀ n _)
      (norm_carriedFactor_le h₀ hW₀ hB n _ fun j hj ↦ hyp j (hj.trans n.lt_succ_self)) p.1 _

variable {ϱ₀} in
/-- **The integrands of the terms of a run are dominated by their test functions** (Core, the
proof of `lem:step-term`, "It is bounded", at every order), if those of `ϱ₀` are and the numbers of
the steps below `n` satisfy the Core's hypotheses (`IsStepNumbers`): at each order the step
carries a bounded factor (`IsStepNumbers.factorHyp`, `Φ` being bounded by the domination,
`CoreTerm.exists_norm_reducedIntegrand_le_of_isBigO`), and `𝐑 F T` keeps the domination
(`Density.isBigO_integrand_term_rOperationMean_mulFactor_stepOpt`). -/
theorem isBigO_integrand_run
    (h₀ : ∀ i, (ϱ₀.term i).integrand =O[⊤] (ϱ₀.term i).testFunction 𝔇.c) {g : ℕ → ℝ} :
    ∀ (n : ℕ) (h : n ≤ C.k), (∀ j < n, 𝔇.IsStepNumbers g j) →
      ∀ i, ((𝔇.run ϱ₀ a n h).term i).integrand =O[⊤] ((𝔇.run ϱ₀ a n h).term i).testFunction 𝔇.c
  | 0, _, _ => h₀
  | n + 1, _, hnum => fun p ↦
    Density.isBigO_integrand_term_rOperationMean_mulFactor_stepOpt
      (fun _ hσ ↦ (hnum n n.lt_succ_self).factorHyp hσ fun i ↦
        CoreTerm.exists_norm_reducedIntegrand_le_of_isBigO
          (isBigO_integrand_run h₀ n _ (fun j hj ↦ hnum j (hj.trans n.lt_succ_self)) i))
      _ _ _ _ _ _ p

variable {ϱ₀} in
/-- **The integrands of the terms of a run are integrable** (Core `def:density`(iv),
`thm:inductive`(i): the terms of a density are finite measures), if those of `ϱ₀` are and are
dominated by their test functions, and the numbers of the steps below `n` satisfy the Core's
hypotheses (`IsStepNumbers`): at each order the step carries a bounded factor
(`IsStepNumbers.factorHyp`, by the domination `isBigO_integrand_run`), and `𝐑 F T` keeps the
integrability, in every component form
(`Density.integrable_integrand_rOperationMean_mulFactor_stepOpt`). -/
theorem integrable_integrand_run
    (h₀ : ∀ i, (ϱ₀.term i).integrand =O[⊤] (ϱ₀.term i).testFunction 𝔇.c)
    (hint : ∀ i, Integrable (ϱ₀.term i).integrand (ϱ₀.term i).measure) {g : ℕ → ℝ} :
    ∀ (n : ℕ) (h : n ≤ C.k), (∀ j < n, 𝔇.IsStepNumbers g j) →
      ∀ i, Integrable ((𝔇.run ϱ₀ a n h).term i).integrand ((𝔇.run ϱ₀ a n h).term i).measure
  | 0, _, _ => hint
  | n + 1, _, hnum => fun p ↦
    have hnum' : ∀ j < n, 𝔇.IsStepNumbers g j := fun j hj ↦ hnum j (hj.trans n.lt_succ_self)
    Density.integrable_integrand_rOperationMean_mulFactor_stepOpt
      (fun _ hσ ↦ (hnum n n.lt_succ_self).factorHyp hσ fun i ↦
        CoreTerm.exists_norm_reducedIntegrand_le_of_isBigO
          (𝔇.isBigO_integrand_run a h₀ n _ hnum' i))
      (integrable_integrand_run h₀ hint n _ hnum') _ _ _ _ _ _ p

/-! #### The first step -/

variable {𝔇} in
/-- **The step data of the construction for `ϱ₀` satisfy the hypotheses of `lem:step-term`** (Core,
`lem:step-term` at `n = 0`), under the Core's hypotheses on the numbers of the step
(`IsStepNumbers`), with no hypothesis on the field `V₀`.  `ϱ₀` has one term, whose test function is
`1` (`CoreTerm.testFunction_of_ord_zero`) and whose weight is bounded by `1` and gauge invariant;
the data `V₀` are regular where the step reads them, by `lem:old-tests`(i)
(`CoreTerm.stepDataRegular_of_ord_zero`).  Such step data exist
(`IsStepNumbers.exists_isConstruction_initial`). -/
theorem IsStepNumbers.stepData_hyp_initial {g : ℕ → ℝ} (hnum : 𝔇.IsStepNumbers g 0)
    {hk : 0 < C.k} : ∀ σ ∈ 𝔇.stepData (Density.initial g) hk, σ.Hyp := fun σ hσ ↦
  have hc := (𝔇.isConstruction_of_mem_stepData hσ).2.2
  hc.hyp_of_stepDataRegular
    (hnum.factorHyp hσ fun _ ↦ ⟨1, Density.norm_reducedIntegrand_initialTerm_le_one _ _⟩)
    (fun _ ↦ Density.hasHistorySupport_initialTerm (g 0) 𝔇.c)
    (fun _ ↦ Density.integrable_initialWeight _)
    (fun i ↦ Density.isStepGaugeInvariant_initialTerm (g 0) 𝔇.c hk (σ.componentForm i))
    hc.stepDataRegular_of_ord_zero

end RunData

/-! ### The hypotheses along the run of a history -/

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (W : GField G (S.cubeSystem.cellNum 0) → ℂ)
  (hW : Measurable W)

instance instFiniteIndexHistoryDensity (n : ℕ) (hn : n ≤ S.k) :
    Finite (S.historyDensity 𝔇 β x n hn).Index :=
  𝔇.finite_index_run _ _ n hn

instance instFiniteIndexNumeratorDensity (n : ℕ) (hn : n ≤ S.k) :
    Finite (S.numeratorDensity 𝔇 β x W hW n hn).Index :=
  inferInstanceAs (Finite (S.historyDensity 𝔇 β x n hn).Index)

/-! #### The clauses of `lem:step-term` for the terms of the run -/

/-- **The integrands of the terms of the run of a history are dominated by their test functions**
(Core, the proof of `lem:step-term`, "It is bounded"), at every order: at the order `0`
`|F| ≤ 1 = χ_0` for the term of `ϱ₀` (`Density.norm_reducedIntegrand_initialTerm_le_one`), and
along the run `RunData.isBigO_integrand_run`. -/
theorem isBigO_integrand_historyDensity {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ((S.historyDensity 𝔇 β x n hn).term i).integrand =O[⊤]
      ((S.historyDensity 𝔇 β x n hn).term i).testFunction 𝔇.c :=
  𝔇.isBigO_integrand_run _ (fun _ ↦ isBigO_top.2 ⟨1, fun y ↦ by
    rw [CoreTerm.testFunction_of_ord_zero, norm_one, one_mul]
    exact Density.norm_initialWeight_le_one _ y⟩)
    n hn hnum i

/-- **`Φ` is bounded on the terms of the run of a history** (Core, the proof of `lem:step-term`,
"The identity of the step"; for a density, `Density.IsDensity.exists_norm_reducedIntegrand_le`),
at every order: the integrand is dominated by the test function
(`isBigO_integrand_historyDensity`).  At the orders `n ≥ 1` this rests on the domination of the new
terms of a step by the tests of a fresh density
(`CoreTerm.StepFactorHyp.isBigO_integrand_newStepTerm`) and its transport by the operation `𝐑`
(`CoreTerm.isBigO_integrand_rOperationCoreTerm`, proved), with the geometry of the proof of
`lem:box-tests` (`Label.mem_refine_D₁_of_mem_freshTestCubes_step`, proved).  In the step, the
bound `‖Dψ_b - 1‖ ≤ C ‖𝐇^{(n)}(b)‖/ϑ_n` of the derivatives of the maps of the bonds
(`exists_norm_val_fderiv_boundaryBondMap_sub_le`, from the proofs of `lem:change-terms`(i) and
`prop:boundary-change`(ii)) bounds `|det DΨ_{n+1}|` on `𝒜'`
(`BoundaryChangeConstants.Holds.exists_abs_det_fderiv_change_le`) and with it the factors of the
measure of a new term (`CoreTerm.StepFactorHyp.isBigO_integrand_newStepTerm_of_stepZeta_le`; the
Core keeps them in the operation `𝐓_{n+1}`). -/
theorem exists_norm_reducedIntegrand_historyDensity_le {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ∃ M, ∀ y, ‖((S.historyDensity 𝔇 β x n hn).term i).reducedIntegrand 𝔇.c y‖ ≤ M :=
  CoreTerm.exists_norm_reducedIntegrand_le_of_isBigO
    (S.isBigO_integrand_historyDensity 𝔇 β x hn hnum i)

/-- **The terms of the run of a history have their history sets** (Core `def:density`(iv),
`def:history`(ii)(b),(c), `thm:inductive`): at the orders `1 ≤ n ≤ k`, whenever the numbers of
the steps below `n` satisfy the Core's hypotheses, every term of `ϱ^h_n` is carried by its history
set and the supports of its test functions (`CoreTerm.HasHistorySupport`; for a term of a density
`CoreTerm.IsDensityTerm.hasHistorySupport`, and from one order to the next
`RunData.hasHistorySupport_term_next`, Core `lem:box-tests`), and its data have a history at the
points of its history set (`Label.Formation.HasHistory`; `CoreTerm.IsDensityTerm.hasHistory_of_mem`,
kept by the operation, `CoreTerm.IsDensityTerm.hasHistory_of_mem_rOperationCoreTerm`).

A named hypothesis, a debt with two blockers.  Ledger #921: the terms of the run are formed with
the new terms of `Core/StepTermDensity.lean`, whose history set is `{W ∈ 𝒲}`
(`CoreTerm.stepTermHistory`) and does not ask `def:history`(ii)(b),(c); with it the clauses are
false, and they hold for the history set `B′` which #921 owes.  Ledger #887: the history set of
the terms of the operation does not carry the tests `def:history`(iii)(c) of the relic regions,
which `CoreTerm.hasHistory_of_mem_rOperationCoreTerm` takes as a premise at the field, so the
clause `hasHistory` is not derived for them either. -/
structure HasTermHistories : Prop where
  /-- The terms are carried by their history sets and the supports of their test functions. -/
  hasHistorySupport : ∀ n (hn : n ≤ S.k), 1 ≤ n →
    (∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
    ∀ i, ((S.historyDensity 𝔇 β x n hn).term i).HasHistorySupport 𝔇.c
  /-- The data of the terms have a history at the points of their history sets. -/
  hasHistory : ∀ n (hn : n ≤ S.k), 1 ≤ n →
    (∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
    ∀ i, ∀ y ∈ ((S.historyDensity 𝔇 β x n hn).term i).history,
      ((S.historyDensity 𝔇 β x n hn).term i).formation.HasHistory 𝔇.c.historyNumbers
        (((S.historyDensity 𝔇 β x n hn).term i).data y)

/-- **The integrands of the terms of the run of a history are integrable** (Core `thm:inductive`(i),
`def:density`(iv): the terms of a density are finite measures; [WL] `thm:densities`), at every
order: `RunData.integrable_integrand_run`, for the bounded weight of `ϱ₀`
(`Density.integrable_initialWeight`).  It holds for every component form which the step data
choose: neither the invariance of `Φ` on the fibres, nor the regularity of the data, nor the outer
variables of the state are used, and of the parameters `x` only the numbers of the steps matter. -/
theorem integrable_historyDensity {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    Integrable ((S.historyDensity 𝔇 β x n hn).term i).integrand
      ((S.historyDensity 𝔇 β x n hn).term i).measure :=
  𝔇.integrable_integrand_run _
    (S.isBigO_integrand_historyDensity 𝔇 β x (Nat.zero_le _)
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
    (fun _ ↦ Density.integrable_initialWeight _) n hn hnum i

/-- **`Φ` is invariant on the fibres under the gauge transformations of the step** (Core, the proof
of `lem:step-term`; `DensityTerm.ComponentForm.IsStepGaugeInvariant`), for the component forms of
the step data of the run of a history, at the orders `n ≥ 1`.  `sorry`: the Core proves it for the
terms of a density, for the axial background and the fields whose data have a history (ledger
#888, #893: the claim is tentative for the component forms which the step data choose); the run is
formed with the new terms of `Core/StepTermDensity.lean` (debt #920).  Tentative.

**Warning: this statement is not decided by its hypotheses** (by an argument on paper, not
formalised).  The component form of the step data is an arbitrary choice, restricted, beyond the
structure `DensityTerm.ComponentForm`, only by `DensityTerm.ComponentForm.StateLocal`
(`Density.StepData.IsConstruction`).  `StateLocal` does not see the outer variable `A'^out` of a
step, which is not in the state (ledger #877, #920).  So a shift of `A'^out` by a Borel function of
the field on the Haar bonds turns a component form into another admissible one, and if that function
is not gauge invariant, `Φ` need not be invariant on the fibres of the new form.  The component form
has to be pinned before this can be proved. -/
theorem isStepGaugeInvariant_componentForm_historyDensity (hR : S.IsRunData 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k) (h1 : 1 ≤ n)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    ∀ σ ∈ 𝔇.stepData (S.historyDensity 𝔇 β x n hn.le) hn, ∀ i,
      (σ.componentForm i).IsStepGaugeInvariant 𝔇.c hn := by
  -- Planned route, once the run carries the forms which the construction gives: by induction along
  -- the run, `Φ` is invariant under the action of the group `𝒢(ℓ)` of the label of the term
  -- (`Label.gaugeGroup`), which contains the transformations of the step by the first theorem and
  -- does not grow in a step by the second.
  have _ := @Label.blockConst_mem_gaugeGroup
  have _ := @Label.gaugeGroup_step_le
  -- In a step, the integral over the fluctuation is covariant: its coordinates and their Jacobian
  -- are, under `V^ref ↦ (V^ref)^u`, `B̃ ↦ Ad_u B̃`, which preserves the Lebesgue measure.
  have _ := @fluctCoord_gauge
  have _ := @fluctJacobian_gauge
  -- With the weights, the change of variables and the tests, the integrand of the new term is
  -- invariant under the transformations of `𝒢(ℓ)` which are constant on the blocks of the new
  -- layer, if the integrand of the old term is.
  have _ := @HistoryTests.StepIdentitySetting.stepTermIntegrand_gauge.{0}
  -- does not grow in a step by the second.  The induction starts at the term of `ϱ₀`, whose
  -- fields have an action; in the integrals over the old fields one substitutes by the maps of the
  -- action, which are Borel and preserve the measure; and an integrand invariant under the action
  -- gives the invariance on the fibres.
  have _ := @Label.blockConst_mem_gaugeGroup
  have _ := @Label.gaugeGroup_step_le
  have _ := @DensityTerm.ComponentForm.GaugeAction.ofOrdZero
  have _ := @Density.isInvariant_initialTerm
  have _ := @Density.stateCovariant_initialTerm
  have _ := @DensityTerm.ComponentForm.GaugeAction.measurable_fieldAct
  have _ := @DensityTerm.ComponentForm.GaugeAction.measurePreserving_fieldAct
  have _ := @DensityTerm.ComponentForm.GaugeAction.IsInvariant.isStepGaugeInvariant
  sorry

/-! #### The hypotheses of `lem:step-term` for the step data of the run -/

/-- **The step data of the run of a history carry bounded factors** (`Density.StepData.FactorHyp`),
at every order: the numbers of the step (`RunData.IsStepNumbers.factorHyp`) and `Φ` bounded
(`exists_norm_reducedIntegrand_historyDensity_le`).  No regularity of the data is asked. -/
theorem stepData_factorHyp_historyDensity {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    ∀ σ ∈ 𝔇.stepData (S.historyDensity 𝔇 β x n hn.le) hn, σ.FactorHyp := fun _ hσ ↦
  (hnum n le_rfl).factorHyp hσ (S.exists_norm_reducedIntegrand_historyDensity_le 𝔇 β x hn.le
    fun j hj ↦ hnum j hj.le)

/-- **The step data of the run of a history satisfy the hypotheses of `lem:step-term` at the orders
`n ≥ 1`** (Core, `thm:inductive`, `lem:step-term` and its proof; [WL] `thm:densities`,
`prop:construction-admissible`), for run data of the tube whose numbers satisfy the Core's
hypotheses of the steps up to the order `n` and those of `prop:history-regular`
(`HasRegularHistories`), and whose terms have their history sets (`HasTermHistories`):
`Density.StepData.IsConstruction.hyp`, with the bounded factors
(`stepData_factorHyp_historyDensity`), the clauses of the terms of the run, and the regularity of
the data from `prop:history-regular`(i) with `δ̄_j ≤ δ̄_n` (`lem:cascade-factor`(i),
`HasRegularHistories.δ_le`).  The clauses of the terms of the run are stated at the orders `n ≥ 1`;
the order `0` is treated by `complexIntegral_step_numeratorDensity_zero`. -/
theorem stepData_hyp_historyDensity (hR : S.IsRunData 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) (hth : S.HasTermHistories 𝔇 β x) {n : ℕ} (hn : n < S.k)
    (h1 : 1 ≤ n)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    ∀ σ ∈ 𝔇.stepData (S.historyDensity 𝔇 β x n hn.le) hn, σ.Hyp := fun σ hσ ↦
  have hnum' : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j := fun j hj ↦ hnum j hj.le
  (𝔇.isConstruction_of_mem_stepData hσ).2.2.hyp
    (S.stepData_factorHyp_historyDensity 𝔇 β x hn hnum σ hσ)
    (hth.hasHistorySupport n hn.le h1 hnum')
    (S.integrable_historyDensity 𝔇 β x hn.le hnum')
    (S.isStepGaugeInvariant_componentForm_historyDensity 𝔇 β x hR hx hn h1 hnum σ hσ)
    (hth.hasHistory n hn.le h1 hnum') (hreg.historyRegular hR)
    fun _ hj ↦ hreg.δ_le hR hj

/-- **The carried loop is bounded by the bound of `W_𝒞`** along the run of a history whose numbers
satisfy the Core's hypotheses of the steps below the order `n` ([WL] `prop:step-identity`;
`RunData.norm_carriedFactor_le`, `stepData_factorHyp_historyDensity`). -/
theorem norm_carriedLoop_le {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) {B : ℝ}
    (hB : ∀ V, ‖W V‖ ≤ B) (i : (S.historyDensity 𝔇 β x n hn).Index)
    (y : ((S.historyDensity 𝔇 β x n hn).term i).Field) :
    ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B :=
  𝔇.norm_carriedFactor_le _ (Density.isPositive_initial _) _ (fun _ _ ↦ hB _) n hn
    (fun _ hj ↦ S.stepData_factorHyp_historyDensity 𝔇 β x (hj.trans_le hn) fun l hl ↦
      hnum l (hl.trans_lt hj)) i y

/-- **`Φ` times the carried loop is invariant on the fibres under the gauge transformations of the
step, at the orders `n ≥ 1`** ([WL], the proof of `prop:step-identity`: "We show that
`𝒲_k(V_k^u) = 𝒲_k(V_k)` for these `u`"): the open case of `isStepGaugeInvariant_carriedLoop`, whose
case `n = 0` is proved.  `sorry`: [WL] derives it from the covariance of the factors of a dressed
loop (`def:dressed-loop`(iii)); that the carried loop is a dressed loop is [WL]
`thm:inductive-step`, and the invariance of `Φ` is Core `lem:step-term`, "The identity of the step"
(ledger #888).

**Warning: this statement is not decided by its hypotheses** (by an argument on paper, not
formalised), for the reason given at `isStepGaugeInvariant_componentForm_historyDensity`: the
component form of the step data is an arbitrary choice, restricted, beyond the structure
`DensityTerm.ComponentForm`, only by `DensityTerm.ComponentForm.StateLocal`, which does not see the
outer variable of a step.  The component form has to be pinned before this can be proved.

The warning is about the construction once the index `Label.StepTermIndex` of the new terms is
restricted to the regions which some failing bonds give (ledger debt).  Under the present
definitions the statement looks vacuous: for `𝔤 ≠ 0` a term of `ϱ^h_1` has no component form, so
`ϱ^h_1` has no step data, and the densities of the orders `n ≥ 2` have no terms.  It must not be
closed in this way. -/
theorem isStepGaugeInvariant_carriedLoop_of_pos (hR : S.IsRunData 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k) (h1 : 1 ≤ n)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hflow : ∀ j < n, historyCoeff β x j = 0)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V) :
    ∀ σ ∈ 𝔇.stepData (S.historyDensity 𝔇 β x n hn.le) hn, ∀ i,
      ((σ.componentForm i).mulIntegrand (S.carriedLoop 𝔇 β x W hW n hn.le i)
        (S.measurable_carriedLoop 𝔇 β x W hW n hn.le i)).IsStepGaugeInvariant 𝔇.c hn := by
  -- Planned route: that of `isStepGaugeInvariant_componentForm_historyDensity`, for the group of
  -- the label, which is constant on the blocks where a separated label determines the background.
  -- The labels of the run are separated.
  have _ := fun i ↦ (S.isSpaced_label_historyDensity 𝔇 β x n hn.le i).separated
  have _ := @Label.blockConst_mem_gaugeGroup
  have _ := @Label.gaugeGroup_apply_centre_of_Ω
  have _ := @Label.gaugeGroup_apply_centre_of_Ω
  have _ := @DensityTerm.ComponentForm.GaugeAction.IsInvariant.mulIntegrand
  sorry

/-- **`W` times `Φ` is invariant on the fibres under the gauge transformations of the first step**
([WL], the proof of `prop:step-identity`, at `k = 0`: "the word is the product of the Wilson loops
of `V_0`, which is invariant under every gauge transformation"), for a gauge-invariant `W`, in every
component form of the term of `ϱ₀`
(`DensityTerm.ComponentForm.isStepGaugeInvariant_of_ord_zero`): the integrand is `W` times the
weight of `ϱ₀`, both gauge invariant. -/
theorem isStepGaugeInvariant_carriedLoop_zero (hk : 0 < S.k)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V)
    (σ : (S.historyDensity 𝔇 β x 0 hk.le).StepData 𝔇.c hk)
    (i : (S.historyDensity 𝔇 β x 0 hk.le).Index) :
    ((σ.componentForm i).mulIntegrand (S.carriedLoop 𝔇 β x W hW 0 hk.le i)
      (S.measurable_carriedLoop 𝔇 β x W hW 0 hk.le i)).IsStepGaugeInvariant 𝔇.c hk :=
  DensityTerm.ComponentForm.isStepGaugeInvariant_of_ord_zero _ _ _
    (F := fun V ↦ Density.initialWeight ((S.parameterSystem x).coupling 0) V * W V)
    (fun _ ↦ rfl) fun u V ↦ by rw [Density.initialWeight_smul, hWu]

/-- **`Φ` times the carried loop is invariant on the fibres under the gauge transformations of the
step** ([WL], the proof of `prop:step-identity`: "We show that `𝒲_k(V_k^u) = 𝒲_k(V_k)` for these
`u`"; at `k = 0` "the word is the product of the Wilson loops of `V_0`, which is invariant under
every gauge transformation"), along a flow, for a gauge-invariant `W`, at the step data of the run.
At the order `0` it holds in every component form (`isStepGaugeInvariant_carriedLoop_zero`).
At the orders `n ≥ 1` it rests on the tentative named `sorry`
`isStepGaugeInvariant_carriedLoop_of_pos`. -/
theorem isStepGaugeInvariant_carriedLoop (hR : S.IsRunData 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    {n : ℕ} (hn : n < S.k) (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hflow : ∀ j < n, historyCoeff β x j = 0)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V) :
    ∀ σ ∈ 𝔇.stepData (S.historyDensity 𝔇 β x n hn.le) hn, ∀ i,
      ((σ.componentForm i).mulIntegrand (S.carriedLoop 𝔇 β x W hW n hn.le i)
        (S.measurable_carriedLoop 𝔇 β x W hW n hn.le i)).IsStepGaugeInvariant 𝔇.c hn := by
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · exact fun σ _ i ↦ S.isStepGaugeInvariant_carriedLoop_zero 𝔇 β x W hW hn hWu σ i
  · exact S.isStepGaugeInvariant_carriedLoop_of_pos 𝔇 β x W hW hR hx hn h1 hnum hflow hWu

/-- **The terms of the steps of the run satisfy the hypotheses of `lem:r-integrals`** (Core,
`lem:r-integrals`, whose hypothesis on the boxes is `prop:box-denominator`; `thm:inductive`(i) and
its proof): at every order `n < k` at which the numbers of the steps up to `n` satisfy the Core's
hypotheses, the terms of `T ϱ^h_n`, at the step data of the run, satisfy the hypotheses of
`lem:r-integrals` at every choice of the orientations, with the data `op (n + 1)` of the
operation, the stages of the couplings of the run and the smallness `s` of the box measures
(`Density.IsRIntegralsSetting`).

A named hypothesis, a debt (ledger #675): its truth depends on `s` and on the data of the
operation.  The run data of the construction have the Core's `M₀` and `β = 3/80`, and
`s = c₉ M^{-10}` for an admissible number `c₉` of `prop:free-data`, which pins only
`0 < s ≤ c_max M^{-10}` (`RunData.HasCoreNumbers`, a field of `RunFamily.IsWLRun`). The run also
has `0 < a_⋆ ≤ a_∘` (Core `eq:a-star`, `HasRegularHistories`). The width stays free.
Of the clauses of `CoreTerm.IsRIntegralsSetting`, the measurability of the box measures
(`isBoxWeightMeasurable`,
#669) then holds (`RunData.HasCoreNumbers.isBoxWeightMeasurable`, in the setting of
`thm:minimiser` of `IsStepNumbers`).  What remains: the hypotheses
of `lem:r-decomposition` (#826, #817), the stage invariance (#477), the integrability of the terms
(#825) and `𝒩^r_X ≠ 0` where `Π_X` does not vanish (#818, Core `prop:box-denominator`, whose
smallness conditions read `M₀`).

The stage invariance asks nothing at the orders at which no component can be small and old
(`CoreTerm.isStagesGaugeInvariant_of_not_isActive`); at the others the existence of the maps is
argued on paper only, for the terms of the Core (`lem:stage-invariance`(ii)), and is not known for
the terms of the run as they are defined here. -/
def HasRIntegralsSteps : Prop :=
  ∀ n (hn : n < S.k), (∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
    ∀ σ ∈ 𝔇.stepData (S.historyDensity 𝔇 β x n hn.le) hn,
      ((S.historyDensity 𝔇 β x n hn.le).step σ).IsRIntegralsSetting (𝔇.op (n + 1)) 𝔇.hL
        (𝔇.c.stageNumbers (S.historyDensity 𝔇 β x n hn.le).couplings.coupling) 𝔇.s

/-- **The terms of `T N_n` are invariant under the groups of their stages, at the orders at which a
component can be small and old** (`OperationParams.IsActive`; Core `lem:stage-invariance`(ii),
`CoreTerm.IsStagesGaugeInvariant`; for the carried loop [WL] `def:dressed-loop`(iii), Supplement
`S-prop:ensemble-operation`), along a flow, for a bounded gauge-invariant `W`, at the step data of
the run: the open case of `isRIntegralsSetting_step_numeratorDensity`, whose other hypotheses are
proved; at the other orders there are no stages
(`CoreTerm.isStagesGaugeInvariant_of_not_isActive`).  `sorry`: `HasRIntegralsSteps` gives maps of
the fields which preserve the terms of `T ϱ^h_n` (ledger #477), not that they preserve the factor
`⟨W⟩` of the terms of `T N_n`.

**Warning: the Core's argument does not prove this statement, and it may not be decided by its
hypotheses.**  The conclusion is only the existence of maps of the fields with the properties of
`CoreTerm.StageGaugeAction`.  The Core takes the gauge transformations of the fields of the term and
uses that every factor of the density is covariant.  Here the new terms are formed with the
component form of the step data, an arbitrary choice which need not be compatible with these
transformations (see `isStepGaugeInvariant_componentForm_historyDensity`), so they need not preserve
the integrand; whether other maps do is not known.  The component form has to be pinned before the
Core's argument applies.

As for `isStepGaugeInvariant_carriedLoop_of_pos`, the warning is about the construction once
`Label.StepTermIndex` is restricted (ledger debt).  Under the present definitions the statement
looks vacuous at the orders `n ≥ 1`, for the reason given there, and must not be closed in this
way. -/
theorem isStagesGaugeInvariant_step_numeratorDensity_of_isActive (hR : S.IsRunData 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hrun : S.HasRIntegralsSteps 𝔇 β x) {n : ℕ} (hn : n < S.k)
    (hact : (𝔇.op (n + 1)).IsActive S.cubeSystem (n + 1))
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hflow : ∀ j < n, historyCoeff β x j = 0) (hWb : ∃ B, ∀ V, ‖W V‖ ≤ B)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V) :
    ∀ σ ∈ 𝔇.stepData (S.historyDensity 𝔇 β x n hn.le) hn, ∀ p,
      (((S.numeratorDensity 𝔇 β x W hW n hn.le).step
        (σ.mulIntegrand _ (S.measurable_carriedLoop 𝔇 β x W hW n hn.le))).term
          p).IsStagesGaugeInvariant (𝔇.op (n + 1)) := by
  -- The terms of `T N_n` are those of `T ϱ^h_n` with the factor `⟨W⟩`
  -- (`Density.step_mulIntegrand`), so the statement follows from the first theorem below once maps
  -- of the terms of `T ϱ^h_n` are constructed which preserve `⟨W⟩`, which needs the component form
  -- to be pinned; and with `hrun` from the second, if `⟨W⟩` is a function of the data on the bonds
  -- `Label.termDataBonds` and the outer variables, invariant under the joint action. Neither is
  -- stated as a step: `hrun` says nothing about what its maps do to `⟨W⟩`, and `⟨W⟩` reads the
  -- variable `A'^out` of the new step, which the state of the new term does not record (ledger
  -- #920).
  have _ := @CoreTerm.isStagesGaugeInvariant_mulIntegrand
  have _ := @CoreTerm.IsStagesGaugeInvariant.mulIntegrand_of_eq_comp
  -- The transformations of the stages belong to the group of the label, under which the terms of
  -- the run are to be shown invariant, and this group fixes the data on the bonds of the relic
  -- regions.
  intro σ _ p
  have hp : ((((S.numeratorDensity 𝔇 β x W hW n hn.le).step
      (σ.mulIntegrand _ (S.measurable_carriedLoop 𝔇 β x W hW n hn.le))).term p).label).IsSpaced :=
    Density.isSpaced_label_step (S.isSpaced_label_numeratorDensity 𝔇 β x W hW n hn.le) _ p
  have _ := fun X (hX : Label.IsSmallOld _ (𝔇.op (n + 1)).toOperationParams X) (j : ℕ)
      (hj : j < n + 1) ↦
    hX.stageBlockGauge_mem_gaugeGroup_of_isolatedRelics (G := G) (hj := hj) hp.isolatedRelics
  have _ := @Label.IsSmallOld.stageBlockGauge_mem_gaugeGroup
  have _ := @Label.gauge_apply_of_mem_bondsMeeting_relic
  sorry

/-- **The terms of `T N_n` satisfy the hypotheses of `lem:r-integrals`** (Core, `lem:r-integrals`;
[WL] `sec:two-integrals`: the `𝐑`-operation preserves the integral "for complex measures as well"),
at every choice of the orientations, with the stages of the couplings of the run, along a flow,
for a bounded gauge-invariant `W`, at the step data of the run (`Density.IsRIntegralsSetting`),
when the terms of `T ϱ^h_n` do (`HasRIntegralsSteps`).  The terms of `T N_n` are those
of `T ϱ^h_n` with the factor `⟨W⟩`, so they have the same labels, boxes and test functions, and the
factor is bounded, which keeps the integrability (`Density.IsRIntegralsSetting.step_mulIntegrand`).
Their invariance under the stages of the operation (Core `lem:stage-invariance`(ii)) asks nothing at
the orders at which no component can be small and old
(`CoreTerm.isStagesGaugeInvariant_of_not_isActive`); at the others it rests on the tentative named
`sorry` `isStagesGaugeInvariant_step_numeratorDensity_of_isActive`. -/
theorem isRIntegralsSetting_step_numeratorDensity (hR : S.IsRunData 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hrun : S.HasRIntegralsSteps 𝔇 β x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hflow : ∀ j < n, historyCoeff β x j = 0) (hWb : ∃ B, ∀ V, ‖W V‖ ≤ B)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V) :
    ∀ σ ∈ 𝔇.stepData (S.historyDensity 𝔇 β x n hn.le) hn,
      ((S.numeratorDensity 𝔇 β x W hW n hn.le).step
        (σ.mulIntegrand _ (S.measurable_carriedLoop 𝔇 β x W hW n hn.le))).IsRIntegralsSetting
        (𝔇.op (n + 1)) 𝔇.hL
        (𝔇.c.stageNumbers (S.historyDensity 𝔇 β x n hn.le).couplings.coupling) 𝔇.s := by
  intro σ hσ
  have ⟨B, hB⟩ := hWb
  refine (hrun n hn hnum σ hσ).step_mulIntegrand
    (S.stepData_factorHyp_historyDensity 𝔇 β x hn hnum σ hσ)
    (S.isPositive_historyDensity 𝔇 β x n hn.le) _
    (fun i ↦ ⟨B, S.norm_carriedLoop_le 𝔇 β x W hW hn.le (fun j hj ↦ hnum j hj.le) hB i⟩)
    fun p ↦ ?_
  by_cases hact : (𝔇.op (n + 1)).IsActive S.cubeSystem (n + 1)
  · exact S.isStagesGaugeInvariant_step_numeratorDensity_of_isActive 𝔇 β x W hW hR hx hrun hn hact
      hnum hflow hWb hWu σ hσ p
  · exact CoreTerm.isStagesGaugeInvariant_of_not_isActive _ hact

/-! ### The step preserves the integral of the numerator -/

/-- **`eq:step-term` for the numerator at the order `0`: `∫ F d(T N₀) = ∫ F ∘ M dN₀`** ([WL]
`sec:two-integrals`: "the block averaging `T` does [preserve the integral], because
`∫ δ(Ū(c) V(c)⁻¹) dV(c) = 1` for the Haar measure"; Core `thm:step-density`, `lem:step-term`),
for the step data of the run of a history, a bounded gauge-invariant `W`, and a bounded Borel `F`.
In [WL] and the Core `T ϱ` is the image of `ϱ` under the average, and the identity is its
definition; here `T` is formed with the new terms of `lem:step-term` (`Density.step`), and the
identity is `StepData.Hyp.complexIntegral_step` for `ϱ₀` with the factor `W`
(`RunData.IsStepNumbers.stepData_hyp_initial`, `isStepGaugeInvariant_carriedLoop_zero`).

The identity holds for every field `V₀` (ledger #891).  The support of the first step to a region
`Ω₁` is `Ω₁^∼`, as in the third remark of the Core after `lem:old-tests`
(`Density.StepData.IsConstruction.support_eq`, `Label.stepSupport`).  Where the weight of the region
does not vanish its tests pass, and `lem:old-tests`(i) gives from them the regularity of `V₀` on
`Ω₁^∼`, which is what `thm:step-identity` reads (`CoreTerm.StepDataRegular`; the regularity on the
torus `W⁺` may fail).  The region `Ω₁ = ∅` has the empty support
(`Density.StepData.IsConstruction.support_eq_empty`) and asks nothing of `V₀`: its term carries the
fields with large plaquettes everywhere. -/
theorem complexIntegral_step_numeratorDensity_zero (hk : 0 < S.k)
    (hnum : 𝔇.IsStepNumbers (S.parameterSystem x).coupling 0) (hWb : ∃ B, ∀ V, ‖W V‖ ≤ B)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V) :
    ∀ σ ∈ 𝔇.stepData (S.historyDensity 𝔇 β x 0 hk.le) hk,
      ∀ {F : GField G (S.cubeSystem.cellNum 1) → ℝ}, Measurable F → (∃ c, ∀ V, |F V| ≤ c) →
        ((S.numeratorDensity 𝔇 β x W hW 0 hk.le).step
          (σ.mulIntegrand _ (S.measurable_carriedLoop 𝔇 β x W hW 0 hk.le))).complexIntegral
            (fun V ↦ (F V : ℂ)) =
          (S.numeratorDensity 𝔇 β x W hW 0 hk.le).complexIntegral
            (fun V ↦ (F (stepAverage S.cubeSystem.toScales 𝔇.c.hr 0 hk V) : ℂ)) := by
  intro σ hσ F hF hFb
  obtain ⟨B, hB⟩ := hWb
  have hb (i) : ∃ B, ∀ y, ‖S.carriedLoop 𝔇 β x W hW 0 hk.le i y‖ ≤ B := ⟨B, fun _ ↦ hB _⟩
  exact (Density.StepData.Hyp.mulIntegrand σ (hnum.stepData_hyp_initial σ hσ) hb
    (S.isStepGaugeInvariant_carriedLoop_zero 𝔇 β x W hW hk hWu σ)).complexIntegral_step hF hFb

/-- **`eq:step-term` for the numerator: `∫ F d(T N_n) = ∫ F ∘ M dN_n`** ([WL] `sec:two-integrals`,
after `prop:step-identity`: "the proposition gives `∫ (T N_k) dV_{k+1} = ∫ N_k dV_k`"), along a
flow, for the step data of the run of a history, a bounded gauge-invariant `W`, and a bounded Borel
`F`: at the order `0` `complexIntegral_step_numeratorDensity_zero`; at the orders `n ≥ 1`
`Density.StepData.Hyp.complexIntegral_step` for the density with the factor
(`Density.StepData.Hyp.mulIntegrand`), from `stepData_hyp_historyDensity`, the bounded carried loop
(`norm_carriedLoop_le`) and `isStepGaugeInvariant_carriedLoop`. -/
theorem complexIntegral_step_numeratorDensity (hR : S.IsRunData 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇)
    (hth : S.HasTermHistories 𝔇 β x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hflow : ∀ j < n, historyCoeff β x j = 0) (hWb : ∃ B, ∀ V, ‖W V‖ ≤ B)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V) :
    ∀ σ ∈ 𝔇.stepData (S.historyDensity 𝔇 β x n hn.le) hn,
      ∀ {F : GField G (S.cubeSystem.cellNum (n + 1)) → ℝ}, Measurable F →
        (∃ c, ∀ V, |F V| ≤ c) →
        ((S.numeratorDensity 𝔇 β x W hW n hn.le).step
          (σ.mulIntegrand _ (S.measurable_carriedLoop 𝔇 β x W hW n hn.le))).complexIntegral
            (fun V ↦ (F V : ℂ)) =
          (S.numeratorDensity 𝔇 β x W hW n hn.le).complexIntegral
            (fun V ↦ (F (stepAverage S.cubeSystem.toScales 𝔇.c.hr n hn V) : ℂ)) := by
  intro σ hσ F hF hFb
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · exact S.complexIntegral_step_numeratorDensity_zero 𝔇 β x W hW hn (hnum 0 le_rfl) hWb hWu σ hσ
      hF hFb
  obtain ⟨B, hB⟩ := hWb
  exact (Density.StepData.Hyp.mulIntegrand σ
    (S.stepData_hyp_historyDensity 𝔇 β x hR hx hreg hth hn h1 hnum σ hσ)
    (fun i ↦ ⟨B, S.norm_carriedLoop_le 𝔇 β x W hW hn.le
      (fun j hj ↦ hnum j hj.le) hB i⟩)
    (S.isStepGaugeInvariant_carriedLoop 𝔇 β x W hW hR hx hn hnum hflow hWu σ
      hσ)).complexIntegral_step hF hFb

/-! ### The integral of the numerator -/

/-- **`∫ N_{n+1} = ∫ N_n` at a step of a flow** ([WL] `sec:two-integrals`, after
`prop:step-identity`: "the proposition gives `∫ (T N_k) dV_{k+1} = ∫ N_k dV_k`", and the
`𝐑`-operation preserves the integral), for step data of `ϱ^h_n` which carry a bounded carried loop,
when the step preserves the integral of `N_n` and the terms of `T N_n` satisfy the hypotheses of
`lem:r-integrals`: `N_{n+1} = 𝐑 T N_n` (`complexIntegral_numeratorDensity_succ`, `F_{n+1} = 1`),
and `𝐑` preserves the integral (`Density.complexIntegral_rOperationMean`). -/
theorem complexIntegral_numeratorDensity_succ_of_isFlow [ConnectedSpace G.carrier] (n : ℕ)
    (h : n + 1 ≤ S.k) {σ : (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le h)).StepData 𝔇.c h}
    (hσ : 𝔇.stepData (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le h)) h = some σ)
    (hσf : σ.FactorHyp) {B : ℝ}
    (hWb : ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n (Nat.le_of_succ_le h) i y‖ ≤ B)
    (hT : ((S.numeratorDensity 𝔇 β x W hW n (Nat.le_of_succ_le h)).step
        (σ.mulIntegrand _ (S.measurable_carriedLoop 𝔇 β x W hW n _))).complexIntegral
          (fun _ ↦ (1 : ℂ)) =
      (S.numeratorDensity 𝔇 β x W hW n (Nat.le_of_succ_le h)).complexIntegral (fun _ ↦ (1 : ℂ)))
    (hr : ((S.numeratorDensity 𝔇 β x W hW n (Nat.le_of_succ_le h)).step
        (σ.mulIntegrand _ (S.measurable_carriedLoop 𝔇 β x W hW n _))).IsRIntegralsSetting
      (𝔇.op (n + 1)) 𝔇.hL
      (𝔇.c.stageNumbers (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le h)).couplings.coupling) 𝔇.s)
    (hflow : historyCoeff β x n = 0) :
    (S.numeratorDensity 𝔇 β x W hW (n + 1) h).complexIntegral (fun _ ↦ (1 : ℂ)) =
      (S.numeratorDensity 𝔇 β x W hW n (Nat.le_of_succ_le h)).complexIntegral
        (fun _ ↦ (1 : ℂ)) := by
  have : Finite ((S.numeratorDensity 𝔇 β x W hW n (Nat.le_of_succ_le h)).step
      (σ.mulIntegrand _ (S.measurable_carriedLoop 𝔇 β x W hW n (Nat.le_of_succ_le h)))).Index :=
    Density.instFiniteIndexStep _ _
  rw [S.complexIntegral_numeratorDensity_succ 𝔇 β x W hW n h hσ hσf (fun i ↦ ⟨B, hWb i⟩), hflow,
    Density.mulFactor_zero]
  exact (Density.complexIntegral_rOperationMean hr
    fun _ ↦ Label.isRIntegralsTest_const _ G _ _ (1 : ℂ)).trans hT

/-- **[WL] `eq:numerator-integral`: `∫ N_n = ∫ W_𝒞 ϱ₀ = Z_K(𝒞)` along a flow** (`sec:two-integrals`:
"Each operation of the construction preserves the integral of a density: the block averaging `T`
does … and the `𝐑`-operation does, for complex measures as well, by Core `lem:r-integrals`"): for
a history of the tube which is a flow up to the order `n` (the factors `F_{j+1}` are one, [WL]
`def:construction`), run data of the tube whose numbers satisfy the hypotheses of the steps and
those of `prop:history-regular` (`HasRegularHistories`), whose terms have their history sets
(`HasTermHistories`) and whose steps satisfy the hypotheses of `lem:r-integrals`
(`HasRIntegralsSteps`), and a bounded gauge-invariant observable `W`, the integral of the
numerator of the order `n` is that of `W ϱ₀`. The construction supplies `HasRegularHistories`
through `RunFamily.IsWLRun.hasRegularHistories` (Core `prop:history-regular`, ledger #889).
The remaining hypotheses are `HasTermHistories` (ledger #921, the history set `B′`) and
`HasRIntegralsSteps` (ledger #675, the smallness `s` and the data of the operation).
By induction on `n` (`complexIntegral_numeratorDensity_succ_of_isFlow`), with the step data of
`exists_isConstruction_historyDensity`, which carry bounded factors
(`stepData_factorHyp_historyDensity`), the carried loop bounded by the bound of `W`
(`norm_carriedLoop_le`), the step preserving the integral (`complexIntegral_step_numeratorDensity`)
and the hypotheses of `lem:r-integrals` (`isRIntegralsSetting_step_numeratorDensity`).  The gauge
group is connected, as in the main theorem: `lem:r-integrals` asks it. -/
theorem complexIntegral_numeratorDensity [ConnectedSpace G.carrier] (hR : S.IsRunData 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇)
    (hth : S.HasTermHistories 𝔇 β x) (hrun : S.HasRIntegralsSteps 𝔇 β x) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hflow : ∀ j < n, historyCoeff β x j = 0) (hWb : ∃ B, ∀ V, ‖W V‖ ≤ B)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V) :
    (S.numeratorDensity 𝔇 β x W hW n hn).complexIntegral (fun _ ↦ (1 : ℂ)) =
      ((Density.initial (S.parameterSystem x).coupling).term PUnit.unit).complexIntegral W := by
  induction n with
  | zero =>
    set ϱ₀ := Density.initial (C := S.cubeSystem) (G := G) (S.parameterSystem x).coupling
    have hW₀ : ∀ i, Measurable fun y ↦ W ((ϱ₀.term i).toBlock y) :=
      fun i ↦ hW.comp (ϱ₀.term i).measurable_toBlock
    change (ϱ₀.mulIntegrand _ hW₀).complexIntegral (fun _ ↦ (1 : ℂ)) = _
    rw [Density.complexIntegral_eq_sum, Fintype.sum_unique]
    refine (ExpansionTerm.complexIntegral_mulIntegrand_comp_toBlock _ hW _).trans ?_
    simp only [smul_eq_mul, mul_one]
    rfl
  | succ n ih =>
    have hn' : n < S.k := hn
    have hnum' : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j :=
      fun j hj ↦ hnum j (Nat.lt_succ_of_le hj)
    have hflow' : ∀ j < n, historyCoeff β x j = 0 := fun j hj ↦ hflow j (hj.trans n.lt_succ_self)
    obtain ⟨σ, -, hσ⟩ := 𝔇.exists_stepData_eq_some
      (S.exists_isConstruction_historyDensity 𝔇 β x hR hx hn' (hnum n n.lt_succ_self))
    have hT := S.complexIntegral_step_numeratorDensity 𝔇 β x W hW hR hx hreg hth hn' hnum' hflow'
      hWb hWu σ hσ (F := fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by simp⟩
    simp only [Complex.ofReal_one] at hT
    obtain ⟨B, hB⟩ := hWb
    rw [S.complexIntegral_numeratorDensity_succ_of_isFlow 𝔇 β x W hW n hn hσ
      (S.stepData_factorHyp_historyDensity 𝔇 β x hn' hnum' σ hσ)
      (S.norm_carriedLoop_le 𝔇 β x W hW hn'.le (fun j hj ↦ hnum' j hj.le) hB) hT
      (S.isRIntegralsSetting_step_numeratorDensity 𝔇 β x W hW hR hx hrun hn' hnum' hflow' ⟨B, hB⟩
        hWu σ hσ) (hflow n n.lt_succ_self)]
    exact ih hn'.le (fun j hj ↦ hnum j (hj.trans n.lt_succ_self)) hflow'

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
