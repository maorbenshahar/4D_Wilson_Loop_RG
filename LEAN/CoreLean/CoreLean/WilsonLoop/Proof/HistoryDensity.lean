module

public import CoreLean.WilsonLoop.Core.AveragedData
public import CoreLean.WilsonLoop.Core.CarriedFactor
public import CoreLean.WilsonLoop.Core.ComponentLocality
public import CoreLean.WilsonLoop.Core.ConstructionROperation
public import CoreLean.WilsonLoop.Core.MarkedOldComponents
public import CoreLean.WilsonLoop.Core.StepComponentForm
public import CoreLean.WilsonLoop.Proof.ConstructionSystem

/-!
# The densities of a history, the numerator and its carried loops — [WL] `def:construction`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) runs the construction of the
Core for the system of parameters of a tube and a history `h = (x₀, …, x_k)` of it
(`def:construction`, `prop:construction-admissible`, "Histories which are not flows"):

`ϱ^h_0 = e^{−x₀ A}`,  `ϱ^h_{j+1} = 𝐑 F_{j+1} T ϱ^h_j`,

with the step `T` of the Core, the factor `F_{j+1}` of `eq:history-factor` with the coefficient
`c_{j+1}(h) = x_j − x_{j+1} − β_{j+1}(h) − β^c_{j+1}(h)`, and the `𝐑`-operation of the order
`j + 1`, the mean `𝔼_r` over the orientations (Core `def:r-operation`, `eq:joint-operation`).  The
numerator `N_k` of `eq:numerator-integral` is formed by the same operations from `N₀ = W_𝒞 ϱ₀`; its
form is "that of `ϱ_k` with one more factor in each term" (`sec:two-integrals`).

This file defines the run of the operations on a cube system with given data (`RunData`), the
densities of a history of a tube (`historyDensity`), the factor which the operations carry from
`W_𝒞` (`carriedLoop`) and the numerator (`numeratorDensity`), and states their defining
identity `N_{n+1} = 𝐑 F T N_n` (`complexIntegral_numeratorDensity_succ`); that
`∫ N_n = ∫ W_𝒞 ϱ₀` along a flow is `Proof/NumeratorIntegral.lean`.

## Main definitions

* `RunData`: the constants of the densities, the constants `δ̄_j` of `prop:history-regular`, the
  numbers `O` of `lem:old-tests` and `K_m` of the second threshold, the data of the `𝐑`-operation
  of every order and the smallness `s` of the box measures;
  `ParameterConstants.TubeSetting.IsRunData`: these are the parameters of the tube ([WL]
  `def:tube-parameters`, `def:depth`); `RunData.IsStepNumbers`: the numbers satisfy the Core's
  hypotheses of a step, which run data of a tube can do (`RunData.exists_isStepNumbers`,
  `Proof/HistoryRegularRun.lean`).
* `RunData.stepData`, `RunData.fresh`, `RunData.next`, `RunData.run`: the step data of the
  construction, `ϱ ↦ F T ϱ`, `ϱ ↦ 𝐑 F T ϱ` and its iteration; `RunData.HasROperationData`: the terms
  of `F T ϱ` have the integrals over the old fields of the components on which `𝐑` acts;
  `RunData.nextFactor`, `RunData.carriedFactor`: the factor carried along; `RunData.nextMul`: the
  operation on `F T(W ϱ)`.
* `RunData.nextForm`, `RunData.runForm`: the component forms of the terms of `𝐑 F T ϱ` and of the
  run (Core `def:density`(iv)), with which the steps and the operations of the run are made.
* `RunData.oldComponents`: the small and old components on which the operation of the run acts,
  (i)–(v) of `def:treated-components`; `RunData.nextMarks`, `RunData.runMarks`, `historyMarks`: the
  marks of the terms, from which the condition (iv) is read.
* `historyCoeff`, `historyDensity`, `historyForm`, `carriedLoop`, `numeratorDensity`: `c_{j+1}(h)`,
  `ϱ^h_n`, the component forms of its terms, the carried loop and `N_n` for a history `h` of a tube.

## Main statements

* `ParameterConstants.TubeSetting.isRunData_runData`,
  `ParameterConstants.TubeSetting.exists_isRunData`: the parameters of the tube can be the data of
  a run, with any other data (`ParameterConstants.TubeSetting.runData`).
* `historyDensity_zero`, `historyDensity_succ`: `ϱ^h_0 = e^{−x₀ A}` and
  `ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n`; `fresh_historyDensity_of_isFlow`: for a flow the factor is one;
  `isPositive_historyDensity`: `ϱ^h_n` is positive.
* `RunData.hasAveragedData_run`, `RunData.hasStageField_fresh`: the data of the terms of a run are
  averages off the domains (Core `def:successive-sequences`(ii)); `RunData.hasFreshTests_fresh`: the
  terms of `F T ϱ` are dominated by the tests of a fresh density (Core `lem:box-tests`).
* `RunData.hasHistorySupport_term_next`: the terms of `𝐑 F T ϱ` are carried by their history sets
  if those of `T ϱ` are (Core `lem:box-tests`).
* `stateLocal_historyForm`, `componentLocal_historyForm`: the state of the terms of the run is
  local in the forms which the run carries, on the fibres (ledger #877) and component by component
  (`RunData.stateLocal_nextForm`, `RunData.componentLocal_nextForm`).
* `exists_isConstruction_historyDensity`: the step data of the construction exist along the run.
* `RunData.IsStepNumbers.exists_isConstruction`,
  `RunData.IsStepNumbers.exists_isConstruction_initial`: the step data of the construction exist at
  a step whose numbers satisfy the Core's hypotheses; for `ϱ₀` with no hypothesis on its term, the
  support of the region `Ω₁ = ∅` being empty.
* `RunData.isConstruction_of_mem_stepData`, `RunData.IsStepNumbers.factorHyp`: the step data chosen
  by the run are of the construction, and carry bounded factors at a step with such numbers.
* `RunData.fresh_mulIntegrand`, `RunData.complexIntegral_nextMul`,
  `mulFactor_step_numeratorDensity`, `complexIntegral_numeratorDensity_succ`: **[WL]
  `eq:carried-step` with the operation**, `N_{n+1} = 𝐑 F_{n+1} T N_n` as complex measures.

## Implementation notes

* **The coefficients.**  `β_{j+1}(h) + β^c_{j+1}(h)` enter as an argument `β : ℕ → (ℕ → ℝ) → ℝ`
  (`β j x` the sum of the coefficients of the step `j + 1` of the history `x`); the construction
  sets it to `historyStepBeta + β^c` (`Core/StepBeta.lean`), and every statement here holds for
  every `β`.
* **What is pinned and what is still free.**  The cube system, the couplings `g_j = x_j^{-1/2}` and
  `ϱ₀` are those of the tube and the history; the thresholds `ε_j`, `ϑ_j`, the radii, the softness,
  the depth `N_j`, the thresholds `δ'_j` of the operation, the constants
  `δ̄_j = 2^{7+r} L² (log ĝ_j⁻²)^{r_F} ε_j` of `prop:history-regular` (Core `lem:cascade-factor`),
  the numbers `O` (numbers of `lem:old-tests` for the constants) and `K_m ≥ 1` are pinned by
  `IsRunData`; the step data are
  chosen among those of the construction with these `O` and `K_m`
  (`Density.StepData.IsConstruction`: coupling `g_n`, supports `Label.stepSupport`,
  `ε̂ = max {ε_n, δ̄_n}`, the component forms which the run carries, `RunData.runForm`); the
  coupling `g` of the stages of the operation is that of the density.  Still free, each a debt: the
  other numbers of the constants (`thm:minimiser`, the bounds of the families), the transport rule
  `𝔱` of the constants (ledger #117), the range `r_m` of the mean ([WL] `def:construction`, Core
  `prop:inner-background`), the width and `a_⋆` of the operation, the value
  `K_m = max {1, 8 √N B₇² N_δ², 8 C_W}` (awaiting `B₇`, `δ₃`, `C_W`, ledger #1991), the
  integrals over the old fields among those of the construction
  (`Density.constructionROperationData`), and the coefficients `β`.
  `M₀` and the constant `β = 3/80` of the cascade are pinned for the run data
  of the construction, and the smallness `s = c₉ M^{-10}` of the box measures for an admissible
  `c₉`, which pins `0 < s ≤ c_max M^{-10}` only (`RunData.HasCoreNumbers`,
  `Proof/RunNumbers.lean`; ledger #675).
* **No step data.**  Where a density has no step data of the construction, the step gives the
  density without terms (`Density.stepOpt`), so that the run is defined for every history; along
  the run of a history of the tube there are step data (`exists_isConstruction_historyDensity`).
  So does the operation drop a term without integrals over the old fields; a density of a history
  has none (`hasROperationData_historyDensity`, `Proof/OperationData.lean`).
* **The numerator.**  Its terms are those of `ϱ^h_n` times the carried loop, as in [WL]
  (`N_k = Σ χ_k(Ω_k) 𝐓_k[𝒲_k exp A_k]`).  The carried loop of the order `n + 1` is the factor
  `⟨F⟩` which the step carries (`Density.stepFactor`, the quotient of the new term of the term
  with the factor by the new term), then its mean over the old fields which the operation
  integrates out (`Density.rCoreMeanFactorOn`).  That this is `𝐑 F T N_n` is
  `complexIntegral_numeratorDensity_succ`, by `CoreTerm.StepFactorHyp.newStepIntegrandMul_eq_zero`.
  `N_n` is defined for every history; [WL]
  forms it along the flow, where `∫ N_n = ∫ W_𝒞 ϱ₀`.
* **The carried loop is not yet the dressed loop.**  That `carriedLoop` has the form
  `eq:dressed-loop` of [WL] `def:dressed-loop` (`IsDressedLoop`) is [WL] `thm:inductive-step`.

## References

* [WL] `def:construction`, `eq:history-factor`, `eq:history-coupling`, `thm:densities`,
  `prop:construction-admissible`, `sec:two-integrals`, `eq:two-integrals`, `eq:numerator-integral`,
  `def:dressed-loop`, `prop:step-identity`, `eq:carried-step`, `thm:stopping-identity`.
* Core, `thm:inductive`, `thm:step-density`, `lem:step-term`, `lem:old-tests`, `def:r-operation`,
  `eq:joint-operation`, `lem:r-integrals`.
* Supplement, `S-prop:ensemble-operation`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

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

variable (𝔇 : RunData C G) {n : ℕ}

/-- The data of the `𝐑`-operation of the order `j`: those of the constants. -/
abbrev op (j : ℕ) : ROperationParams := 𝔇.c.op j

/-- The smallness `s` of the critical sets of the box measures: that of the constants. -/
abbrev s : ℝ := 𝔇.c.boxSmallness

/-- **The step data of the construction for a density** (Core, `lem:step-term`; [WL]
`def:construction`): step data with the numbers `O` and `K_m` of the run, the coupling `g_n`, the
supports `Label.stepSupport`, `ε̂ = max {ε_n, δ̄_n}` and the component forms `f` of the terms
(`Density.constructionStepData`), if there are any. -/
def stepData {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) : Option (ϱ.StepData 𝔇.c hk) :=
  ϱ.constructionStepData 𝔇.c hk 𝔇.O 𝔇.Km 𝔇.δ f

/-- **The step data of the run are of the construction** whenever there are any. -/
theorem exists_stepData_eq_some {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k}
    (h : ∃ σ : ϱ.StepData 𝔇.c hk, σ.O = 𝔇.O ∧ σ.Km = 𝔇.Km ∧ σ.IsConstruction 𝔇.δ f) :
    ∃ σ : ϱ.StepData 𝔇.c hk, (σ.O = 𝔇.O ∧ σ.Km = 𝔇.Km ∧ σ.IsConstruction 𝔇.δ f) ∧
      𝔇.stepData f hk = some σ :=
  Density.constructionStepData_eq_some h

/-- **The step data chosen by the run are of the construction**, with the numbers `O`, `K_m` and
`δ̄` of the run. -/
theorem isConstruction_of_mem_stepData {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k}
    {σ : ϱ.StepData 𝔇.c hk} (h : σ ∈ 𝔇.stepData f hk) :
    σ.O = 𝔇.O ∧ σ.Km = 𝔇.Km ∧ σ.IsConstruction 𝔇.δ f :=
  Density.isConstruction_of_mem_constructionStepData h

/-- **The fresh density `F T ϱ`** of a step of the construction (Core, `thm:step-density`,
`thm:r-operation`: "the fresh density of the construction"; [WL] `eq:history-factor`): the step `T`
with the step data of the construction (`stepData`) and the factor `F` of the coefficient `a`
(`Density.mulFactor`, which reads the cut-off function `φ_{n+1}` of the new label,
`Density.historyFactor_term_step`). -/
abbrev fresh {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (a : ℝ) : Density C G (n + 1) :=
  (ϱ.stepOpt (𝔇.stepData f hk)).mulFactor a

/-- The component forms of the terms of `F T ϱ` (`Density.stepOptComponentForm`). -/
abbrev freshForm {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (a : ℝ) (i : (𝔇.fresh f hk a).Index) :
    ((𝔇.fresh f hk a).term i).ComponentForm :=
  Density.stepOptComponentForm a (𝔇.stepData f hk) i

/-- **The marks of the terms of `F T ϱ`** (Core, `def:local-density`): those of the terms of `ϱ` and
the marks of the step `n + 1` (`Density.stepOptIndex`). -/
abbrev freshMarks {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : (𝔇.fresh f hk a).TermMarks hk :=
  Density.stepOptIndex .historyMark 𝔥 a (𝔇.stepData f hk)

/-- **The small and old components of the terms of `F T ϱ`**, (i)–(v) of Core
`def:treated-components`, for the operation of the order `n + 1`; the condition (iv) is read from
the marks of the terms (`Density.markedOldComponents`).  For the densities of a run it is the
condition of the Core on the components which the earlier operations have left
(`RunData.mem_oldComponents_run_iff`, `Proof/RunMarks.lean`). -/
abbrev oldComponents {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : (𝔇.fresh f hk a).ComponentSets :=
  (𝔇.fresh f hk a).markedOldComponents .historyMark (𝔇.op (n + 1)).toOperationParams
    (𝔇.freshMarks f hk 𝔥 a)

/-- **The terms of `F T ϱ` have integrals over the old fields** of the components on which the
operation acts (`oldComponents`; Core, `thm:r-operation`(i), (v), `lem:stage-coordinates`), for the
operation of the order `n + 1` with the stages of the couplings of `ϱ`.  For the densities of a
history this is `ParameterConstants.TubeSetting.hasROperationData_historyDensity`
(`Proof/OperationData.lean`). -/
def HasROperationData {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : Prop :=
  ∀ i, (𝔇.freshForm f hk a i).HasROperationData (𝔇.op (n + 1)) (𝔇.oldComponents f hk 𝔥 a i) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s

/-- The integrals over the old fields of the terms of `F T ϱ`, for the terms which have them
(`Density.constructionROperationData`). -/
abbrev nextData {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) :=
  Density.constructionROperationData (𝔇.freshForm f hk a) (𝔇.op (n + 1)) (𝔇.oldComponents f hk 𝔥 a)
    𝔇.hL (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s

/-- **One step of the construction, `ϱ ↦ 𝐑 F T ϱ`** (Core, `thm:inductive`; [WL] `thm:densities`,
`def:construction`): the operation of the order `n + 1` on the small and old components of the
terms of the fresh density `F T ϱ` (`fresh`, `oldComponents`), the mean `𝔼_r` over the orientations
with the old fields of the first class integrated out (`Density.constructionROperationOn`).  The
terms of `ϱ` have the marks `𝔥`, those of `𝐑 F T ϱ` the marks `nextMarks`.  The stages read the
couplings of the density, and the backgrounds are formed with the transport rule of the constants.

A term of `F T ϱ` without integrals over the old fields (`HasROperationData`) is dropped, so that
the step is defined for every density.  No term of the densities of a history is dropped
(`ParameterConstants.TubeSetting.hasROperationData_historyDensity`, Core `thm:r-operation`(i)). -/
def next {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : Density C G (n + 1) :=
  Density.rCoreMeanOn (𝔇.nextData f hk 𝔥 a) (𝔇.oldComponents f hk 𝔥 a) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱

/-- **The marks of the terms of `𝐑 F T ϱ`** (Core, `lem:operation-gluing`): those of the terms of
`F T ϱ` and the marks of the operation (`Density.rCoreMeanOnIndex`). -/
def nextMarks {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) : (𝔇.next f hk 𝔥 a).TermMarks hk :=
  Density.rCoreMeanOnIndex (𝔇.nextData f hk 𝔥 a) (𝔇.oldComponents f hk 𝔥 a) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱 .historyMark (𝔇.freshMarks f hk 𝔥 a)

/-- **The fresh density with given step data of the construction.** -/
theorem fresh_of_stepData_eq_some {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {σ : ϱ.StepData 𝔇.c hk}
    (hσ : 𝔇.stepData f hk = some σ) (a : ℝ) : 𝔇.fresh f hk a = (ϱ.step σ).mulFactor a := by
  rw [fresh, hσ, Density.stepOpt_some]

/-- `𝐑 F T ϱ` has the couplings of `ϱ`. -/
@[simp]
theorem couplings_next {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) :
    (𝔇.next f hk 𝔥 a).couplings = ϱ.couplings := by
  simp [next, fresh]

/-- **For the coefficient `0` the factor is one** (Core, `thm:step-density`: `F_{n+1} T ϱ_n =
T ϱ_n` if `c_{n+1} = 0`; [WL]: "If `h` is a flow, the factor is one at every step"). -/
theorem fresh_zero {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) :
    𝔇.fresh f hk 0 = ϱ.stepOpt (𝔇.stepData f hk) :=
  Density.mulFactor_zero _

/-- The fresh density `F T ϱ` of a positive density is positive (`Density.isPositive_step`,
`Density.isPositive_mulFactor`); the density without terms is positive. -/
theorem isPositive_fresh {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    (h : ϱ.toDensityExpansion.IsPositive) (hk : n < C.k) (a : ℝ) :
    (𝔇.fresh f hk a).toDensityExpansion.IsPositive := by
  refine Density.isPositive_mulFactor ?_ a
  cases 𝔇.stepData f hk with
  | none => exact fun p ↦ p.elim
  | some σ => exact Density.isPositive_step σ h

/-- **`𝐑 F T ϱ` is positive for a positive `ϱ`** (Core, `thm:inductive`(i), "The positivity of the
terms"): the fresh density is (`isPositive_fresh`), and the operation keeps positivity
(`Density.isPositive_rCoreMeanOn`). -/
theorem isPositive_next {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    (h : ϱ.toDensityExpansion.IsPositive) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) :
    (𝔇.next f hk 𝔥 a).toDensityExpansion.IsPositive :=
  Density.isPositive_rCoreMeanOn (𝔇.nextData f hk 𝔥 a) _ _ _ _ _ _ (𝔇.isPositive_fresh h hk a)

/-- **The terms of `𝐑 F T ϱ` are carried by their history sets and the supports of their test
functions if those of `T ϱ` are** (Core, `thm:inductive`, `def:density`(iv), `lem:box-tests`): the
terms of `T ϱ` carry the tests of `lem:box-tests`, and the stages of the operation read the tests
of the constants (`Density.hasHistorySupport_term_rCoreMeanOn`).  This is the clause
`CoreTerm.StepTermHyp.hasHistorySupport` of the next step. -/
theorem hasHistorySupport_term_next {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le}
    (h : ∀ p, ((ϱ.stepOpt (𝔇.stepData f hk)).term p).HasHistorySupport 𝔇.c) (a : ℝ)
    (p : (𝔇.next f hk 𝔥 a).Index) : ((𝔇.next f hk 𝔥 a).term p).HasHistorySupport 𝔇.c :=
  Density.hasHistorySupport_term_rCoreMeanOn (ϱ := 𝔇.fresh f hk a) (D := 𝔇.nextData f hk 𝔥 a)
    (Density.isConstruction_constructionROperationData _ _ _ _ _ _)
    (fun i ↦ (h i).mulIntegrand _ (CoreTerm.measurable_historyFactor _ a))
    (fun i ↦ (Density.hasBoxTests_term_stepOpt _ _ i).mulFactor a) rfl p

/-- **The terms of `𝐑 F T ϱ` have averaged data if those of `ϱ` have** (Core, `lem:step-term`,
`thm:r-operation`(i); `CoreTerm.HasAveragedData`). -/
theorem hasAveragedData_term_next {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le}
    (h : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr) (a : ℝ) (p : (𝔇.next f hk 𝔥 a).Index) :
    ((𝔇.next f hk 𝔥 a).term p).HasAveragedData 𝔇.c.cubeTest.hr :=
  Density.hasAveragedData_term_rCoreMeanOn (𝔇.nextData f hk 𝔥 a) _ _ _ _ _ _
    (Density.hasAveragedData_term_mulFactor_stepOpt h _ _) p

/-- **The block field of the terms of `F T ϱ` is that of the last stage** near their small and old
components (Core, `def:successive-sequences`(ii), `def:density`(iv); `CoreTerm.HasStageField`), if
the data of the terms of `ϱ` are averages off the domains
(`CoreTerm.HasAveragedData.hasStageField`). -/
theorem hasStageField_fresh {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    (h : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr) (a : ℝ) (P : ROperationParams)
    (g : ℕ → ℝ) (i : (𝔇.fresh f hk a).Index) :
    ((𝔇.fresh f hk a).term i).HasStageField P (𝔇.c.stageNumbers g) :=
  CoreTerm.HasAveragedData.hasStageField
    (Density.hasAveragedData_term_mulFactor_stepOpt h _ _ i) P

/-- **The terms of `F T ϱ` carry the tests of a fresh density** (Core, `lem:box-tests`, "`Φ` is
bounded"; `CoreTerm.HasFreshTests`) when the step carries bounded factors
(`Density.hasFreshTests_term_stepOpt`): the factor `F` is bounded. -/
theorem hasFreshTests_fresh {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    (h : ∀ σ ∈ 𝔇.stepData f hk, σ.FactorHyp) (a : ℝ) {P : OperationParams}
    (i : (𝔇.fresh f hk a).Index) : ((𝔇.fresh f hk a).term i).HasFreshTests 𝔇.c P :=
  (Density.hasFreshTests_term_stepOpt h P i).mulFactor a

/-- **The component forms of the terms of `𝐑 F T ϱ`** (Core `def:density`(iv), `thm:r-operation`(i),
(v)), from those of the terms of `ϱ`: the step, the factor and the operation make them
(`Density.stepOptComponentForm`, `Density.rCoreMeanFormOn`). -/
def nextForm {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (p : (𝔇.next f hk 𝔥 a).Index) :
    ((𝔇.next f hk 𝔥 a).term p).ComponentForm :=
  Density.rCoreMeanFormOn (𝔇.nextData f hk 𝔥 a) _ _ _ _ _ _ p

/-- **The state of the terms of `𝐑 F T ϱ` is local on the fibres** (Core `def:density`(iv),
`thm:r-operation`(i), (v)), for all forms of the terms of `ϱ`: a new term of the step reads the old
state at the point `fibrePoint φ 1` of the fibre (`Density.stateLocal_stepOptComponentForm`), and
the operation keeps the property (`Density.stateLocal_rCoreMeanFormOn`). -/
theorem stateLocal_nextForm {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (p : (𝔇.next f hk 𝔥 a).Index) :
    (𝔇.nextForm f hk 𝔥 a p).StateLocal :=
  Density.stateLocal_rCoreMeanFormOn (Density.stateLocal_stepOptComponentForm a _) p

/-- **The state of the terms of `𝐑 F T ϱ` is local component by component** (Core
`def:density`(iv), `thm:r-operation`(i), (v)) if that of the terms of `ϱ` is. -/
theorem componentLocal_nextForm {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    (hf : ∀ i, (f i).ComponentLocal) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (p : (𝔇.next f hk 𝔥 a).Index) : (𝔇.nextForm f hk 𝔥 a p).ComponentLocal :=
  Density.componentLocal_rCoreMeanFormOn (Density.componentLocal_stepOptComponentForm a _
    fun _ hσ i ↦ (𝔇.isConstruction_of_mem_stepData hσ).2.2.componentForm_eq i ▸ hf i) p

/-- **The factor which one step carries to the new terms** ([WL] `eq:carried-step`; Supplement
`S-prop:ensemble-operation`): the factor of the step (`Density.stepOptFactor`), unchanged by `F`,
which multiplies the terms of the density and of the numerator alike
(`Density.mulIntegrand_mulFactor`), then the factor of the operation
(`Density.rCoreMeanFactorOn`), a mean of the factor over the old fields. -/
def nextFactor {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (W : ∀ i, (ϱ.term i).Field → ℂ) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (p : (𝔇.next f hk 𝔥 a).Index) : ((𝔇.next f hk 𝔥 a).term p).Field → ℂ :=
  Density.rCoreMeanFactorOn (𝔇.nextData f hk 𝔥 a) (𝔇.oldComponents f hk 𝔥 a) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱
    (Density.stepOptFactor W (𝔇.stepData f hk)) p

theorem measurable_nextFactor {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (W : ∀ i, (ϱ.term i).Field → ℂ) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le)
    (a : ℝ) (p : (𝔇.next f hk 𝔥 a).Index) : Measurable (𝔇.nextFactor f W hk 𝔥 a p) :=
  Density.measurable_rCoreMeanFactorOn (𝔇.nextData f hk 𝔥 a) _ _ _ _ _ _
    (Density.measurable_stepOptFactor W _) p

/-- **The factor which one step carries keeps its bound** ([WL] `prop:step-identity`,
`eq:carried-step`), for a positive density whose step data carry bounded factors
(`Density.StepData.FactorHyp`): it is an expectation of the factor
(`Density.norm_stepOptFactor_le`, `Density.norm_rCoreMeanFactorOn_le`). -/
theorem norm_nextFactor_le {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le} (h : ∀ σ ∈ 𝔇.stepData f hk, σ.FactorHyp)
    (hpos : ϱ.toDensityExpansion.IsPositive) {W : ∀ i, (ϱ.term i).Field → ℂ} {B : ℝ}
    (hB : ∀ i x, ‖W i x‖ ≤ B) (a : ℝ) (p : (𝔇.next f hk 𝔥 a).Index)
    (y : ((𝔇.next f hk 𝔥 a).term p).Field) :
    ‖𝔇.nextFactor f W hk 𝔥 a p y‖ ≤ B :=
  have hb := Density.norm_stepOptFactor_le _ h hpos hB p.1.1
  Density.norm_rCoreMeanFactorOn_le (𝔇.nextData f hk 𝔥 a) _ _ _ _ _ _ (𝔇.isPositive_fresh hpos hk a)
    ((norm_nonneg _).trans (hb ((𝔇.nextData f hk 𝔥 a p.1).basePoint y))) hb y

/-- **The operation on `F T(W ϱ)`, with the data of `ϱ`** ([WL] `eq:numerator-integral`,
`eq:carried-step`): the density `F T(W ϱ)` is `F T ϱ` with the factor which the step carries
(`fresh_mulIntegrand`), and the operation on it is made with the integrals over the old fields of
the terms of `F T ϱ` and on their small and old components
(`Density.constructionROperationMulOn`). -/
def nextMul {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (W : ∀ i, (ϱ.term i).Field → ℂ) :
    Density C G (n + 1) :=
  Density.constructionROperationMulOn (𝔇.freshForm f hk a) (𝔇.op (n + 1))
    (𝔇.oldComponents f hk 𝔥 a) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱 (Density.stepOptFactor W _)
    (Density.measurable_stepOptFactor W _)

/-- **`F T(W ϱ)` is `F T ϱ` with the factor which the step carries** ([WL] `eq:carried-step`;
`Density.step_mulIntegrand`, `Density.mulIntegrand_mulFactor`): the step of the density with the
factor `W` made with the step data of `ϱ`, for a positive density with bounded factors under the
hypotheses with which the step carries a factor (`Density.StepData.FactorHyp`). -/
theorem fresh_mulIntegrand {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {σ : ϱ.StepData 𝔇.c hk}
    (hσ : 𝔇.stepData f hk = some σ) (h : σ.FactorHyp) (hpos : ϱ.toDensityExpansion.IsPositive)
    {W : ∀ i, (ϱ.term i).Field → ℂ} (hW : ∀ i, Measurable (W i)) (hWb : ∀ i, ∃ B, ∀ x, ‖W i x‖ ≤ B)
    (a : ℝ) :
    ((ϱ.mulIntegrand W hW).step (σ.mulIntegrand W hW)).mulFactor a =
      (𝔇.fresh f hk a).mulIntegrand (Density.stepOptFactor W (𝔇.stepData f hk))
        (Density.measurable_stepOptFactor W _) := by
  rw [Density.step_mulIntegrand hW h hpos hWb, Density.mulIntegrand_mulFactor]
  have key : ∀ o : Option (ϱ.StepData 𝔇.c hk), o = some σ →
      ((ϱ.step σ).mulFactor a).mulIntegrand (Density.stepFactor W σ)
          (Density.measurable_stepFactor W σ) =
        ((ϱ.stepOpt o).mulFactor a).mulIntegrand (Density.stepOptFactor W o)
          (Density.measurable_stepOptFactor W o) := by
    rintro o rfl
    rfl
  exact key _ hσ

/-- **[WL] `eq:carried-step` with the factor and the operation: `𝐑 F T(W ϱ)` is `𝐑 F T ϱ` with the
carried factor, as complex measures**
(`Density.complexIntegral_constructionROperationMulOn_eq`), for a positive density `ϱ` such that the
terms of `F T ϱ` are terms of a fresh density (`Density.IsIntegratedOutSetting`).  That the density
on which the operation `nextMul` acts is `F T(W ϱ)` is `fresh_mulIntegrand`. -/
theorem complexIntegral_nextMul {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le} {a : ℝ}
    (hS : (𝔇.fresh f hk a).IsIntegratedOutSetting (𝔇.op (n + 1)) (𝔇.oldComponents f hk 𝔥 a)
      (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c)
    (hpos : ϱ.toDensityExpansion.IsPositive) (W : ∀ i, (ϱ.term i).Field → ℂ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (F : GField G (C.cellNum (n + 1)) → E) :
    (𝔇.nextMul f hk 𝔥 a W).complexIntegral F =
      ((𝔇.next f hk 𝔥 a).mulIntegrand (𝔇.nextFactor f W hk 𝔥 a)
        (𝔇.measurable_nextFactor f W hk 𝔥 a)).complexIntegral F :=
  Density.complexIntegral_constructionROperationMulOn_eq hS
    (𝔇.isPositive_fresh hpos hk a) _ F

variable {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)

/-- **The densities of the run with the component forms and the marks of their terms**, from the
forms `f₀` of the terms of `ϱ₀` (Core, `thm:inductive`, `def:density`(iv), `def:local-density`; [WL]
`thm:densities`): `run`, `runForm` and `runMarks`.  The terms of `ϱ₀` have no marks, as there are no
pairs `(i, □)` with `1 ≤ i ≤ 0`. -/
def runWithForms : (n : ℕ) → (h : n ≤ C.k) →
    Σ ϱ : Density C G n, (∀ i, (ϱ.term i).ComponentForm) × ϱ.TermMarks h
  | 0, _ => ⟨ϱ₀, f₀, fun _ q ↦ q.1.elim0⟩
  | n + 1, h =>
    have r := runWithForms n (Nat.le_of_succ_le h)
    ⟨𝔇.next r.2.1 h r.2.2 (a n), 𝔇.nextForm r.2.1 h r.2.2 (a n), 𝔇.nextMarks r.2.1 h r.2.2 (a n)⟩

/-- **The densities of the run**, `ϱ_0 = ϱ₀` and `ϱ_{n+1} = 𝐑 F_{n+1} T ϱ_n` (`next`) with the
coefficient `a n` of the factor of the step `n + 1`, for the orders `n ≤ k` of the cube system
(Core, `thm:inductive`; [WL] `thm:densities`).  The step data and the integrals over the old fields
of every step are those for the component forms `runForm`, and the operation of every step acts on
the small and old components of the terms with the marks `runMarks`. -/
def run (n : ℕ) (h : n ≤ C.k) : Density C G n :=
  (𝔇.runWithForms f₀ a n h).1

/-- **The component forms of the terms of the run** (Core, `def:density`(iv): the form of the
measure of a term is made by the operations of the construction, `def:step-operation`,
`def:r-operation`): those of `ϱ₀`, and at each step the forms `nextForm`. -/
def runForm (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index) :
    ((𝔇.run f₀ a n h).term i).ComponentForm :=
  (𝔇.runWithForms f₀ a n h).2.1 i

/-- **The marks of the terms of the run** (Core, `def:local-density`, `prop:operation-locality`):
those which the steps and the operations of the run have made (`nextMarks`). -/
def runMarks (n : ℕ) (h : n ≤ C.k) : (𝔇.run f₀ a n h).TermMarks h :=
  (𝔇.runWithForms f₀ a n h).2.2

@[simp]
theorem run_zero (h : 0 ≤ C.k) : 𝔇.run f₀ a 0 h = ϱ₀ :=
  rfl

theorem run_succ (n : ℕ) (h : n + 1 ≤ C.k) :
    𝔇.run f₀ a (n + 1) h = 𝔇.next (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
      (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) (a n) :=
  rfl

theorem runForm_zero (h : 0 ≤ C.k) : 𝔇.runForm f₀ a 0 h = f₀ :=
  rfl

theorem runForm_succ (n : ℕ) (h : n + 1 ≤ C.k) :
    𝔇.runForm f₀ a (n + 1) h = 𝔇.nextForm (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
      (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) (a n) :=
  rfl

theorem runMarks_succ (n : ℕ) (h : n + 1 ≤ C.k) :
    𝔇.runMarks f₀ a (n + 1) h = 𝔇.nextMarks (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
      (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) (a n) :=
  rfl

/-- **The state of the terms of the run is local on the fibres** if that of the terms of `ϱ₀` is
(`stateLocal_nextForm`, which asks nothing of the terms of the order below). -/
theorem stateLocal_runForm (h₀ : ∀ i, (f₀ i).StateLocal) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index), (𝔇.runForm f₀ a n h i).StateLocal
  | 0, _ => h₀
  | n + 1, h => 𝔇.stateLocal_nextForm (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h _ (a n)

/-- **The state of the terms of the run is local component by component** if that of the terms of
`ϱ₀` is (`componentLocal_nextForm`). -/
theorem componentLocal_runForm (h₀ : ∀ i, (f₀ i).ComponentLocal) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index), (𝔇.runForm f₀ a n h i).ComponentLocal
  | 0, _ => h₀
  | n + 1, h => 𝔇.componentLocal_nextForm (componentLocal_runForm h₀ n (Nat.le_of_succ_le h)) h _ _

/-- The densities of the run have the couplings of `ϱ₀`. -/
@[simp]
theorem couplings_run : ∀ (n : ℕ) (h : n ≤ C.k), (𝔇.run f₀ a n h).couplings = ϱ₀.couplings
  | 0, _ => rfl
  | n + 1, h => by rw [run_succ, couplings_next, couplings_run]

/-- **The densities of the run are positive** if `ϱ₀` is (`isPositive_next`). -/
theorem isPositive_run (h₀ : ϱ₀.toDensityExpansion.IsPositive) :
    ∀ (n : ℕ) (h : n ≤ C.k), (𝔇.run f₀ a n h).toDensityExpansion.IsPositive
  | 0, _ => h₀
  | n + 1, h => 𝔇.isPositive_next (isPositive_run h₀ n (Nat.le_of_succ_le h)) h _ (a n)

/-- **The terms of the densities of a run have averaged data** (Core, `lem:step-term`,
`thm:r-operation`(i); `CoreTerm.HasAveragedData`) if those of `ϱ₀` have. -/
theorem hasAveragedData_run (h₀ : ∀ i, (ϱ₀.term i).HasAveragedData 𝔇.c.cubeTest.hr) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index),
      ((𝔇.run f₀ a n h).term i).HasAveragedData 𝔇.c.cubeTest.hr
  | 0, _ => h₀
  | n + 1, h => 𝔇.hasAveragedData_term_next (hasAveragedData_run h₀ n (Nat.le_of_succ_le h)) _

/-- **The factor carried along the run**, from the factor `W₀` on the terms of `ϱ₀`
(`nextFactor` at every step), with its measurability. -/
def carriedFactor (W₀ : ∀ i, (ϱ₀.term i).Field → ℂ) (hW₀ : ∀ i, Measurable (W₀ i)) :
    (n : ℕ) → (h : n ≤ C.k) →
      {W : ∀ i, ((𝔇.run f₀ a n h).term i).Field → ℂ // ∀ i, Measurable (W i)}
  | 0, _ => ⟨W₀, hW₀⟩
  | n + 1, h =>
    ⟨𝔇.nextFactor _ (carriedFactor W₀ hW₀ n (Nat.le_of_succ_le h)).1 h _ (a n),
      𝔇.measurable_nextFactor _ _ h _ (a n)⟩

/-- **The numbers of a step of the run satisfy the Core's hypotheses** (Core, `thm:step-identity`,
`lem:old-tests`, `lem:step-term`, `prop:boundary-change`; the hypotheses on the numbers of
`Density.StepData.exists_isConstruction` and of `CoreTerm.StepTermHyp` at the order `n` with the
coupling `g n` and `ε̂ = max {ε_n, δ̄_n}`): the setting of `thm:minimiser`, the hypotheses of
`thm:step-identity` at `g_n`, `ε̂ ≤ c₈`, the tail bound, the mean transports, the numbers of
`prop:boundary-change`, `ϑ_n ≤ (π/2) C₁₂ ε_n`, and the smallness of `ε' = 2 L² (1 + κ_s) ε̂` for
the reference families of `thm:fluctuation-coordinates`.  The Core and [WL]
(`prop:construction-admissible`, `prop:coefficients`) assert them for the constants of the
construction and `γ` small.  For run data of the tubes whose numbers are chosen before `γ` and
satisfy the inequalities between them, the conditions which `γ` has to meet hold for all small `γ`
(`PreCouplingConstants.eventually_isStepNumbers`, `Proof/StepNumbers.lean`), and `runData` below
forms run data with such numbers (`PreCouplingConstants.eventually_isStepNumbers_runData`,
`Proof/RunDataExist.lean`). -/
structure IsStepNumbers (g : ℕ → ℝ) (n : ℕ) : Prop where
  /-- The setting of `thm:minimiser`. -/
  minimiserSetting : 𝔇.c.historyTests.MinimiserSetting 𝔇.c.minimiser 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc
  /-- The hypotheses of `thm:step-identity` at `g_n`. -/
  stepIdentityHyp : ∃ a₈, 𝔇.c.historyTests.StepIdentityHyp 𝔇.O n (g n) a₈
  /-- `ε̂ ≤ c₈`. -/
  le_c₈ : max (𝔇.c.ε n).toReal (𝔇.δ n) ≤ 𝔇.O.c₈
  /-- `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`. -/
  tail_le : ENNReal.ofReal (𝔇.O.tailBound C (n + 1) * max (𝔇.c.ε n).toReal (𝔇.δ n)) ≤
    𝔇.c.historyTests.ϑ n
  /-- The tests use the mean transports. -/
  usesMeanTransports : 𝔇.c.historyTests.UsesMeanTransports
  /-- The numbers of `prop:boundary-change`. -/
  boundaryChange : ∃ B : BoundaryChangeConstants,
    𝔇.c.minimiser.IsBoundaryChangeConstants 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc 𝔇.O B ∧
      𝔇.c.historyTests.BoundaryChangeNumbers B 𝔇.O n (max (𝔇.c.ε n).toReal (𝔇.δ n))
  /-- `ϑ_n ≤ (π/2) C₁₂ ε_n`. -/
  ϑ_le : 𝔇.c.historyTests.ϑ n ≤ ENNReal.ofReal (𝔇.c.historyTests.stepRadius 𝔇.O n)
  /-- `ε' = 2 L² (1 + κ_s) ε̂` is small for the reference families of
  `thm:fluctuation-coordinates` (`MinimiserConstants.IsStepReferenceConstant`). -/
  referenceFamily : ∃ c, 𝔇.c.minimiser.IsStepReferenceConstant 𝔇.c.hr 𝔇.c.hG c ∧
    𝔇.c.historyTests.newDataConstant (max (𝔇.c.ε n).toReal (𝔇.δ n)) ≤ c

/-- **The densities of the boxes of the operation of the order `m` are bounded** (Core,
`prop:box-denominator`, `eq:box-density`; `Label.HasBoxDensityBound`), for the stages of the
couplings `g`, at every label, every isometry of every box and every set of small and old
components.  For run data of a tube with the numbers of the operation this is
`ParameterConstants.TubeSetting.IsOperationNumbers.exists_hasBoxDensityBound`. -/
def HasBoxDensityBounds (g : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ (ℓ : Label C m) (R : Finset (C.pi m ℓ.ord_le).Idx → SignedPerm (Fin 4))
    (𝒳 : Finset (Finset (C.pi m ℓ.ord_le).Idx)),
    (∀ X ∈ 𝒳, ℓ.IsSmallOld (𝔇.op m).toOperationParams X) →
      ∃ k, ℓ.HasBoxDensityBound (𝔇.op m) (𝔇.c.stageNumbers g) R 𝔇.s 𝒳 k

variable {𝔇} in
/-- **The step data of the run carry a bounded factor at a step whose numbers satisfy the Core's
hypotheses** (`Density.StepData.FactorHyp`), if `Φ` is bounded on every term: the numbers of
`prop:boundary-change` and `ϑ_n ≤ (π/2) C₁₂ ε_n` are those of the run (`IsStepNumbers`), with
`ε̂ = max {ε_n, δ̄_n}` and the supports `W(Ω_{n+1}) ⊇ Λ_n ∩ Ω₁^∼` of the step data of the
construction (`isConstruction_of_mem_stepData`, `IsConstruction.containsBoundaryHull`).  No
regularity of the data is asked, so this holds at the order `0` as well. -/
theorem IsStepNumbers.factorHyp {g : ℕ → ℝ} (hnum : 𝔇.IsStepNumbers g n) {ϱ : Density C G n}
    {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k} {σ : ϱ.StepData 𝔇.c hk}
    (hσ : σ ∈ 𝔇.stepData f hk)
    (hb : ∀ i, ∃ M, ∀ x, ‖(ϱ.term i).reducedIntegrand 𝔇.c x‖ ≤ M) : σ.FactorHyp := by
  obtain ⟨hO, -, hc⟩ := 𝔇.isConstruction_of_mem_stepData hσ
  obtain ⟨B, hB, hN⟩ := hnum.boundaryChange
  intro i
  refine ⟨hb i, ⟨B, hO ▸ hB, ?_⟩,
    hc.containsBoundaryHull i,
    hO ▸ hnum.ϑ_le⟩
  rw [hc.ε_eq i]
  exact hO ▸ hN

variable {𝔇} in
/-- **The step data of the construction exist at a step whose numbers satisfy the Core's
hypotheses** (`IsStepNumbers`; `Density.StepData.exists_isConstruction`), at every order `n`, for a
density with the coupling `g_n`, any component forms `f` of its terms, and numbers `O` of
`lem:old-tests` and `K_m ≥ 1`.  The reference families of
`thm:fluctuation-coordinates` are those of the case of a step
(`MinimiserConstants.IsStepReferenceConstant`), for `ε' = 2 L² (1 + κ_s) ε̂` small
(`IsStepNumbers.referenceFamily`), on the supports `W(Ω_{n+1})` of the sequences of the steps
(`Label.exists_support_stepSeq_eq_stepSupport`). -/
theorem IsStepNumbers.exists_isConstruction {g : ℕ → ℝ} (hnum : 𝔇.IsStepNumbers g n)
    (hO : 𝔇.c.minimiser.IsOldTestsConstants 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc 𝔇.O) (hKm : 1 ≤ 𝔇.Km)
    (hk : n < C.k) {ϱ : Density C G n} (hg : ϱ.couplings.coupling n = g n)
    (f : ∀ i, (ϱ.term i).ComponentForm) :
    ∃ σ : ϱ.StepData 𝔇.c hk, σ.O = 𝔇.O ∧ σ.Km = 𝔇.Km ∧ σ.IsConstruction 𝔇.δ f := by
  obtain ⟨a₈, hyp⟩ := hnum.stepIdentityHyp
  rw [← hg] at hyp
  exact Density.StepData.exists_isConstruction _ _ hk f 𝔇.O hKm 𝔇.δ hnum.minimiserSetting hO hyp
    hnum.le_c₈ hnum.tail_le hnum.usesMeanTransports fun i V _ Ω _ ↦ by
      obtain ⟨c, hc, hε⟩ := hnum.referenceFamily
      obtain ⟨W, hW⟩ := (ϱ.term i).label.exists_support_stepSeq_eq_stepSupport 𝔇.c
        hyp.numbers.lt_eight_mul_L_mul_R Ω
      rw [← hW]
      exact hc _ hnum.minimiserSetting hnum.usesMeanTransports _ _ Ω W V _ hε

variable {𝔇} in
/-- **The step data of the construction exist for `ϱ₀`, with the empty support at the region
`Ω₁ = ∅`** (Core, `lem:step-term` at `n = 0`): at the order `0` the hypotheses are the numbers of
the step only.  The empty set is a region `Ω₁` of the step
(`Label.empty_mem_newRegions`), that of the fields none of whose tests need pass; the setting, its
support and its reference families exist for it as for every region, and its support is empty, as
for all such step data (`Density.StepData.IsConstruction.support_eq_empty`). Thus the hypotheses of
`thm:step-identity` can be met at `n = 0`, even at the region which carries the fields `V₀` with
no regular plaquette. -/
theorem IsStepNumbers.exists_isConstruction_initial {g : ℕ → ℝ} (hnum : 𝔇.IsStepNumbers g 0)
    (hO : 𝔇.c.minimiser.IsOldTestsConstants 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc 𝔇.O) (hKm : 1 ≤ 𝔇.Km)
    (hk : 0 < C.k) :
    ∃ σ : (Density.initial g).StepData 𝔇.c hk,
      (σ.O = 𝔇.O ∧ σ.Km = 𝔇.Km ∧ σ.IsConstruction 𝔇.δ (Density.initialForm g)) ∧
        ∀ i, ((σ.setting i).W ⟨∅, Label.empty_mem_newRegions _ hk⟩).sites = ∅ := by
  obtain ⟨σ, hσ⟩ := hnum.exists_isConstruction hO hKm hk (ϱ := Density.initial g) rfl
    (Density.initialForm g)
  exact ⟨σ, hσ, fun i ↦ hσ.2.2.support_eq_empty i rfl⟩

end RunData

/-! ### The densities of a history of a tube -/

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting)

/-- **The run data are those of the tube** ([WL] `def:construction`, `def:tube-parameters`,
`def:depth`, `prop:construction-admissible`): the thresholds `ε_j = A₀ ĝ_j (log ĝ_j⁻²)^{p₀}` and
`ϑ_j = (A₁/A₀) ε_j`, the radii `α_{0,j}`, `α_{1,j}` and the softness `κ_s` of the constants are
those of the system of parameters of the tube (`parameterSystem`), the operation of the order `j`
has the depth `N_j` (`CubeSystem.depth`, [WL] `def:depth` by `depth_cubeSystem`) and the
thresholds `δ'_i = A₁ ĝ_i (log ĝ_i⁻²)^{p₁}` ([WL] `def:tube-parameters`(iii)), the constants
`δ̄_j` of `prop:history-regular` are `2^{7+r} L² (log ĝ_j⁻²)^{r_F} ε_j` (Core `lem:cascade-factor`,
`AdmissibleConstants.cascadeThreshold`, with which the Core states `prop:history-regular`), the
numbers `O` are numbers of `lem:old-tests` for the constants (Core `lem:old-tests`), and
`K_m ≥ 1` (Core `def:step-regions`(vi); its value `max {1, 8 √N B₇² N_δ², 8 C_W}` awaits `B₇`, `δ₃`,
`C_W`, ledger #1991).  The other data are free (see the module docstring); `exists_isRunData` shows
the conditions consistent. -/
structure IsRunData (𝔇 : RunData S.cubeSystem G) : Prop where
  ε_eq : ∀ j, 𝔇.c.ε j = ENNReal.ofReal (couplingThreshold PC.A₀ PC.p₀ (S.ref j))
  ϑ_eq : ∀ j, 𝔇.c.ϑ j = ENNReal.ofReal (PC.A₁ / PC.A₀ * couplingThreshold PC.A₀ PC.p₀ (S.ref j))
  κs_eq : 𝔇.c.κs = PC.κs
  α₀_eq : ∀ j, 𝔇.c.α₀ j = couplingThreshold PC.Cα₀ PC.q₀ (S.ref j)
  α₁_eq : ∀ j, 𝔇.c.α₁ j = couplingThreshold PC.Cα₁ PC.q₁ (S.ref j)
  depth_eq : ∀ j, (𝔇.op j).depth = S.cubeSystem.depth PC.admissibleConstants S.ref j
  δ'_eq : ∀ j, (𝔇.op j).δ' = PC.admissibleConstants.opThreshold S.ref
  δ_eq : ∀ j, 𝔇.δ j = PC.admissibleConstants.cascadeThreshold L S.ref j
  isOldTestsConstants : 𝔇.c.minimiser.IsOldTestsConstants 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc 𝔇.O
  one_le_Km : 1 ≤ 𝔇.Km

/-- **Run data of a tube from constants of the densities** `c₀`, numbers `O` of `lem:old-tests`, the
factor `K_m` and `L ≥ 28`: the thresholds `ε_j`, `ϑ_j`, the radii `α_{0,j}`, `α_{1,j}` and the
softness `κ_s` of `c₀`, and the depth and the thresholds `δ'_i` of its operations, are replaced by
the parameters of the tube, and the constants `δ̄_j` are those of the tube.  The other data are
those of `c₀`, among them the width, `β`, `M₀` and `a_⋆` of the operations and the number `s` of the
box backgrounds.  The conditions `TubeSetting.IsRunData` hold if `O` are numbers of the lemma for
`c₀` and `K_m ≥ 1` (`isRunData_runData`). -/
@[simps]
def runData (c₀ : DensityConstants S.cubeSystem G) (O : OldTestsConstants) (Km : ℝ≥0∞)
    (hL : 28 ≤ L) : RunData S.cubeSystem G where
  c := { c₀ with
    ε := fun j ↦ ENNReal.ofReal (couplingThreshold PC.A₀ PC.p₀ (S.ref j))
    ϑ := fun j ↦ ENNReal.ofReal (PC.A₁ / PC.A₀ * couplingThreshold PC.A₀ PC.p₀ (S.ref j))
    κs := PC.κs
    α₀ := fun j ↦ couplingThreshold PC.Cα₀ PC.q₀ (S.ref j)
    α₁ := fun j ↦ couplingThreshold PC.Cα₁ PC.q₁ (S.ref j)
    op := fun j ↦ { c₀.op j with
      depth := S.cubeSystem.depth PC.admissibleConstants S.ref j
      one_le_depth := le_trans (Nat.le_add_left 1 _) CubeSystem.depthStart_succ_le_depth
      δ' := PC.admissibleConstants.opThreshold S.ref
      δ'_pos := fun i ↦ S.couplingThreshold_ref_pos PC.A₁_pos _ i } }
  δ := PC.admissibleConstants.cascadeThreshold L S.ref
  O := O
  Km := Km
  hL := hL

/-- The run data `runData` are run data of the tube. -/
theorem isRunData_runData (c₀ : DensityConstants S.cubeSystem G) {O : OldTestsConstants}
    (hO : c₀.minimiser.IsOldTestsConstants c₀.hr c₀.hG c₀.eMc O) {Km : ℝ≥0∞} (hKm : 1 ≤ Km)
    (hL : 28 ≤ L) : S.IsRunData (S.runData c₀ O Km hL) where
  ε_eq _ := rfl
  ϑ_eq _ := rfl
  κs_eq := rfl
  α₀_eq _ := rfl
  α₁_eq _ := rfl
  depth_eq _ := rfl
  δ'_eq _ := rfl
  δ_eq _ := rfl
  isOldTestsConstants := hO
  one_le_Km := hKm

/-- **The run data of a tube exist** (non-vacuity of `IsRunData`): any constants of the densities
with numbers `O` of `lem:old-tests` (`MinimiserConstants.IsMinimalOrbit.exists_isOldTestsConstants`)
can be modified to the parameters of the tube (`runData`), the depth `N_j ≥ 1` and the thresholds
`δ'_j > 0` being admissible data of the operation. -/
theorem exists_isRunData (c₀ : DensityConstants S.cubeSystem G) {O : OldTestsConstants}
    (hO : c₀.minimiser.IsOldTestsConstants c₀.hr c₀.hG c₀.eMc O) (hL : 28 ≤ L) :
    ∃ 𝔇 : RunData S.cubeSystem G, S.IsRunData 𝔇 :=
  ⟨_, S.isRunData_runData c₀ hO le_rfl hL⟩

/-- **The coefficient `c_{j+1}(h)` of the factor of the step `j + 1`** ([WL] `eq:history-factor`):
`x_j − x_{j+1} − β_{j+1}(h) − β^c_{j+1}(h)`, with `β j x` the sum of the coefficients of the two
families of the step `j + 1` of the history `x` (the construction takes `historyStepBeta + β^c`). -/
def historyCoeff (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  x j - x (j + 1) - β j x

/-- **The coefficient vanishes exactly at the steps of a flow** ([WL] `def:construction`:
`x_{j+1} = x_j − β_{j+1} − β^c_{j+1}`). -/
theorem historyCoeff_eq_zero_iff (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (j : ℕ) :
    historyCoeff β x j = 0 ↔ x (j + 1) = x j - β j x := by
  rw [historyCoeff]
  constructor <;> intro h <;> linarith

variable (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The densities `ϱ^h_n` of a history `h = (x₀, …, x_k)` of the tube** ([WL] `def:construction`,
"Histories which are not flows", `thm:densities`): the run of the construction (`RunData.run`) on
the cubes of the tube, from `ϱ₀ = e^{−x₀ A}` with the couplings `g_j = x_j^{-1/2}` of the system of
parameters of the history (`Density.initial`, `parameterSystem`), with the factors of the
coefficients `x_j − x_{j+1} − β_{j+1}(h) − β^c_{j+1}(h)` (`historyCoeff`), for `n ≤ k`.  For a flow
these are the densities of the construction started at `g₀ = x₀^{-1/2}`
(`fresh_historyDensity_of_isFlow`).  The component forms of its terms are `historyForm`. -/
def historyDensity (n : ℕ) (hn : n ≤ S.k) : Density S.cubeSystem G n :=
  𝔇.run (Density.initialForm (S.parameterSystem x).coupling) (historyCoeff β x) n hn

/-- **The component forms of the terms of `ϱ^h_n`** (Core, `def:density`(iv), `def:step-operation`,
`def:r-operation`; [WL] `def:construction`), made by the operations of the construction
(`RunData.runForm`) from that of the term of `ϱ₀` (`Density.initialForm`).  The steps and the
operations of the run are formed with them. -/
def historyForm (n : ℕ) (hn : n ≤ S.k) (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ((S.historyDensity 𝔇 β x n hn).term i).ComponentForm :=
  𝔇.runForm (Density.initialForm (S.parameterSystem x).coupling) (historyCoeff β x) n hn i

/-- **The marks of the terms of `ϱ^h_n`** (Core, `def:local-density`; `RunData.runMarks`), from
which the operations of the run read the condition (iv) of `def:treated-components`. -/
def historyMarks (n : ℕ) (hn : n ≤ S.k) : (S.historyDensity 𝔇 β x n hn).TermMarks hn :=
  𝔇.runMarks (Density.initialForm (S.parameterSystem x).coupling) (historyCoeff β x) n hn

/-- **The components of the terms of `F_{n+1} T ϱ^h_n` on which the operation acts** (Core,
`def:treated-components`; `RunData.oldComponents`). -/
abbrev historyOldComponents (n : ℕ) (h : n + 1 ≤ S.k) :=
  𝔇.oldComponents (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
    (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le h)) (historyCoeff β x n)

/-- `ϱ^h_0 = e^{−x₀ A}` with the couplings of the history. -/
@[simp]
theorem historyDensity_zero (h : 0 ≤ S.k) :
    S.historyDensity 𝔇 β x 0 h = Density.initial (S.parameterSystem x).coupling :=
  rfl

/-- **`ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n`** ([WL] `def:construction`, `eq:history-factor`). -/
theorem historyDensity_succ (n : ℕ) (h : n + 1 ≤ S.k) :
    S.historyDensity 𝔇 β x (n + 1) h =
      𝔇.next (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
        (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le h)) (historyCoeff β x n) :=
  rfl

/-- The component form of the term of `ϱ^h_0 = ϱ₀`. -/
theorem historyForm_zero (h : 0 ≤ S.k) :
    S.historyForm 𝔇 β x 0 h = Density.initialForm (S.parameterSystem x).coupling :=
  rfl

/-- **The component forms of the terms of `ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n`** are made from those of
`ϱ^h_n` by the step, the factor and the operation (`RunData.nextForm`). -/
theorem historyForm_succ (n : ℕ) (h : n + 1 ≤ S.k) :
    S.historyForm 𝔇 β x (n + 1) h =
      𝔇.nextForm (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
        (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le h)) (historyCoeff β x n) :=
  rfl

/-- **For a flow the factor is one** ([WL], after `eq:history-factor`: "If `h` is a flow, the
factor is one at every step and `ϱ^h_j` is the density of the construction"): the fresh density
`F_{n+1} T ϱ^h_n` is `T ϱ^h_n`, so that `ϱ^h_{n+1} = 𝐑 T ϱ^h_n` (`historyDensity_succ`,
`RunData.next`). -/
theorem fresh_historyDensity_of_isFlow (n : ℕ) (h : n + 1 ≤ S.k)
    (hx : x (n + 1) = x n - β n x) :
    𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h (historyCoeff β x n) =
      (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le h)).stepOpt
        (𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h) := by
  rw [(historyCoeff_eq_zero_iff β x n).2 hx]
  exact 𝔇.fresh_zero _ h

/-- **The couplings of `ϱ^h_n` are `g_j = x_j^{-1/2}`** ([WL] `def:construction`). -/
@[simp]
theorem coupling_historyDensity (n : ℕ) (hn : n ≤ S.k) :
    (S.historyDensity 𝔇 β x n hn).couplings.coupling = (S.parameterSystem x).coupling :=
  congrArg DensityCouplings.coupling (RunData.couplings_run _ _ _ n hn)

/-- **The densities `ϱ^h_n` are positive** (Core, `thm:inductive`(i); [WL], the proof of
`thm:stopping-identity`: "every term of the construction is positive"): `ϱ₀` is
(`Density.isPositive_initial`), and so are the operations (`RunData.isPositive_run`). -/
theorem isPositive_historyDensity (n : ℕ) (hn : n ≤ S.k) :
    (S.historyDensity 𝔇 β x n hn).toDensityExpansion.IsPositive :=
  𝔇.isPositive_run _ _ (Density.isPositive_initial _) n hn

/-- **The terms of the densities `ϱ^h_n` have averaged data** (Core, `lem:step-term`,
`thm:r-operation`(i)): the term of `ϱ₀` has (`Density.hasAveragedData_initial`), and the steps and
the operations keep them (`RunData.hasAveragedData_run`). -/
theorem hasAveragedData_historyDensity (n : ℕ) (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ((S.historyDensity 𝔇 β x n hn).term i).HasAveragedData 𝔇.c.cubeTest.hr :=
  𝔇.hasAveragedData_run _ _ (Density.hasAveragedData_initial _ _) n hn i

/-- **The state of the terms of `ϱ^h_n` is local on the fibres** (Core `def:density`(iv), the proof
of `lem:step-term`, "The integrand as a function of `V_n`": off the Haar block the state reads the
fields of the components only, `DensityTerm.ComponentForm.StateLocal`; the Core takes it tacitly for
the terms of a density, ledger #877): `RunData.stateLocal_runForm`. -/
theorem stateLocal_historyForm (n : ℕ) (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) : (S.historyForm 𝔇 β x n hn i).StateLocal :=
  𝔇.stateLocal_runForm _ _ (Density.stateLocal_initialForm _) n hn i

/-- **The state of the terms of `ϱ^h_n` is local component by component** (Core `def:density`(iv),
the remark after `def:preparatory-tests`; `DensityTerm.ComponentForm.ComponentLocal`):
`RunData.componentLocal_runForm`. -/
theorem componentLocal_historyForm (n : ℕ) (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) : (S.historyForm 𝔇 β x n hn i).ComponentLocal :=
  𝔇.componentLocal_runForm _ _ (Density.componentLocal_initialForm _) n hn i

/-- **The step data of the construction exist along the run of a history** (Core,
`thm:inductive`, `lem:step-term`; [WL] `prop:construction-admissible`, `thm:densities`): for a
history of the tube, run data of the tube whose numbers satisfy the Core's hypotheses of the step
(`RunData.IsStepNumbers`), the density `ϱ^h_n`, `n < k`, has step data of the construction with
the numbers `O` and `K_m` of the run and the component forms `historyForm`
(`RunData.IsStepNumbers.exists_isConstruction`). -/
theorem exists_isConstruction_historyDensity (hR : S.IsRunData 𝔇) {n : ℕ} (hn : n < S.k)
    (hnum : 𝔇.IsStepNumbers (S.parameterSystem x).coupling n) :
    ∃ σ : (S.historyDensity 𝔇 β x n hn.le).StepData 𝔇.c hn,
      σ.O = 𝔇.O ∧ σ.Km = 𝔇.Km ∧ σ.IsConstruction 𝔇.δ (S.historyForm 𝔇 β x n hn.le) :=
  hnum.exists_isConstruction hR.isOldTestsConstants hR.one_le_Km hn
    (congrFun (S.coupling_historyDensity 𝔇 β x n hn.le) n)
    _

variable (W : GField G (S.cubeSystem.cellNum 0) → ℂ) (hW : Measurable W)

/-- **The loop carried to the terms of `ϱ^h_n`** ([WL] `sec:two-integrals`, the factor of each
term of the numerator; the proof of `prop:step-identity`, `N_k = Σ χ_k(Ω_k) 𝐓_k[𝒲_k exp A_k]`):
the observable `W_𝒞(V₀)` on the term of `ϱ₀`, and at every later order the factor which the step
and the operation carry (`RunData.carriedFactor`).  The terms of the numerator are those of
`ϱ^h_n` times it (`numeratorDensity`).  That it has the form of a dressed loop
(`def:dressed-loop`) is [WL] `thm:inductive-step`. -/
def carriedLoop (n : ℕ) (hn : n ≤ S.k) (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ((S.historyDensity 𝔇 β x n hn).term i).Field → ℂ :=
  (𝔇.carriedFactor (Density.initialForm (S.parameterSystem x).coupling) (historyCoeff β x)
    (fun i y ↦ W (((Density.initial (S.parameterSystem x).coupling).term i).toBlock y))
    (fun _ ↦ hW.comp (ExpansionTerm.measurable_toBlock _)) n hn).1 i

theorem measurable_carriedLoop (n : ℕ) (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) : Measurable (S.carriedLoop 𝔇 β x W hW n hn i) :=
  (𝔇.carriedFactor _ _ _ _ n hn).2 i

/-- **The numerator `N_n`** ([WL] `eq:numerator-integral`, `N₀ = W_𝒞 ϱ₀`; `sec:two-integrals`,
"the form of `N_k`, which is that of `ϱ_k` with one more factor in each term"): the terms of
`ϱ^h_n` with their integrands multiplied by the carried loop.  It is `𝐑 F T N_{n-1}`
(`complexIntegral_numeratorDensity_succ`), and along a flow `∫ N_n = ∫ W_𝒞 ϱ₀`
(`complexIntegral_numeratorDensity`, `Proof/NumeratorIntegral.lean`). -/
def numeratorDensity (n : ℕ) (hn : n ≤ S.k) : Density S.cubeSystem G n :=
  (S.historyDensity 𝔇 β x n hn).mulIntegrand (S.carriedLoop 𝔇 β x W hW n hn)
    (S.measurable_carriedLoop 𝔇 β x W hW n hn)

/-- The terms of `N_n` are those of `ϱ^h_n` times the carried loop (the definition). -/
@[simp]
theorem integrand_numeratorDensity (n : ℕ) (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) (y : ((S.historyDensity 𝔇 β x n hn).term i).Field) :
    ((S.numeratorDensity 𝔇 β x W hW n hn).term i).integrand y =
      ((S.historyDensity 𝔇 β x n hn).term i).integrand y * S.carriedLoop 𝔇 β x W hW n hn i y :=
  rfl

/-- **`N₀ = W_𝒞 ϱ₀`** ([WL] `eq:numerator-integral`). -/
theorem numeratorDensity_zero (h : 0 ≤ S.k) :
    S.numeratorDensity 𝔇 β x W hW 0 h =
      (Density.initial (S.parameterSystem x).coupling).mulIntegrand
        (fun i y ↦ W (((Density.initial (S.parameterSystem x).coupling).term i).toBlock y))
        (fun _ ↦ hW.comp (ExpansionTerm.measurable_toBlock _)) :=
  rfl

/-- The carried loop is the quotient of the integrands of `N_n` and `ϱ^h_n` on the support. -/
@[simp]
theorem carriedLoop_eq_div (n : ℕ) (hn : n ≤ S.k) (i : (S.historyDensity 𝔇 β x n hn).Index)
    {y : ((S.historyDensity 𝔇 β x n hn).term i).Field}
    (hy : ((S.historyDensity 𝔇 β x n hn).term i).integrand y ≠ 0) :
    S.carriedLoop 𝔇 β x W hW n hn i y =
      ((S.numeratorDensity 𝔇 β x W hW n hn).term i).integrand y /
        ((S.historyDensity 𝔇 β x n hn).term i).integrand y := by
  rw [integrand_numeratorDensity, mul_div_cancel_left₀ _ hy]

/-- **The carried loop of the order `n + 1`** ([WL] `eq:carried-step`; Supplement
`S-prop:ensemble-operation`): on the term `(j, r, ρ)` of `ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n`, the
factor which the operation carries (`Density.rCoreMeanFactorOn`, a mean over the old fields) from
the factor which the step carries from the loop of the order `n` to the term `j` of `T ϱ^h_n`
(`Density.stepOptFactor`, the quotient of the new term of the term with the factor by the new term,
`Density.integrand_mul_stepFactor`). -/
theorem carriedLoop_succ (n : ℕ) (h : n + 1 ≤ S.k)
    (p : (S.historyDensity 𝔇 β x (n + 1) h).Index)
    (y : ((S.historyDensity 𝔇 β x (n + 1) h).term p).Field) :
    S.carriedLoop 𝔇 β x W hW (n + 1) h p y =
      𝔇.nextFactor (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h))
        (S.carriedLoop 𝔇 β x W hW n (Nat.le_of_succ_le h)) h
        (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le h)) (historyCoeff β x n) p y :=
  rfl

/-- **The density on which the operation acts to give `N_{n+1}` is `F_{n+1} T N_n`** ([WL]
`eq:numerator-integral`, `eq:carried-step`; `RunData.fresh_mulIntegrand`): the step of `N_n` made
with the step data `σ` of `ϱ^h_n` (`Density.StepData.mulIntegrand`) and the factor `F_{n+1}` are
`F_{n+1} T ϱ^h_n` with the factor which the step carries, for a bounded carried loop under the
hypotheses with which the step carries a factor (`Density.StepData.FactorHyp`). -/
theorem mulFactor_step_numeratorDensity (n : ℕ) (h : n + 1 ≤ S.k)
    {σ : (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le h)).StepData 𝔇.c h}
    (hσ : 𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h = some σ)
    (hσh : σ.FactorHyp)
    (hWb : ∀ i, ∃ B, ∀ y, ‖S.carriedLoop 𝔇 β x W hW n (Nat.le_of_succ_le h) i y‖ ≤ B) (a : ℝ) :
    ((S.numeratorDensity 𝔇 β x W hW n (Nat.le_of_succ_le h)).step
        (σ.mulIntegrand _ (S.measurable_carriedLoop 𝔇 β x W hW n _))).mulFactor a =
      (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h a).mulIntegrand
        (Density.stepOptFactor (S.carriedLoop 𝔇 β x W hW n (Nat.le_of_succ_le h)) _)
        (Density.measurable_stepOptFactor _ _) :=
  𝔇.fresh_mulIntegrand hσ hσh (S.isPositive_historyDensity 𝔇 β x n _)
    (S.measurable_carriedLoop 𝔇 β x W hW n _) hWb a

/-- **`N_{n+1} = 𝐑 F_{n+1} T N_n`** ([WL] `eq:numerator-integral`, `prop:step-identity`,
`eq:carried-step`; Supplement `S-prop:ensemble-operation`): as complex measures, the numerator of
the order `n + 1` is the image of `F_{n+1} T N_n` (`mulFactor_step_numeratorDensity`) under the
operation, made with the integrals over the old fields of the terms of `F_{n+1} T ϱ^h_n`
(`RunData.nextMul`), if these are terms of a fresh density (`Density.IsIntegratedOutSetting`;
`RunData.complexIntegral_nextMul`; `ϱ^h_n` is positive, `isPositive_historyDensity`). -/
theorem complexIntegral_numeratorDensity_succ (n : ℕ) (h : n + 1 ≤ S.k)
    (hS : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
      (historyCoeff β x n)).IsIntegratedOutSetting (𝔇.op (n + 1))
        (S.historyOldComponents 𝔇 β x n h)
        (𝔇.c.stageNumbers (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le h)).couplings.coupling)
        𝔇.s 𝔇.c)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : GField G (S.cubeSystem.cellNum (n + 1)) → E) :
    (S.numeratorDensity 𝔇 β x W hW (n + 1) h).complexIntegral f =
      (𝔇.nextMul (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
        (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le h)) (historyCoeff β x n)
        (S.carriedLoop 𝔇 β x W hW n (Nat.le_of_succ_le h))).complexIntegral f :=
  (𝔇.complexIntegral_nextMul hS (S.isPositive_historyDensity 𝔇 β x n _) _ f).symm

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
