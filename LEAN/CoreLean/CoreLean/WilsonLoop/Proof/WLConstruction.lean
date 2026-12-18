import CoreLean.WilsonLoop.Core.OneLoopWindow
import CoreLean.WilsonLoop.Core.StepBeta
import CoreLean.WilsonLoop.Core.WLRegime
import CoreLean.WilsonLoop.Proof.ConditionalWord
import CoreLean.WilsonLoop.Proof.RunNumbers
import CoreLean.WilsonLoop.Statement

/-!
# The construction of [WL], characterised by its defining identities — `def:construction`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) defines one RG construction
(`def:construction`): the running couplings `g_k = x_k^{-1/2}` of the target `(K, ḡ)` follow the
flow `x_{k+1} = x_k - β_{k+1} - β^c_{k+1}` with the coefficients of `eq:beta-definition` and end at
`g_K = ḡ` (`thm:coupling-flow`), the stopping index is that of `def:stopping-index`, and the step
factors `κ_j(C, χ)` of `def:step-factor` are those which the conditional words of the run recover
(`eq:recover-step`), whose sums over the steps are the coefficients of `eq:mass-and-corner`.

This file states these defining identities about the data of an `RGConstruction`, as a predicate
`RGConstruction.IsWLConstruction`, so that the main theorem can speak of the RG constructions
which *are* the construction of [WL], and the proofs of its estimates can use exactly these
properties.  The predicate is stated relative to

* the constants `PC` of the construction (the tubes, the cube systems, the thresholds);
* the setting `P` of the coefficients of the first family (`ZeroCouplingSetting`), from which
  `β_{k+1}` is *defined* (`ZeroCouplingSetting.historyStepBeta`, [WL] `eq:beta-definition`);
* the coefficients `β^c` of the second family, which are not yet defined in Lean (they need the
  collected families of Core `thm:collected-step`): an argument, with the properties of
  `ConstructionConstants.IsCollectedCoeff`;
* run data `𝔇` of the tubes on every tube setting (`ParameterConstants.RunFamily`), pinned to `P`,
  to the bounds of the families and to the Core's hypotheses of the steps as far as the run data
  are formalised (`ParameterConstants.RunFamily.IsWLRun`,
  `ParameterConstants.RunFamily.HasTermBounds`).

## Main definitions

* `ParameterConstants.tubeThreshold`: the thresholds `ϑ_j` of a tube at a cutoff.
* `ParameterConstants.flowCoeff`: `β_{k+1}(h) + β^c_{k+1}(h)` of a tube at a cutoff.
* `ConstructionConstants.IsCollectedCoeff`: what the construction says of `β^c`: it reads the
  history up to its step, it is continuous on the histories, and `|β^c_{k+1}| ≤ E ĝ_{k+1}^{κ₀-4}`.
* `ParameterConstants.RunFamily`, `ParameterConstants.RunFamily.chainRun`: run data of the tubes,
  and the run of a tube with given coefficients and history.
* `ParameterConstants.RunFamily.IsSettingRun`, `ParameterConstants.RunFamily.IsWLRun`: the run
  data have the numbers of `thm:minimiser` and the transport rule of the setting `P`, satisfy the
  Core's hypotheses of the steps, and (`IsWLRun`) have the Core's numbers of the operation
  `s = c₉ M^{-10}`, `M₀`, `β = 3/80` (`RunData.HasCoreNumbers`).
* `ParameterConstants.RunFamily.HasTermBounds`: `E^c_j = E^c_0 ĝ_j^{κ₀ - 4}` and `ϱ_j = ĝ_j^{κ₀}`.
* `RGConstruction.invSq`: `x_k = g_k⁻²`.
* `RGConstruction.IsWLConstruction`: **the construction of [WL]**.
* `ZeroCouplingSetting.ExistsWLConstruction`: there is a construction of [WL] at a setting, with a
  given window constant and a given property.

## Main statements

* `RGConstruction.IsWLConstruction.eq_rgConstruction`: the constants and the stopping index are
  those of `Parameters.rgConstruction`.
* `RGConstruction.IsWLConstruction.invSq_eq_flow`,
  `RGConstruction.IsWLConstruction.invSq_zero_mem_flowSolutions`: the running couplings are the
  flow of the coefficients from the bare coupling, which solves the problem of
  [WL] `thm:coupling-flow`.
* `RGConstruction.IsWLConstruction.couplingFlow`: **[WL] `thm:coupling-flow`** for it.
* `RGConstruction.IsWLConstruction.runningCoupling_eq_of_runningCoupling_zero_eq`,
  `RGConstruction.IsWLConstruction.stepFactor_eq_of_runningCoupling_eq`: the uniqueness which the
  source implies: the bare coupling determines the running couplings, and these determine the step
  factors on the loops of the chain.
* `FlowData.isWLConstruction_rgConstructionOfSteps`: a reduction: the RG construction of step
  coefficients of a `FlowData` with the coefficients `β_{k+1} + β^c_{k+1}`, whose runs have the
  exact factorisation of `thm:flat-part`, is a construction of [WL].
* `RGConstruction.IsWLConstruction.isChainLoopAt`: the loops of the ensembles of [WL] `thm:main`
  are loops of the chain, so the step factors are the recovered ones on all of them.
* `RGConstruction.IsWLConstruction.layerCondition`: the construction forces the layer condition
  `L³ (R₂ + 1) M₁ ≤ M` on the setting `P`, so its settings are those of
  `ZeroCouplingSetting.wlRegime`.
* `ParameterConstants.RunFamily.eventually_exists_isSettingRun`: run data with the setting exist
  (stated; its proof is open); `ParameterConstants.RunFamily.eventually_exists_isWLRun`: so do run
  data of the construction, the numbers of the operation being read by no other condition
  (`RunFamily.IsSettingRun.exists_isWLRun`).
* `exists_isWLConstruction_of_window`, `exists_isWLConstruction`: the construction of [WL] exists
  at the settings of `ZeroCouplingSetting.wlRegime`, for every constant of the one-loop window, and
  with the constant of the window of the setting (the first is open; the second follows from it and
  `exists_abs_sum_zeroCouplingCoeff_sub_le`).

## Implementation notes

* **Characterised, not defined.**  The predicate states the identities by which [WL] defines the
  data of the `RGConstruction`: the constants, the stopping index, the flow of the couplings with
  the coefficients `β_{k+1} + β^c_{k+1}`, and the step factors recovered from the run.  The step
  coefficients `μ`, `ζ` are pinned through the step factors they give on the loops of the chain
  (`RGConstruction.HasRunRecoveredStepFactorsAt`): the recovery fixes `κ_j(C, χ)` and leaves the
  gauge freedom `a_{±μ} ↦ a_{±μ} ± 2πik/p`, `ζ_{v,w} ↦ ζ_{v,w} + φ(w) - φ(v)` of the coefficients,
  which the normalisation does not see.  The bare coupling is one of the solutions of
  `thm:coupling-flow` ([WL] asserts a solution, not its uniqueness).
* **What is weaker than [WL], each a debt.**
  * `β^c` is pinned only by `ConstructionConstants.IsCollectedCoeff`: causality, continuity on the
    histories and the bound `E ĝ^{κ₀-4}`, with `E` existential after the constants (so after `γ`)
    and not tied to `E^c_0`, whereas [WL] `app:constants` fixes `E = C₉ C_δ E^c_0` before `γ`: only
    the profile `ĝ^{κ₀-4}` is pinned.  These are satisfied by `β^c ≡ 0`, so the predicate does
    not determine the second family; `β^c` is to be defined from the collected families of Core
    `thm:collected-step` (ledger #113), and the field is then to become an identity.
  * The run data are pinned by `TubeSetting.IsRunData`, by `RunFamily.IsWLRun` (the numbers of
    `thm:minimiser`, the log radius and the transport rule of `P`, the Core's hypotheses of the
    steps, `RunData.IsStepNumbers`, and the numbers `s`, `M₀`, `β` of the operation,
    `RunData.HasCoreNumbers`) and by `RunFamily.HasTermBounds` (`E^c_j`, `ϱ_j`); the other
    numbers listed in the module docstring of `Proof/HistoryDensity.lean` (the range `r_m` of the
    mean, the width and `a_⋆` of the operation, the value of `K_m`, the other constants of the
    families) are free.  The separation `R` of `P` is not tied to the cube
    systems.
* **The block size.**  The setting `P` of the first family and the constants `PC` have one block
  size `M = L^m` in [WL]; the predicate pins `P.e = m` (`IsWLConstruction.e_eq`).  With the
  numbers of `thm:minimiser` shared with the run data, this forces the layer condition
  `L³ (R₂ + 1) M₁ ≤ M` on `P` (`IsWLConstruction.layerCondition`, Core `eq:layer-condition`,
  `eq:block-size`): the constructions of [WL] exist at the settings of
  `ZeroCouplingSetting.wlRegime`, where `M` is chosen after the numbers of `thm:minimiser`
  ([WL] Appendix A, Stage 3), not at all those of `ZeroCouplingSetting.regime`.
* **The window.**  The constant `C_W` of the constants is that of the one-loop window of the
  coefficients at zero coupling of `P` (`IsWLConstruction.oneLoopWindow`, [WL]
  `thm:one-loop-window`), so that a statement about the constructions of [WL] does not take the
  window as a hypothesis.

## References

* [WL] `def:construction`, `def:tube-parameters`, `def:stopping-index`, `thm:coupling-flow`,
  `sec:flow-coefficients`, `eq:beta-definition`, `prop:coefficients`, `def:step-factor`,
  `eq:step-factor`, `eq:recover-step`, `def:normalisation`, `eq:mass-and-corner`,
  `eq:tube-class-constants`.
* Core `thm:collected-step`, `prop:polarisation`, `thm:minimiser`, `thm:inductive`,
  `def:other-terms`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- The coefficients `β_{k+1}` of the first family of a history read the history up to `k`
(`ZeroCouplingSetting.historyStepBeta_congr`). -/
theorem ZeroCouplingSetting.isCausalCoeff_historyStepBeta [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] {L : ℕ} (P : ZeroCouplingSetting G L) (ϑ : ℕ → ℝ) :
    IsCausalCoeff (P.historyStepBeta ϑ) :=
  fun _ _ _ h ↦ ZeroCouplingSetting.historyStepBeta_congr h

/-! ### The coefficients of the flow of a tube -/

/-- **What the construction says of the coefficients `β^c` of the second family** ([WL]
`eq:beta-definition`, `prop:coefficients` and its proof; Core `thm:collected-step`(i),
`prop:polarisation`), for the constants `E = C₉ C_δ E^c_0` and `κ₀`, with `βc K ḡ k h` the
coefficient `β^c_{k+1}(h)` of the history `h` of the tube of the target `(K, ḡ)`:

* it reads the history `(x₀, …, x_k)` only ("a function of the history");
* it is continuous on the histories `H_k` (the proof of `prop:coefficients`(ii), by Core
  `prop:coupling-continuity`);
* `|β^c_{k+1}(h)| ≤ E ĝ_{k+1}^{κ₀ - 4}` on `H_k` (the proof of `prop:coefficients`(i):
  `|β(𝐄^{(k+1)}_c)| ≤ C₉ C_δ E^c_{k+1}` with `E^c_{k+1} = E^c_0 ĝ_{k+1}^{κ₀ - 4}`).

[WL] defines `β^c_{k+1}` as the limit of the moments of the second family (`eq:beta-definition`),
which needs the collected families of Core `thm:collected-step` and is not yet formalised; these
are the properties of it which the construction uses. -/
structure ConstructionConstants.IsCollectedCoeff {L : ℕ} (C : ConstructionConstants L) (E κ₀ : ℝ)
    (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ) : Prop where
  /-- `β^c_{k+1}` reads the history `(x₀, …, x_k)` only. -/
  isCausal : ∀ (K : ℕ) (gbar : ℝ), IsCausalCoeff (βc K gbar)
  /-- `β^c_{k+1}` is continuous on the histories `H_k` of the tube of the target. -/
  continuousOn : ∀ (K : ℕ) (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ C.γ₀) (k : ℕ), k < K →
    ContinuousOn (βc K gbar k) ((ConstructionConstants.tube hg hle).histories K k)
  /-- `|β^c_{k+1}(h)| ≤ E ĝ_{k+1}^{κ₀ - 4}` on the histories `H_k` of the tube of the target. -/
  abs_le : ∀ (K : ℕ) (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ C.γ₀) (k : ℕ), k < K →
    ∀ x ∈ (ConstructionConstants.tube hg hle).histories K k,
      |βc K gbar k x| ≤ E * (ConstructionConstants.tube hg hle).ref (K - (k + 1)) ^ (κ₀ - 4)

namespace ParameterConstants

variable {L : ℕ} (PC : ParameterConstants L)

/-- **The thresholds `ϑ_j = (A₁/A₀) ε_j` of a tube at the cutoff `K`** ([WL]
`def:tube-parameters`(ii)), `ε_j = A₀ ĝ_j (log ĝ_j⁻²)^{p₀}` at the reference coupling
`ĝ_j = ĝ(K - j)` of the scale `j`: the thresholds of the fluctuation fields of the construction,
at which the coefficients `β_{j+1}` of the first family are defined
(`ZeroCouplingSetting.stepCutoff`) and which the run data carry (`TubeSetting.IsRunData.ϑ_eq`). -/
def tubeThreshold (tube : Tube PC.toTubeClass) (K j : ℕ) : ℝ :=
  PC.A₁ / PC.A₀ * couplingThreshold PC.A₀ PC.p₀ (tube.ref (K - j))

theorem tubeThreshold_pos (tube : Tube PC.toTubeClass) (K j : ℕ) :
    0 < PC.tubeThreshold tube K j :=
  mul_pos (div_pos PC.A₁_pos PC.A₀_pos)
    (couplingThreshold_pos PC.A₀_pos (tube.ref_pos _) ((tube.ref_le_gamma _).trans_lt PC.γ_lt_one))

variable {PC}

/-- The thresholds of the system of parameters of a tube setting are those of its tube. -/
theorem TubeSetting.parameterSystem_ϑ_eq_tubeThreshold (S : PC.TubeSetting) (x : ℕ → ℝ) (j : ℕ) :
    (S.parameterSystem x).ϑ j = PC.tubeThreshold S.tube S.K j :=
  rfl

/-- The thresholds of run data of a tube setting are those of its tube. -/
theorem TubeSetting.IsRunData.ϑ_eq_tubeThreshold {G : GaugeGroup N} [CompactSpace G.carrier]
    [NeZero N] {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G} (h : S.IsRunData 𝔇) (j : ℕ) :
    𝔇.c.ϑ j = ENNReal.ofReal (PC.tubeThreshold S.tube S.K j) :=
  h.ϑ_eq j

variable (PC) {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]

/-- **The coefficient `β_{k+1}(h) + β^c_{k+1}(h)` of the flow of a tube at the cutoff `K`** ([WL]
`def:construction`, `eq:beta-definition`): the coefficient of the first family of the history,
defined from the setting `P` at the thresholds of the tube
(`ZeroCouplingSetting.historyStepBeta`), plus the coefficient `βc K ḡ k h` of the second family. -/
def flowCoeff (P : ZeroCouplingSetting G L) (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ)
    (tube : Tube PC.toTubeClass) (K k : ℕ) (x : ℕ → ℝ) : ℝ :=
  P.historyStepBeta (PC.tubeThreshold tube K) k x + βc K tube.gbar k x

variable {PC} in
/-- The coefficient of the flow reads the history up to its step, if that of the second family
does. -/
theorem isCausalCoeff_flowCoeff {P : ZeroCouplingSetting G L} {βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ}
    (hβc : ∀ K gbar, IsCausalCoeff (βc K gbar)) (tube : Tube PC.toTubeClass) (K : ℕ) :
    IsCausalCoeff (PC.flowCoeff P βc tube K) :=
  (P.isCausalCoeff_historyStepBeta _).add (hβc K tube.gbar)

variable (G)

/-- **Every constants of the construction have a tube setting**: the tube of the target `(0, γ₀)`
at the cutoff `0`, of order `0`, on a torus which the grid of the scale `0` fits. -/
theorem nonempty_tubeSetting : Nonempty PC.TubeSetting := by
  let T := ConstructionConstants.tube (C := PC.toConstructionConstants) PC.γ₀_pos le_rfl
  exact ⟨{ tube := T
           K := 0
           k := 0
           mT := PC.m + (PC.stoppingDataOf T).cubeExp T.gbar 0 + 1
           le_cutoff := le_rfl
           one_le_mT := by omega
           fits := by
             intro j hj
             obtain rfl : j = 0 := Nat.le_zero.1 hj
             simp }⟩

/-! ### Run data of the tubes -/

/-- **Run data of the tubes on every tube setting** (`TubeSetting.IsRunData`): one choice, for the
whole construction, of the numbers of the run which [WL] fixes and the run data do not yet pin
(see the module docstring of `Proof/HistoryDensity.lean`). -/
structure RunFamily where
  /-- The run data on the torus of a tube setting. -/
  runData : (S : PC.TubeSetting) → RunData S.cubeSystem G
  /-- They are run data of the tube ([WL] `def:tube-parameters`, `def:depth`). -/
  isRunData : ∀ S : PC.TubeSetting, S.IsRunData (runData S)

variable {PC G}

/-- **Run data of the tubes exist** if every tube setting has run data of its tube
(`TubeSetting.exists_isRunData`). -/
theorem RunFamily.nonempty (h : ∀ S : PC.TubeSetting, ∃ 𝔇, S.IsRunData (G := G) 𝔇) :
    Nonempty (PC.RunFamily G) :=
  ⟨⟨fun S ↦ (h S).choose, fun S ↦ (h S).choose_spec⟩⟩

/-- **The run of a tube at the cutoff `K`** with the coefficients `β` and the history `x`, on the
run data `𝔇` (`ChainRun`). -/
def RunFamily.chainRun (𝔇 : PC.RunFamily G) (tube : Tube PC.toTubeClass) (K : ℕ)
    (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : PC.ChainRun G tube K where
  β := β
  x := x
  runData S := 𝔇.runData S.1
  isRunData S := 𝔇.isRunData S.1

variable (𝔇 : PC.RunFamily G) (tube : Tube PC.toTubeClass) (K : ℕ) (β : ℕ → (ℕ → ℝ) → ℝ)
  (x : ℕ → ℝ)

@[simp] theorem RunFamily.chainRun_β : (𝔇.chainRun tube K β x).β = β := rfl

@[simp] theorem RunFamily.chainRun_x : (𝔇.chainRun tube K β x).x = x := rfl

@[simp]
theorem RunFamily.chainRun_runData (S : {S : PC.TubeSetting // S.tube = tube ∧ S.K = K}) :
    (𝔇.chainRun tube K β x).runData S = 𝔇.runData S.1 :=
  rfl

variable {𝔇}

/-- **Run data with the numbers of the setting `P` whose steps satisfy the Core's hypotheses**
([WL] `def:construction`: one construction, whose densities and coefficients are formed with the
same numbers; Core `thm:minimiser`, `thm:inductive`): on every tube setting,

* the log radius `r_G` and the numbers `M₁`, `R₂`, `a^v_0`, `a^v_1`, `B₃` of `thm:minimiser` of the
  constants of the densities are those of `P`, with which `β_{k+1}` is formed;
* the deviation tests use the mean transports, the transport rule of `P` (Core
  `eq:deviation-test`, ledger #117);
* at every history of the tube and every order `n < k`, the numbers of the run satisfy the Core's
  hypotheses of the step (`RunData.IsStepNumbers`), which [WL] asserts for the constants of the
  construction and `γ` small (`prop:construction-admissible`, `thm:densities`).

These are the conditions of `RunFamily.IsWLRun` which do not read the numbers of the operation. -/
structure RunFamily.IsSettingRun (𝔇 : PC.RunFamily G) (P : ZeroCouplingSetting G L) : Prop where
  /-- The log radius and the numbers of `thm:minimiser` are those of `P`. -/
  minimiser_eq : ∀ S : PC.TubeSetting,
    (⟨(𝔇.runData S).c.r, (𝔇.runData S).c.minimiser⟩ : Σ r, MinimiserConstants G r L) =
      ⟨P.r, P.K⟩
  /-- The deviation tests use the mean transports.  This is also a field of `RunData.IsStepNumbers`,
  but that is asserted only at the orders `n < k` of the histories of the tube; on a tube setting
  with `k = 0` or without a history it would leave the transport rule free. -/
  usesMeanTransports : ∀ S : PC.TubeSetting, (𝔇.runData S).c.historyTests.UsesMeanTransports
  /-- The numbers of every step of the run of every history satisfy the Core's hypotheses. -/
  isStepNumbers : ∀ (S : PC.TubeSetting) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x →
    ∀ n < S.k, (𝔇.runData S).IsStepNumbers (S.parameterSystem x).coupling n

/-- **Run data of the construction of [WL] with the setting `P`** ([WL] `def:construction`,
`app:constants`; Core `thm:minimiser`, `thm:inductive`, `prop:free-data`, `prop:box-general`,
`def:cascade`): the run data have the numbers of `P` and satisfy the Core's hypotheses of the steps
(`RunFamily.IsSettingRun`), and on every tube setting they have the Core's numbers of the operation
(`RunData.HasCoreNumbers`): the smallness `s = c₉ M^{-10}` of the box measures,
`M₀ = max {4 C₁₄ M⁷, 4.4 · 10⁸ √𝗇 B₈ M⁹}` and the constant `β = 3/80` of the cascade, for numbers
`c₉`, `B₈`, `c₁₀`, `C₁₄` of the box at the numbers of `thm:minimiser` of `P`.  The numbers of the
operation are not read by the other conditions, so any run data with the setting can be given them
(`RunFamily.IsSettingRun.withCoreNumbers`). -/
structure RunFamily.IsWLRun (𝔇 : PC.RunFamily G) (P : ZeroCouplingSetting G L) : Prop
    extends 𝔇.IsSettingRun P where
  /-- The Core's numbers of the operation. -/
  hasCoreNumbers : ∀ S : PC.TubeSetting, (𝔇.runData S).HasCoreNumbers

namespace RunFamily.IsWLRun

variable {P : ZeroCouplingSetting G L} (h : 𝔇.IsWLRun P) (S : PC.TubeSetting)
include h

/-- The log radius of the run data is that of the setting. -/
theorem r_eq : (𝔇.runData S).c.r = P.r :=
  congrArg Sigma.fst (h.minimiser_eq S)

/-- The exponent of `M₁` of the run data is that of the setting. -/
theorem minimiser_eM₁_eq : (𝔇.runData S).c.minimiser.eM₁ = P.K.eM₁ :=
  congrArg (fun s : Σ r, MinimiserConstants G r L ↦ s.2.eM₁) (h.minimiser_eq S)

/-- `M₁` of the run data is that of the setting. -/
theorem minimiser_M₁_eq : (𝔇.runData S).c.minimiser.M₁ = P.K.M₁ :=
  congrArg (fun s : Σ r, MinimiserConstants G r L ↦ s.2.M₁) (h.minimiser_eq S)

/-- `R₂` of the run data is that of the setting. -/
theorem minimiser_R₂_eq : (𝔇.runData S).c.minimiser.R₂ = P.K.R₂ :=
  congrArg (fun s : Σ r, MinimiserConstants G r L ↦ s.2.R₂) (h.minimiser_eq S)

/-- `a^v_0` of the run data is that of the setting. -/
theorem minimiser_a₀v_eq : (𝔇.runData S).c.minimiser.a₀v = P.K.a₀v :=
  congrArg (fun s : Σ r, MinimiserConstants G r L ↦ s.2.a₀v) (h.minimiser_eq S)

/-- `a^v_1` of the run data is that of the setting. -/
theorem minimiser_a₁v_eq : (𝔇.runData S).c.minimiser.a₁v = P.K.a₁v :=
  congrArg (fun s : Σ r, MinimiserConstants G r L ↦ s.2.a₁v) (h.minimiser_eq S)

/-- `B₃` of the run data is that of the setting. -/
theorem minimiser_B₃_eq : (𝔇.runData S).c.minimiser.B₃ = P.K.B₃ :=
  congrArg (fun s : Σ r, MinimiserConstants G r L ↦ s.2.B₃) (h.minimiser_eq S)

include S in
/-- **The setting has the layer condition** if the block size of the constants is that of the
setting: the constants of the densities of the run data have a block size `M_c` with
`M_c ≥ L (R₂ + 1) M₁` and `L² M_c ≤ M` (`DensityConstants.L_mul_R₂_add_one_mul_M₁_le`,
`DensityConstants.eMc_add_two_le`), and their numbers of `thm:minimiser` are those of the
setting. -/
theorem layerCondition (he : P.e = PC.m) : P.LayerCondition := by
  have h1 := (𝔇.runData S).c.L_mul_R₂_add_one_mul_M₁_le
  have h2 := (𝔇.runData S).c.eMc_add_two_le
  simp only [TubeSetting.cubeSystem_L, TubeSetting.cubeSystem_eM] at h1 h2
  rw [h.minimiser_R₂_eq S] at h1
  have h1' : L * (P.K.R₂ + 1) * P.K.M₁ ≤ L ^ (𝔇.runData S).c.eMc := by
    rw [MinimiserConstants.M₁_def, ← h.minimiser_eM₁_eq S]
    exact h1
  unfold ZeroCouplingSetting.LayerCondition
  rw [he]
  calc L ^ 3 * (P.K.R₂ + 1) * P.K.M₁ = L ^ 2 * (L * (P.K.R₂ + 1) * P.K.M₁) := by ring
    _ ≤ L ^ 2 * L ^ (𝔇.runData S).c.eMc := Nat.mul_le_mul_left _ h1'
    _ = L ^ ((𝔇.runData S).c.eMc + 2) := by rw [pow_add, mul_comm]
    _ ≤ L ^ PC.m := Nat.pow_le_pow_right (by have := PC.three_le_L; omega) h2

end RunFamily.IsWLRun

/-- **The run data of a family with the Core's numbers of the operation** (`RunData.withCoreNumbers`
on every tube setting), for numbers `b S` of the box of every tube setting. -/
def RunFamily.withCoreNumbers (𝔇 : PC.RunFamily G) (b : ∀ S, (𝔇.runData S).BoxConstants) :
    PC.RunFamily G where
  runData S := (𝔇.runData S).withCoreNumbers (b S)
  isRunData S := (𝔇.isRunData S).withCoreNumbers (b S)

@[simp]
theorem RunFamily.withCoreNumbers_runData (b : ∀ S, (𝔇.runData S).BoxConstants)
    (S : PC.TubeSetting) :
    (𝔇.withCoreNumbers b).runData S = (𝔇.runData S).withCoreNumbers (b S) :=
  rfl

namespace RunFamily.IsSettingRun

variable {P : ZeroCouplingSetting G L} (h : 𝔇.IsSettingRun P)
include h

/-- The numbers of `thm:minimiser` of the run data have its conclusion, as those of the setting
do (`ZeroCouplingSetting.isMinimalOrbit`). -/
theorem isMinimalOrbit (S : PC.TubeSetting) :
    (𝔇.runData S).c.minimiser.IsMinimalOrbit (𝔇.runData S).c.hr (𝔇.runData S).c.hG := by
  have key : ∀ (r : ℝ) (hr : G.IsLogRadius r) (K : MinimiserConstants G r L),
      (⟨r, K⟩ : Σ r, MinimiserConstants G r L) = ⟨P.r, P.K⟩ →
        K.IsMinimalOrbit hr (𝔇.runData S).c.hG := by
    rintro r hr K e
    cases e
    exact P.isMinimalOrbit
  exact key _ _ _ (h.minimiser_eq S)

/-- **Run data with the setting and the Core's numbers of the operation are run data of the
construction**: the conditions of `IsSettingRun` do not read the numbers of the operation
(`RunData.isStepNumbers_withCoreNumbers_iff`). -/
theorem withCoreNumbers (b : ∀ S, (𝔇.runData S).BoxConstants) :
    (𝔇.withCoreNumbers b).IsWLRun P where
  minimiser_eq := h.minimiser_eq
  usesMeanTransports := h.usesMeanTransports
  isStepNumbers S x hx n hn :=
    ((𝔇.runData S).isStepNumbers_withCoreNumbers_iff (b S)).2 (h.isStepNumbers S x hx n hn)
  hasCoreNumbers S := (𝔇.runData S).hasCoreNumbers_withCoreNumbers (b S)

/-- **Run data of the construction exist wherever run data with the setting do**, with the same
constants of the densities: the numbers of the box exist for the numbers of `thm:minimiser` of the
setting (`RunData.nonempty_boxConstants`). -/
theorem exists_isWLRun [ConnectedSpace G.carrier] :
    ∃ 𝔇' : PC.RunFamily G, 𝔇'.IsWLRun P ∧ ∀ S, (𝔇'.runData S).c = (𝔇.runData S).c :=
  ⟨_, h.withCoreNumbers fun S ↦ ((𝔇.runData S).nonempty_boxConstants (h.isMinimalOrbit S)).some,
    fun _ ↦ rfl⟩

end RunFamily.IsSettingRun

/-- **The bounds of the families of the run data** ([WL] `eq:regular-part`, `eq:r-bound`; Core
`thm:collected-step`, `def:other-terms`(i)): on every tube setting, the bound of the terms of the
second family of the scale `j` is `E^c_j = E^c_0 ĝ_j^{κ₀ - 4}`, and the bound of the `𝐑`-terms is
`ϱ_j = ĝ_j^{κ₀}`, at the reference coupling `ĝ_j` of the scale. -/
structure RunFamily.HasTermBounds (𝔇 : PC.RunFamily G) (κ₀ Ec₀ : ℝ) : Prop where
  /-- `E^c_j = E^c_0 ĝ_j^{κ₀ - 4}`. -/
  Ec_eq : ∀ (S : PC.TubeSetting) (j : ℕ), (𝔇.runData S).c.Ec j = Ec₀ * S.ref j ^ (κ₀ - 4)
  /-- `ϱ_j = ĝ_j^{κ₀}`. -/
  ϱ_eq : ∀ (S : PC.TubeSetting) (j : ℕ), (𝔇.runData S).c.ϱ j = S.ref j ^ κ₀

end ParameterConstants

/-! ### The construction of [WL] -/

namespace RGConstruction

variable {G : GaugeGroup N} {L : ℕ} (rg : RGConstruction G L)

/-- **The inverse squares `x_k = g_k⁻²`** of the running couplings of the run at the cutoff `K`
for the coupling `ḡ` ([WL] `def:construction`). -/
def invSq (K : ℕ) (gbar : ℝ) (k : ℕ) : ℝ := rg.runningCoupling K gbar k ^ (-2 : ℤ)

open ConstructionConstants

variable [NeZero N] [CompactSpace G.carrier] [NeZero L]

/-- **The RG construction of [WL]** (`def:construction`), for the constants `PC` of the
construction, the setting `P` of the coefficients of the first family, the coefficients `βc` of the
second family and the run data `𝔇` of the tubes: for every target `(K, ḡ)` with `ḡ ∈ (0, γ₀]`,
with the tube of the target (`ConstructionConstants.tube`),

* **the constants and the stopping index** are those of the construction: `rg` is
  `Parameters.rgConstruction` of the constants (`eq_rgConstruction`): the window constants
  `b = A - δ'`, `b' = A + δ'`, `C_W`, the bound `γ₀`, the level threshold of `eq:level-threshold`,
  and the stopping index of `def:stopping-index`;
* **`A = 2 c ln L`** with the one-loop coefficient `c` of `G` ([WL] `eq:tube-class-constants`,
  `b_* = c ln L`, `b^* = 3 c ln L`; `thm:coupling-flow`);
* **one block size**: the block size `M = L^e` of the setting of the first family is that of the
  construction, `M = L^m`;
* **the window** (`thm:one-loop-window`): `C_W` is a constant of the one-loop window of the
  coefficients `b_{j+1}` at zero coupling of `P`, `|∑_{j=m+1}^{n} b_j - A (n - m)| ≤ C_W`;
* **the second family** (`eq:beta-definition`, `prop:coefficients`, Core `thm:collected-step`):
  for some `κ₀ ≥ 13` ([WL] Appendix A, the constants, Stage 4), `E` and `E^c_0`, `β^c` has the
  properties of `IsCollectedCoeff` with `E`, `κ₀`, and the run data have the bounds
  `E^c_j = E^c_0 ĝ_j^{κ₀ - 4}`, `ϱ_j = ĝ_j^{κ₀}` (`RunFamily.HasTermBounds`).  The constant `E` of
  `IsCollectedCoeff` is `C₉ C_δ E^c_0` in [WL]; `C₉ C_δ` is not formalised, so `E` and `E^c_0` are
  not tied;
* **the run data** are those of the construction with the setting `P` (`RunFamily.IsWLRun`);
* **the couplings** (`def:construction`, `thm:coupling-flow`): the running couplings
  `g_0, …, g_K` are positive, `g_K = ḡ`, the inverse squares `x_k = g_k⁻²` form a history of the
  tube ("the couplings are defined up to the step `k ≤ K` as long as `(x₀, …, x_k)` is a history"),
  and `x_{k+1} = x_k - β_{k+1}(x) - β^c_{k+1}(x)` for `k < K`, with `β_{k+1}` defined from `P` at
  the thresholds of the tube (`ParameterConstants.flowCoeff`, [WL] `eq:beta-definition`);
* **the step factors** (`def:step-factor`, `eq:recover-step`): for every loop `C` of the tori of
  the chain whose chord–arc constant is at most a `Λ_* ≥ 2` with `L ≥ L₀(Λ_*)`, every
  representation `π` and every level `q ≥ q_♯(c_π, ḡ)`, the factor of every step
  `j + 1 ≤ K - j_q` is the factor recovered from the ratios of the conditional words of the run of
  the target, on the run data `𝔇`, with these coefficients and couplings
  (`RGConstruction.HasRunRecoveredStepFactorsAt`).  Their logarithms summed over the steps are the
  coefficients of `eq:mass-and-corner` (`RGConstruction.normalisation_eq_kappa`).

**The range of the recovery.**  [WL] defines the step factors for the loops and the
representations of the ensembles of `thm:main` (`def:step-factor`: `1 ≤ j ≤ K'`), and derives
`eq:recover-step` from `thm:flat-part` and `prop:r-flat-part`, which hold for `L ≥ L₀(Λ_*)`, for
admissible loops and for `γ_q` small depending on `c_𝒞`, the condition `q ≥ q_♯(c_𝒞, ḡ)` of
`thm:main`.  The predicate pins the step factors on exactly that range, without condition there.
`BoundAndLimit` and `Nonvanishing` speak of the same range: an ensemble with `q ≥ q_♯(c_𝒞, ḡ)` has
`q ≥ q_♯(c_π, ḡ)` for each of its representations, `q_♯` being nondecreasing in `c`.  Outside it the
step coefficients of the source are not defined, and requiring the recovery there could make the
predicate unsatisfiable (the words need not factorise).  Since `blockingThreshold` is monotone on
`[0, ∞)` and `Loop.ChordArcLE` is monotone in the constant (`Loop.ChordArcLE.mono`), the
quantification over `Λ_* ≥ 2` with `L₀(Λ_*) ≤ L` amounts to one bound on the chord–arc constant of
the loop, determined by `L`.

What is left free: the bare coupling among the solutions of `thm:coupling-flow` ([WL] asserts a
solution, not its uniqueness; `invSq_zero_mem_flowSolutions`); the coefficients `μ`, `ζ` up to the
gauge freedom which the step factors do not see (`Proof/RecoveredStepFactor.lean`); the values of
the data outside the targets, the steps `k ≤ K`, the characters and the loops of the chain, which
nothing reads.  What is weaker than [WL], each a debt: `β^c` is pinned only by `IsCollectedCoeff`,
which `β^c ≡ 0` satisfies, and the run data only as far as `IsRunData`, `IsWLRun` and
`HasTermBounds` go (see the module docstring). -/
structure IsWLConstruction (PC : ParameterConstants L) (P : ZeroCouplingSetting G L)
    (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ) (𝔇 : PC.RunFamily G) : Prop where
  /-- The constants of Theorem 1.5 are those of the construction. -/
  constants_eq : rg.constants = PC.toParameters.constants
  /-- The stopping index is that of [WL] `def:stopping-index`. -/
  stoppingIndex_eq : rg.stoppingIndex = PC.stoppingData.stoppingIndex
  /-- `A = 2 c ln L` ([WL] `eq:tube-class-constants`). -/
  A_eq : PC.A = 2 * G.oneLoopCoefficient * Real.log L
  /-- The first family is formed with the block size of the construction. -/
  e_eq : P.e = PC.m
  /-- `|∑_{j=m+1}^{n} b_j - A (n - m)| ≤ C_W` for the coefficients at zero coupling of `P`
  ([WL] `thm:one-loop-window`). -/
  oneLoopWindow : ∀ m n : ℕ, m < n →
    |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j - PC.A * ((n : ℝ) - m)| ≤ PC.CW
  /-- `β^c` has the properties of the second family for some `κ₀ ≥ 13`, with the bounds of the
  families of the run data ([WL] `eq:beta-definition`, `prop:coefficients`, Appendix A). -/
  isCollectedCoeff : ∃ E κ₀ Ec₀ : ℝ, 13 ≤ κ₀ ∧ PC.IsCollectedCoeff E κ₀ βc ∧
    𝔇.HasTermBounds κ₀ Ec₀
  /-- The run data are those of the construction with the setting `P`. -/
  isWLRun : 𝔇.IsWLRun P
  /-- The running couplings `g_0, …, g_K` are positive. -/
  runningCoupling_pos : ∀ gbar : ℝ, 0 < gbar → gbar ≤ PC.γ₀ → ∀ K k : ℕ, k ≤ K →
    0 < rg.runningCoupling K gbar k
  /-- `g_K = ḡ` ([WL] `thm:coupling-flow`). -/
  runningCoupling_self : ∀ gbar : ℝ, 0 < gbar → gbar ≤ PC.γ₀ → ∀ K : ℕ,
    rg.runningCoupling K gbar K = gbar
  /-- `(x₀, …, x_K)` is a history of the tube of the target ([WL] `def:construction`). -/
  isHistory : ∀ (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ PC.γ₀) (K : ℕ),
    (tube hg hle).IsHistory K K (rg.invSq K gbar)
  /-- `x_{k+1} = x_k - β_{k+1}(x) - β^c_{k+1}(x)` ([WL] `def:construction`,
  `eq:beta-definition`). -/
  invSq_succ : ∀ (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ PC.γ₀) (K k : ℕ), k < K →
    rg.invSq K gbar (k + 1) =
      rg.invSq K gbar k - PC.flowCoeff P βc (tube hg hle) K k (rg.invSq K gbar)
  /-- The step factors are those recovered from the words of the run of the target, for the
  admissible loops and the levels `q ≥ q_♯(c_π, ḡ)` ([WL] `def:step-factor`,
  `eq:recover-step`). -/
  hasRunRecoveredStepFactorsAt : ∀ (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ PC.γ₀)
    (Λstar : ℝ), 2 ≤ Λstar → blockingThreshold Λstar ≤ L →
    ∀ (K q n : ℕ) [NeZero n] (C : Loop n) (π : Irrep G), C.ChordArcLE Λstar →
      rg.constants.qsharp π.repConst gbar ≤ q →
      rg.HasRunRecoveredStepFactorsAt
        (𝔇.chainRun (tube hg hle) K (PC.flowCoeff P βc (tube hg hle) K) (rg.invSq K gbar)) q C π

namespace IsWLConstruction

variable {rg} {PC : ParameterConstants L} {P : ZeroCouplingSetting G L}
  {βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ} {𝔇 : PC.RunFamily G} (h : rg.IsWLConstruction PC P βc 𝔇)
include h

/-- **The construction of [WL] is `Parameters.rgConstruction` of its constants**, with its own
running couplings and step coefficients: its constants, level threshold and stopping index are
those of [WL]. -/
theorem eq_rgConstruction :
    rg = PC.toParameters.rgConstruction G rg.runningCoupling rg.stepMass rg.stepCorner := by
  obtain ⟨c, g, j, hj, μ, ζ⟩ := rg
  obtain rfl : c = _ := h.constants_eq
  obtain rfl : j = _ := h.stoppingIndex_eq
  rfl

/-- The bound `γ₀` of the couplings is that of the constants. -/
theorem γ₀_eq : rg.constants.γ₀ = PC.γ₀ := by
  rw [h.constants_eq]
  rfl

/-- `β^c_{k+1}` reads the history up to its step. -/
theorem isCausalCoeff_βc (K : ℕ) (gbar : ℝ) : IsCausalCoeff (βc K gbar) :=
  let ⟨_, _, _, _, hβc, _⟩ := h.isCollectedCoeff
  hβc.isCausal K gbar

/-- **The setting of the first family has the layer condition** `L³ (R₂ + 1) M₁ ≤ M`
(`ParameterConstants.RunFamily.IsWLRun.layerCondition`): the construction of [WL] forces it, so
its settings are those of `ZeroCouplingSetting.wlRegime`
(`ZeroCouplingSetting.eventually_layerCondition`) rather than of `ZeroCouplingSetting.regime`. -/
theorem layerCondition : P.LayerCondition :=
  let ⟨S⟩ := PC.nonempty_tubeSetting
  h.isWLRun.layerCondition S h.e_eq

variable {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ PC.γ₀)
include hg hle

/-- `g_k = x_k^{-1/2}` for `k ≤ K`. -/
theorem runningCoupling_eq {K k : ℕ} (hk : k ≤ K) :
    rg.runningCoupling K gbar k = (√(rg.invSq K gbar k))⁻¹ :=
  (inv_sqrt_zpow_neg_two_self (h.runningCoupling_pos gbar hg hle K k hk).le).symm

/-- `x_K = ḡ⁻²`. -/
theorem invSq_self (K : ℕ) : rg.invSq K gbar K = gbar ^ (-2 : ℤ) := by
  rw [invSq, h.runningCoupling_self gbar hg hle K]

/-- **The running couplings are the flow of the coefficients from the bare coupling** ([WL]
`def:construction`): `x_k` is the flow of `β_{k+1} + β^c_{k+1}` from `x₀ = g₀⁻²`, for `k ≤ K`. -/
theorem invSq_eq_flow (K : ℕ) :
    ∀ k ≤ K, rg.invSq K gbar k =
      flow (PC.flowCoeff P βc (tube hg hle) K) (rg.invSq K gbar 0) k :=
  (ParameterConstants.isCausalCoeff_flowCoeff h.isCausalCoeff_βc _ K).eq_flow
    (h.invSq_succ gbar hg hle K)

/-- **The bare coupling solves the problem of [WL] `thm:coupling-flow`**: the flow of the
coefficients from `x₀ = g₀⁻²` is a history of the tube of the target and ends at `ḡ⁻²`
(`Tube.flowSolutions`). -/
theorem invSq_zero_mem_flowSolutions (K : ℕ) :
    rg.invSq K gbar 0 ∈ (tube hg hle).flowSolutions K (PC.flowCoeff P βc (tube hg hle) K) := by
  have hflow := h.invSq_eq_flow hg hle K
  refine ⟨(h.isHistory gbar hg hle K).congr fun j hj ↦ hflow j hj, ?_⟩
  rw [← hflow K le_rfl, h.invSq_self hg hle]
  rfl

/-- **The bare coupling determines the running couplings**: two constructions of [WL] with the
same data and the same bare coupling `g₀(K, ḡ)` have the same couplings `g_0, …, g_K`. -/
theorem runningCoupling_eq_of_runningCoupling_zero_eq {rg' : RGConstruction G L}
    (h' : rg'.IsWLConstruction PC P βc 𝔇) {K : ℕ}
    (h0 : rg.runningCoupling K gbar 0 = rg'.runningCoupling K gbar 0) {k : ℕ} (hk : k ≤ K) :
    rg.runningCoupling K gbar k = rg'.runningCoupling K gbar k := by
  rw [h.runningCoupling_eq hg hle hk, h'.runningCoupling_eq hg hle hk,
    h.invSq_eq_flow hg hle K k hk, h'.invSq_eq_flow hg hle K k hk, invSq, invSq, h0]

/-- **The running couplings determine the step factors**: two constructions of [WL] with the same
data and the same running couplings of the target `(K, ḡ)` have the same factor of every step
`j + 1 ≤ K - j_q` on every admissible loop of the tori of the chain with a representation `π` at a
level `q ≥ q_♯(c_π, ḡ)` ([WL] `eq:recover-step`). -/
theorem stepFactor_eq_of_runningCoupling_eq {rg' : RGConstruction G L}
    (h' : rg'.IsWLConstruction PC P βc 𝔇) {Λstar : ℝ} (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) {K q n : ℕ} [NeZero n] {C : Loop n} {π : Irrep G}
    (hCΛ : C.ChordArcLE Λstar) (hq : rg.constants.qsharp π.repConst gbar ≤ q)
    (hrun : rg.runningCoupling K gbar = rg'.runningCoupling K gbar)
    (hC : rg.IsChainLoopAt (tube hg hle) K q n) {j : ℕ}
    (hj : j < K - rg.stoppingIndex gbar q) :
    rg.stepFactor K q gbar j C π = rg'.stepFactor K q gbar j C π := by
  have hs : rg.stoppingIndex = rg'.stoppingIndex :=
    h.stoppingIndex_eq.trans h'.stoppingIndex_eq.symm
  have hx : rg.invSq K gbar = rg'.invSq K gbar := funext fun k ↦ by rw [invSq, invSq, hrun]
  have hC' : rg'.IsChainLoopAt (tube hg hle) K q n := by
    unfold IsChainLoopAt
    rw [← hs]
    exact hC
  have hq' : rg'.constants.qsharp π.repConst gbar ≤ q := by
    rwa [h'.constants_eq, ← h.constants_eq]
  refine (h.hasRunRecoveredStepFactorsAt gbar hg hle Λstar hΛ hL K q n C π hCΛ hq hC j hj).trans ?_
  rw [hx]
  exact (h'.hasRunRecoveredStepFactorsAt gbar hg hle Λstar hΛ hL K q n C π hCΛ hq' hC' j
    (hs ▸ hj)).symm

/-- **The loops of the theorem are loops of the chain**: a loop of the lattice of the level `q` of
the torus of side `2 L^{m_T + q}` (the loops of the ensembles of [WL] `thm:main`), read on the
lattice of every step `j + 1 ≤ K - j_q`, lies on a torus of the chain which admits that step
(`RGConstruction.IsChainLoopAt`).  The torus is that of the tube setting of the order `j + 1` and
side `2 L^{m_T + K - j}`; its grids fit because `j_q ≥ q + 3 + m + log_L R^{[j_q+1]}`
([WL] `def:stopping-index`) and the cube exponents grow by at most one per step
([WL] `lem:tube-cubes`(ii)).  Hence the step factors of the construction are the recovered ones
(`IsWLConstruction.hasRunRecoveredStepFactorsAt`) on every loop of the ensembles of `thm:main`,
without condition. -/
theorem isChainLoopAt (K q mT : ℕ) : rg.IsChainLoopAt (tube hg hle) K q (2 * L ^ (mT + q)) := by
  intro j hj
  rw [h.stoppingIndex_eq, tube_gbar] at hj
  set jq := PC.stoppingData.stoppingIndex gbar q
  have hjq : q + PC.stoppingData.qbar gbar jq ≤ jq :=
    StoppingData.add_qbar_stoppingIndex_le hg (lt_one hle).le q
  unfold StoppingData.qbar at hjq
  clear_value jq
  have hfits : ∀ i ≤ j + 1, PC.m + PC.stoppingData.cubeExp gbar (K - i) + i ≤
      K - j + mT - 1 + (j + 1) := fun i hi ↦ by
    have hmono : PC.stoppingData.cubeExp gbar (K - i) ≤
        PC.stoppingData.cubeExp gbar (jq + 1 + (K - i - jq)) :=
      StoppingData.cubeExp_mono hg (lt_one hle).le (by omega)
    have hadd := cubeExp_add_le (C := PC.toConstructionConstants) hg hle (jq + 1) (K - i - jq)
    change PC.stoppingData.cubeExp gbar (jq + 1 + (K - i - jq)) ≤
      PC.stoppingData.cubeExp gbar (jq + 1) + (K - i - jq) at hadd
    change PC.stoppingData.m + _ + i ≤ _
    omega
  let S : PC.TubeSetting :=
    { tube := tube hg hle
      K := K
      k := j + 1
      mT := K - j + mT - 1
      le_cutoff := by omega
      one_le_mT := by omega
      fits := hfits }
  refine ⟨S, rfl, rfl, rfl, ?_⟩
  change 2 * L ^ (K - j + mT - 1 + (j + 1) - j) = L ^ (K - q - j) * (2 * L ^ (mT + q))
  rw [show K - j + mT - 1 + (j + 1) - j = (K - q - j) + (mT + q) by omega, pow_add]
  ring

omit hg hle

/-- **The constants of the window are those of [WL] `thm:coupling-flow`**: `b = 2 c ln L - δ'`,
`b' = 2 c ln L + δ'` with `0 ≤ δ' ≤ (2/5) c ln L`. -/
theorem hasOneLoopRate : rg.constants.HasOneLoopRate G.oneLoopCoefficient L := by
  rw [h.constants_eq]
  exact PC.toConstructionConstants.hasOneLoopRate_constants h.A_eq

/-- **[WL] `thm:coupling-flow` for the construction of [WL]**: the constants of the window are
those of the one-loop coefficient of `G`, and for every `ḡ ∈ (0, γ₀]` and every `K` the running
couplings are positive, `g_K = ḡ`, and they satisfy the window `eq:coupling-window`, which is the
statement that their inverse squares form a history of the tube of the target. -/
theorem couplingFlow : rg.CouplingFlow G.oneLoopCoefficient := by
  refine couplingFlow_of_histories h.hasOneLoopRate fun gbar hg hle K ↦ ?_
  rw [h.γ₀_eq] at hle
  refine ⟨_, tube hg hle, rg.invSq K gbar, rfl, ?_, ?_, ?_, h.isHistory gbar hg hle K,
    h.invSq_self hg hle K, fun k hk ↦ h.runningCoupling_eq hg hle hk⟩ <;>
    rw [h.constants_eq] <;> rfl

end IsWLConstruction

end RGConstruction

/-! ### Constructions of [WL] from the data of the flow -/

namespace FlowData

open ConstructionConstants

variable {L : ℕ} [NeZero L] {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]

/-- **A reduction: the RG construction of step coefficients of a `FlowData` is a construction of
[WL]** if the data are those of [WL]: the constants of `F` are those of `PC`, its coefficients at
zero coupling are those of the setting `P` (whose block size is that of `PC`), its coefficients of
the flow are `β_{k+1} + β^c_{k+1}` (`flowCoeff`), `β^c` and the run data `𝔇` have the properties of
the second family and of the run of the construction, and on the run of every target, on the run
data `𝔇` and on the loops and levels of the range of the recovery, the ratios of the conditional
words have the exact factorisation with the coefficients of the step coefficients `c` ([WL]
`thm:flat-part`, `prop:r-flat-part`, `lem:coefficients`).  The window and the flow are those of
`F` (`FlowData.couplingFlow`), and the recovery is
`hasRunRecoveredStepFactorsAt_rgConstructionOfSteps`.
This is the form in which the construction of [WL] is to be exhibited
(`exists_isWLConstruction_of_window`); the hypotheses `hβ` ([WL] `prop:coefficients` for the
coefficients of `F`) and `hD` (`thm:flat-part`) are the content. -/
theorem isWLConstruction_rgConstructionOfSteps {PC : ParameterConstants L}
    {P : ZeroCouplingSetting G L} (F : FlowData G.oneLoopCoefficient L (zeroCouplingCoeff P))
    (hFC : F.toConstructionConstants = PC.toConstructionConstants) (he : P.e = PC.m)
    {βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ} {𝔇 : PC.RunFamily G}
    (hβc : ∃ E κ₀ Ec₀ : ℝ, 13 ≤ κ₀ ∧ PC.IsCollectedCoeff E κ₀ βc ∧ 𝔇.HasTermBounds κ₀ Ec₀)
    (h𝔇 : 𝔇.IsWLRun P)
    (hβ : ∀ (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ PC.γ₀) (K : ℕ),
      F.β K gbar = PC.flowCoeff P βc (tube hg hle) K)
    (c : ℕ → ℝ → ℕ → (G.carrier → ℂ) → StepCoefficients (Fin 4 × Bool))
    (hD : ∀ (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ PC.γ₀) (Λstar : ℝ), 2 ≤ Λstar →
      blockingThreshold Λstar ≤ L → ∀ (K q n : ℕ) [NeZero n] (C : Loop n) (π : Irrep G),
      C.ChordArcLE Λstar → (F.rgConstructionOfSteps G c).constants.qsharp π.repConst gbar ≤ q →
      (F.rgConstructionOfSteps G c).IsChainLoopAt (tube hg hle) K q n →
      ∀ j < K - (F.rgConstructionOfSteps G c).stoppingIndex gbar q, ∃ E : LoopFunctional,
        ((𝔇.chainRun (tube hg hle) K (PC.flowCoeff P βc (tube hg hle) K)
          ((F.rgConstructionOfSteps G c).invSq K gbar)).wordRatio π j).IsFlatFactorisation L
          (PC.squareUnit (tube hg hle) K (j + 1)) (L ^ (K - q - j) * n)
          (c K gbar (j + 1) π.character).stepMass (c K gbar (j + 1) π.character).stepCorner E ∧
        ((𝔇.chainRun (tube hg hle) K (PC.flowCoeff P βc (tube hg hle) K)
          ((F.rgConstructionOfSteps G c).invSq K gbar)).wordRatio π j).IsFlatOnDilations L
          (L ^ (K - q - j) * n)
          (c K gbar (j + 1) π.character).stepMass
          (c K gbar (j + 1) π.character).stepCorner E
          (C.refine (L ^ (K - q - j)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _))) :
    (F.rgConstructionOfSteps G c).IsWLConstruction PC P βc 𝔇 := by
  obtain ⟨FC, A_eq, β, hsum, hcont, habs⟩ := F
  subst hFC
  set F : FlowData G.oneLoopCoefficient L (zeroCouplingCoeff P) :=
    ⟨PC.toConstructionConstants, A_eq, β, hsum, hcont, habs⟩
  have hflow := F.couplingFlow G (fun K gbar j χ ↦ (c K gbar j χ).stepMass)
    (fun K gbar j χ ↦ (c K gbar j χ).stepCorner)
  have hcausal : ∀ K gbar, IsCausalCoeff (βc K gbar) :=
    let ⟨_, _, _, _, h, _⟩ := hβc
    h.isCausal
  -- `x_k = g_k⁻²` is the flow of `F` up to the cutoff.
  have hx : ∀ (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ PC.γ₀) (K k : ℕ), k ≤ K →
      (F.rgConstructionOfSteps G c).invSq K gbar k = F.invSq K gbar k :=
    fun gbar hg hle K k hk ↦ inv_sqrt_zpow_neg_two ((F.isHistory_invSq hg hle K).pos hk).le
  refine
    { constants_eq := rfl
      stoppingIndex_eq := rfl
      A_eq := A_eq
      e_eq := he
      oneLoopWindow := hsum
      isCollectedCoeff := hβc
      isWLRun := h𝔇
      runningCoupling_pos := fun gbar hg hle K k hk ↦ ((hflow.2 gbar hg hle K).2 k hk).1
      runningCoupling_self := fun gbar hg hle K ↦ (hflow.2 gbar hg hle K).1
      isHistory := fun gbar hg hle K ↦
        (F.isHistory_invSq hg hle K).congr fun k hk ↦ (hx gbar hg hle K k hk).symm
      invSq_succ := fun gbar hg hle K k hk ↦ ?_
      hasRunRecoveredStepFactorsAt := fun gbar hg hle Λstar hΛ hL K q n _ C π hCΛ hq ↦ ?_ }
  · have hcaus : IsCausalCoeff (F.β K gbar) :=
      hβ gbar hg hle K ▸ ParameterConstants.isCausalCoeff_flowCoeff hcausal _ K
    rw [hx gbar hg hle K (k + 1) hk, hx gbar hg hle K k hk.le, F.invSq_succ hg hle,
      ← hβ gbar hg hle K]
    congr 1
    refine hcaus k _ _ fun j hj ↦ ?_
    rw [flowState_apply_of_le _ _ hj, ← F.invSq_eq hg hle, hx gbar hg hle K j (hj.trans hk.le)]
  · have hL2 : (2 : ℝ) ≤ L := le_trans (by norm_num) ((two_pow_le_blockingThreshold Λstar).trans hL)
    exact F.hasRunRecoveredStepFactorsAt_rgConstructionOfSteps c
      (𝔇.chainRun (tube hg hle) K (PC.flowCoeff P βc (tube hg hle) K)
        ((F.rgConstructionOfSteps G c).invSq K gbar)) (by exact_mod_cast hL2)
      ((F.rgConstructionOfSteps G c).level_le_stoppingIndex gbar q hg hle) C π
      (hD gbar hg hle Λstar hΛ hL K q n C π hCΛ hq)

end FlowData

/-! ### Constructions of [WL] at a setting -/

namespace ZeroCouplingSetting

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]

/-- **There is a construction of [WL] at the setting `P` with the window constant `C_W` and the
property `Q`**: there are constants `PC` of the construction with this `C_W`, coefficients `β^c`
of the second family, run data `𝔇` of the tubes and an RG construction which is the construction
of [WL] with these data (`RGConstruction.IsWLConstruction`) and has the property `Q`. -/
def ExistsWLConstruction (P : ZeroCouplingSetting G L) (CW : ℝ)
    (Q : RGConstruction G L → Prop) : Prop :=
  ∃ PC : ParameterConstants L, PC.CW = CW ∧
    ∃ (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ) (𝔇 : PC.RunFamily G) (rg : RGConstruction G L),
      rg.IsWLConstruction PC P βc 𝔇 ∧ Q rg

namespace ExistsWLConstruction

variable {P : ZeroCouplingSetting G L} {CW : ℝ} {Q Q' : RGConstruction G L → Prop}

/-- A property of the constructions of [WL] at `P` which follows from `Q` for them. -/
theorem mono (h : P.ExistsWLConstruction CW Q)
    (hQ : ∀ ⦃PC : ParameterConstants L⦄ ⦃βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ⦄ ⦃𝔇 : PC.RunFamily G⦄
      ⦃rg : RGConstruction G L⦄, rg.IsWLConstruction PC P βc 𝔇 → Q rg → Q' rg) :
    P.ExistsWLConstruction CW Q' :=
  let ⟨PC, hCW, βc, 𝔇, rg, hrg, hQrg⟩ := h
  ⟨PC, hCW, βc, 𝔇, rg, hrg, hQ hrg hQrg⟩

/-- The construction, forgetting its window constant. -/
theorem exists_isWLConstruction (h : P.ExistsWLConstruction CW Q) :
    ∃ (PC : ParameterConstants L) (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ) (𝔇 : PC.RunFamily G)
      (rg : RGConstruction G L), rg.IsWLConstruction PC P βc 𝔇 ∧ Q rg :=
  let ⟨PC, _, βc, 𝔇, rg, hrg, hQrg⟩ := h
  ⟨PC, βc, 𝔇, rg, hrg, hQrg⟩

end ExistsWLConstruction

end ZeroCouplingSetting

/-! ### The existence of the construction -/

/-- **Run data with the setting `P` exist** (refines `RunData.exists_isStepNumbers`, relative to the
setting; [WL] `prop:construction-admissible`, `thm:densities`, Appendix A; Core `thm:inductive` with
`thm:minimiser`, `lem:old-tests`, `thm:step-identity`, `prop:boundary-change`): for a simple compact
connected group (so that `A = 2 c ln L > 0`, the one-loop coefficient `c` being positive), at every
setting `P` of the construction (`ZeroCouplingSetting.wlRegime`: the block size large after the
numbers of `thm:minimiser` of `P`) and for every `C_W ≥ 0`, there are constants of the construction
with this `C_W`, the decrease `A = 2 c ln L` and the block size of `P`, with a tube setting of at
least one step which has a history (so that the step numbers are not asserted vacuously), and run
data of the tubes with the log radius, the numbers of `thm:minimiser` and the transport rule of `P`
whose numbers satisfy the Core's hypotheses of the steps at every order of every history
(`ParameterConstants.RunFamily.IsSettingRun`).  `sorry`: as for `RunData.exists_isStepNumbers`, the
numbers of `lem:old-tests` and the smallness conditions of the steps at the couplings of a tube with
`γ` small are not yet derived. -/
theorem ParameterConstants.RunFamily.eventually_exists_isSettingRun (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ)
    [NeZero L] :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∀ CW : ℝ, 0 ≤ CW →
      ∃ PC : ParameterConstants L, PC.CW = CW ∧
        PC.A = 2 * G.oneLoopCoefficient * Real.log L ∧ PC.m = P.e ∧
        (∃ S : PC.TubeSetting, 1 ≤ S.k ∧ ∃ x, S.tube.IsHistory S.K S.k x) ∧
        ∃ 𝔇 : PC.RunFamily G, 𝔇.IsSettingRun P := by
  sorry

/-- **Run data of the construction with the setting `P` exist** ([WL] `def:construction`,
`app:constants`): as `ParameterConstants.RunFamily.eventually_exists_isSettingRun`, with the Core's
numbers of the operation (`s = c₉ M^{-10}`, `M₀`, `β = 3/80`; `RunData.HasCoreNumbers`), which the
other conditions do not read (`RunFamily.IsSettingRun.exists_isWLRun`). -/
theorem ParameterConstants.RunFamily.eventually_exists_isWLRun (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ)
    [NeZero L] :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∀ CW : ℝ, 0 ≤ CW →
      ∃ PC : ParameterConstants L, PC.CW = CW ∧
        PC.A = 2 * G.oneLoopCoefficient * Real.log L ∧ PC.m = P.e ∧
        (∃ S : PC.TubeSetting, 1 ≤ S.k ∧ ∃ x, S.tube.IsHistory S.K S.k x) ∧
        ∃ 𝔇 : PC.RunFamily G, 𝔇.IsWLRun P := by
  have := hsimple.neZero
  filter_upwards [eventually_exists_isSettingRun G hsimple L] with P hP CW hCW
  obtain ⟨PC, h₁, h₂, h₃, h₄, 𝔇, h𝔇⟩ := hP CW hCW
  obtain ⟨𝔇', h𝔇', -⟩ := h𝔇.exists_isWLRun
  exact ⟨PC, h₁, h₂, h₃, h₄, 𝔇', h𝔇'⟩

/-- **The construction of [WL] exists, for every constant of the one-loop window**
(`def:construction`): for a simple group, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)`, at the
settings `P` of the construction (`ZeroCouplingSetting.wlRegime`: `a^v_1` small and the block size
large after the numbers of `thm:minimiser` of `P`, [WL] Appendix A) and for every `C_W ≥ 0` with
which the coefficients at zero coupling of `P` have the one-loop window (`thm:one-loop-window`),
there are constants `PC` of the construction with this `C_W`, coefficients `β^c` of the second
family, run data `𝔇` of the tubes, and an RG construction which is the construction of [WL] with
these data (`RGConstruction.IsWLConstruction`; `ZeroCouplingSetting.ExistsWLConstruction` with no
further property).

It is implied by the RG leaf `exists_isWLConstruction_stoppingTermEstimates_of_window`, which
asserts the same construction with its estimates; it is kept as the first half of that statement,
the existence, whose proof is separate from that of the estimates (the leaf cannot yet be split into
the two, see `Proof/Construction.lean`, "Why there is one remaining statement and not two").

The settings are those of `wlRegime`, not of `ZeroCouplingSetting.regime`: the construction forces
the layer condition `L³ (R₂ + 1) M₁ ≤ M` on `P` (`RGConstruction.IsWLConstruction.layerCondition`),
which fails at some setting of every set of `regime`
(`ZeroCouplingSetting.frequently_not_layerCondition_regime`).  The proof is to exhibit the
construction as `FlowData.isWLConstruction_rgConstructionOfSteps`: a `FlowData` whose coefficients
are `β_{k+1} + β^c_{k+1}` ([WL] `prop:coefficients` for them: continuity on the histories and
`|β_{k+1} + β^c_{k+1} - b_{k+1}| ≤ δ'`), run data of the construction
(`ParameterConstants.RunFamily.eventually_exists_isWLRun`), and step coefficients with which the
ratios of the words of the runs factorise ([WL] `thm:flat-part`, `prop:r-flat-part`,
`lem:coefficients`). -/
theorem exists_isWLConstruction_of_window (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ) [NeZero L]
    (hΛ : 2 ≤ Λstar) (hOdd : Odd L) (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∀ CW : ℝ, 0 ≤ CW →
      (∀ m n : ℕ, m < n → |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j -
        2 * G.oneLoopCoefficient * Real.log L * ((n : ℝ) - m)| ≤ CW) →
      P.ExistsWLConstruction CW fun _ ↦ True := by
  -- The construction is to be exhibited in this form, with the run data of the construction.
  have _ := @FlowData.isWLConstruction_rgConstructionOfSteps
  have _ := @ParameterConstants.RunFamily.eventually_exists_isWLRun
  -- At the pinned smallness `s = c₉ M^{-10}` of the run data of the construction, the box measures
  -- are Borel: the clause `isBoxWeightMeasurable` of the hypotheses of `lem:r-integrals`
  -- (`TubeSetting.HasRIntegralsSteps`, ledger #675) for the components which do not wrap around
  -- the torus.
  have _ := @RunData.HasCoreNumbers.isBoxWeightMeasurable
  sorry

/-- **The construction of [WL] exists** (`def:construction`): for a simple group, every
`Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)`, at every setting `P` of the construction
(`ZeroCouplingSetting.wlRegime`) there are constants `PC` of the construction, coefficients `β^c`
of the second family, run data `𝔇` of the tubes and an RG construction which is the construction of
[WL] with these data.  The constant `C_W` of `PC` is one of the one-loop window of `P`
(`IsWLConstruction.oneLoopWindow`), which exists in the regime ([WL] `thm:one-loop-window`,
`exists_abs_sum_zeroCouplingCoeff_sub_le`).  There are such settings
(`ZeroCouplingSetting.wlRegime_neBot`). -/
theorem exists_isWLConstruction (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ) [NeZero L]
    (hΛ : 2 ≤ Λstar) (hOdd : Odd L) (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L,
      ∃ (PC : ParameterConstants L) (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ) (𝔇 : PC.RunFamily G)
        (rg : RGConstruction G L), rg.IsWLConstruction PC P βc 𝔇 := by
  have := hsimple.neZero
  filter_upwards [(exists_abs_sum_zeroCouplingCoeff_sub_le hsimple).filter_mono
      (ZeroCouplingSetting.wlRegime_le_regime G L),
    exists_isWLConstruction_of_window G hsimple Λstar L hΛ hOdd hL] with P ⟨CW, hCW, hwin⟩ h
  obtain ⟨PC, βc, 𝔇, rg, hrg, -⟩ := (h CW hCW hwin).exists_isWLConstruction
  exact ⟨PC, βc, 𝔇, rg, hrg⟩

end WilsonLoop

end CoreLean
