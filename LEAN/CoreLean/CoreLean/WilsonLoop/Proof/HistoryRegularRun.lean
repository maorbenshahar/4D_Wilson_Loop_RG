import CoreLean.WilsonLoop.Core.BoundaryChangeExistence
import CoreLean.WilsonLoop.Core.OldTestsExistence
import CoreLean.WilsonLoop.Proof.HistoryDensity
import CoreLean.WilsonLoop.Proof.TubeSmallness

/-!
# Data with a history are regular along the run of a tube — `prop:history-regular`

The step of a term (Core `lem:step-term`) asks that the data of the term be regular on `W⁺` with
the constant `δ̄_n`, which the Core takes from `prop:history-regular`(i): data with a history are
regular in every layer `j` with the constant `δ̄_j` of `lem:cascade-factor`, and `δ̄_j ≤ δ̄_n` for
`j ≤ n` (`lem:cascade-factor`(i)).  The proposition holds for an admissible system of parameters
with `p₀ ≥ 0` and `γ ≤ γ_Φ`, the hypotheses of `lem:old-tests` on the numbers, `R₁ ≥ 2`, the
conditions `eq:join-room` and `eq:relic-data-room`, and the hypotheses of `prop:box-background`.
This file states these hypotheses for the run of a tube, and the proposition in the form of the
existence of its numbers, as `lem:old-tests` is stated (`MinimiserConstants.IsOldTestsConstants`).

## Main definitions

* `CoreLean.WilsonLoop.HistoryRegularConstants`: the numbers `c_h` of `prop:history-regular`,
  `C₃₄` of `lem:step-plaquettes`, `C₃₅` of `lem:join-plaquettes`, `B₈` of `prop:free-data` and
  `c₁₀(a_⋆)` of `prop:box-general`, which its hypotheses read.
* `ParameterConstants.TubeSetting.IsHistoryRegularNumbers`: the hypotheses of
  `prop:history-regular` on the numbers of the run of a tube.
* `MinimiserConstants.IsHistoryRegularConstants`: `prop:history-regular` holds with the numbers,
  for the numbers `K` of `thm:minimiser`, `M_c = L^{eMc}` and the numbers `O` of `lem:old-tests`.
* `ParameterConstants.TubeSetting.HasRegularHistories`: the run has the hypotheses of the
  proposition for numbers with which it holds.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_isHistoryRegularConstants`: **`prop:history-regular`**,
  the numbers exist (`sorry`).
* `RunData.exists_eventually_isStepNumbers`: there are constants of the construction chosen before
  `γ` whose tubes, for all small `γ`, have run data with the numbers of the steps and the
  hypotheses of `prop:history-regular` (`sorry`).
* `RunData.exists_isStepNumbers`: there are constants of the construction whose tubes have such run
  data, with a tube setting which has a history; proved from the previous statement.
* `ParameterConstants.TubeSetting.IsHistoryRegularNumbers.δ_le`: **`lem:cascade-factor`(i)** along
  the run, `δ̄_j ≤ δ̄_n` for `j ≤ n`.
* `ParameterConstants.TubeSetting.HasRegularHistories.historyRegular`: the data with a history of
  the run are regular in the layers (`HistoryNumbers.HistoryRegular`).

## Implementation notes

* **The numbers of the hypotheses.**  `C₃₄`, `C₃₅` belong to lemmata not yet formalised, and `c_h`
  is chosen in the proof of the proposition ("so small that ... the conditions of
  `lem:old-tests`, `lem:step-plaquettes` and `lem:join-plaquettes` ... hold").  So the proposition
  is the existence of numbers `HistoryRegularConstants` with `c_h > 0` and `c₁₀(a) > 0` for `a > 0`
  with which its conclusion holds for every run with its hypotheses (`IsHistoryRegularConstants`),
  and the run carries the hypotheses with such numbers (`HasRegularHistories`).
* **`γ ≤ γ_Φ`.**  The Core's `γ_Φ` of `lem:cascade-factor` is a number for which the parts (i)
  and (ii) of the lemma hold.  The proof of (i) asks `γ ≤ e^{-p₀-r_F-1}`, which is the hypothesis
  `IsHistoryRegularNumbers.γ_le` (and gives `δ̄_j ≤ δ̄_n`, `IsHistoryRegularNumbers.δ_le`); the
  conclusions of (ii), the bounds `eq:cascade-factor-bounds` at the orders at which `N₀(n)` is
  defined (`AdmissibleConstants.CascadeFactorBounds`), are the hypothesis
  `IsHistoryRegularNumbers.cascadeFactorBounds`, which the proof of the proposition reads at the
  operations.  `L₀ = 2`, as in the Core.
* **The orders.**  The hypotheses are asked at the orders of the tube, `n ≤ k` (`n < k` for those of
  a step); the Core asks the third condition of `eq:join-room` and those of `prop:box-background`
  at the orders at which the depth `N(n)` is defined, which is every order here
  (`CubeSystem.depth`).
* **The run.**  `RunData.exists_isStepNumbers` asserts `HasRegularHistories` for the run data it
  gives, from `exists_isHistoryRegularConstants`; the results along a run which need the regularity
  take `HasRegularHistories` as a hypothesis (ledger #889).
* **The operations.**  `Label.Formation.HasHistory` asks the treated components of an operation
  of the order `n` to be small and old for the data `op n` of the run (Core `def:history`(iii),
  `Label.RChoice.TreatsSmallOld`), as `prop:box-background` does.  So a relic region `(Y, n)` is
  formed only at an order at which some component is small and old (`OperationParams.IsActive`;
  never at `n = 1`), and its box `Λ_Y` is not empty (`Label.IsSmallOld.treatedBox_nonempty`).
* **The number of the box backgrounds.**  The clause (iii)(c) reads `V^r_Λ` with the number
  `boxSmallness` of the run, which the hypotheses do not fix; `prop:box-background` is stated
  with the Core's `c₉ M^{-10}`.  Where the critical set of `prop:free-data` is one orbit, `V^r_Λ`
  for another number is either undefined (and the clause fails) or the same field, so the
  proposition does not depend on it.

## References

* Core, `prop:history-regular`, `lem:cascade-factor`, `eq:cascade-factor-bounds`, `eq:join-room`,
  `eq:relic-data-room`, `prop:box-background`, `prop:box-general`, `lem:old-tests`,
  `def:history`(iii)(c).
-/

open scoped ENNReal Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The numbers which the hypotheses of `prop:history-regular` read** (Core): `c_h > 0` of the
proposition (`eq:join-room`), `C₃₄` of `lem:step-plaquettes` (through `K_b = 3 B₃ + 5 C₃₄ + 5`),
`C₃₅` of `lem:join-plaquettes`, `B₈` of `prop:free-data` (`eq:relic-data-room`) and `c₁₀ > 0` of
`prop:box-general` (the hypotheses `eq:box-smallness` of `prop:box-background`), which depends on
`a_⋆` (and on `L` and `G`). -/
structure HistoryRegularConstants where
  /-- The number `c_h` of `eq:join-room`. -/
  ch : ℝ
  /-- The number `C₃₄` of `lem:step-plaquettes`. -/
  C₃₄ : ℝ
  /-- The number `C₃₅` of `lem:join-plaquettes`. -/
  C₃₅ : ℝ
  /-- The number `B₈` of `prop:free-data`. -/
  B₈ : ℝ
  /-- The number `c₁₀` of `prop:box-general`, as a function of `a_⋆`. -/
  c₁₀ : ℝ → ℝ
  ch_pos : 0 < ch
  c₁₀_pos : ∀ a, 0 < a → 0 < c₁₀ a

/-- The number `K_b = 3 B₃ + 5 C₃₄ + 5` of `prop:history-regular`, for the number `B₃` of
`thm:minimiser`. -/
def HistoryRegularConstants.Kb (Hc : HistoryRegularConstants) (B₃ : ℝ) : ℝ :=
  3 * B₃ + 5 * Hc.C₃₄ + 5

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (Hc : HistoryRegularConstants)

/-- **The hypotheses of `prop:history-regular` on the numbers of the run of a tube** (Core): the
system is admissible (with `p₀ ≥ 0`, `DepthConstants.p₀_nonneg`) and `γ ≤ γ_Φ`, read as the bound
`γ ≤ e^{-p₀-r_F-1}` which the proof of `lem:cascade-factor`(i) asks and the conclusions
`eq:cascade-factor-bounds` of `lem:cascade-factor`(ii) at the orders `n` with `n - N(n) ≥ 1` at
which `N₀(n)` is defined (`OperationParams.IsActive`), with `L₀ = 2`; the transport rule is `m`,
the hypotheses of `lem:old-tests` on the numbers hold at every step
(`HistoryTests.OldTestsNumbers`), `R₁ ≥ 2`, and at every order `n` the three conditions of
`eq:join-room`,

`ε̄_n ≤ c_h`,  `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} δ̄_n ≤ ϑ_n`,
`4 C₃₅ (K_b + B₃) N(n)^{5/2} e^{-¼ δ₂ M R_n} ε̄_n ≤ ε_n`,

the hypotheses of `prop:box-background` (`κ_s ≤ ¼`, among those of `lem:old-tests`, `R_n ≥ L`,
and `eq:box-smallness`: `M^{16} ε_n ≤ c₁₀(a_⋆)`, `M⁵ R_n ε_n ≤ c₁₀(a_⋆)`), and
`eq:relic-data-room`, `5 B₈ M⁶ + 4 (1 + κ_s) M₀ ≤ 2^{7+r} L² (log ĝ_n⁻²)^{r_F}`, with the depth
`N(n)`, the number `M₀` and the constant `a_⋆` of the operation of the order `n`.

A relic component lies in a box shorter than the torus, as the Lean `box_background` uses: it is
small and old, and `Label.IsSmallOld` reads the cube of `def:treated-components`(i) as one which
does not wrap around the torus (`Label.IsSmallOld.inShortBox`; ledger #481, tentative: on a torus
shorter than `100 M R_n a_n` this excludes components which the literal (i) admits). -/
structure IsHistoryRegularNumbers : Prop where
  /-- `γ ≤ e^{-p₀-r_F-1}` (the proof of `lem:cascade-factor`(i)). -/
  γ_le : PC.γ ≤ Real.exp (-(PC.p₀ + PC.admissibleConstants.cascadeExponent L + 1))
  /-- The bounds `eq:cascade-factor-bounds` of `lem:cascade-factor`(ii), at the orders with
  `n - N(n) ≥ 1` at which `N₀(n)` is defined. -/
  cascadeFactorBounds : ∀ n ≤ S.k, (𝔇.op n).IsActive S.cubeSystem n →
    PC.admissibleConstants.CascadeFactorBounds L S.ref 𝔇.c.κs (𝔇.op n).depth
      ((𝔇.op n).startDepth S.cubeSystem n) n
  /-- The transport rule is `m`. -/
  usesMeanTransports : 𝔇.c.historyTests.UsesMeanTransports
  /-- The hypotheses of `lem:old-tests` on the numbers, at every step. -/
  oldTestsNumbers : ∀ n < S.k, 𝔇.c.historyTests.OldTestsNumbers 𝔇.O n
  /-- `R₁ ≥ 2`. -/
  two_le_R_one : 2 ≤ S.cubeSystem.R 1
  /-- `ε̄_n ≤ c_h` (`eq:join-room`). -/
  join_room_one : ∀ n ≤ S.k, PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n ≤ Hc.ch
  /-- `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} δ̄_n ≤ ϑ_n` (`eq:join-room`). -/
  join_room_two : ∀ n < S.k,
    ENNReal.ofReal (𝔇.O.tailBound S.cubeSystem (n + 1) * 𝔇.δ n) ≤ 𝔇.c.ϑ n
  /-- `4 C₃₅ (K_b + B₃) N(n)^{5/2} e^{-¼ δ₂ M R_n} ε̄_n ≤ ε_n` (`eq:join-room`). -/
  join_room_three : ∀ n ≤ S.k,
    4 * Hc.C₃₅ * (Hc.Kb 𝔇.c.minimiser.B₃ + 𝔇.c.minimiser.B₃) *
        ((𝔇.op n).depth : ℝ) ^ ((5 : ℝ) / 2) *
        Real.exp (-(𝔇.O.δ₂ * S.cubeSystem.M * S.cubeSystem.R n) / 4) *
        PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n ≤ (𝔇.c.ε n).toReal
  /-- `R_n ≥ L` (`prop:box-background`). -/
  L_le_R : ∀ n ≤ S.k, L ≤ S.cubeSystem.R n
  /-- `M^{16} ε_n ≤ c₁₀(a_⋆)` (`eq:box-smallness`). -/
  box_smallness_one : ∀ n ≤ S.k,
    (S.cubeSystem.M : ℝ) ^ 16 * (𝔇.c.ε n).toReal ≤ Hc.c₁₀ (𝔇.op n).aStar
  /-- `M⁵ R_n ε_n ≤ c₁₀(a_⋆)` (`eq:box-smallness`). -/
  box_smallness_two : ∀ n ≤ S.k,
    (S.cubeSystem.M : ℝ) ^ 5 * S.cubeSystem.R n * (𝔇.c.ε n).toReal ≤ Hc.c₁₀ (𝔇.op n).aStar
  /-- `5 B₈ M⁶ + 4 (1 + κ_s) M₀ ≤ 2^{7+r} L² (log ĝ_n⁻²)^{r_F}` (`eq:relic-data-room`). -/
  relic_data_room : ∀ n ≤ S.k,
    5 * Hc.B₈ * (S.cubeSystem.M : ℝ) ^ 6 + 4 * (1 + 𝔇.c.κs) * (𝔇.op n).M₀ ≤
      PC.admissibleConstants.cascadeFactor L S.ref n

end ParameterConstants.TubeSetting

/-- **The numbers of `prop:history-regular`** (Core) for the numbers `K` of `thm:minimiser`, the
block size `M_c = L^{eMc}` and the numbers `O` of `lem:old-tests`: for every tube setting and run
data of the tube (`TubeSetting.IsRunData`) with these numbers whose numbers satisfy the hypotheses
of the proposition with `Hc` (`TubeSetting.IsHistoryRegularNumbers`), data with a history are
regular in the layers with the constants `δ̄_j` of the run (`HistoryNumbers.HistoryRegular`). -/
def MinimiserConstants.IsHistoryRegularConstants {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryRegularConstants) : Prop :=
  ∀ {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G),
    HEq 𝔇.c.minimiser K → 𝔇.c.eMc = eMc → 𝔇.O = O → S.IsRunData 𝔇 →
      S.IsHistoryRegularNumbers 𝔇 Hc → 𝔇.c.historyNumbers.HistoryRegular 𝔇.δ

/-- **`prop:history-regular`** (Core, "Data with a History Are Regular in the Layers", (i)): for a
compact connected group, numbers `K` of `thm:minimiser` at which its conclusion holds, a block size
`M_c = L^{eMc}` and numbers `O` of `lem:old-tests` for them, there are numbers `c_h > 0`, `C₃₄`,
`C₃₅`, `B₈`, and `c₁₀(a) > 0` for `a > 0`, with which the proposition holds
(`IsHistoryRegularConstants`): along the run of a tube whose numbers satisfy its hypotheses, the
plaquettes of the data with a history of a label of an order `m ≥ 1`, at which `χ_m(Ω_m)` does not
vanish, are at most `δ̄_j` in every layer `j ≤ m`.  The Core's `c_h` depends on `L` and `G` only.

**The relic regions.**  The test functions `labelTest` omit the cubes of `Y^{∼-6}` of a relic
region `(Y, n)`; the data on the bonds there are bounded by the clause (iii)(c) of `def:history`
(`HistoryNumbers.OperationTestsPass`): `χ_{n,Λ} ≠ 0`, `V^r_Λ` defined and the cut-offs of `w^r_Y`
nonvanishing, from which the Core's proof bounds the plaquettes in `Y^{∼-6}` by
`(5 B₈ M⁶ + 4 (1 + κ_s) M₀) ε_n ≤ δ̄_n` (`prop:box-background`(i), `eq:relic-data-room`), the
relic region being a small and old component (`Label.RChoice.TreatsSmallOld`, also part of
(iii)), whose box is not empty and which does not wrap around the torus
(`Label.IsSmallOld.inShortBox`).
Before the two clauses were part of `Label.Formation.HasHistory` the statement was false (ledger
#253: a datum `g ≠ 1` on one bond deep in a relic box kept a history, also when the box was
empty).  It is used by the run through
`RunData.exists_isStepNumbers`.

`sorry`: the Core's proof is an induction on the formation of the label, through the steps
(`lem:old-tests`, `lem:step-plaquettes`) and the operations (`prop:box-background`,
`thm:minimiser`(i), `lem:join-plaquettes`); `lem:step-plaquettes` and `lem:join-plaquettes` are
not formalised.  The last sentence of the proposition (only some factors of `χ_m` nonvanishing)
is not included (`HistoryNumbers.HistoryRegular`). -/
theorem MinimiserConstants.IsMinimalOrbit.exists_isHistoryRegularConstants
    [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) (eMc : ℕ) {O : OldTestsConstants}
    (hO : K.IsOldTestsConstants hr hG eMc O) :
    ∃ Hc : HistoryRegularConstants, K.IsHistoryRegularConstants eMc O Hc := by
  sorry

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)

/-- **The run has the hypotheses of `prop:history-regular`** (Core) with numbers with which the
proposition holds for the numbers of `thm:minimiser`, `M_c` and the numbers `O` of the run
(`MinimiserConstants.IsHistoryRegularConstants`, `IsHistoryRegularNumbers`). -/
def HasRegularHistories : Prop :=
  ∃ Hc : HistoryRegularConstants,
    𝔇.c.minimiser.IsHistoryRegularConstants 𝔇.c.eMc 𝔇.O Hc ∧ S.IsHistoryRegularNumbers 𝔇 Hc

variable {S 𝔇} {Hc : HistoryRegularConstants}

/-- **`δ̄_j ≤ δ̄_n` for `j ≤ n` along the run** (Core `lem:cascade-factor`(i), for the family `δ̄`):
the reference couplings increase (`ref_le_ref`) and are at most `γ ≤ e^{-(p₀ + r_F)}`
(`AdmissibleConstants.cascadeThreshold_le_cascadeThreshold`). -/
theorem IsHistoryRegularNumbers.δ_le (hR : S.IsRunData 𝔇) (h : S.IsHistoryRegularNumbers 𝔇 Hc)
    {j n : ℕ} (hjn : j ≤ n) : 𝔇.δ j ≤ 𝔇.δ n := by
  rw [hR.δ_eq, hR.δ_eq]
  refine AdmissibleConstants.cascadeThreshold_le_cascadeThreshold PC.odd_L.pos (S.ref_pos j)
    (ref_le_ref hjn) (S.ref_lt_one n) ((S.tube.ref_le_gamma _).trans (h.γ_le.trans ?_))
  have hp : PC.admissibleConstants.p₀ = PC.p₀ := rfl
  exact Real.exp_le_exp.2 (by rw [hp]; linarith)

/-- **The data with a history of the run are regular in the layers** (Core
`prop:history-regular`(i), `HistoryNumbers.HistoryRegular` with the constants `δ̄_j` of the run). -/
theorem HasRegularHistories.historyRegular (hR : S.IsRunData 𝔇) (h : S.HasRegularHistories 𝔇) :
    𝔇.c.historyNumbers.HistoryRegular 𝔇.δ :=
  let ⟨_, hc, hn⟩ := h
  hc S 𝔇 HEq.rfl rfl rfl hR hn

/-- **`δ̄_j ≤ δ̄_n` for `j ≤ n` along the run** (Core `lem:cascade-factor`(i)). -/
theorem HasRegularHistories.δ_le (hR : S.IsRunData 𝔇) (h : S.HasRegularHistories 𝔇) {j n : ℕ}
    (hjn : j ≤ n) : 𝔇.δ j ≤ 𝔇.δ n :=
  let ⟨_, _, hn⟩ := h
  hn.δ_le hR hjn

end ParameterConstants.TubeSetting

/-- **For constants chosen before `γ`, run data with the Core's hypotheses of the steps and of
`prop:history-regular` exist for all small `γ`** ([WL] `prop:construction-admissible`,
`thm:densities`, `app:constants`, stage 6; Core `thm:inductive` with `thm:minimiser`,
`lem:old-tests`, `thm:step-identity`, `prop:boundary-change`, `thm:fluctuation-coordinates`,
`prop:history-regular`): for a gauge group as in `RunData.exists_isStepNumbers` there are constants
`C` of the construction chosen before `γ` (`PreCouplingConstants`) such that, for every small `γ`
which satisfies the conditions `eq:gamma-conditions` and `eq:gamma-depth` for them, every tube
setting of the constants with this `γ` has run data of the tube with the hypotheses of
`prop:history-regular` for numbers with which it holds, and whose numbers satisfy the hypotheses of
the step at every order of every history.

This is an interim form, for one choice of `C`.  It is to be proved from a statement for every `C`
which satisfies named conditions against the numbers of the Core, so that
`ParameterConstants.RunFamily.eventually_exists_isSettingRun`, which prescribes `L`, `C_W`, `A`, `m`
and `κ_s`, follows from the same statement.

`sorry`: the numbers of `thm:minimiser` and `lem:old-tests` for the group, the numbers of
`prop:history-regular` (`MinimiserConstants.IsMinimalOrbit.exists_isHistoryRegularConstants`,
itself `sorry`) with the smallness of the numbers of the run against them
(`TubeSetting.IsHistoryRegularNumbers`), and the smallness of `ε̂_n` against `c₈`, of the tail
`C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂_n` against `ϑ_n`, of the numbers of `prop:boundary-change` and of
`ε' = 2 L² (1 + κ_s) ε̂_n` against the number of the reference families, at the couplings of a
tube with `γ` small, are not yet derived.  The numbers of `prop:boundary-change` come from
`MinimiserConstants.IsOldTestsConstants.exists_isBoundaryChangeConstants`, at the numbers of
`lem:old-tests` with the rate `δ₂` lowered to its `δ` (`OldTestsConstants.withδ₂`): the numbers
of the run are to be chosen with that rate, and `HistoryTests.BoundaryChangeNumbers` asks the
smallness of `ε̂_n` against them.  That the thresholds and the tails are small at the couplings of a
tube with `γ` small is in `Proof/TubeSmallness.lean`. -/
theorem RunData.exists_eventually_isStepNumbers [ConnectedSpace G.carrier] (hG : G.LieInput)
    {r : ℝ} (hr : G.IsLogRadius r) :
    ∃ (L' : ℕ) (C : PreCouplingConstants L'), ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∀ (hγ : C.IsSmallCoupling γ) (S' : (C.toParameterConstants γ hγ).TubeSetting),
        ∃ 𝔇 : RunData S'.cubeSystem G, S'.IsRunData 𝔇 ∧ S'.HasRegularHistories 𝔇 ∧
          ∀ x, S'.tube.IsHistory S'.K S'.k x →
            ∀ n < S'.k, 𝔇.IsStepNumbers (S'.parameterSystem x).coupling n := by
  -- `HasRegularHistories` takes its numbers from `prop:history-regular`
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_isHistoryRegularConstants
  -- `IsRunData.isOldTestsConstants` takes its numbers from `lem:old-tests`
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_isOldTestsConstants
  -- `IsStepNumbers.boundaryChange` takes its numbers from `prop:boundary-change`
  have _ := @MinimiserConstants.IsOldTestsConstants.exists_isBoundaryChangeConstants
  -- The exponents of `C` are to be those of [WL] `app:constants`, stage 0
  have _ := @ConstructionExponents.wl_conditions
  -- `γ` small makes the thresholds and the tails of these hypotheses small along the tubes
  have _ := @PreCouplingConstants.eventually_cascadeThreshold_ref
  have _ := @PreCouplingConstants.eventually_exp_mul_cascadeFactor_le
  have _ := @ParameterConstants.TubeSetting.log_ref_le_two_mul_M₂_mul_R_succ
  have _ := @ParameterConstants.TubeSetting.eventually_le_R
  -- `ε_n ≤ 2 ε_{n+1}` and `ε_{n+1} ≤ 2 ε_n` (`HistoryTests.OldTestsNumbers`)
  have _ := @ParameterConstants.TubeSetting.couplingThreshold_ref_le_two_mul_succ
  have _ := @ParameterConstants.TubeSetting.couplingThreshold_ref_succ_le_two_mul
  sorry

/-- **Run data whose numbers satisfy the Core's hypotheses of the steps and of
`prop:history-regular` exist** (non-vacuity of `RunData.IsStepNumbers` and of
`TubeSetting.HasRegularHistories`; [WL] `prop:construction-admissible`, `thm:densities`,
Appendix A; Core `thm:inductive` with `thm:minimiser`, `lem:old-tests`, `thm:step-identity`,
`prop:boundary-change`, `thm:fluctuation-coordinates`, `prop:history-regular`): for a gauge group
with the Lie input and a log radius (Core `lem:lie-algebra`, `lem:logarithm`), connected (the case
of a step of `thm:fluctuation-coordinates`, `HistoryTests.exists_isStepReferenceFamily`, asks it),
there are constants of the construction, `γ` small, with a tube setting of at least one step which
has a history (so that neither quantifier below is vacuous), such that every tube setting of them
has run data of the tube with the hypotheses of `prop:history-regular` for numbers with which it
holds, and whose numbers satisfy the hypotheses of the step at every order of every history.

[WL] fixes the constants other than `γ` (Appendix A) and then takes `γ` small in the sense of
`thm:densities`, and the proof follows this order.  The constants other than `γ` are those of
`RunData.exists_eventually_isStepNumbers`.  The conditions `eq:gamma-conditions` and
`eq:gamma-depth` of `ParameterConstants` on `γ` hold for all small `γ`
(`PreCouplingConstants.eventually_exists_toParameterConstants`), and the tube setting with a history
is `ParameterConstants.exists_tubeSetting_isHistory`. -/
theorem RunData.exists_isStepNumbers [ConnectedSpace G.carrier] (hG : G.LieInput) {r : ℝ}
    (hr : G.IsLogRadius r) :
    ∃ (L' : ℕ) (PC' : ParameterConstants L'),
      (∃ S' : PC'.TubeSetting, 1 ≤ S'.k ∧ ∃ x, S'.tube.IsHistory S'.K S'.k x) ∧
      ∀ S' : PC'.TubeSetting, ∃ 𝔇 : RunData S'.cubeSystem G, S'.IsRunData 𝔇 ∧
        S'.HasRegularHistories 𝔇 ∧
        ∀ x, S'.tube.IsHistory S'.K S'.k x →
          ∀ n < S'.k, 𝔇.IsStepNumbers (S'.parameterSystem x).coupling n := by
  obtain ⟨L', C, hC⟩ := RunData.exists_eventually_isStepNumbers hG hr
  obtain ⟨γ, hγ, hrun⟩ := (C.eventually_exists_toParameterConstants
    (p := fun PC ↦ ∀ S' : PC.TubeSetting, ∃ 𝔇 : RunData S'.cubeSystem G, S'.IsRunData 𝔇 ∧
      S'.HasRegularHistories 𝔇 ∧ ∀ x, S'.tube.IsHistory S'.K S'.k x →
        ∀ n < S'.k, 𝔇.IsStepNumbers (S'.parameterSystem x).coupling n) hC).exists
  obtain ⟨S', -, hk, hx⟩ :=
    (C.toParameterConstants γ hγ).exists_tubeSetting_isHistory (le_refl 1)
  exact ⟨L', C.toParameterConstants γ hγ, ⟨S', hk.ge, hx⟩, hrun⟩

end WilsonLoop

end CoreLean
