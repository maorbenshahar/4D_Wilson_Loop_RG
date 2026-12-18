import CoreLean.WilsonLoop.Proof.HistoryDensity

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
  `c₁₀` of `prop:box-general`, which its hypotheses read.
* `ParameterConstants.TubeSetting.IsHistoryRegularNumbers`: the hypotheses of
  `prop:history-regular` on the numbers of the run of a tube.
* `MinimiserConstants.IsHistoryRegularConstants`: `prop:history-regular` holds with the numbers,
  for the numbers `K` of `thm:minimiser`, `M_c = L^{eMc}` and the numbers `O` of `lem:old-tests`.
* `ParameterConstants.TubeSetting.HasRegularHistories`: the run has the hypotheses of the
  proposition for numbers with which it holds.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_isHistoryRegularConstants`: **`prop:history-regular`**,
  the numbers exist (`sorry`).
* `ParameterConstants.TubeSetting.IsHistoryRegularNumbers.δ_le`: **`lem:cascade-factor`(i)** along
  the run, `δ̄_j ≤ δ̄_n` for `j ≤ n`.
* `ParameterConstants.TubeSetting.HasRegularHistories.historyRegular`: the data with a history of
  the run are regular in the layers (`HistoryTests.HistoryRegular`).
* `RunData.exists_isStepNumbers`: there are constants of the construction whose tubes have run
  data with the numbers of the steps and of `prop:history-regular` (`sorry`).

## Implementation notes

* **The numbers of the hypotheses.**  `C₃₄`, `C₃₅` belong to lemmata not yet formalised, and `c_h`
  is chosen in the proof of the proposition ("so small that ... the conditions of
  `lem:old-tests`, `lem:step-plaquettes` and `lem:join-plaquettes` ... hold").  So the proposition
  is the existence of numbers `HistoryRegularConstants` with `c_h, c₁₀ > 0` with which its
  conclusion holds for every run with its hypotheses (`IsHistoryRegularConstants`), and the run
  carries the hypotheses with such numbers (`HasRegularHistories`).  The existence is not vacuous:
  `c_h > 0` and `c₁₀ > 0`, and every hypothesis on the run holds for `γ` small.
* **`γ ≤ γ_Φ`.**  The Core's `γ_Φ` of `lem:cascade-factor` serves (i) and (ii) of the lemma;
  `prop:history-regular` reads (i), whose proof asks `γ ≤ e^{-p₀-r_F-1}`, which is the hypothesis
  here (`IsHistoryRegularNumbers.γ_le`).  The part (ii) is not formalised.
* **The orders.**  The hypotheses are asked at the orders of the tube, `n ≤ k` (`n < k` for those of
  a step); the Core asks the third condition of `eq:join-room` and those of `prop:box-background`
  at the orders at which the depth `N(n)` is defined, which is every order here
  (`CubeSystem.depth`).

## References

* Core, `prop:history-regular`, `lem:cascade-factor`, `eq:join-room`, `eq:relic-data-room`,
  `prop:box-background`, `lem:old-tests`.
-/

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The numbers which the hypotheses of `prop:history-regular` read** (Core): `c_h > 0` of the
proposition (`eq:join-room`), `C₃₄` of `lem:step-plaquettes` (through `K_b = 3 B₃ + 5 C₃₄ + 5`),
`C₃₅` of `lem:join-plaquettes`, `B₈` of `prop:free-data` (`eq:relic-data-room`) and `c₁₀ > 0` of
`prop:box-general` (the hypotheses `eq:box-smallness` of `prop:box-background`). -/
structure HistoryRegularConstants where
  /-- The number `c_h` of `eq:join-room`. -/
  ch : ℝ
  /-- The number `C₃₄` of `lem:step-plaquettes`. -/
  C₃₄ : ℝ
  /-- The number `C₃₅` of `lem:join-plaquettes`. -/
  C₃₅ : ℝ
  /-- The number `B₈` of `prop:free-data`. -/
  B₈ : ℝ
  /-- The number `c₁₀` of `prop:box-general`. -/
  c₁₀ : ℝ
  ch_pos : 0 < ch
  c₁₀_pos : 0 < c₁₀

/-- The number `K_b = 3 B₃ + 5 C₃₄ + 5` of `prop:history-regular`, for the number `B₃` of
`thm:minimiser`. -/
def HistoryRegularConstants.Kb (Hc : HistoryRegularConstants) (B₃ : ℝ) : ℝ :=
  3 * B₃ + 5 * Hc.C₃₄ + 5

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (Hc : HistoryRegularConstants)

/-- **The hypotheses of `prop:history-regular` on the numbers of the run of a tube** (Core): the
system is admissible with `p₀ ≥ 0` and `γ ≤ e^{-p₀-r_F-1}` (the bound which the proof of
`lem:cascade-factor`(i) asks of `γ ≤ γ_Φ`), the transport rule is `m`, the hypotheses of
`lem:old-tests` on the numbers hold at every step (`HistoryTests.OldTestsNumbers`), `R₁ ≥ 2`, and
at every order `n` the three conditions of `eq:join-room`,

`ε̄_n ≤ c_h`,  `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} δ̄_n ≤ ϑ_n`,
`4 C₃₅ (K_b + B₃) N(n)^{5/2} e^{-¼ δ₂ M R_n} ε̄_n ≤ ε_n`,

the hypotheses of `prop:box-background` (`κ_s ≤ ¼`, among those of `lem:old-tests`, `R_n ≥ L`,
and `eq:box-smallness`: `M^{16} ε_n ≤ c₁₀`, `M⁵ R_n ε_n ≤ c₁₀`), and `eq:relic-data-room`,
`5 B₈ M⁶ + 4 (1 + κ_s) M₀ ≤ 2^{7+r} L² (log ĝ_n⁻²)^{r_F}`, with the depth `N(n)` and the number
`M₀` of the operation of the order `n`. -/
structure IsHistoryRegularNumbers : Prop where
  /-- `p₀ ≥ 0`. -/
  p₀_nonneg : 0 ≤ PC.p₀
  /-- `γ ≤ e^{-p₀-r_F-1}` (`lem:cascade-factor`). -/
  γ_le : PC.γ ≤ Real.exp (-(PC.p₀ + PC.admissibleConstants.cascadeExponent L + 1))
  /-- The transport rule is `m`. -/
  usesMeanTransports : 𝔇.c.historyTests.UsesMeanTransports
  /-- The hypotheses of `lem:old-tests` on the numbers at every step. -/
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
  /-- `M^{16} ε_n ≤ c₁₀` (`eq:box-smallness`). -/
  box_smallness_one : ∀ n ≤ S.k, (S.cubeSystem.M : ℝ) ^ 16 * (𝔇.c.ε n).toReal ≤ Hc.c₁₀
  /-- `M⁵ R_n ε_n ≤ c₁₀` (`eq:box-smallness`). -/
  box_smallness_two : ∀ n ≤ S.k,
    (S.cubeSystem.M : ℝ) ^ 5 * S.cubeSystem.R n * (𝔇.c.ε n).toReal ≤ Hc.c₁₀
  /-- `5 B₈ M⁶ + 4 (1 + κ_s) M₀ ≤ 2^{7+r} L² (log ĝ_n⁻²)^{r_F}` (`eq:relic-data-room`). -/
  relic_data_room : ∀ n ≤ S.k,
    5 * Hc.B₈ * (S.cubeSystem.M : ℝ) ^ 6 + 4 * (1 + 𝔇.c.κs) * (𝔇.op n).M₀ ≤
      2 ^ (7 + PC.r) * (L : ℝ) ^ 2 *
        Real.log (S.ref n ^ (-2 : ℤ)) ^ PC.admissibleConstants.cascadeExponent L

end ParameterConstants.TubeSetting

/-- **The numbers of `prop:history-regular`** (Core) for the numbers `K` of `thm:minimiser`, the
block size `M_c = L^{eMc}` and the numbers `O` of `lem:old-tests`: for every tube setting and run
data of the tube (`TubeSetting.IsRunData`) with these numbers whose numbers satisfy the hypotheses
of the proposition with `Hc` (`TubeSetting.IsHistoryRegularNumbers`), data with a history are
regular in the layers with the constants `δ̄_j` of the run (`HistoryTests.HistoryRegular`). -/
def MinimiserConstants.IsHistoryRegularConstants {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryRegularConstants) : Prop :=
  ∀ {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G),
    HEq 𝔇.c.minimiser K → 𝔇.c.eMc = eMc → 𝔇.O = O → S.IsRunData 𝔇 →
      S.IsHistoryRegularNumbers 𝔇 Hc → 𝔇.c.historyTests.HistoryRegular 𝔇.δ

/-- **`prop:history-regular`** (Core, "Data with a History Are Regular in the Layers", (i)): for a
compact connected group, numbers `K` of `thm:minimiser` at which its conclusion holds, a block size
`M_c = L^{eMc}` and numbers `O` of `lem:old-tests` for them, there are numbers `c_h > 0`, `C₃₄`,
`C₃₅`, `B₈`, `c₁₀ > 0` with which the proposition holds (`IsHistoryRegularConstants`): along the
run of a tube whose numbers satisfy its hypotheses, the plaquettes of the data with a history of a
label of an order `m ≥ 1`, at which `χ_m(Ω_m)` does not vanish, are at most `δ̄_j` in every layer
`j ≤ m`.  The Core's `c_h` depends on `L` and `G` only.

`sorry`: the Core's proof is an induction on the formation of the label, through the steps
(`lem:old-tests`, `lem:step-plaquettes`) and the operations (`prop:box-background`,
`thm:minimiser`(i), `lem:join-plaquettes`); `lem:step-plaquettes` and `lem:join-plaquettes` are
not formalised.  The last sentence of the proposition (only some factors of `χ_m` nonvanishing)
is not included (`HistoryTests.HistoryRegular`). -/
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

/-- **Run data whose numbers satisfy the Core's hypotheses of the steps exist** (non-vacuity of
`RunData.IsStepNumbers`; [WL] `prop:construction-admissible`, `thm:densities`, Appendix A; Core
`thm:inductive` with `thm:minimiser`, `lem:old-tests`, `thm:step-identity`,
`prop:boundary-change`): for a gauge group with the Lie input and a log radius (Core
`lem:lie-algebra`, `lem:logarithm`), there are constants of the construction, `γ` small, with a
tube setting of at least one step which has a history (so that neither quantifier below is
vacuous), such that every tube setting of them has run data of the tube whose numbers satisfy the
hypotheses of the step at every order of every history, and those of `prop:history-regular`
(`HasRegularHistories`, with the numbers of
`MinimiserConstants.IsMinimalOrbit.exists_isHistoryRegularConstants`).  [WL] fixes the
constants other than `γ` (Appendix A) and then takes `γ` small in the sense of `thm:densities`;
`ParameterConstants` holds `γ` with the conditions `eq:gamma-conditions` and `eq:gamma-depth` on
it, so the constants are asked for together.  `sorry`: the numbers of `thm:minimiser` and
`lem:old-tests` for the group, and the smallness of `ε̂_n` against `c₈`, of the tail
`C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂_n` against `ϑ_n`, of the numbers of `prop:boundary-change` and of
those of `prop:history-regular` (`IsHistoryRegularNumbers`), at the couplings of a tube with `γ`
small, are not yet derived. -/
theorem _root_.CoreLean.WilsonLoop.RunData.exists_isStepNumbers (hG : G.LieInput) {r : ℝ}
    (hr : G.IsLogRadius r) :
    ∃ (L' : ℕ) (PC' : ParameterConstants L'),
      (∃ S' : PC'.TubeSetting, 1 ≤ S'.k ∧ ∃ x, S'.tube.IsHistory S'.K S'.k x) ∧
      ∀ S' : PC'.TubeSetting, ∃ 𝔇 : RunData S'.cubeSystem G, S'.IsRunData 𝔇 ∧
        S'.HasRegularHistories 𝔇 ∧ ∀ x, S'.tube.IsHistory S'.K S'.k x →
          ∀ n < S'.k, 𝔇.IsStepNumbers (S'.parameterSystem x).coupling n := by
  -- the numbers of `prop:history-regular`, with which the run is to be chosen
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_isHistoryRegularConstants
  sorry

variable {S 𝔇} {Hc : HistoryRegularConstants}

/-- The reference couplings increase along the tube: `ĝ_j ≤ ĝ_n` for `j ≤ n`. -/
theorem ref_le_ref {j n : ℕ} (hjn : j ≤ n) : S.ref j ≤ S.ref n :=
  S.tube.ref_anti (Nat.sub_le_sub_left hjn S.K)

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
`prop:history-regular`(i), `HistoryTests.HistoryRegular` with the constants `δ̄_j` of the run). -/
theorem HasRegularHistories.historyRegular (hR : S.IsRunData 𝔇) (h : S.HasRegularHistories 𝔇) :
    𝔇.c.historyTests.HistoryRegular 𝔇.δ :=
  let ⟨_, hc, hn⟩ := h
  hc S 𝔇 HEq.rfl rfl rfl hR hn

/-- **`δ̄_j ≤ δ̄_n` for `j ≤ n` along the run** (Core `lem:cascade-factor`(i)). -/
theorem HasRegularHistories.δ_le (hR : S.IsRunData 𝔇) (h : S.HasRegularHistories 𝔇) {j n : ℕ}
    (hjn : j ≤ n) : 𝔇.δ j ≤ 𝔇.δ n :=
  let ⟨_, _, hn⟩ := h
  hn.δ_le hR hjn

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
