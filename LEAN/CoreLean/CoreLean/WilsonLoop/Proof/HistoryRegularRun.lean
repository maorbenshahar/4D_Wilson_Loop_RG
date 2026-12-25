module

public import CoreLean.WilsonLoop.Proof.CascadeSmallness
public import CoreLean.WilsonLoop.Proof.RunDataExist
public import CoreLean.WilsonLoop.Proof.RunNumbers
public import CoreLean.WilsonLoop.Core.ChainMembers
public import CoreLean.WilsonLoop.Core.HistoryRegularInduction

/-!
# Data with a history are regular along the run of a tube — `prop:history-regular`

The step of a term (Core `lem:step-term`) asks that the data of the term be regular on `W⁺` with
the constant `δ̄_n`, which the Core takes from `prop:history-regular`(i): data with a history are
regular in every layer `j` with the constant `δ̄_j` of `lem:cascade-factor`, and `δ̄_j ≤ δ̄_n` for
`j ≤ n` (`lem:cascade-factor`(i)).  The proposition holds for an admissible system of parameters
with `p₀ ≥ 0` and `γ ≤ γ_Φ`, the hypotheses of `lem:old-tests` on the numbers, `R₁ ≥ 2`, the
conditions `eq:join-room` and `eq:relic-data-room`, and the hypotheses of `prop:box-background`.
This file states these hypotheses for the run of a tube, and the proposition in the form of the
existence of its numbers, as `lem:old-tests` is stated (`MinimiserConstants.IsOldTestsConstants`),
and proves that the runs of the construction have the hypotheses for all small `γ`.

## Main definitions

* `CoreLean.WilsonLoop.HistoryRegularConstants`: the numbers `c_h` of `prop:history-regular`,
  `C₃₄` of `lem:step-plaquettes`, `C₃₅` of `lem:join-plaquettes`, `B₈` of `prop:free-data`, the
  bound `a_∘` of `a_⋆` (`eq:a-star`) and `c₁₀(a_⋆)` of `prop:box-general`, which its hypotheses
  read.
* `ParameterConstants.TubeSetting.IsHistoryRegularNumbers`: the hypotheses of
  `prop:history-regular` on the numbers of the run of a tube.
* `MinimiserConstants.IsHistoryRegularConstants`: `prop:history-regular` holds with the numbers,
  for the numbers `K` of `thm:minimiser`, `M_c = L^{eMc}` and the numbers `O` of `lem:old-tests`.
* `MinimiserConstants.HasHistoryRegularConstants`: for `K` and `M_c` there is a bound `a_∘` with
  which there are such numbers for every `O`.
* `MinimiserConstants.IsOperationHistoryRegularConstants`: the operations keep the part (i) of
  the proposition with the numbers, the step of the induction of the Core which is open.
* `MinimiserConstants.IsHistoryThreshold` records the bound on `a_∘` from the `C_s a^v_1`
  entry of `eq:a-star` and the estimates of `lem:localised-background` at that threshold.
* `ParameterConstants.TubeSetting.HasRegularHistories`: the run has the hypotheses of the
  proposition for numbers with which it holds.

## Main statements

* `ParameterConstants.TubeSetting.IsHistoryRegularNumbers.newLayerBound`: the tests of a step of
  the run bound its new layer by `δ̄_{n+1}`; so the data with a history of the run are regular in
  the layers if the operations keep this
  (`IsHistoryRegularNumbers.historyRegular_of_forall_operation`,
  `MinimiserConstants.IsOperationHistoryRegularConstants.isHistoryRegularConstants`).
* `MinimiserConstants.eventually_hasOperationHistoryRegularConstants`: the operations keep the
  part (i) for `K` beyond some thresholds and every large `M_c` (`sorry`).
* `MinimiserConstants.eventually_hasHistoryRegularConstants`: **`prop:history-regular`**, the
  numbers exist for `K` beyond some thresholds and every large `M_c`;
  `ZeroCouplingSetting.exists_eventually_hasHistoryRegularConstants`: so they do at the settings of
  the construction of [WL].
* `MinimiserConstants.IsLocalisedBackgroundConstants.withACirc` and
  `MinimiserConstants.IsHistoryRegularConstants.exists_of_le` restrict the two sets of
  estimates to a smaller positive threshold.
* `MinimiserConstants.HasHistoryRegularConstants.exists_isHistoryThreshold` chooses a common
  threshold before the numbers `O` of `lem:old-tests`.
* `PreCouplingConstants.eventually_isHistoryRegularNumbers`: for constants chosen before `γ` which
  fit the numbers of the Core, the hypotheses of the proposition on the numbers hold for all small
  `γ`; so the runs have them for numbers with which the proposition holds, if `a_⋆ ≤ a_∘`
  (`PreCouplingConstants.eventually_hasRegularHistories`).
* `RunData.exists_isStepNumbers`: there are constants of the construction whose tubes have such run
  data, with a tube setting which has a history.  The run data of the construction of [WL] itself
  are obtained in `Proof/RunFamily.lean` (`PreCouplingConstants.eventually_exists_isWLRun`).
* `ParameterConstants.TubeSetting.IsHistoryRegularNumbers.δ_le`: **`lem:cascade-factor`(i)** along
  the run, `δ̄_j ≤ δ̄_n` for `j ≤ n`.
* `ParameterConstants.TubeSetting.HasRegularHistories.historyRegular`: the data with a history of
  the run are regular in the layers (`HistoryNumbers.HistoryRegular`).

## Implementation notes

* **The numbers of the hypotheses.**  `C₃₄`, `C₃₅` belong to lemmata not yet formalised, and `c_h`
  is chosen in the proof of the proposition ("so small that ... the conditions of
  `lem:old-tests`, `lem:step-plaquettes` and `lem:join-plaquettes` ... hold").  So the proposition
  is the existence of numbers `HistoryRegularConstants` with `c_h > 0`, `a_∘ > 0` and
  `c₁₀(a) > 0` for `0 < a ≤ a_∘` with which its conclusion holds for every run with its hypotheses
  (`IsHistoryRegularConstants`), and the run carries the hypotheses with such numbers
  (`HasRegularHistories`).
* **The range of `a_⋆`.**  The Core's operation has a constant `a_⋆` with `0 < a_⋆ ≤ a_∘` (the
  remark after `eq:a-star`), and `prop:box-general` and the proposition are stated for it.  The
  number `a_∘` depends on `L` and `G` only, through the numbers of `thm:minimiser`, `M_c` and those
  of the results of the Core.
  `MinimiserConstants.HasHistoryRegularConstants.exists_isHistoryThreshold` chooses
  `HistoryRegularConstants.aCirc` before `O` of `lem:old-tests`. This threshold may be smaller than
  the value in `eq:a-star`. The bound is a hypothesis of the proposition
  (`IsHistoryRegularNumbers.aStar_le`).
* **`γ ≤ γ_Φ`.**  The Core's `γ_Φ` of `lem:cascade-factor` is a number for which the parts (i)
  and (ii) of the lemma hold.  The proof of (i) asks `γ ≤ e^{-p₀-r_F-1}`, which is the hypothesis
  `IsHistoryRegularNumbers.γ_le` (and gives `δ̄_j ≤ δ̄_n`, `IsHistoryRegularNumbers.δ_le`); the
  conclusions of (ii), the bounds `eq:cascade-factor-bounds` at the orders at which `N₀(n)` is
  defined (`AdmissibleConstants.CascadeFactorBounds`), are the hypothesis
  `IsHistoryRegularNumbers.cascadeFactorBounds`, which the proof of the proposition reads at the
  operations.  `L₀ = 2`, as in the Core.  That both hold along the tubes for small `γ` is part of
  `PreCouplingConstants.eventually_isHistoryRegularNumbers`.
* **The orders.**  The hypotheses are asked at the orders of the tube, `n ≤ k` (`n < k` for those of
  a step); the Core asks the third condition of `eq:join-room` and those of `prop:box-background`
  at the orders at which the depth `N(n)` is defined, which is every order here
  (`CubeSystem.depth`).
* **The run.**  The results along a run which need the regularity take `HasRegularHistories` as a
  hypothesis (ledger #889).  The run data of the construction have it, by
  `eventually_hasHistoryRegularConstants` and the smallness of `γ`
  (`PreCouplingConstants.eventually_exists_isWLRun`).
* **The order of the constants.**  The Core bounds the data of the relic regions by
  `prop:box-background`(i), which rests on `prop:free-data`.  The numbers of `prop:free-data` exist
  for `K` beyond some thresholds and `M_c` large after them
  (`exists_isFreeDataConstants_isCriticalClosedConstants`), so the proposition is stated in the
  same order (`MinimiserConstants.orbitRegime`).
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
  `def:history`(iii)(c), `lem:two-minimisers`, `eq:a-star`, `lem:localised-background`.
-/

@[expose] public section

open scoped ENNReal Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The numbers which the hypotheses of `prop:history-regular` read** (Core): `c_h > 0` of the
proposition (`eq:join-room`), `C₃₄` of `lem:step-plaquettes` (through `K_b = 3 B₃ + 5 C₃₄ + 5`),
`C₃₅` of `lem:join-plaquettes`, `B₈` of `prop:free-data` (`eq:relic-data-room`), the bound
`a_∘ > 0` of the constant `a_⋆` of the operation (`eq:a-star` and the remark after it), and
`c₁₀ > 0` of `prop:box-general` (the hypotheses `eq:box-smallness` of `prop:box-background`), which
depends on `a_⋆` (and on `L` and `G`) and is a number of the Core for `0 < a_⋆ ≤ a_∘` only. -/
structure HistoryRegularConstants where
  /-- The number `c_h` of `eq:join-room`. -/
  ch : ℝ
  /-- The number `C₃₄` of `lem:step-plaquettes`. -/
  C₃₄ : ℝ
  /-- The number `C₃₅` of `lem:join-plaquettes`. -/
  C₃₅ : ℝ
  /-- The number `B₈` of `prop:free-data`. -/
  B₈ : ℝ
  /-- The bound `a_∘` of `a_⋆` (`eq:a-star`). -/
  aCirc : ℝ
  /-- The number `c₁₀` of `prop:box-general`, as a function of `a_⋆`; its values off `(0, a_∘]` have
  no meaning. -/
  c₁₀ : ℝ → ℝ
  ch_pos : 0 < ch
  aCirc_pos : 0 < aCirc
  c₁₀_pos : ∀ a, 0 < a → a ≤ aCirc → 0 < c₁₀ a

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
`a_⋆ ≤ a_∘` for the constant of the operation, and `eq:box-smallness`: `M^{16} ε_n ≤ c₁₀(a_⋆)`,
`M⁵ R_n ε_n ≤ c₁₀(a_⋆)`), and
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
  /-- `a_⋆ ≤ a_∘` (the remark after `eq:a-star`). -/
  aStar_le : ∀ n ≤ S.k, (𝔇.op n).aStar ≤ Hc.aCirc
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

/-- Numbers of `prop:history-regular` for `K`, `M_c` and `O` are numbers of the proposition for the
numbers of run data which have them (`RunData.HasPreCouplingNumbers`). -/
theorem RunData.HasPreCouplingNumbers.isHistoryRegularConstants {C : CubeSystem}
    {𝔇 : RunData C G} {r : ℝ} {K : MinimiserConstants G r C.L} {eMc : ℕ} {O : OldTestsConstants}
    (h : 𝔇.HasPreCouplingNumbers K eMc O) {Hc : HistoryRegularConstants}
    (hHc : K.IsHistoryRegularConstants eMc O Hc) :
    𝔇.c.minimiser.IsHistoryRegularConstants 𝔇.c.eMc 𝔇.O Hc :=
  h.transport (p := fun _ _ K eMc O ↦ K.IsHistoryRegularConstants eMc O Hc)
    (hr := h.r_eq ▸ 𝔇.c.hr) hHc

/-- **There are numbers of `prop:history-regular` for `K` and `M_c = L^{eMc}`** (Core): a bound
`a_∘ > 0` (`eq:a-star`) independent of the numbers `O` of `lem:old-tests`, and for every such `O`
numbers `c_h > 0`, `C₃₄`, `C₃₅`, `B₈` and `c₁₀(a) > 0` for `0 < a ≤ a_∘` with which the proposition
holds (`IsHistoryRegularConstants`).  It holds for `K` beyond some thresholds and every large `M_c`
(`eventually_hasHistoryRegularConstants`). -/
def MinimiserConstants.HasHistoryRegularConstants {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) : Prop :=
  ∃ aCirc : ℝ, 0 < aCirc ∧ ∀ O, K.IsOldTestsConstants hr hG eMc O →
    ∃ Hc : HistoryRegularConstants, Hc.aCirc = aCirc ∧ K.IsHistoryRegularConstants eMc O Hc

/-! ### The steps of the induction along the run -/

/-- **`2^{7+r} L² (log ĝ_l⁻²)^{r_F} ≥ 4`** for `L ≥ 1` and `log ĝ_l⁻² ≥ 1`: `r ≥ 2`. -/
theorem AdmissibleConstants.four_le_cascadeFactor (a : AdmissibleConstants) {L : ℕ}
    {ĝ : ℕ → ℝ} {l : ℕ} (hL : 1 ≤ L) (hy : 1 ≤ Real.log (ĝ l ^ (-2 : ℤ))) :
    4 ≤ a.cascadeFactor L ĝ l := by
  have h₁ : (4 : ℝ) ≤ 2 ^ (7 + a.r) :=
    (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℝ)).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [a.two_le_r]))
  have h₂ : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hL)
  have h₃ : 1 ≤ Real.log (ĝ l ^ (-2 : ℤ)) ^ a.cascadeExponent L :=
    Real.one_le_rpow hy (AdmissibleConstants.cascadeExponent_nonneg L)
  rw [AdmissibleConstants.cascadeFactor, AdmissibleConstants.cascadeCoeff,
    WilsonLoop.cascadeCoeff]
  calc (4 : ℝ) ≤ 2 ^ (7 + a.r) := h₁
    _ ≤ 2 ^ (7 + a.r) * (L : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) h₂
    _ ≤ _ := le_mul_of_one_le_right (by positivity) h₃

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
  {Hc : HistoryRegularConstants}

/-- **`2 (1 + κ_s) ε_j ≤ δ̄_j` along the run** (Core, the proof of `prop:history-regular`, "The top
layer": `2 (1 + κ_s) ε_n ≤ δ̄_n`), for `κ_s ≤ 1`: the factor of the cascade is at least `4`. -/
theorem IsRunData.two_mul_one_add_κs_mul_toReal_ε_le (h : S.IsRunData 𝔇) (hκ : 𝔇.c.κs ≤ 1)
    (j : ℕ) : 2 * ((1 + 𝔇.c.κs) * (𝔇.c.ε j).toReal) ≤ 𝔇.δ j := by
  rw [h.toReal_ε, h.δ_eq, AdmissibleConstants.cascadeThreshold]
  have hε := couplingThreshold_nonneg (p := PC.p₀) PC.A₀_pos.le (S.ref_pos j).le
    (zero_le_two.trans (S.two_le_log_ref j))
  have hF := PC.admissibleConstants.four_le_cascadeFactor (L := L)
    (le_trans (by norm_num) (S.cubeSystem_L ▸ 𝔇.hL)) (one_le_two.trans (S.two_le_log_ref j))
  change 2 * ((1 + 𝔇.c.κs) * couplingThreshold PC.A₀ PC.p₀ (S.ref j)) ≤
    PC.admissibleConstants.cascadeFactor L S.ref j * couplingThreshold PC.A₀ PC.p₀ (S.ref j)
  nlinarith [𝔇.c.κs]

/-- **The tests of the steps of the run bound their new layers by `δ̄_{n+1}`**
(`HistoryTests.NewLayerBound`; Core, the proof of `prop:history-regular`, "The top layer"): the
numbers of the tests are those of `thm:minimiser`
(`MinimiserConstants.parameterBounds_cubeTestParams`), `R_{n+1} ≥ L ≥ 28`, the hypotheses of
`lem:old-tests` on the numbers hold, and `2 (1 + κ_s) ε_{n+1} ≤ δ̄_{n+1}`. -/
theorem IsHistoryRegularNumbers.newLayerBound (hR : S.IsRunData 𝔇)
    (h : S.IsHistoryRegularNumbers 𝔇 Hc) {n : ℕ} (hn : n < S.k) :
    𝔇.c.historyTests.NewLayerBound n 𝔇.δ := by
  have hnum := h.oldTestsNumbers n hn
  have hP : 𝔇.c.cubeTest.ParameterBounds :=
    𝔇.c.minimiser.parameterBounds_cubeTestParams 𝔇.c.hr 𝔇.c.hG rfl 𝔇.c.R₂_mul_M₁_le
      hnum.eMc_le_eM₂
  exact
    { M₁_le := hP.M₁_le
      eMc_le_eM₂ := hnum.eMc_le_eM₂
      seven_le_R := le_trans (by have := S.cubeSystem_L ▸ 𝔇.hL; omega) (h.L_le_R (n + 1) hn)
      κs_pos := hnum.κs_pos
      ε_ne_zero := hnum.ε_succ_ne_zero
      ε_ne_top := hnum.ε_succ_ne_top
      small := .inr ⟨hP.a₀v_nonneg, hP.a₀v_le⟩
      le_δ := hR.two_mul_one_add_κs_mul_toReal_ε_le (hnum.κs_le.trans (by norm_num)) (n + 1) }

/-- **`prop:history-regular`(i) along the run from its case of the operations** (Core, the proof of
the proposition, "The first step", "A step from an order `n ≥ 1`"): for run data with the hypotheses
of the proposition, data with a history are regular in the layers with the constants `δ̄_j` if every
operation of an order `n ≥ 1` keeps the part (i).  At the first step `lem:old-tests`(i) at `n = 0`
(`OldTestsConstants.PlaquetteTestsHold`, from the numbers `O` of the run) bounds the layer `0` by
`ε₀ ≤ δ̄_0`; at every step the tests of the step bound the new layer (`newLayerBound`)
(`HistoryNumbers.historyRegular_of_forall_operation`). -/
theorem IsHistoryRegularNumbers.historyRegular_of_forall_operation
    (hR : S.IsRunData 𝔇) (h : S.IsHistoryRegularNumbers 𝔇 Hc)
    (hop : ∀ ⦃n : ℕ⦄ (ℓ : Label S.cubeSystem n) (f : ℓ.Formation), 1 ≤ n →
      f.HistoryRegularAt 𝔇.c.historyNumbers 𝔇.δ → ∀ (ρ : ℓ.RChoice)
        (hLR : 27 < S.cubeSystem.L * S.cubeSystem.R n),
        (f.operation ρ hLR).HistoryRegularAt 𝔇.c.historyNumbers 𝔇.δ) :
    𝔇.c.historyNumbers.HistoryRegular 𝔇.δ := by
  have hU : 𝔇.c.historyTests.UsesMinimiserConstants 𝔇.c.minimiser 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc :=
    ⟨rfl, 𝔇.c.heMc, 𝔇.c.cubeTest_eq_cubeTestParams⟩
  have hO := (hR.isOldTestsConstants.holds _ _ hU
    h.usesMeanTransports.usesAxialOrMeanTransports).toPlaquetteTestsHold
  refine HistoryNumbers.historyRegular_of_forall_operation (O := 𝔇.O) hO
    (fun hk ↦ h.oldTestsNumbers 0 hk) ?_ h.two_le_R_one (fun n hn ↦ h.newLayerBound hR hn) hop
  change 𝔇.c.ε 0 ≤ _
  rw [hR.ε_eq, hR.δ_eq]
  exact ENNReal.ofReal_le_ofReal (PC.admissibleConstants.couplingThreshold_le_cascadeThreshold
    (L := L) (le_trans (by norm_num) (S.cubeSystem_L ▸ 𝔇.hL)) (S.ref_pos 0)
    (one_le_two.trans (S.two_le_log_ref 0)))

end ParameterConstants.TubeSetting

/-- **The operations keep `prop:history-regular`(i)** (Core, the proof of `prop:history-regular`,
"An operation of an order `n`: the data") for the numbers `K` of `thm:minimiser`, the block size
`M_c = L^{eMc}`, the numbers `O` of `lem:old-tests` and `Hc`: along the run of every tube whose
numbers satisfy the hypotheses of the proposition with `Hc`, if the data with a history of a
formation `f` of a label of an order `n ≥ 1` are regular in the layers wherever `χ_n(Ω_n) ≠ 0`
(`Label.Formation.HistoryRegularAt`), so are the data with a history of the formation which
operates on it with a choice `ρ` of regions.  With the steps
(`IsHistoryRegularNumbers.historyRegular_of_forall_operation`) this is the induction of the Core
(`IsOperationHistoryRegularConstants.isHistoryRegularConstants`). -/
def MinimiserConstants.IsOperationHistoryRegularConstants {r : ℝ} {L : ℕ}
    (K : MinimiserConstants G r L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryRegularConstants) : Prop :=
  ∀ {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G),
    HEq 𝔇.c.minimiser K → 𝔇.c.eMc = eMc → 𝔇.O = O → S.IsRunData 𝔇 →
      S.IsHistoryRegularNumbers 𝔇 Hc → ∀ ⦃n : ℕ⦄ (ℓ : Label S.cubeSystem n) (f : ℓ.Formation),
        1 ≤ n → f.HistoryRegularAt 𝔇.c.historyNumbers 𝔇.δ → ∀ (ρ : ℓ.RChoice)
          (hLR : 27 < S.cubeSystem.L * S.cubeSystem.R n),
          (f.operation ρ hLR).HistoryRegularAt 𝔇.c.historyNumbers 𝔇.δ

/-- **The induction of `prop:history-regular`** (Core): numbers with which the operations keep the
part (i) are numbers of the proposition; the first step and the steps are proved
(`ParameterConstants.TubeSetting.IsHistoryRegularNumbers.historyRegular_of_forall_operation`). -/
theorem MinimiserConstants.IsOperationHistoryRegularConstants.isHistoryRegularConstants
    {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryRegularConstants} (h : K.IsOperationHistoryRegularConstants eMc O Hc) :
    K.IsHistoryRegularConstants eMc O Hc := fun S 𝔇 hK he hO hR hH ↦
  hH.historyRegular_of_forall_operation hR (h S 𝔇 hK he hO hR hH)

/-- **The operations keep `prop:history-regular`(i) for numbers beyond some thresholds** (Core, the
proof of `prop:history-regular`, "An operation of an order `n`: the data"): for a compact connected
group and `L ≥ 28`, the numbers `K` of `thm:minimiser` beyond some thresholds and every large block
size `M_c = L^{eMc}`, there is a bound `a_∘ > 0` (`eq:a-star`) independent of the numbers `O` of
`lem:old-tests`, and for every such `O` numbers `Hc` with which the operations keep the part (i)
(`IsOperationHistoryRegularConstants`).

`sorry`: the Core's argument bounds the plaquettes of the new data of an operation in three
regions.  On the layers below the order and away from the new regions the data are those of the
formation operated on.  In the treated regions the new background is the member `U_n` of the chain
(`def:chain-members`(iii)), regular by `prop:chain-regular`, and the term of the construction is
regular on `W⁺` (`thm:minimiser`(i)).  In the relic regions `Y^{∼-6}` the data are bounded by the
clause (iii)(c) of `def:history` through `prop:box-background`(i): `(5 B₈ M⁶ + 4 (1 + κ_s) M₀) ε_n
≤ δ̄_n` (`eq:relic-data-room`).  `lem:step-plaquettes` and `lem:join-plaquettes` are not used here:
they serve the background bounds of the part (ii). -/
theorem MinimiserConstants.eventually_hasOperationHistoryRegularConstants
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∃ aCirc : ℝ, 0 < aCirc ∧
      ∀ O, K.IsOldTestsConstants hr hG eMc O → ∃ Hc : HistoryRegularConstants,
        Hc.aCirc = aCirc ∧ K.IsOperationHistoryRegularConstants eMc O Hc := by
  -- The terms of the construction are regular on `W⁺` (`thm:minimiser`(i)).
  have _ := @Density.StepData.IsConstruction.isRegularData_term_step
  -- The numbers of the box bound the data of the relic regions (`prop:box-background`(i)).
  have _ := eventually_nonempty_boxConstants (hr := hr) (hG := hG) hL
  -- the sequence of the new label of an operation is a sequence of domains: it is the new
  -- sequence of the chain (lem:chain-sequences(i))
  have _ := @Label.AreSmallOld.rLabel_toDomainSeq_eq_chainNewSeq
  -- the new background of a treated term is the member `U_n` of the chain (def:chain-members(iii)),
  -- whose regularity prop:chain-regular gives
  have _ := @Label.RChoice.chainNewMember
  sorry

/-- **`prop:history-regular`** (Core, "Data with a History Are Regular in the Layers", (i)): for a
compact connected group and `L ≥ 28`, the numbers `K` of `thm:minimiser` beyond some thresholds
(`MinimiserConstants.orbitRegime`) and every block size `M_c = L^{eMc}` which is large in terms of
`K`, there is a bound `a_∘ > 0` (`eq:a-star`) independent of the numbers `O` of
`lem:old-tests`. For every such `O` there are numbers `c_h > 0`, `C₃₄`, `C₃₅`, `B₈` and
`c₁₀(a) > 0` for `0 < a ≤ a_∘`, with which the proposition holds
(`HasHistoryRegularConstants`, `IsHistoryRegularConstants`): along the run of a tube whose numbers
satisfy its hypotheses, the plaquettes of the data with a history of a label of an order `m ≥ 1`, at
which `χ_m(Ω_m)` does not vanish, are at most `δ̄_j` in every layer `j ≤ m`.  The Core's `c_h`
depends on `L` and `G` only.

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
empty).  It is used by the runs through `PreCouplingConstants.eventually_hasRegularHistories`.

The proof is the Core's induction on the formation of the label
(`IsOperationHistoryRegularConstants.isHistoryRegularConstants`): the first step and the steps are
proved (`lem:old-tests`, the tests of a step bound its new layer); the operations are the named
`eventually_hasOperationHistoryRegularConstants`.  The part (i) does not use `lem:step-plaquettes`
and `lem:join-plaquettes`, which serve the background bounds of the part (ii).  The last sentence
of the proposition (only some factors of `χ_m` nonvanishing) is not included
(`HistoryNumbers.HistoryRegular`). -/
theorem MinimiserConstants.eventually_hasHistoryRegularConstants
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop,
      K.HasHistoryRegularConstants hr hG eMc := by
  filter_upwards [eventually_hasOperationHistoryRegularConstants hr hG hL] with K hK
  filter_upwards [hK] with eMc ⟨aCirc, ha, h⟩
  refine ⟨aCirc, ha, fun O hO ↦ ?_⟩
  obtain ⟨Hc, he, hc⟩ := h O hO
  exact ⟨Hc, he, hc.isHistoryRegularConstants⟩

/-- **The numbers of `prop:history-regular` exist at the settings of the construction** (Core; [WL]
`app:constants`, stage 2) for every block size `M_c` beyond a function `f` of the log radius and the
numbers of `thm:minimiser`. -/
theorem ZeroCouplingSetting.exists_eventually_hasHistoryRegularConstants (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ f : (Σ r, MinimiserConstants G r L) → ℕ, ∀ᶠ P in wlRegime G L, ∀ eMc ≥ f ⟨P.r, P.K⟩,
      P.K.HasHistoryRegularConstants P.isLogRadius G.lieInput_of_compactSpace eMc := by
  by_cases hL : 28 ≤ L
  · exact exists_eventually_of_orbitRegime fun _ hr ↦
      MinimiserConstants.eventually_hasHistoryRegularConstants hr _ hL
  · exact ⟨0, .of_forall fun P ↦ absurd P.twentyEight_le_L hL⟩

namespace MinimiserConstants

variable {r : ℝ} {L : ℕ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {K : MinimiserConstants G r L} {eMc : ℕ}

/-- Two properties of the threshold `a_∘` of Core `lem:two-minimisers`. The entry `C_s a^v_1`
in the minimum in `eq:a-star` gives `a ≤ a^v_1 / (8 B₃)`, and `lem:localised-background` holds
with threshold `a`. The predicate does not impose the full formula of `eq:a-star`. -/
def IsHistoryThreshold (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (eMc : ℕ) (a : ℝ) : Prop :=
  a ≤ K.a₁v / (8 * K.B₃) ∧ ∃ B : LocalisedBackgroundConstants,
    K.IsLocalisedBackgroundConstants hr hG eMc B ∧ B.aCirc = a

/-- Any smaller positive threshold also works for Core `lem:localised-background`. At the
new endpoint the bound `ρ(0)` in the moved-average estimate decreases as well. -/
theorem IsLocalisedBackgroundConstants.withACirc {B : LocalisedBackgroundConstants}
    (hB : K.IsLocalisedBackgroundConstants hr hG eMc B) {a : ℝ} (ha : 0 < a) (hle : a ≤ B.aCirc) :
    K.IsLocalisedBackgroundConstants hr hG eMc { B with aCirc := a, aCirc_pos := ha } where
  mixedDataRegular := hB.mixedDataRegular.mono hle
  comparison := hB.comparison.mono hle le_rfl le_rfl le_rfl le_rfl
  movedAverage := hB.movedAverage.mono hle
    (B.ρ_mono_left (mul_le_mul_of_nonneg_left hle K.B₃_nonneg) 0)

/-- Restrict the range of `a_⋆` in Core `prop:history-regular`. Only the upper bound of the
operation changes. The values of `c₁₀` at the remaining arguments are unchanged. -/
theorem IsHistoryRegularConstants.exists_of_le {O : OldTestsConstants}
    {Hc : HistoryRegularConstants} (h : K.IsHistoryRegularConstants eMc O Hc)
    {a : ℝ} (ha : 0 < a) (hle : a ≤ Hc.aCirc) :
    ∃ H : HistoryRegularConstants, H.aCirc = a ∧ K.IsHistoryRegularConstants eMc O H := by
  let H := { Hc with
    aCirc := a
    aCirc_pos := ha
    c₁₀_pos := fun x hx hx' ↦ Hc.c₁₀_pos x hx (hx'.trans hle) }
  refine ⟨H, rfl, ?_⟩
  intro PC S 𝔇 hK he hO hR hn
  exact h S 𝔇 hK he hO hR { hn with aStar_le := fun n hₙ ↦ (hn.aStar_le n hₙ).trans hle }

/-- A smaller threshold serves too (`IsLocalisedBackgroundConstants.withACirc`). -/
theorem IsHistoryThreshold.of_le {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc : ℕ} {a a' : ℝ} (h : K.IsHistoryThreshold hr hG eMc a) (ha' : 0 < a')
    (hle : a' ≤ a) : K.IsHistoryThreshold hr hG eMc a' := by
  obtain ⟨h₁, B, hB, rfl⟩ := h
  exact ⟨hle.trans h₁, _, hB.withACirc ha' hle, rfl⟩

/-- Choose `a_∘` before the numbers of `lem:old-tests`, for both `lem:localised-background` and
`prop:history-regular` (Core `eq:a-star`). For a given `M_c` the existence of any admissible
old-test numbers supplies localised background estimates. Take a common smaller threshold
once, independently of the subsequent choice of `O`. The history estimates are the hypothesis
(`eventually_hasHistoryRegularConstants`). -/
theorem HasHistoryRegularConstants.exists_isHistoryThreshold
    (h : K.HasHistoryRegularConstants hr hG eMc) :
    ∃ aCirc : ℝ, 0 < aCirc ∧ ∀ O, K.IsOldTestsConstants hr hG eMc O →
      K.IsHistoryThreshold hr hG eMc aCirc ∧
        ∃ Hc : HistoryRegularConstants, Hc.aCirc = aCirc ∧
          K.IsHistoryRegularConstants eMc O Hc := by
  by_cases hex : ∃ B, K.IsLocalisedBackgroundConstants hr hG eMc B
  · obtain ⟨B, hB⟩ := hex
    obtain ⟨a, ha, h⟩ := h
    let t := min (min a B.aCirc) (K.a₁v / (8 * K.B₃))
    have ht : 0 < t := lt_min (lt_min ha B.aCirc_pos)
      (div_pos K.a₁v_pos (mul_pos (by norm_num) (zero_lt_one.trans_le K.one_le_B₃)))
    have hle : t ≤ min a B.aCirc := min_le_left _ _
    have hthreshold : K.IsHistoryThreshold hr hG eMc t :=
      ⟨min_le_right _ _, _, hB.withACirc ht (hle.trans (min_le_right _ _)), rfl⟩
    refine ⟨t, ht, fun O hO ↦ ⟨hthreshold, ?_⟩⟩
    obtain ⟨Hc, heq, hHc⟩ := h O hO
    exact hHc.exists_of_le ht ((hle.trans (min_le_left _ _)).trans_eq heq.symm)
  · refine ⟨1, one_pos, fun O hO ↦ ?_⟩
    obtain ⟨B, hB, -⟩ := hO.isC₈Choice.exists_three_mul_le_aCirc
    exact (hex ⟨B, hB⟩).elim

end MinimiserConstants

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)

/-- **The run has the hypotheses of `prop:history-regular`** (Core) with numbers with which the
proposition holds for the numbers of `thm:minimiser`, `M_c` and the numbers `O` of the run
(`MinimiserConstants.IsHistoryRegularConstants`, `IsHistoryRegularNumbers`), with the threshold
`a_∘` of `lem:localised-background` for the same minimiser and block size. -/
def HasRegularHistories : Prop :=
  ∃ Hc : HistoryRegularConstants,
    𝔇.c.minimiser.IsHistoryThreshold 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc Hc.aCirc ∧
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
  let ⟨_, _, hc, hn⟩ := h
  hc S 𝔇 HEq.rfl rfl rfl hR hn

/-- **`δ̄_j ≤ δ̄_n` for `j ≤ n` along the run** (Core `lem:cascade-factor`(i)). -/
theorem HasRegularHistories.δ_le (hR : S.IsRunData 𝔇) (h : S.HasRegularHistories 𝔇) {j n : ℕ}
    (hjn : j ≤ n) : 𝔇.δ j ≤ 𝔇.δ n :=
  let ⟨_, _, _, hn⟩ := h
  hn.δ_le hR hjn

end ParameterConstants.TubeSetting

namespace PreCouplingConstants

variable {L : ℕ} {C : PreCouplingConstants L} {rG : ℝ} {K : MinimiserConstants G rG L}
  {hrG : G.IsLogRadius rG} {hG : G.LieInput} {eMc : ℕ} {Q : StepConstants}

open ParameterConstants.TubeSetting in
/-- **The hypotheses of `prop:history-regular` on the numbers hold for small `γ`** ([WL]
`app:constants`, stage 6: `γ` "small in terms of everything before it"; Core `prop:history-regular`,
`lem:cascade-factor`).  Let the numbers `K` of `thm:minimiser`, the block size `M_c`, the numbers
`Q` of the results of the Core on a step, the constants `C` with `FitsStepConstants`, any numbers
`Hc` (whether or not `prop:history-regular` holds with them) and the numbers `M₀` and
`0 < a_⋆ ≤ a_∘` of the operation be chosen before `γ`, with the bound `a_∘` of `Hc`.
Then for all small `γ` and all tube settings of the constants with this `γ`, run data of the tube
with these numbers (`RunData.HasPreCouplingNumbers`, `DensityConstants.HasOperationNumbers`) satisfy
the hypotheses of the proposition with the numbers `Hc` (`IsHistoryRegularNumbers`).

The hypotheses of `lem:old-tests` and the second condition of `eq:join-room` are among those of a
step (`eventually_isStepNumbers`), every tube setting having a history; the others are conditions
on `γ` (`Proof/CascadeSmallness.lean`). -/
theorem eventually_isHistoryRegularNumbers (hQ : K.IsStepConstants hrG hG eMc Q)
    (hC : C.FitsStepConstants eMc Q) (Hc : HistoryRegularConstants) (M₀ : ℝ) {aStar : ℝ}
    (ha : 0 < aStar) (ha' : aStar ≤ Hc.aCirc) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G),
      S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc Q.O →
        𝔇.c.HasOperationNumbers M₀ aStar → S.IsHistoryRegularNumbers 𝔇 Hc := by
  have hc₁₀ := Hc.c₁₀_pos aStar ha ha'
  have hbox := eventually_const_mul_le_nhds_zero (((L : ℝ) ^ C.m) ^ 16) hc₁₀
  filter_upwards [eventually_isStepNumbers hQ hC,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds
      (Real.exp_pos (-(C.p₀ + C.cascadeExponent + 1)))),
    C.eventually_cascadeFactorBounds,
    ((eventually_le_R (max 2 L)).and
      (eventually_couplingThreshold_ref C.A₀ C.p₀ hbox)).atConstants C,
    C.eventually_cascadeBackgroundThreshold_ref (eventually_le_nhds Hc.ch_pos),
    C.eventually_mul_rpow_depth_mul_exp_mul_le
      (4 * Hc.C₃₅ * (Hc.Kb K.B₃ + K.B₃)) (by norm_num : (0 : ℝ) ≤ 5 / 2)
      (div_pos Q.O.δ₂_pos (by norm_num : (0 : ℝ) < 4)),
    C.eventually_mul_R_mul_couplingThreshold_ref C.p₀ (a := ((L : ℝ) ^ C.m) ^ 5)
      (by positivity) C.A₀_pos.le hc₁₀,
    C.eventually_le_cascadeFactor
      (5 * Hc.B₈ * ((L : ℝ) ^ C.m) ^ 6 + 4 * (1 + C.κs) * M₀)]
    with γ hstep hexp hcascade hbounds hεbar hjoin hbox₂ hrelic hγ S 𝔇 h𝔇 hnum hop
  obtain ⟨hle, hbox₁⟩ := hbounds hγ S
  have hM : (S.cubeSystem.M : ℝ) = (L : ℝ) ^ C.m := Nat.cast_pow L C.m
  have hκ : 𝔇.c.κs = C.κs := h𝔇.κs_eq
  have hR (j : ℕ) : 2 ≤ S.cubeSystem.R j ∧ L ≤ S.cubeSystem.R j := by
    have h := max_le_iff.1 (hle j)
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  -- the numbers of the steps, at a history of the tube
  obtain ⟨x, hx⟩ := S.exists_isHistory
  have hstep := hstep hγ S 𝔇 h𝔇 hnum x hx
  exact
    { γ_le := hexp
      cascadeFactorBounds := fun n hn hact ↦ hcascade hγ S (le_trans (by norm_num) 𝔇.hL) _
        (hκ.trans_le C.κs_le_one) n hn _ hact (h𝔇.depth_eq n)
      usesMeanTransports := hnum.usesMeanTransports
      oldTestsNumbers := fun n hn ↦
        let ⟨_, h⟩ := (hstep n hn).stepIdentityHyp
        h.numbers
      two_le_R_one := (hR 1).1
      join_room_one := fun n _ ↦ hεbar hγ S n
      join_room_two := fun n hn ↦ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (le_max_right _ _) (𝔇.O.tailBound_nonneg _ _))).trans (hstep n hn).tail_le
      join_room_three := fun n hn ↦ by
        rw [h𝔇.toReal_ε, h𝔇.depth_eq, hnum.B₃_eq, hnum.O_eq, mul_assoc Q.O.δ₂, neg_div,
          mul_div_right_comm Q.O.δ₂]
        exact hjoin hγ S n hn _ (S.log_ref_le_two_mul_M_mul_R n)
      L_le_R := fun n _ ↦ (hR n).2
      aStar_le := fun n _ ↦ (hop n).2.trans_le ha'
      box_smallness_one := fun n _ ↦ by
        rw [h𝔇.toReal_ε, (hop n).2, hM]
        exact hbox₁ n
      box_smallness_two := fun n _ ↦ by
        rw [h𝔇.toReal_ε, (hop n).2, hM]
        exact hbox₂ hγ S n
      relic_data_room := fun n _ ↦ by
        rw [hκ, (hop n).1, hM]
        exact hrelic hγ S n }

/-- **The runs of the construction have the hypotheses of `prop:history-regular` for small `γ`**
([WL] `app:constants`, stage 6). Fix `a_∘` for Core `lem:localised-background` and the operations
(`eq:a-star`) before choosing the step numbers `Q`, including the numbers `Q.O` of `lem:old-tests`.
For every such choice, fix `C`, `M₀` and `0 < a_⋆ ≤ a_∘` before `γ`. The other numbers of
`prop:history-regular` can depend on `Q.O` (the choice of `c_h` in its proof). The hypothesis that
such numbers exist for `K` and `M_c` holds for `K` beyond some thresholds and every large `M_c`
(`MinimiserConstants.eventually_hasHistoryRegularConstants`). -/
theorem eventually_hasRegularHistories (hH : K.HasHistoryRegularConstants hrG hG eMc) :
    ∃ aCirc : ℝ, 0 < aCirc ∧ ∀ Q, K.IsStepConstants hrG hG eMc Q →
      K.IsHistoryThreshold hrG hG eMc aCirc ∧
        ∀ C : PreCouplingConstants L, C.FitsStepConstants eMc Q →
          ∀ M₀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
            C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G,
              S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc Q.O →
                𝔇.c.HasOperationNumbers M₀ aStar → S.HasRegularHistories 𝔇 := by
  obtain ⟨aCirc, haCirc, h⟩ := hH.exists_isHistoryThreshold
  refine ⟨aCirc, haCirc, fun Q hQ ↦ ?_⟩
  obtain ⟨ht, Hc, heq, hHc⟩ := h Q.O hQ.isOldTestsConstants
  subst aCirc
  refine ⟨ht, fun C hC M₀ aStar ha ha' ↦ ?_⟩
  refine (eventually_isHistoryRegularNumbers hQ hC Hc M₀ ha ha').mono ?_
  intro γ hγ S hn 𝔇 h𝔇 hnum hop
  exact ⟨Hc, hnum.transport (p := fun _ hr K e _ ↦ K.IsHistoryThreshold hr hG e Hc.aCirc) ht,
    hnum.isHistoryRegularConstants hHc, hn 𝔇 h𝔇 hnum hop⟩

end PreCouplingConstants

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

The constants are chosen in the order of [WL] `app:constants`: the numbers of `thm:minimiser` for
`L = 49` beyond the thresholds of `prop:history-regular`, the block size `M_c` and the numbers of
the Core on a step (`MinimiserConstants.IsMinimalOrbit.eventually_exists_isStepConstants`); then the
exponents of [WL], `M₂ = M_c`, `M = L² M_c` and `κ_s = 1/4` (`PreCouplingConstants.witness`), and
`A₁ / A₀` (`PreCouplingConstants.withRatio`); and `γ` last.  This is
`PreCouplingConstants.eventually_isStepNumbers_runData` and
`PreCouplingConstants.eventually_hasRegularHistories` at one `γ`; the conditions of
`ParameterConstants` on `γ` hold for all small `γ`
(`PreCouplingConstants.eventually_exists_toParameterConstants`), and the tube setting with a history
is `ParameterConstants.exists_tubeSetting_isHistory`.  The constant of the operation is `a_⋆ = a_∘`;
the other numbers are not the Core's, but the value `1` (`PreCouplingConstants.witness`,
`DensityConstants.ofMinimiser`, `ROperationParams.witness`).

`L = 49` because the Core assumes `L ≥ 49` from its cluster expansion on (`sec:cluster-expansion`,
the remark on `L` before it), and the numbers of the step come from results after that point
(`lem:old-tests`, `prop:boundary-change`).  `ZeroCouplingSetting` has the same bound.
The run data of the construction, with every number prescribed, are those of
`PreCouplingConstants.eventually_exists_isWLRun`. -/
theorem RunData.exists_isStepNumbers [ConnectedSpace G.carrier] (hG : G.LieInput) {r : ℝ}
    (hr : G.IsLogRadius r) :
    ∃ (L' : ℕ) (PC' : ParameterConstants L'),
      (∃ S' : PC'.TubeSetting, 1 ≤ S'.k ∧ ∃ x, S'.tube.IsHistory S'.K S'.k x) ∧
      ∀ S' : PC'.TubeSetting, ∃ 𝔇 : RunData S'.cubeSystem G, S'.IsRunData 𝔇 ∧
        S'.HasRegularHistories 𝔇 ∧
        ∀ x, S'.tube.IsHistory S'.K S'.k x →
          ∀ n < S'.k, 𝔇.IsStepNumbers (S'.parameterSystem x).coupling n := by
  have := MinimiserConstants.orbitRegime_neBot hr hG (by norm_num : 3 ≤ 49)
  obtain ⟨K, hH, hK⟩ := ((MinimiserConstants.eventually_hasHistoryRegularConstants hr hG
    (by norm_num : 28 ≤ 49)).and MinimiserConstants.eventually_isMinimalOrbit).exists
  obtain ⟨eMc, he, hH⟩ := (hK.eventually_exists_isStepConstants.and hH).exists
  obtain ⟨aCirc, haCirc, h⟩ := PreCouplingConstants.eventually_hasRegularHistories hH
  obtain ⟨Q, hQ⟩ := he
  have hreg := (h Q hQ).2
  let C := (PreCouplingConstants.witness (by decide : Odd 49) (by norm_num) (le_refl (eMc + 2))
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)).withRatio Q.min_c₈_C₁₂_pos
  have hC : C.FitsStepConstants eMc Q :=
    PreCouplingConstants.fitsStepConstants_withRatio _ le_rfl Q.min_c₈_C₁₂_pos le_rfl le_rfl
  obtain ⟨γ, hγ, hrun⟩ := (C.eventually_exists_toParameterConstants
    (p := fun PC ↦ ∀ S' : PC.TubeSetting, ∃ 𝔇 : RunData S'.cubeSystem G, S'.IsRunData 𝔇 ∧
      S'.HasRegularHistories 𝔇 ∧ ∀ x, S'.tube.IsHistory S'.K S'.k x →
        ∀ n < S'.k, 𝔇.IsStepNumbers (S'.parameterSystem x).coupling n) (by
    refine ((PreCouplingConstants.eventually_isStepNumbers_runData (by norm_num) hQ hC).and
      (hreg C hC 1 aCirc haCirc le_rfl)).eventually_forall ?_
    intro γ hγ h S'
    obtain ⟨hstep, hreg⟩ := h S'
    have hc₀ := DensityConstants.hasPreCouplingNumbers_ofMinimiser (C := S'.cubeSystem) hr hG K eMc
      le_rfl hQ.L_mul_R₂_add_one_mul_M₁_le 1 .witness
      (fun _ ↦ .witness 3 le_rfl haCirc) 1
    obtain ⟨hR, hsteps⟩ := hstep _ hc₀ le_rfl
    exact ⟨_, hR, hreg _ hR (hc₀.runData _ _ _) fun _ ↦ ⟨rfl, rfl⟩, hsteps⟩)).exists
  obtain ⟨S', -, hk, hx⟩ :=
    (C.toParameterConstants γ hγ).exists_tubeSetting_isHistory (le_refl 1)
  exact ⟨49, C.toParameterConstants γ hγ, ⟨S', hk.ge, hx⟩, hrun⟩

end WilsonLoop

end CoreLean
