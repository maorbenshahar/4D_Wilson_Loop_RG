module

public import CoreLean.WilsonLoop.Core.ChainMembers
public import CoreLean.WilsonLoop.Core.HistoryInductionSum
public import CoreLean.WilsonLoop.Core.HistoryLayerPlaquettes
public import CoreLean.WilsonLoop.Core.StepPlaquettes
public import CoreLean.WilsonLoop.Proof.HistoryRegularRun

/-!
# The plaquettes of the background along the run of a tube — `prop:history-regular`(ii)

The part (ii) of `prop:history-regular` (Core) bounds the minimal configuration `U` for data with
a history layer by layer, `A_j(U) ≤ B₃ ε̄_j + (5 C₃₄ + 5) ε_j ≤ K_b ε̄_j`
(`eq:layer-plaquettes-all`).  The Core proves it by an induction on the formation of the label, with
the bound `eq:history-induction`, which a step increases by the term of `lem:step-plaquettes` and an
operation by that of `lem:join-plaquettes`; the two sums of the bound are at most `5 ε_j` each.
This file states the proposition for the runs of the tubes, as the part (i) is stated in
`Proof/HistoryRegularRun.lean`, and reduces it to the two increments along the runs.

## Main definitions

* `ParameterConstants.TubeSetting.historyInductionBound`: the bound of `eq:history-induction`
  along the run of a tube, with the sum over the steps up to an order `m` and the sum over the
  operations of the orders below an order `l`.
* `MinimiserConstants.IsHistoryPlaquetteConstants`: the part (ii) holds with the numbers along the
  runs; `MinimiserConstants.IsHistoryInductionConstants`: the bound `eq:history-induction` does.
* `MinimiserConstants.IsHistoryStepIncrement`, `MinimiserConstants.IsHistoryBlockIncrement`: the
  steps, and the operations, keep the bound `eq:history-induction` along the runs
  (`HistoryNumbers.StepIncrement`, `HistoryNumbers.BlockIncrement`).

## Main statements

* `MinimiserConstants.eventually_exists_isHistoryPlaquetteConstants`:
  **`prop:history-regular`(ii)**, from
  `MinimiserConstants.eventually_exists_isHistoryInductionConstants`, the induction
  `eq:history-induction`, by
  `MinimiserConstants.IsHistoryInductionConstants.isHistoryPlaquetteConstants`, the bounds of its
  two sums (`historyStepSum_le`, `historyJoinSum_le`), with `lem:cascade-factor`(i) along the tube
  (`ParameterConstants.TubeSetting.couplingThreshold_ref_le_mul_sqrt`).
* `MinimiserConstants.eventually_exists_isHistoryInductionConstants`: the induction, from the two
  increments (`MinimiserConstants.isHistoryInductionConstants_of_increment`, by
  `HistoryNumbers.historyLayerPlaquettes_of_increment`):
  `MinimiserConstants.eventually_exists_isHistoryStepIncrement` (`lem:step-plaquettes`, `sorry`)
  and `MinimiserConstants.eventually_exists_isHistoryBlockIncrement` (`lem:join-plaquettes`,
  `sorry`).

## Implementation notes

* **The sums.**  The Core's `eq:history-induction` for a label of the order `m` has the sum over
  the steps up to the order `m - 1` and the sum over the operations of the formation.  The bound
  here at the order `m` (`historyInductionBound` at `m` and `m + 1`) has the same sum over the steps
  and the sum over all the orders `n ≤ m` with `h(n) = n - N(n) > j`, whether the formation has an
  operation of the order `n` or not; at the start of a block of operations of the order `m` the
  sum stops at `m - 1`.  The final bound (`IsHistoryInductionConstants`) is that of the order `k`.
* **Blocks of operations.**  A formation may have several consecutive operations of one order, which
  the Core's proof excludes (see `HistoryNumbers.BlockIncrement`); the bound counts a block as one
  operation, the increment of an operation being taken from the start of its block.

## References

* Core, `prop:history-regular`, `eq:history-induction`, `lem:step-plaquettes`,
  `eq:step-plaquettes-data`, `lem:join-plaquettes`, `eq:join-smallness`, `eq:join-room`,
  `lem:cascade-factor`, `lem:old-tests`, `thm:minimiser`, `eq:a-star`, `def:history`.
-/

@[expose] public section

open scoped ENNReal Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)

/-- **The bound of `eq:history-induction` along the run of a tube** (Core, the proof of
`prop:history-regular`(ii)), with the numbers `B₃` and `C₃₄`, at the layer `j`:

`B₃ ε̄_j + C₃₄ ∑_{n=j}^{m-1} L^{-16 max {n-j-2, 0}} ε_n
  + ∑_n L^{-16 max {h(n)-j-2, 0}} (1 + (h(n)-j)^{1/2}) ε_j / (2 N(n)²)`,

the last sum over the orders `n < l` with `h(n) = n - N(n) > j`, with the depths `N(n)` of the
operations of the run (`historyStepSum`, `historyJoinSum`).  For a label of the order `m` the bound
is that at `m` and `l = m + 1`, and `l = m` at the start of a block of operations of the order
`m`. -/
def historyInductionBound (B₃ C₃₄ : ℝ) (m l j : ℕ) : ℝ :=
  B₃ * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j +
    C₃₄ * historyStepSum L (fun n ↦ (𝔇.c.ε n).toReal) j m +
      historyJoinSum L (fun n ↦ (𝔇.op n).depth) j l * (𝔇.c.ε j).toReal

/-- The bound of `eq:history-induction` grows with the orders of its two sums, for `C₃₄ ≥ 0`. -/
theorem historyInductionBound_mono {B₃ C₃₄ : ℝ} (hC₃₄ : 0 ≤ C₃₄) {m m' l l' : ℕ} (hm : m ≤ m')
    (hl : l ≤ l') (j : ℕ) :
    S.historyInductionBound 𝔇 B₃ C₃₄ m l j ≤ S.historyInductionBound 𝔇 B₃ C₃₄ m' l' j := by
  have hε (n : ℕ) : 0 ≤ (𝔇.c.ε n).toReal := ENNReal.toReal_nonneg
  have h₁ := mul_le_mul_of_nonneg_left (historyStepSum_mono L hε j hm) hC₃₄
  have h₂ := mul_le_mul_of_nonneg_right (historyJoinSum_mono L (fun n ↦ (𝔇.op n).depth) j hl) (hε j)
  unfold historyInductionBound
  linarith

end ParameterConstants.TubeSetting

/-- **The numbers of `prop:history-regular`(ii)** (Core, `eq:layer-plaquettes-all`) for the numbers
`K` of `thm:minimiser`, the block size `M_c = L^{eMc}` and the numbers `O` of `lem:old-tests`: for
all run data of the tubes with these numbers (`ForallRuns`) which satisfy the hypotheses of the
proposition with `Hc` (`TubeSetting.IsHistoryPlaquetteNumbers`), the minimal configuration `U`
on `W⁺` in the axial gauge for data of a label of an order `m ≥ 1` with a history at which
`χ_m(Ω_m)` does not vanish satisfies, for every `j ≤ m`,

`A_j(U) ≤ B₃ ε̄_j + (5 C₃₄ + 5) ε_j ≤ K_b ε̄_j`,  `K_b = 3 B₃ + 5 C₃₄ + 5`,

with the suprema `A_j(U)` over the plaquettes whose lowest layer is `j`
(`HistoryNumbers.HistoryLayerPlaquettes`). -/
def MinimiserConstants.IsHistoryPlaquetteConstants {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) : Prop :=
  K.ForallRuns eMc O fun {PC} S 𝔇 ↦ S.IsHistoryPlaquetteNumbers 𝔇 Hc →
    𝔇.c.historyNumbers.HistoryLayerPlaquettes (fun j ↦
      K.B₃ * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j +
        (5 * Hc.C₃₄ + 5) * (𝔇.c.ε j).toReal) ∧
    ∀ j ≤ S.k,
      K.B₃ * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j +
          (5 * Hc.C₃₄ + 5) * (𝔇.c.ε j).toReal ≤
        Hc.Kb K.B₃ * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j

/-- **The numbers of the induction of `prop:history-regular`(ii)** (Core, `eq:history-induction`),
for the numbers `K` of `thm:minimiser`, the block size `M_c = L^{eMc}` and the numbers `O` of
`lem:old-tests`: for all run data of the tubes with these numbers (`ForallRuns`) which satisfy the
hypotheses of the proposition with `Hc` (`TubeSetting.IsHistoryPlaquetteNumbers`), the minimal
configuration `U` on `W⁺` in the axial gauge for data of a label of an order `m ≥ 1` with a history
at which `χ_m(Ω_m)` does not vanish satisfies, for every `j ≤ m`,

`A_j(U) ≤ B₃ ε̄_j + C₃₄ ∑_{n=j}^{k-1} L^{-16 max {n-j-2, 0}} ε_n
  + ∑_n L^{-16 max {h(n)-j-2, 0}} (1 + (h(n)-j)^{1/2}) ε_j / (2 N(n)²)`,

the last sum over the orders `n ≤ k` with `h(n) = n - N(n) > j`, with the depths `N(n)` of the
operations of the run (`TubeSetting.historyInductionBound` at the order `k`).

The Core's `eq:history-induction` has the first sum up to the order `m - 1` of the label and the
second over the orders of the operations of its formation only; both sums here are at least
those (`historyStepSum_mono`, `historyJoinSum_mono`), and they are bounded in the same way
(`IsHistoryInductionConstants.isHistoryPlaquetteConstants`). -/
def MinimiserConstants.IsHistoryInductionConstants {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) : Prop :=
  K.ForallRuns eMc O fun S 𝔇 ↦ S.IsHistoryPlaquetteNumbers 𝔇 Hc →
    𝔇.c.historyNumbers.HistoryLayerPlaquettes
      (S.historyInductionBound 𝔇 K.B₃ Hc.C₃₄ S.k (S.k + 1))

/-- **`eq:history-induction` gives `eq:layer-plaquettes-all`** (Core, the proof of
`prop:history-regular`(ii)): the sum over the steps is at most `5 ε_j` (`historyStepSum_le`, by
`lem:cascade-factor`(i), `ε_n ≤ (1 + β₀) (n - j)^{1/2} ε_j`, and `1 + β₀ ≤ √2`), the sum over the
operations at most `5 ε_j` (`historyJoinSum_le`), and `B₃ ε̄_j + (5 C₃₄ + 5) ε_j ≤ K_b ε̄_j` since
`ε_j ≤ ε̄_j` (`lem:cascade-factor`(i)), for `C₃₄ ≥ 0`. -/
theorem MinimiserConstants.IsHistoryInductionConstants.isHistoryPlaquetteConstants {r : ℝ}
    {L : ℕ} {K : MinimiserConstants G r L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} (h : K.IsHistoryInductionConstants eMc O Hc)
    (hC₃₄ : 0 ≤ Hc.C₃₄) : K.IsHistoryPlaquetteConstants eMc O Hc := by
  intro PC S 𝔇 hK he hO hR hn
  have hB₃ : 0 ≤ K.B₃ := zero_le_one.trans K.one_le_B₃
  have hε (j : ℕ) : 0 ≤ (𝔇.c.ε j).toReal := ENNReal.toReal_nonneg
  -- `ε_j ≤ ε̄_j`
  have hlog (j : ℕ) : 1 ≤ Real.log (S.ref j ^ (-2 : ℤ)) := one_le_two.trans (S.two_le_log_ref j)
  have hεε (j : ℕ) :
      (𝔇.c.ε j).toReal ≤ PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j := by
    rw [hR.toReal_ε]
    exact (AdmissibleConstants.couplingThreshold_le_cascadeThreshold (a := PC.admissibleConstants)
      PC.odd_L.pos (S.ref_pos j) (hlog j)).trans
        (AdmissibleConstants.cascadeThreshold_le_cascadeBackgroundThreshold PC.odd_L.pos
          (S.ref_pos j) (hlog j))
  refine ⟨(h S 𝔇 hK he hO hR hn).mono fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · -- the two sums are at most `5 ε_j`
    have hstep : historyStepSum L (fun n ↦ (𝔇.c.ε n).toReal) j S.k ≤ 5 * (𝔇.c.ε j).toReal := by
      refine historyStepSum_le PC.three_le_L (hε j) (c := 1 + PC.β₀) (by linarith [PC.β₀_pos])
        (by linarith [PC.β₀_le]) fun n hjn hnk ↦ ?_
      simp only [hR.toReal_ε]
      exact S.couplingThreshold_ref_le_mul_sqrt PC.A₀_pos.le PC.p₀_nonneg hjn hnk.le
    have hjoin := historyJoinSum_le (by linarith [PC.three_le_L] : 2 ≤ L)
      (fun n ↦ (𝔇.op n).depth) j (S.k + 1)
    have h₁ := mul_le_mul_of_nonneg_left hstep hC₃₄
    have h₂ := mul_le_mul_of_nonneg_right hjoin (hε j)
    unfold ParameterConstants.TubeSetting.historyInductionBound
    linarith
  · -- `B₃ ε̄_j + (5 C₃₄ + 5) ε_j ≤ (3 B₃ + 5 C₃₄ + 5) ε̄_j`
    have hεbar := (hε j).trans (hεε j)
    rw [HistoryPlaquetteConstants.Kb]
    linarith [mul_le_mul_of_nonneg_left (hεε j) (by linarith : (0 : ℝ) ≤ 5 * Hc.C₃₄ + 5),
      mul_nonneg hB₃ hεbar]

/-- **A step keeps the bound `eq:history-induction` along the runs** (Core, the proof of
`prop:history-regular`(ii), "the first step" and "a step from an order `n ≥ 1`"), for the numbers
`K` of `thm:minimiser`, the block size `M_c = L^{eMc}` and the numbers `O` of `lem:old-tests`: for
all run data of the tubes with these numbers which satisfy the hypotheses of the proposition with
`Hc`, a step from a formation of a label of the order `n` whose data with a history have the bound
`eq:history-induction` of the order `n` gives data with the bound of the order `n + 1` at the start
of a block of operations (`HistoryNumbers.StepIncrement`, with `historyInductionBound` at `(m, m)`
and `(m, m + 1)`): it adds `C₃₄ L^{-16 max {n-j-2, 0}} ε_n` to `A_j` for `j ≤ n`
(`lem:step-plaquettes`), and `A_{n+1}(U) ≤ B₃ ε̄_{n+1}` (`lem:old-tests`(ii)). -/
def MinimiserConstants.IsHistoryStepIncrement {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) : Prop :=
  K.ForallRuns eMc O fun S 𝔇 ↦ S.IsHistoryPlaquetteNumbers 𝔇 Hc →
    𝔇.c.historyNumbers.StepIncrement (fun m ↦ S.historyInductionBound 𝔇 K.B₃ Hc.C₃₄ m m)
      (fun m ↦ S.historyInductionBound 𝔇 K.B₃ Hc.C₃₄ m (m + 1))

/-- **An operation keeps the bound `eq:history-induction` along the runs** (Core, the proof of
`prop:history-regular`(ii), "an operation of an order `n`: the background"), for the numbers `K` of
`thm:minimiser`, the block size `M_c = L^{eMc}` and the numbers `O` of `lem:old-tests`: for all run
data of the tubes with these numbers which satisfy the hypotheses of the proposition with `Hc`, an
operation of the order `n` gives data with the bound `eq:history-induction` of the order `n`, if
the data of the formation before it have that bound and those of the start of its block of
operations the bound without the term of the order `n` (`HistoryNumbers.BlockIncrement`, with
`historyInductionBound` at `(m, m)` and `(m, m + 1)`): `A_l(U) ≤ B₃ ε̄_l` for
`h(n) ≤ l ≤ n` (`thm:minimiser`(i)), and the operations of the block add at most
`L^{-16 max {h(n)-l-2, 0}} (1 + (h(n)-l)^{1/2}) ε_l / (2 N(n)²)` to `A_l` for `l < h(n)`
(`lem:join-plaquettes`). -/
def MinimiserConstants.IsHistoryBlockIncrement {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) : Prop :=
  K.ForallRuns eMc O fun S 𝔇 ↦ S.IsHistoryPlaquetteNumbers 𝔇 Hc →
    𝔇.c.historyNumbers.BlockIncrement (fun m ↦ S.historyInductionBound 𝔇 K.B₃ Hc.C₃₄ m m)
      (fun m ↦ S.historyInductionBound 𝔇 K.B₃ Hc.C₃₄ m (m + 1))

/-- **The two increments give the induction `eq:history-induction`** (Core, the proof of
`prop:history-regular`(ii)), by the induction on the formation
(`HistoryNumbers.historyLayerPlaquettes_of_increment`): the bound at the start of a block is at
most that after it, and the bound of an order `m ≤ k` at most that of the order `k`, for
`C₃₄ ≥ 0`. -/
theorem MinimiserConstants.isHistoryInductionConstants_of_increment {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} (hs : K.IsHistoryStepIncrement eMc O Hc)
    (hb : K.IsHistoryBlockIncrement eMc O Hc) (hC₃₄ : 0 ≤ Hc.C₃₄) :
    K.IsHistoryInductionConstants eMc O Hc := by
  intro PC S 𝔇 hK he hO hR hn
  exact HistoryNumbers.historyLayerPlaquettes_of_increment (hs S 𝔇 hK he hO hR hn)
    (hb S 𝔇 hK he hO hR hn)
    (fun m j _ ↦ S.historyInductionBound_mono 𝔇 hC₃₄ le_rfl m.le_succ j)
    fun _ hm j _ ↦ S.historyInductionBound_mono 𝔇 hC₃₄ hm (Nat.succ_le_succ hm) j

/-- **A step keeps the bound `eq:history-induction`** (Core, the proof of
`prop:history-regular`(ii), with `lem:step-plaquettes` and `lem:old-tests`(ii)): for a compact
connected group and `L ≥ 28`, the numbers `K` of `thm:minimiser` beyond some thresholds and every
block size `M_c = L^{eMc}` which is large in terms of `K`, and every numbers `O` of
`lem:old-tests`, there is `C₃₄ ≥ 0` such that for all small `c_h > 0`, every `C₃₅` and every numbers
`B₈`, `a_∘`, `c₁₀` of the part (i) of the proposition (`IsHistoryRegularConstants`), the steps keep
the bound along the runs which satisfy the hypotheses of the proposition
(`IsHistoryStepIncrement`).

`sorry`: statement only.  The Core's proof: `C₃₄ = 4 C_p C_c C₁₂` (`lem:step-plaquettes`), and
`c_h` so small that the conditions of `lem:old-tests` and `lem:step-plaquettes` hold with
`ε̂ = δ̄_n`, `ε' = 2 L² (1 + κ_s) δ̄_n`, `ε = ε_n`, and `K_b c_h ≤ c_p`, so that the bound of the
old background is at most `c_p` (`historyStepSum_le`, `historyJoinSum_le`).
* *The first step* (`n = 0`, where the hypothesis is empty): the plaquettes of `V_0` in `Ω^∼_1` are
  at most `ε_0` (`lem:old-tests`(i)), the background of the order `0` is `V_0`, and
  `lem:step-plaquettes` at `j = 0` gives `A_0(U) ≤ (1 + C₃₄) ε_0`.
* *A step from `n ≥ 1`*: the data `V^o` of the old label with `V_n` have a history and the bound of
  the order `n`; `lem:old-tests`(ii) gives `A_{n+1}(U) ≤ 2 B₃ ε_{n+1} ≤ B₃ ε̄_{n+1}` and
  `eq:step-plaquettes-data` with `ε = ε_n`, and `lem:step-plaquettes` adds
  `C₃₄ L^{-16 max {n-j-2, 0}} ε_n` to `A_j` for `j ≤ n`.

It rests on `lem:two-minimisers`(ii), through `lem:step-plaquettes`.

The second condition of `eq:step-plaquettes-data`, `4 C₁₂ ε ≤ 8 C_s B₃ a_∘`, reads the Core's
threshold `a_∘` of `eq:a-star` (a number of `L` and `G`), the field
`LocalisedBackgroundConstants.aCirc` of the numbers of `lem:two-minimisers` and
`lem:localised-background`, not the bound `HistoryRegularConstants.aCirc` of the constant `a_⋆` of
the operation.  As `c_h` is chosen before `Hr`, the condition reads this fixed number whichever way
`Hr.aCirc` compares with it.  `lem:step-plaquettes` compares two minimisers on one support `W`; here
the backgrounds of the old and of the new label are taken on their own supports `W⁺`
(`Label.backgroundField`), which are equal for `n ≥ 1`. -/
theorem MinimiserConstants.eventually_exists_isHistoryStepIncrement
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ O, K.IsOldTestsConstants hr hG eMc O →
      ∃ C₃₄ : ℝ, 0 ≤ C₃₄ ∧ ∀ᶠ ch in 𝓝[>] 0, ∀ (hch : 0 < ch) (C₃₅ : ℝ)
        (Hr : HistoryRegularConstants), K.IsHistoryRegularConstants eMc O Hr →
          K.IsHistoryStepIncrement eMc O
            { Hr with ch := ch, C₃₄ := C₃₄, C₃₅ := C₃₅, ch_pos := hch } := by
  -- lem:old-tests(ii): the new background has small plaquettes in the layer `n + 1`, and the
  -- field `V_n` is near the evaluation field `V^{(n)}` (eq:step-plaquettes-data)
  have _ := @OldTestsConstants.NewBackgroundHolds
  -- lem:step-plaquettes, from lem:two-minimisers(ii) (the maintainers' area)
  have _ := @MinimiserConstants.TwoMinimisersComparison.stepPlaquettes
  have _ := @MinimiserConstants.eventually_exists_twoMinimisersComparison
  sorry

/-- **An operation keeps the bound `eq:history-induction`** (Core, the proof of
`prop:history-regular`(ii), with `lem:join-plaquettes`, `thm:minimiser`(i) and the part (i)): for a
compact connected group and `L ≥ 28`, the numbers `K` of `thm:minimiser` beyond some thresholds
and every block size `M_c = L^{eMc}` which is large in terms of `K`, and every numbers `O` of
`lem:old-tests`, there is `C₃₅` such that for every `C₃₄ ≥ 0`, all small `c_h > 0` and every
numbers `B₈`, `a_∘`, `c₁₀` of the part (i) of the proposition (`IsHistoryRegularConstants`), the
operations keep the bound along the runs which satisfy the hypotheses of the proposition
(`IsHistoryBlockIncrement`).

`sorry`: statement only.  The Core's proof: `C₃₅ = 2 C_p C_c C_s` (`lem:join-plaquettes`), and
`c_h` so small that the conditions of `lem:join-plaquettes` (`eq:join-smallness`) hold with
`α = K_b ε̄_n`, `σ = (K_b + B₃) ε̄_n`, and `K_b c_h ≤ c_p`.  For an operation of the order `n`, with
`h = n - N(n)`:
* the new data are regular with `δ̄_n` (the part (i)), and `thm:minimiser`(i) gives
  `A_l(U) ≤ B₃ δ̄_n ≤ B₃ ε̄_l` for `h ≤ l ≤ n` (`eq:cascade-factor-bounds`);
* for `l < h`, the sequence of the new label is a sequence of domains (`lem:chain-sequences`(i)),
  and `lem:join-plaquettes`, with `D = M R_n`, adds at most `L^{-16 max {h-l-2, 0}} θ_n ε_n` to
  `A_l`, `θ_n = C₃₅ (K_b + B₃) e^{-¼ δ₂ M R_n} ε̄_n / ε_n`, which `lem:cascade-factor`(i) and the
  third condition of `eq:join-room` bound by the term of the order `n` of `historyJoinSum`.

It rests on `lem:two-minimisers`(ii), through `lem:join-plaquettes`.

The second condition of `eq:join-smallness`, `σ ≤ 4 B₃ a_∘`, reads the Core's threshold `a_∘` of
`eq:a-star`, the field `LocalisedBackgroundConstants.aCirc`, not `HistoryRegularConstants.aCirc`;
as `c_h` is chosen before `Hr`, the condition reads this fixed number whichever way `Hr.aCirc`
compares with it.

**Blocks of operations (tentative).**  A formation (`Label.Formation`, Core `def:history`) may have
several consecutive operations of one order, while the Core's proof uses "for each order there is
at most one step from it and one operation of it".  The bound counts a block as one operation, so
the comparison of `lem:join-plaquettes` is made with the background at the start of the block
(`Label.Formation.blockStart`), with which the new label agrees outside the union of the regions
`𝒵` of the operations of the block.  The Core does not show that `lem:join-plaquettes` applies to
this union; it does, applied once to the union `𝒵 = ⋃ᵢ 𝒵ᵢ` of the regions of the operations of the
block:
* (a) `𝒵^{∼-1} ⊇ 𝒵ᵢ^{∼-1}`, so a point of `𝒵 \ 𝒵^{∼-1}` lies in some `𝒵ᵢ \ 𝒵ᵢ^{∼-1}`, which lies
  in the domain `Ω_n` of the label before the operation `i`, `Ω_n ∪ 𝒵₁ ∪ ⋯ ∪ 𝒵_{i-1}`; by induction
  on `i`, the closure of `𝒵 \ 𝒵^{∼-1}` lies in `Ω_n` of the label at the start of the block;
* (b) the new domains are `Ω̂_i = Ω_i ∪ 𝒵`;
* (c) the bound of the background at the start of the block is `α = K_b ε̄_n`;
* (d) the new data are regular by the part (i).
The increment does not depend on `𝒵`, and the operations of the order `n` share the depth `N(n)`,
so the block adds one term of the order `n`.  The proof will want two lemmas on the formations:
data with a history along `f.operation` give data `W₀` with a history along `blockStart`, with
`χ_n(W₀) ≠ 0` and agreeing with the new data off the union of the `𝒵ᵢ^{∼-2}`; and the closure of
`𝒵 \ 𝒵^{∼-1}` lies in `Ω_n`. -/
theorem MinimiserConstants.eventually_exists_isHistoryBlockIncrement
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ O, K.IsOldTestsConstants hr hG eMc O →
      ∃ C₃₅ : ℝ, ∀ C₃₄ : ℝ, 0 ≤ C₃₄ → ∀ᶠ ch in 𝓝[>] 0, ∀ (hch : 0 < ch)
        (Hr : HistoryRegularConstants), K.IsHistoryRegularConstants eMc O Hr →
          K.IsHistoryBlockIncrement eMc O
            { Hr with ch := ch, C₃₄ := C₃₄, C₃₅ := C₃₅, ch_pos := hch } := by
  -- the sequence of the new label of an operation is a sequence of domains: it is the new
  -- sequence of the chain (lem:chain-sequences(i))
  have _ := @Label.AreSmallOld.rLabel_toDomainSeq_eq_chainNewSeq
  -- the new background of a treated term is the member `U_n` of the chain
  -- (def:chain-members(iii)), whose regularity prop:chain-regular gives
  have _ := @Label.RChoice.chainNewMember
  -- lem:join-plaquettes rests on lem:two-minimisers(ii) (the maintainers' area)
  have _ := @MinimiserConstants.eventually_exists_twoMinimisersComparison
  sorry

/-- **The induction of `prop:history-regular`(ii)** (Core, `eq:history-induction`): for a compact
connected group and `L ≥ 28`, the numbers `K` of `thm:minimiser` beyond some thresholds and every
block size `M_c = L^{eMc}` which is large in terms of `K`, and every numbers `O` of
`lem:old-tests`, there are numbers `c_h > 0`, `C₃₄ ≥ 0` and `C₃₅` such that for every numbers
`B₈`, `a_∘`, `c₁₀` with which the part (i) of the proposition holds (`IsHistoryRegularConstants`),
the bound `eq:history-induction` of the backgrounds holds along the runs which satisfy the
hypotheses of the proposition (`IsHistoryInductionConstants`).

It is the induction on the formation of the label
(`isHistoryInductionConstants_of_increment`), from the increments of the steps
(`eventually_exists_isHistoryStepIncrement`, `lem:step-plaquettes`) and of the operations
(`eventually_exists_isHistoryBlockIncrement`, `lem:join-plaquettes`), with a common small `c_h`. -/
theorem MinimiserConstants.eventually_exists_isHistoryInductionConstants
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ O, K.IsOldTestsConstants hr hG eMc O →
      ∃ (ch C₃₄ C₃₅ : ℝ) (hch : 0 < ch), 0 ≤ C₃₄ ∧
        ∀ Hr : HistoryRegularConstants, K.IsHistoryRegularConstants eMc O Hr →
          K.IsHistoryInductionConstants eMc O
            { Hr with ch := ch, C₃₄ := C₃₄, C₃₅ := C₃₅, ch_pos := hch } := by
  filter_upwards [eventually_exists_isHistoryStepIncrement hr hG hL,
    eventually_exists_isHistoryBlockIncrement hr hG hL] with K hs hb
  filter_upwards [hs, hb] with eMc hs hb O hO
  obtain ⟨C₃₄, hC₃₄, hs⟩ := hs O hO
  obtain ⟨C₃₅, hb⟩ := hb O hO
  obtain ⟨ch, ⟨hs, hb⟩, hch⟩ :=
    ((hs.and (hb C₃₄ hC₃₄)).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨ch, C₃₄, C₃₅, hch, hC₃₄, fun Hr hHr ↦
    isHistoryInductionConstants_of_increment (hs hch C₃₅ Hr hHr) (hb hch Hr hHr) hC₃₄⟩

/-- **`prop:history-regular`(ii)** (Core, `eq:layer-plaquettes-all`), with the part (i) at the same
numbers: for a compact connected group and `L ≥ 28`, the numbers `K` of `thm:minimiser` beyond some
thresholds and every block size `M_c = L^{eMc}` which is large in terms of `K`, there is a bound
`a_∘ > 0` independent of the numbers `O` of `lem:old-tests`, and for every such `O` there are
numbers `c_h > 0`, `C₃₄`, `C₃₅`, `B₈` and `c₁₀(a) > 0` for `0 < a ≤ a_∘` with which both parts of
the proposition hold: the data are regular in the layers (`IsHistoryRegularConstants`, proved in
`eventually_hasHistoryRegularConstants`), and the plaquettes of their background satisfy
`A_j(U) ≤ B₃ ε̄_j + (5 C₃₄ + 5) ε_j ≤ K_b ε̄_j` (`IsHistoryPlaquetteConstants`).

The part (ii) follows from the induction `eq:history-induction`
(`eventually_exists_isHistoryInductionConstants`) by the bounds of its two sums
(`IsHistoryInductionConstants.isHistoryPlaquetteConstants`). -/
theorem MinimiserConstants.eventually_exists_isHistoryPlaquetteConstants
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop,
      ∃ aCirc : ℝ, 0 < aCirc ∧ ∀ O, K.IsOldTestsConstants hr hG eMc O →
        ∃ Hc : HistoryPlaquetteConstants, Hc.aCirc = aCirc ∧
          K.IsHistoryRegularConstants eMc O Hc.toHistoryRegularConstants ∧
            K.IsHistoryPlaquetteConstants eMc O Hc := by
  filter_upwards [eventually_hasHistoryRegularConstants hr hG hL,
    eventually_exists_isHistoryInductionConstants hr hG hL] with K hK hK'
  filter_upwards [hK, hK'] with eMc ⟨aCirc, haCirc, h⟩ h'
  refine ⟨aCirc, haCirc, fun O hO ↦ ?_⟩
  obtain ⟨Hr, rfl, hHr⟩ := h O hO
  obtain ⟨ch, C₃₄, C₃₅, hch, hC₃₄, hind⟩ := h' O hO
  exact ⟨_, rfl, hHr, IsHistoryInductionConstants.isHistoryPlaquetteConstants (hind Hr hHr) hC₃₄⟩

end WilsonLoop

end CoreLean
