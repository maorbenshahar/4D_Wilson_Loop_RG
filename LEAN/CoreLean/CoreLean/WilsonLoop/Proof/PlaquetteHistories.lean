module

public import CoreLean.WilsonLoop.Proof.HistoryPlaquetteRun

/-!
# The runs with the hypotheses of `prop:history-regular`(ii)

The part (ii) of `prop:history-regular` (Core) bounds the backgrounds of the data with a history
layer by layer, `A_j(U) ≤ K_b ε̄_j` with `K_b = 3 B₃ + 5 C₃₄ + 5`
(`MinimiserConstants.eventually_exists_isHistoryPlaquetteConstants`), for the numbers `K` of
`thm:minimiser` beyond some thresholds, `M_c` large in terms of `K`, and numbers `c_h`, `C₃₄`,
`C₃₅` chosen after them, under the conditions `eq:join-room` on the numbers of the run.  This file
states that a run has these hypotheses with given numbers, as `TubeSetting.HasRegularHistories`
does for the part (i), and shows that the runs of the construction have them for small `γ`, with
the numbers chosen before `γ` in the order of the Core's quantifiers.

## Main definitions

* `ParameterConstants.TubeSetting.HasPlaquetteHistories`: a run has the hypotheses of the part
  (ii) with given numbers `Hc`.

## Main statements

* `ParameterConstants.TubeSetting.HasPlaquetteHistories.historyLayerPlaquettes`: the backgrounds
  of the data with a history of such a run are at most `K_b ε̄_j` in the layer `j`.
* `PreCouplingConstants.eventually_hasPlaquetteHistories`: the runs of the construction have the
  hypotheses of the part (ii) for small `γ`, with numbers chosen before `γ`.

## References

* Core, `prop:history-regular`(ii), `eq:layer-plaquettes-all`, `eq:join-room`, `thm:minimiser`,
  `lem:old-tests`.
* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `app:constants`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- Numbers of `prop:history-regular`(ii) for `K`, `M_c` and `O` are numbers of the part (ii) for
the numbers of run data which have them (`RunData.HasPreCouplingNumbers`). -/
theorem RunData.HasPreCouplingNumbers.isHistoryPlaquetteConstants {C : CubeSystem}
    {𝔇 : RunData C G} {r : ℝ} {K : MinimiserConstants G r C.L} {eMc : ℕ} {O : OldTestsConstants}
    (h : 𝔇.HasPreCouplingNumbers K eMc O) {Hc : HistoryPlaquetteConstants}
    (hHc : K.IsHistoryPlaquetteConstants eMc O Hc) :
    𝔇.c.minimiser.IsHistoryPlaquetteConstants 𝔇.c.eMc 𝔇.O Hc :=
  h.transport (p := fun _ _ K eMc O ↦ K.IsHistoryPlaquetteConstants eMc O Hc)
    (hr := h.r_eq ▸ 𝔇.c.hr) hHc

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

/-- **The run has the hypotheses of `prop:history-regular`(ii) with the numbers `Hc`** (Core): the
part (ii) holds with `Hc` for the numbers of `thm:minimiser`, the block size `M_c` and the numbers
`O` of `lem:old-tests` of the run (`MinimiserConstants.IsHistoryPlaquetteConstants`), and the
numbers of the run satisfy its hypotheses with `Hc` (`IsHistoryPlaquetteNumbers`), the first and
the third condition of `eq:join-room` among them.

Unlike `HasRegularHistories`, the numbers `Hc` are a parameter and not an existential: the bound
`K_b ε̄_j` reads them, with `K_b = 3 B₃ + 5 C₃₄ + 5`, and the estimates along the run choose their
constants after them, before `γ` ([WL] `app:constants`).  The runs of the construction have the
hypotheses for small `γ` (`PreCouplingConstants.eventually_hasPlaquetteHistories`). -/
def HasPlaquetteHistories (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (Hc : HistoryPlaquetteConstants) : Prop :=
  𝔇.c.minimiser.IsHistoryPlaquetteConstants 𝔇.c.eMc 𝔇.O Hc ∧ S.IsHistoryPlaquetteNumbers 𝔇 Hc

/-- **The plaquettes of the backgrounds of the data with a history are at most `K_b ε̄_j` in the
layer `j`** (Core `prop:history-regular`(ii), `eq:layer-plaquettes-all`), for a run with the
hypotheses of the part (ii) (`HasPlaquetteHistories`). -/
theorem HasPlaquetteHistories.historyLayerPlaquettes {S : PC.TubeSetting}
    {𝔇 : RunData S.cubeSystem G} {Hc : HistoryPlaquetteConstants} (hR : S.IsRunData 𝔇)
    (h : S.HasPlaquetteHistories 𝔇 Hc) :
    𝔇.c.historyNumbers.HistoryLayerPlaquettes fun j ↦
      Hc.Kb 𝔇.c.minimiser.B₃ * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j :=
  let ⟨h₁, h₂⟩ := h.1 S 𝔇 rfl rfl rfl hR h.2
  h₁.mono h₂

end ParameterConstants.TubeSetting

open MinimiserConstants ParameterConstants.TubeSetting in
/-- **The runs of the construction have the hypotheses of `prop:history-regular`(ii) for small
`γ`** (Core `prop:history-regular`(ii); [WL] `app:constants`, stages 3 and 6), in the order of the
Core's quantifiers: for a compact connected group and `L ≥ 28`, for the numbers `K` of
`thm:minimiser` beyond some thresholds and every block size `M_c = L^{eMc}` large in terms of `K`,
there is a bound `a_∘ > 0`, and for all numbers `Q` of the results of the Core on a step (with the
numbers `Q.O` of `lem:old-tests`) there are numbers `Hc` with the bound `a_∘` with which the part
(ii) holds (`MinimiserConstants.eventually_exists_isHistoryPlaquetteConstants`), such that for
constants `C` which fit `Q`, the number `M₀` and `0 < a_⋆ ≤ a_∘` of the operation, all chosen
before `γ`, for all small `γ` every run of a tube setting of the constants at `γ` with these
numbers has the hypotheses of the part (ii) with `Hc` (`TubeSetting.HasPlaquetteHistories`;
`PreCouplingConstants.eventually_isHistoryPlaquetteNumbers` for the conditions on the numbers). -/
theorem PreCouplingConstants.eventually_hasPlaquetteHistories [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∃ aCirc : ℝ, 0 < aCirc ∧
      ∀ Q, K.IsStepConstants hr hG eMc Q → ∃ Hc : HistoryPlaquetteConstants, Hc.aCirc = aCirc ∧
        ∀ C : PreCouplingConstants L, C.FitsStepConstants eMc Q →
          ∀ M₀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
            C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G,
              S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc Q.O →
                𝔇.c.HasOperationNumbers M₀ aStar → S.HasPlaquetteHistories 𝔇 Hc := by
  filter_upwards [MinimiserConstants.eventually_exists_isHistoryPlaquetteConstants hr hG hL]
    with K hK
  filter_upwards [hK] with eMc ⟨aCirc, haCirc, h⟩
  refine ⟨aCirc, haCirc, fun Q hQ ↦ ?_⟩
  obtain ⟨Hc, rfl, -, hHc⟩ := h Q.O hQ.isOldTestsConstants
  refine ⟨Hc, rfl, fun C hC M₀ aStar ha ha' ↦ ?_⟩
  refine (eventually_isHistoryPlaquetteNumbers hQ hC Hc M₀ ha ha').mono ?_
  intro γ hγ S hS 𝔇 h𝔇 hnum hop
  exact ⟨hnum.isHistoryPlaquetteConstants hHc, hS 𝔇 h𝔇 hnum hop⟩

end WilsonLoop

end CoreLean
