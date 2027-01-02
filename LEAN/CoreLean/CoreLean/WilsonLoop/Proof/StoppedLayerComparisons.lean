module

public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.PairLayerBounds
public import CoreLean.WilsonLoop.Proof.StoppedComparisonsOfRun

/-!
# Layer comparisons at the stopping grids of two runs

## Main definitions and results

* `ZeroCouplingSetting.WLConstruction.HasLayerComparisons` asks for the local comparisons
  of the terms grouped by descent history, uniformly for large cutoffs.
* `HasLayerComparisons.hasStoppedComparisons` gives the density, word and integrated
  excess estimates on these terms.
* `exists_eventually_hasStoppedComparisons_of_layers` carries the implication through
  the choice of constants and the small coupling bounds of [WL] `app:constants`.

## Implementation notes

The volume in the density estimate is the fourth power of the side at the stopping
order. By `cellNum_stoppingTubeSetting` this side is fixed before the cutoff. The soft
shell has its own bound `Nq ^ 4` on the number of tests. Each of the two measures can
be rescaled after choosing the matching.

## References

* [WL] `eq:stopping-sites`, `lem:matched-decomposition`, `eq:young-old`, `eq:three-piece`,
  `lem:soft-shells`, `thm:lf-comparison`, `prop:stopping-shells`, `eq:leading-word-difference`,
  `sec:cauchy-proof`.
* Supplement `def:matched-terms`, `lem:matched-terms`, `eq:excess-tests`, `eq:comparison-scales`,
  `prop:two-run-stopping`, `eq:stopped-density`, `prop:dressed-loops-two-runs`, `eq:loop-numbers`.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped NNReal

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting.WLConstruction

variable {N L : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants}

/-- The side at order `K - j_q`, written as the side at level `q` refined `j_q - q` times
([WL] `eq:stopping-sites`). The formula holds also at `K = j_q`. -/
theorem cellNum_stoppingTubeSetting {w : P.WLConstruction T} {g : ℝ} (hg : 0 < g)
    (hle : g ≤ w.rg.constants.γ₀) {mT q K : ℕ} (hK : w.rg.stoppingIndex g q ≤ K) :
    (w.stoppingTubeSetting hg hle mT q K hK).cubeSystem.cellNum (K - w.rg.stoppingIndex g q) =
      L ^ (w.rg.stoppingIndex g q - q) * (2 * L ^ (mT + q)) := by
  rw [stoppingTubeSetting, levelTubeSetting, ParameterConstants.cellNum_levelTubeSetting _ le_rfl,
    Nat.sub_right_comm, Nat.sub_sub_self hK]

/-- Joint physical data assumed here on every matching preserving descent histories
([WL] `lem:matched-decomposition`, Supplement `lem:matched-terms`). For each young pair
we require the two weighted maps on a common space, the layer costs of Supplement
`prop:two-run-stopping`, the word estimates of [WL] `lem:term-bound` and Supplement
`prop:dressed-loops-two-runs`, and shell data for [WL] `thm:lf-comparison` and
`prop:stopping-shells`. The charges are summed separately in the two runs.

The constants precede `K`. In particular `F` controls the layers, `R` the word change with
the constant exponent of run A, and `D₀` the change of exponent shared by all young pairs.
Here `s` denotes the soft width in [WL] `prop:stopping-shells`. -/
def HasLayerComparisons (w : P.WLConstruction T) (Λ Cw : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀)
    (E : Ensemble (2 * L ^ (mT + q)) G), E.Admissible Λ →
    w.rg.constants.qsharp E.repConst g ≤ q →
    ∃ (S : ComparisonScales) (c C b a ε κ s U D δ F R D₀ : ℝ) (r Nq : ℕ),
      0 < c ∧ 0 ≤ C ∧ 0 ≤ b ∧ 0 ≤ a ∧ 0 ≤ ε ∧ 0 < κ ∧ 0 < s ∧
      0 ≤ D ∧ 0 < δ ∧ 0 ≤ F ∧ 0 ≤ D₀ ∧ 2 * F ≤ C ∧ R + 2 * D₀ * b ≤ C ∧
      ∀ᶠ K : ℕ in atTop, ∀ (hK : w.rg.stoppingIndex g q < K)
        (DA : w.StoppingTermsData hg hle hK.le E)
        (DB : w.StoppingTermsData hg hle (hK.le.trans K.le_succ) E)
        (M : (w.historyTerms hg hle hmq hK.le E DA).Matching
          (w.historyTermsSucc hg hle hmq hK.le E DB)),
        M.PreservesHistory (w.descentHistory hg hle hmq hK.le E DA)
          (w.descentHistorySucc hg hle hmq hK.le E DB) →
        ∃ (u v : ℝ≥0) (hu : u ≠ 0) (hv : v ≠ 0),
          (M.smulMeasure hu hv).HasLayerComparison
            ((w.descentHistory hg hle hmq hK.le E DA).smulMeasure u hu)
            ((w.descentHistorySucc hg hle hmq hK.le E DB).smulMeasure v hv) S K c F R D₀ C b Cw
            (E.leadingWordRate a ε κ r L (K - w.rg.stoppingIndex g q))
            s U Nq (D * (L : ℝ) ^ (-(δ * ((K - w.rg.stoppingIndex g q : ℕ) : ℝ))))

/-- The assumed layer, word and shell estimates give the stopped comparisons of [WL]
`sec:cauchy-proof`, retaining the separate rates of `eq:leading-word-difference` and
`prop:stopping-shells` and both normalisations. -/
theorem HasLayerComparisons.hasStoppedComparisons {w : P.WLConstruction T} {Λ Cw : ℝ}
    (h : w.HasLayerComparisons Λ Cw) : w.HasStoppedComparisons Λ Cw := by
  intro mT q hmq g hg hle E hE hq
  obtain ⟨S, c, C, b, a, ε, κ, s, U, D, δ, F, R, D₀, r, Nq,
    hc, hC, hb, ha, hε, hκ, hs, hD, hδ, hF, hD₀, hCF, hR, hlayers⟩ :=
    h mT q hmq g hg hle E hE hq
  let j := w.rg.stoppingIndex g q
  let side := L ^ (j - q) * (2 * L ^ (mT + q))
  refine ⟨S, c, C, (side : ℝ) ^ 4, b, a, ε, κ, s, U, D, δ, r, Nq,
    hc, hC, pow_nonneg (Nat.cast_nonneg _) _, hb, ha, hε, hκ, hs, hD, hδ, ?_⟩
  filter_upwards [hlayers, StoppingTerms.eventually_hasStoppedComparison_of_layers S j
    (Cw := Cw) hc.le hF hD₀ hb hCF hR] with K hlayers hcompare
  intro hK DA DB M hM
  obtain ⟨u, v, hu, hv, hdata⟩ := hlayers hK DA DB M hM
  have hlam : 0 ≤ E.leadingWordRate a ε κ r L (K - j) := by
    rw [E.leadingWordRate_eq]
    exact mul_nonneg (E.leadingWordCoeff_nonneg ha hε r) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hside := cellNum_stoppingTubeSetting (mT := mT) hg hle hK.le
  exact ⟨u, v, hu, hv, hcompare (Nat.sub_add_cancel hK.le) (hM.smulMeasure hu hv)
    (cubeSystem_isShift_historyTermsSucc hmq hK.le E DA DB) hlam hs
    (congrArg (fun n : ℕ ↦ (n : ℝ) ^ 4) hside).le hdata⟩

end ZeroCouplingSetting.WLConstruction

variable {N : ℕ}

/-- Stopped comparisons for [WL] `sec:cauchy-proof` from the assumed joint physical data.
The history coefficient is fixed before the construction. Both runs have the same box
numbers `p.s` and `p.M₀` as required for the mixed tests ([WL] `lem:shared-parameters`).

The source also uses control of `β^c` across the runs (Supplement `eq:affine-two-runs`)
for the layer costs, the word difference and the common exponent difference.
`HasDensities` states neither this comparison nor compatibility of the physical variables.
The implication for a single construction does not use `HasDensities`. Its realisation
at positive orders is a separate problem since `CoreTerm.stepTerm` retains the old
action where Core `lem:step-term` prescribes a new one. -/
theorem exists_eventually_hasStoppedComparisons_of_layers (G : GaugeGroup N)
    [CompactSpace G.carrier] [NeZero N] {L : ℕ} [NeZero L] {Λstar : ℝ}
    (h : ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦ ∃ b : ℝ, 1 ≤ b ∧
      P.ForallWLConstructionsBelow T C eMc O Hc
        (fun w ↦ w.HasDensities K ∧ w.HasFixedNumbers p)
        (·.HasLayerComparisons Λstar b)) :
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦ ∃ b : ℝ, 1 ≤ b ∧
      P.ForallWLConstructionsBelow T C eMc O Hc
        (fun w ↦ w.HasDensities K ∧ w.HasFixedNumbers p)
        (·.HasStoppedComparisons Λstar b) := by
  refine h.mono ?_
  rintro P T C eMc O Hc K p - ⟨b, hb, hcomp⟩
  exact ⟨b, hb, hcomp.mono fun _ _ hw ↦ hw.hasStoppedComparisons⟩

end CoreLean.WilsonLoop
