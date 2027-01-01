module

import CoreLean.WilsonLoop.Proof.PairExponents
import CoreLean.WilsonLoop.Proof.PairSoftShells
import CoreLean.WilsonLoop.Proof.ComparisonDecay
import CoreLean.WilsonLoop.Proof.ComparisonWeights
import CoreLean.WilsonLoop.Proof.HistoryExcess
import CoreLean.WilsonLoop.Proof.HistoryLabelWeight
import CoreLean.WilsonLoop.Proof.HistoryPairRates
import CoreLean.WilsonLoop.Proof.RetainedHistoryKey
import CoreLean.WilsonLoop.Proof.SummedEndpointHistory
import CoreLean.WilsonLoop.Proof.SummedHistoryNumerator
import CoreLean.WilsonLoop.Proof.TrivialPairRates

/-!
# Comparing two runs — sums over the orders, history keys, numerators, excesses and rates

Inputs of the pair estimates of [WL] `thm:lf-comparison` and of the inductive step
(have-attachments): the sums over the orders of Supplement `lem:young-constants`, cited by
`twoRunInputs_stopped_word`; the histories of Supplement `S-def:matched-terms`(iii) read from
the retained marks, the numerators of the terms with a given history in [WL]
`sec:cauchy-proof`, the density comparison and excesses of [WL] `thm:lf-comparison`, and the
rates of the trivial pair and the other young pairs of [WL] `sec:cauchy-proof`, all cited by
`twoRunInputs_history_descent`.
-/

public section

namespace CoreLean.WilsonLoop

/-- Supplement `eq:comparison-scales` and `lem:young-constants`: the sums over the orders against
the weights `m_i = Λ (i + 1) t^i + ĝ_i w`, for the comparison of the densities in
`prop:two-run-stopping`.

Cited by `twoRunInputs_stopped_word`. -/
theorem twoRunInputs_comparison_weights : True := by
  -- The numerical hypotheses of `uniform_comparison` from `eq:coupling-smallness`, at the
  -- reference couplings of a tube and at the rate `w`.
  have _ := @exists_comparisonWeight_strict_bound
  have _ := @ParameterConstants.TubeSetting.isCouplingSlope_ref
  have _ := @ComparisonScales.logFactor_pos
  have _ := @ComparisonScales.rpow_le_comparisonRate
  -- The hypothesis `tail_le` of `EndpointComparison` over a retained interval.
  have _ := @ComparisonScales.eventually_mul_rpow_le_comparisonRate
  -- The full count of `prop:two-run-stopping` and the late terms of `lem:young-constants`.
  have _ := @ComparisonScales.eventually_full_count_le_comparisonRate
  have _ := @ComparisonScales.eventually_logFactor_mul_pow_le
  trivial

/-- [WL] `eq:history-quantities`, `eq:young-old`, `lem:term-bound`, `lem:old-component` and
`sec:cauchy-proof`, Supplement `S-def:matched-terms`(iii), `S-prop:ensemble-operation`, Core
`eq:r-exponentiation`: the label of a term with its marks after the sum over the first class
determines the births and the history volumes by descent of its components; the numerator of the
terms with a given label, births and history volumes is bounded through a loop with the same sums
over these terms, the quotient of Supplement `S-prop:ensemble-operation`. The loop of a summed
endpoint family has these sums at every step of a run. The existence of the family and the bound of
its loop are hypotheses.

[WL] `thm:lf-comparison`, `sec:cauchy-proof` and `eq:cauchy-sequence`, Supplement
`prop:two-run-stopping` and `prop:dressed-loops-two-runs`: the estimates of the nontrivial young
pairs with the history factor `e^{(C_w + 1) P}` and of the trivial pair with the shell bound of
[WL] `prop:stopping-shells`, both at the rate of `eq:cauchy-sequence`. Both theorems assume
presentations with bounds on the densities, words and excesses.

For a given presentation of either kind of pair, [WL] `eq:lf-comparison` follows a.e. from
the exponent bound on the common support, assumed here (expected from Supplement
`eq:stopped-density`). The excess of `eq:three-piece` is integrable if it is a.e. strongly
measurable, which follows from a.e. strong measurability of the tests and rests. The full
pair estimate assumes the word bounds, excess measurability and a bound on its integral.

[WL] `thm:lf-comparison`, Supplement `eq:excess-tests`: the sum of the excesses of the nontrivial
young pairs with the factor `e^{C_w P}`, from charges in the two runs. The bounds of the excesses by
the charges and of the sums of the charges are hypotheses of the general summation theorem.
When the charges are the masses, the assumed `prop:large-field-weight` bounds their weighted
sums over the nontrivial young terms.

For the all-small-field pair, [WL] `eq:three-piece`, `lem:soft-shells` and
`prop:stopping-shells` bound the two excesses before division. The comparison of the tested
quantities and the sharp mass bounds on each run are hypotheses of the soft product estimate.

Cited by `twoRunInputs_history_descent`. -/
theorem twoRunInputs_history_comparison : True := by
  -- The excesses of `eq:three-piece` and the comparison on the common support.
  have _ := @StoppingTerms.PairPresentation.aestronglyMeasurable_excess
  have _ := @StoppingTerms.PairPresentation.integrable_excess_of_aestronglyMeasurable
  have _ := @StoppingTerms.PairPresentation.lf_comparison_of_exponents
  have _ := @StoppingTerms.PairPresentation.estimate_of_exponents
  -- Each excess of the trivial pair uses the sharp bound of its own run.
  have _ := @StoppingTerms.PairPresentation.integral_excess_le_of_majorants
  have _ := @StoppingTerms.PairPresentation.integral_excess_le_of_softProduct.{0}
  have _ := @Density.stepSites_retainedMark
  have _ := @RunData.stepSites_retainedMarks
  have _ := @ParameterConstants.TubeSetting.descentRegions_eq_of_retainedMarks_eq
  have _ := @ParameterConstants.TubeSetting.historyKeyOf_factorsThrough_retainedKey
  have _ := @Density.norm_historyNumerator_le_of_summed
  have _ := @ParameterConstants.TubeSetting.norm_termNumerator_historyStoppingTerms_le_of_summed
  -- The sums of a summed endpoint family over the terms with one history.
  have _ := @ParameterConstants.ChainRunSetting.IsSummedEndpointFamily.isSummedLoop_history
  have _ := @ParameterConstants.ChainRunSetting.IsSummedEndpointFamily.isSummedLoop_history_const
  -- The assumed history bound of `prop:large-field-weight` also bounds the labels.
  have _ := @ZeroCouplingSetting.WLConstruction.HasHistoryLargeFieldWeight.hasLargeFieldWeight
  -- The excesses of the young pairs, summed from charges in the two runs.
  have _ := @StoppingTerms.Matching.PreservesHistory.summable_and_tsum_weight_mul_excess_le
  have _ := @StoppingTerms.ComponentHistory.summable_and_tsum_youngSet_historyWeight_mul_mass_le
  have _ := @StoppingTerms.Matching.PreservesHistory.summable_and_tsum_weight_mul_excess_le_of_mass
  -- The nontrivial young pairs and the all-small-field pair at the common rate.
  have _ := @StoppingTerms.Matching.youngPairEstimateWith_of_rates
  have _ := @StoppingTerms.trivialPairEstimate_of_rates
  trivial

end CoreLean.WilsonLoop
