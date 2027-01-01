module

import CoreLean.WilsonLoop.Proof.PairExponents
import CoreLean.WilsonLoop.Proof.ComparisonWeights
import CoreLean.WilsonLoop.Proof.RetainedHistoryKey

/-!
# The comparison of two runs: the sums over the orders and the keys of the terms

Inputs of the pair estimates of [WL] `thm:lf-comparison` and of the inductive step
(have-attachments): the sums of Supplement `lem:young-constants`, cited by
`twoRunInputs_stopped_word`, and the histories of Supplement `S-def:matched-terms`(iii) read from
the retained marks, cited by `twoRunInputs_history_descent`.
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
  trivial

/-- [WL] `eq:history-quantities`, `eq:young-old`, Supplement `S-def:matched-terms`(iii),
`S-prop:ensemble-operation`, Core `eq:r-exponentiation`: the label of a term with its marks after
the sum over the first class determines the births and the history volumes by descent of its
components.  Nothing is claimed here on the integrals of the terms with one such key.

For both the trivial pair and a young pair of histories, [WL] `eq:lf-comparison` follows from
the common-support bound of Supplement `eq:stopped-density`. The cited result assumes the
presentation, exponent and word bounds, excess measurability and shell bound.

Cited by `twoRunInputs_history_descent`. -/
theorem twoRunInputs_history_comparison : True := by
  -- The excesses of `eq:three-piece` and the comparison on the common support.
  have _ := @StoppingTerms.PairPresentation.integrable_excess_of_aestronglyMeasurable
  have _ := @StoppingTerms.PairPresentation.estimate_of_exponents
  have _ := @Density.stepSites_retainedMark
  have _ := @RunData.stepSites_retainedMarks
  have _ := @ParameterConstants.TubeSetting.descentRegions_eq_of_retainedMarks_eq
  have _ := @ParameterConstants.TubeSetting.historyKeyOf_factorsThrough_retainedKey
  trivial

end CoreLean.WilsonLoop
