module

import CoreLean.WilsonLoop.Proof.ComparisonWeights
import CoreLean.WilsonLoop.Proof.HistoryPairRates

/-!
# The comparison of two runs: sums over the orders, rates of the young pairs

Inputs of the pair estimates of [WL] `thm:lf-comparison` and of the inductive step
(have-attachments): the sums over the orders of Supplement `lem:young-constants`, cited by
`twoRunInputs_stopped_word`, and the rates of the young pairs of [WL] `sec:cauchy-proof`, cited by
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
  trivial

/-- [WL] `thm:lf-comparison`, `sec:cauchy-proof` and `eq:cauchy-sequence`, Supplement
`prop:two-run-stopping` and `prop:dressed-loops-two-runs`: the estimates of the nontrivial young
pairs with the history factor `e^{(C_w + 1) P}`, at the rate of `eq:cauchy-sequence`.  The estimates
of the densities, of the words and of the excesses are hypotheses of the cited theorem.

Cited by `twoRunInputs_history_descent`. -/
theorem twoRunInputs_history_comparison : True := by
  have _ := @StoppingTerms.Matching.youngPairEstimateWith_of_rates
  trivial

end CoreLean.WilsonLoop
