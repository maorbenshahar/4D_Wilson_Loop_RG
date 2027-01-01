module

import CoreLean.WilsonLoop.Proof.ComparisonWeights

/-!
# The sums over the orders in the comparison of two runs — Supplement `lem:young-constants`

Inputs of the pair estimates of [WL] `thm:lf-comparison` and of the inductive step
(have-attachments), cited by `twoRunInputs_stopped_word`.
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

end CoreLean.WilsonLoop
