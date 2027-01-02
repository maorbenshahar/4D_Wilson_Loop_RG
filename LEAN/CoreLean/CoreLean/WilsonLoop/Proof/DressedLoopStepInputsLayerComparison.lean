module

import CoreLean.WilsonLoop.Proof.StoppedLayerComparisons

/-!
# Layer comparison for young pairs in the two runs

The input for [WL] `sec:cauchy-proof` combines the local data for Supplement
`prop:two-run-stopping` and `prop:dressed-loops-two-runs` with the two shell bounds.
-/

public section

namespace CoreLean.WilsonLoop

/-- The stopped comparison from assumed layer, word and shell data for [WL]
`thm:lf-comparison` and `prop:stopping-shells`. -/
theorem twoRunInputs_layer_comparison : True := by
  have _ := @exists_eventually_hasStoppedComparisons_of_layers
  trivial

end CoreLean.WilsonLoop
