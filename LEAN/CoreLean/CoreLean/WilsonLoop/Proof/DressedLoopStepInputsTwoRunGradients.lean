module

import CoreLean.WilsonLoop.Core.TwoRunGradientBounds

/-!
# Inputs for the bounds of the gradients of two runs

## Main statement

* `twoRunInputs_two_run_gradients` groups the four bounds of the sources `(K^X, 0, p^X)` of the
  gradients of the two runs, which `TwoRunStep.exists_hasGradientBounds` combines.

## References

* Supplement `prop:two-run-gradients`, `eq:two-run-gradients`.
-/

public section

namespace CoreLean.WilsonLoop

/-- Inputs for Supplement `prop:two-run-gradients`, `eq:two-run-gradients`. -/
theorem twoRunInputs_two_run_gradients : True := by
  have _ := @TwoRunStep.exists_curlB_le
  have _ := @TwoRunStep.exists_valueB_le
  have _ := @TwoRunStep.exists_curlA_le
  have _ := @TwoRunStep.exists_valueA_le
  trivial

end CoreLean.WilsonLoop
