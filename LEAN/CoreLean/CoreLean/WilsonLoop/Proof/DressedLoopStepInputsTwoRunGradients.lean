module

import CoreLean.WilsonLoop.Core.QuadraticTransposeBound
import CoreLean.WilsonLoop.Core.TwoRunGradientBounds

/-!
# Inputs for the gradients and the quadratic terms of two runs

## Main statements

* `twoRunInputs_two_run_gradients` groups the four bounds of the sources `(K^X, 0, p^X)` of the
  gradients of the two runs, which `TwoRunStep.exists_hasGradientBounds` combines.
* `twoRunInputs_quadratic` groups the inputs for the comparison of the quadratic terms of the two
  runs in `eq:parameter-residual`.

## References

* Supplement `prop:two-run-gradients`, `eq:two-run-gradients`.
* Supplement `prop:two-run-parameter-fields`, `eq:parameter-residual`.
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

/-- Inputs for the quadratic terms of Supplement `prop:two-run-parameter-fields`,
`eq:parameter-residual`. -/
theorem twoRunInputs_quadratic : True := by
  -- Core `eq:remainder-transposes` at a difference of row currents and at `HᵀJ`.
  have _ := @TwoRunStep.exists_constraintTranspose_quadratic_le
  have _ := @TwoRunStep.exists_retainedTripleSetQuadraticOperator_le
  trivial

end CoreLean.WilsonLoop
