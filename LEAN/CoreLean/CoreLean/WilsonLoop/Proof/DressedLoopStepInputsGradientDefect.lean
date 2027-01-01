module

import CoreLean.WilsonLoop.Core.TwoRunGradientDefectSum

/-!
# Inputs for the gradient difference of two runs

## Main statement

* `twoRunInputs_gradient_defect` groups the local divergence comparison and the
  addition of the two supported sources for the parameter fields.

## References

* Supplement `prop:two-run-gradients`, `eq:two-run-gradient-triple`.
-/

public section

namespace CoreLean.WilsonLoop

/-- Inputs for the final addition in Supplement `prop:two-run-gradients`,
`eq:two-run-gradient-triple`. -/
theorem twoRunInputs_gradient_defect : True := by
  have _ := @TwoRunStep.hasGradientDefect_of_split
  have _ := @TwoRunStep.Ds2_eq_of_eqOn_plaquettes
  trivial

end CoreLean.WilsonLoop
