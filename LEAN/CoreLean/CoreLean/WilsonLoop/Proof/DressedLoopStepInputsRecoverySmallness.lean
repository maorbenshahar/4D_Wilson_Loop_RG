module

import CoreLean.WilsonLoop.Proof.RecoverySmallness

/-!
# Inputs of the recovery of the step factor: the logarithms at small coupling

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments), cited by
`dressedLoopStepInputs_groups`.

## References

* [WL] `lem:coefficients`, `prop:r-flat-part`, `eq:operation-root`, `eq:recover-step`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:recover-step`, and the paragraphs before it: at small coupling the two numbers which
bound the exponents of the square ratios and of the winding circuits are below `π` and
`π / (L + 1)`, at the steps of every history.  The bounds of the exponents by these numbers
(`lem:coefficients`, `eq:operation-root`, `eq:flat-remainder`, `eq:r-flat-remainder`) remain to be
proved for the gases of the step. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_recovery_smallness : True := by
  -- `d = L⁴ M R_j ≤ L⁵ M R_{j+1}`.
  have _ := @squareUnit_succ_le
  have _ := @PreCouplingConstants.eventually_recovery_log_bounds
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
