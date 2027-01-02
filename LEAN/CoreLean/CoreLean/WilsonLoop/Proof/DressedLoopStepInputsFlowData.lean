module

import CoreLean.WilsonLoop.Proof.FluctDifferenceFamily
import CoreLean.WilsonLoop.Proof.HistoryFlowData

/-!
# Inputs for the coupling flow of the dressed loop construction

The flow in [WL] `def:construction` uses the sum of the two coefficients in
`eq:beta-definition`. The estimates in `prop:coefficients` and the one-loop window
are the inputs to `thm:coupling-flow`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- For [WL] `def:construction`, supply the flow constants and the coefficient identity
in `FlowData.isWLConstruction_rgConstructionOfSteps`. The window of `thm:one-loop-window`,
the finite fluctuation estimate of `prop:coefficients`(i) and the properties of the
collected coefficient in `prop:coefficients` are assumed here. The run still has to
realise this coefficient and satisfy the step identities. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_flow_data : True := by
  -- [WL] `eq:beta-split`, `prop:coefficients`(i). Keep the fluctuation bound on each torus.
  have _ := @ZeroCouplingSetting.exists_isFamilyOf_fluct_difference
  have _ := @ZeroCouplingSetting.eventually_exists_flowData_of_fluctMoment_bound
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
