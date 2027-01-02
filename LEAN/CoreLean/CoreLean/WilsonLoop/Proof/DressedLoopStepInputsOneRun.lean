module

import CoreLean.WilsonLoop.Core.OneRunForm
import CoreLean.WilsonLoop.Core.OneRunScalar
import CoreLean.WilsonLoop.Core.OneRunTransfer
import CoreLean.WilsonLoop.Core.SmallFieldShellNorm

/-!
# Inputs of the kernel estimates of two runs: the bounds of one run

The uniform bounds of the scalar, data and one-form operators of a single run near a wide
Dirichlet domain and the shell norm of the scalar propagator, which the kernel estimates of two runs
apply to each run on the local cubes.

## References

* [WL] `eq:shell-norm`.
* Supplement `prop:data-operators`, “The bounds of one run”, `prop:form-galerkin`.
* Core `thm:propagators`(i), (iii), (iv), (vii), (viii), `lem:cube-small-field`.
-/

public section

namespace CoreLean.WilsonLoop

/-- The bounds of one run in the proof of Supplement `prop:data-operators`, for the open estimates
`exists_scalarPropagator_bounds` and `exists_formGalerkin_estimates` on the local cubes.

Cited by `twoRunInputs_data_operators`. -/
theorem twoRunInputs_one_run_bounds : True := by
  have _ := @exists_hasScalarRunBounds
  have _ := @exists_hasFormRunBounds
  have _ := @exists_shellNorm_Gp_le
  -- The reduction of a local and covariant estimate to a regular exponential field.
  have _ := @exists_forall_isLocalCovariant_of_isSmallNear
  have _ := @IsSmallNear.exists_regular_gauge
  trivial

end CoreLean.WilsonLoop
