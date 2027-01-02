module

import CoreLean.WilsonLoop.Core.CubeGauge

/-!
# Inputs for the curvature across the cut

## Main statements

* `twoRunInputs_cut_curvature` groups the inputs of Supplement `eq:cut-holder`.

## References

* Supplement `eq:cut-holder`; Core `lem:current-plaquettes`.
-/

public section

namespace CoreLean.WilsonLoop

/-- Inputs for the Hölder bound of the curvature across the cut, Supplement `eq:cut-holder`.

Cited by `twoRunInputs_history_comparison`. -/
theorem twoRunInputs_cut_curvature : True := by
  -- The gauge of coordinate paths on a cube, and its links at the bonds of both orientations.
  have _ := @exists_gauge_near_one
  have _ := @exists_gauge_near_one_of_cube
  have _ := @norm_val_sub_one_le_of_cube
  -- The equation of the current around a site, with flat differences up to bounded terms.
  have _ := @TensorDivergence.D0_ofs
  have _ := @TensorDivergence.Ds2_ofs
  have _ := @TensorDivergence.norm_flat_residual_le
  -- Ordinary Hölder quotients from transported ones, and conversely.
  have _ := @TensorDivergence.abs_norm_Ad_hol_sub_sub_le
  have _ := @TensorDivergence.abs_norm_Ad_hol_sub_sub_le_of_cube
  trivial

end CoreLean.WilsonLoop
