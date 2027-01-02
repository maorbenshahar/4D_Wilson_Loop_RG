module

import CoreLean.WilsonLoop.Proof.CollectedCoeffCover
import CoreLean.WilsonLoop.Proof.CommonCoefficientCovers

/-!
# Inputs for the collected coefficients of the construction

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_collected_coeff` records the choice of a
  coefficient from moments on covers and the choice over all targets and steps.

## Implementation notes

The construction still has to supply compatible moment data by induction. The choices
preserve the relation to those data needed for the densities on each torus.

## References

[WL] `def:construction`, `eq:beta-definition`, `lem:infinite-volume`, `prop:coefficients`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Records two inputs to [WL] `def:construction` for the second family. The first assumes
the moment estimates, extension agreement in the limit and continuity inputs of the proof
of `prop:coefficients`. The second allows the limit and reference estimates of
`lem:infinite-volume`(i), (iii) to be retained in the choice at all admissible steps. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_collected_coeff : True := by
  have _ := @exists_secondCoeff_of_cover
  have _ := @ParameterConstants.exists_isCollectedCoeff_of_steps
  -- [WL] `lem:infinite-volume`(i), (iv): retain the prefix coefficient on all later covers.
  have _ := @ParameterConstants.TubeSetting.transfer_refBound_of_common_covers
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
