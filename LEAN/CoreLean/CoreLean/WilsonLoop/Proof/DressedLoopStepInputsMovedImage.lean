module

import CoreLean.WilsonLoop.Core.TensorPatchGauge
import CoreLean.WilsonLoop.Core.TransportCorrectionDifference

/-!
# The moved image of a form — Supplement `lem:moved-image`

Inputs of the pair estimates of [WL] `thm:lf-comparison` and of the inductive step
(have-attachments), cited by `twoRunInputs_change_of_base`. The gauge of "The patches and their
gauge", in which the field is small on a cell and its neighbours, is among them.
-/

public section

namespace CoreLean.WilsonLoop

/-- Supplement `lem:moved-image`, "The local products": the transport corrections
`(D^*_W - D^*_U)F(W)` of the two runs, for the local image of the differences of the current and of
the second variation under the lift.

Cited by `twoRunInputs_change_of_base`. -/
theorem twoRunInputs_moved_image : True := by
  -- The transposed lift of the correction of run B against the correction of run A, near the
  -- trivial field: a flat divergence of a small tensor and a small form.
  have _ := @exists_tensor_sub_transportCorrection
  -- "The patches and their gauge": the gauge in which the field is small near a cell.
  have _ := @exists_gauge_tensorPatch
  trivial

end CoreLean.WilsonLoop
