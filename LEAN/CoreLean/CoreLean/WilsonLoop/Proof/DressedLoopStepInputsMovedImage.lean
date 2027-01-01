module

import CoreLean.WilsonLoop.Core.TensorPatchGauge

/-!
# Inputs of the image of a moved pair — Supplement `lem:moved-image`

Inputs of `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities` (have-attachments): add new `have _ := @…`
lines here for Supplement `lem:moved-image`, which Supplement `prop:theorem-two-pullback` uses.
-/

public section

namespace CoreLean.WilsonLoop

/-- Supplement `lem:moved-image`: the current of the image of a moved pair.

Cited by the collection of the inputs which the two runs share. -/
theorem twoRunInputs_moved_image : True := by
  -- "The patches and their gauge": the gauge in which the field is small near a cell.
  have _ := @exists_gauge_tensorPatch
  trivial

end CoreLean.WilsonLoop
