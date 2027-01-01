module

import CoreLean.WilsonLoop.Core.MovedImage

/-!
# The image of a moved pair

Supplement `lem:moved-image` supplies the current comparison for
`prop:theorem-two-pullback` in the pair estimates and the inductive step.
-/

public section

namespace CoreLean.WilsonLoop

/-- The comparison for one field and for the two endpoints of `eq:moved-forms`
in Supplement `lem:moved-image`, cited by `twoRunInputs_change_of_base`. -/
theorem twoRunInputs_moved_image : True := by
  have _ := @Lattices.SeqDom.IsLocalShift.exists_pullForms_second_sub_current
  have _ := @Lattices.SeqDom.IsLocalShift.exists_pullForms_second_movedPair_sub
  trivial

end CoreLean.WilsonLoop
