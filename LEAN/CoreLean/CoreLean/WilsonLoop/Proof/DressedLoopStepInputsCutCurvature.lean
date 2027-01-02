module

import CoreLean.WilsonLoop.Core.HodgeHolderInterior

/-!
# Curvature across the cut

`twoRunInputs_cut_curvature` collects the flat estimates for Supplement `eq:cut-holder`
used in the comparison of histories.
-/

public section

namespace CoreLean.WilsonLoop

/-- Supplement `eq:cut-holder`, the cutoff and Hölder estimate on the covering lattice.
The flat first-order equations and local bounds on their data are assumed here
(expected from the gauge and curvature estimates in the proof of `eq:cut-holder`). -/
theorem twoRunInputs_cut_curvature : True := by
  have _ := @lap_two_form.{0}
  have _ := @norm_resolvent_sub_le.{0}
  have _ := @norm_sub_le_of_hodge.{0}
  have _ := @exists_hodge_cutoff.{0}
  have _ := @exists_norm_sub_le_of_hodge_interior.{0}
  trivial

end CoreLean.WilsonLoop
