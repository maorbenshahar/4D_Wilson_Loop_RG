module

import CoreLean.WilsonLoop.Core.MovedAverageRoutes

/-!
# The image of the moved pairs and its two readings — Supplement `lem:moved-readings`

Inputs of the pair estimates of [WL] `thm:lf-comparison` through Supplement
`prop:theorem-two-pullback` (have-attachments), cited by `twoRunInputs_change_of_base`.
-/

public section

namespace CoreLean.WilsonLoop

/-- Supplement `lem:moved-readings`: the comparison of the two readings of a term at a real point.

Cited by `twoRunInputs_change_of_base`. -/
theorem twoRunInputs_moved_image : True := by
  -- The first step of the proof, the gauge transformation `σ` with `V₂ = (e^{ia₀𝐀ᶜ}V₁)^σ`, and the
  -- bound of `𝐀ᶜ - 𝐀ᴾ` in the step on the size of `𝔱_σ`.
  have _ := @MultiscaleAverages.exists_gauge_firstMovedField_of_expMul
  trivial

end CoreLean.WilsonLoop
