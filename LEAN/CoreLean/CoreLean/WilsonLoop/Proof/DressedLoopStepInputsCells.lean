module

import CoreLean.WilsonLoop.Proof.HistoryRunCellIdentity

/-!
# Inputs of the cell identity — Supplement `lem:cell-identity`, `lem:affine-two-runs`

Inputs of `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities` (have-attachments): add new `have _ := @…`
lines here for the cell identity on the history runs. The groups are cited in
`twoRunInputs_affine_counterterms`.
-/

public section

namespace CoreLean.WilsonLoop

open ParameterConstants.TubeSetting

/-- Supplement `lem:cell-identity` for the second family of the history runs on the covers, for the
affine counterterms of `lem:affine-two-runs`. -/
theorem twoRunInputs_cell_identity_runs : True := by
  -- Core `eq:small-domain-agreement` on smaller sets of pairs.
  have _ := @RegularFamily.Agrees.mono_pairs
  -- The pairs of Core `def:derived-terms` on the step frame lie in the open classes of the run.
  have _ := @HistoryRun.StepWitness.derivedOver_subset_density_openOver
  have _ := @HistoryRun.cellIdentity_infiniteVolume_second
  have _ := @HistoryRun.cellIdentity_infiniteVolume_second_of_derivedOver
  trivial

end CoreLean.WilsonLoop
