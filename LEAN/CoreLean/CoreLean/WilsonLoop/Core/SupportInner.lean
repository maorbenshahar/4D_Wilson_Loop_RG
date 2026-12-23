import CoreLean.RetainedSupportInner
import CoreLean.RetainedUnitFormTrivialReblock

/-!
# The inner domain of a support on the walk grid

## Main statements

* `gridDirichlet_inner` supplies the grid hypothesis for the Dirichlet problem on
  the inner domain.

## Implementation notes

Apply upstream's `retained_support_inner_grid` at the new block size. Reblocking
preserves the underlying torus and the fine spacing.

## References

Core, `def:support`, `thm:landau-operators`, `lem:free-hessian`.
-/

namespace CoreLean.WilsonLoop

open Lattices RetainedUnit WalkLocal RetainedVariational

/-- At block size `L^m` the inner domain is already a union of cells of the walk grid
(Core `def:support`, `thm:landau-operators`). -/
theorem gridDirichlet_inner (S : SeqDom) (m R₁ : ℕ) (hm : m ≤ S.mM)
    (W : Set (Tor (ellT S.L S.mT))) :
    let T := retainedBaseReblock S m hm (retained_base_cells hm)
    ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R),
      WalkBridge.GridDirichlet T hM hR (retainedSupportInner S m R₁ W) := by
  intro T hM hR
  have hR' : 12 * T.L ≤ (retainedBaseReblock T T.mM le_rfl (retained_base_cells le_rfl)).R := by
    change 12 * T.L ≤ T.R * T.L ^ (T.mM - T.mM)
    simpa using hR
  refine gridDirichlet_reblock T T.mM le_rfl _ (Or.inr ?_) hM hR'
  have he : ((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k 0 =
      (S.L : ℝ) ^ m * SequenceAverages.a0 S := by
    simp [T, retainedBaseReblock, sp, SequenceAverages.a0]
  rw [he]
  exact retained_support_inner_grid S m R₁ W

end CoreLean.WilsonLoop
