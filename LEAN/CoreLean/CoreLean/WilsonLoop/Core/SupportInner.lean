import CoreLean.P3B14b
import CoreLean.RetainedSupportInner
import CoreLean.RetainedUnitFormTrivialReblock

/-!
# The inner domain of a support on the walk grid

## Main statements

* `gridDirichlet_inner` supplies the grid hypothesis for the Dirichlet problem on
  the inner domain.
* `retained_support_inner_wide_of_collar` gives width using the collar at any
  separation `R₂'` with `27 + 5 R₁ ≤ R₂' L`.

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

open SequenceAverages Set

/-- **Width of the inner domain from a strict collar** (Core `def:support`,
`thm:support`). In upstream's `retained_support_inner_wide` it suffices that
`R₂' L ≥ 27 + 5 R₁`. In units of the block side, reserve `21 + 5 R₁` for the
distance to the exterior, one for the cell and at most five for the neighbourhood
of `Ω₁`. This allows the strict collar at `R₂ - 1` in `lem:free-hessian`. -/
theorem retained_support_inner_wide_of_collar (S : SeqDom) (m R₁ R₂' : ℕ)
    (hm : 1 ≤ m) (hR : 27 + 5 * R₁ ≤ R₂' * S.L) (W : Set (Tor (ellT S.L S.mT)))
    (hW : RetainedSupportWideCollar S m R₂' W) :
    S.IsWide (retainedSupportInner S m R₁ W) := by
  let a := sp S.L S.k m
  have ha : 0 < a := sp_pos S.Lpos m
  have hR' : 27 + 5 * (R₁ : ℝ) ≤ R₂' * (S.L : ℝ) := by exact_mod_cast hR
  have hsize : (21 + 5 * (R₁ : ℝ)) * a + a + 5 * sp S.L S.k 1 ≤
      (R₂' : ℝ) * S.L ^ m * sp S.L S.k 1 := calc
    _ ≤ (27 + 5 * (R₁ : ℝ)) * a := by
      have hsp : sp S.L S.k 1 ≤ a := S.sp_mono hm
      linarith only [hsp]
    _ ≤ ((R₂' : ℝ) * S.L) * a := mul_le_mul_of_nonneg_right hR' ha.le
    _ = _ := by simp only [a, sp, pow_one]; ring
  right
  rintro x ⟨y, hy, hxy⟩
  obtain ⟨c, hc, hxc⟩ := cells_cover ha x
  have hfar (z) (hz : z ∈ cell a c) (u) (hu : u ∉ W) :
      (21 + 5 * (R₁ : ℝ)) * a < dist z u := by
    have ht := dist_triangle4 u z x y
    rw [dist_comm u z] at ht
    linarith only [hsize, hW u hu y hy, ht, RetainedSmallField.cell_dist_le S hz hxc, hxy]
  refine mem_iUnion₂.mpr ⟨c, ⟨hc, ?_, fun z hz u hu ↦ (hfar z hz u hu).le⟩, hxc⟩
  intro z hz
  by_contra hn
  have h := hfar z hz z hn
  rw [dist_self] at h
  exact (not_lt_of_ge (by positivity)) h

end CoreLean.WilsonLoop
