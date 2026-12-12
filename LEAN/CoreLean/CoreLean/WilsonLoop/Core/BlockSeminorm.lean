import CoreLean.WilsonLoop.Core.WalkTermFamily

/-!
# Block norms which are continuous seminorms — `def:block-bounds`

The kinds of objects of the walk expansions (upstream's `WalkFamilies.ObjKind`: sources, fields and
data) carry block norms `[f]_y` at the points `y` of `𝐁`, a restriction `1_X` to a set of sites, and
the adjoint action of gauge transformations.  In the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:block-bounds`) the block norms are maxima of
norms and of Hölder moduli of the values on a
block and its neighbourhood, on finite-dimensional spaces, and `1_X` sets the values off `X` to
zero.  Upstream's `ObjKind.IsBlockNorm` records three properties of the block norms (nonnegative,
homogeneous, dominating the norm); `ObjKind.IsBlockSeminorm` (`Core/WalkTermFamily.lean`) adds the
triangle inequality.  This file adds the remaining properties which the bounds of series of walk
terms use, each as its own predicate, so that every statement takes only what it uses.

## Main definitions

* `WalkFamilies.ObjKind.IsBlockSeminorm.seminorm`: the block norm at a point as a Mathlib
  `Seminorm`.
* `WalkFamilies.ObjKind.IsContinuousBlockSeminorm`: block seminorms bounded by a multiple of the
  norm at each point, hence continuous.
* `WalkFamilies.ObjKind.RestCompat`: `1_X 1_Y = 1_X` for `X ⊆ Y`.

## Main statements

* `WalkFamilies.ObjKind.IsContinuousBlockSeminorm.blk_tsum_le`: `[Σ_ι f_ι]_y ≤ Σ_ι [f_ι]_y`.
* `WalkFamilies.ObjKind.IsBlockNorm.summable_of_summable_blk`: a series converges if the series of
  its block norms converge, in a complete space.

## References

* Core, `def:block-bounds`, `lem:walk-expansion-parameters`.
-/

noncomputable section

namespace CoreLean.WalkFamilies.ObjKind

open Lattices SeqDom SequenceAverages

variable {N : ℕ} {S : SeqDom} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {κ : ObjKind (N := N) (S := S) E}

/-- The block norm at a point as a seminorm. -/
def IsBlockSeminorm.seminorm (h : κ.IsBlockSeminorm) (U : Config N (SequenceAverages.N0 S))
    (y : WalkLocal.Bp S) : Seminorm ℂ E :=
  Seminorm.of (fun f ↦ κ.blk U f y) (fun f g ↦ h.add_le U f g y) (fun c f ↦ h.smul U c f y)

@[simp]
theorem IsBlockSeminorm.seminorm_apply (h : κ.IsBlockSeminorm)
    (U : Config N (SequenceAverages.N0 S)) (y : WalkLocal.Bp S) (f : E) :
    h.seminorm U y f = κ.blk U f y :=
  rfl

/-- **Block norms which are continuous seminorms** (Core, `def:block-bounds`: maxima of norms of the
values on a block and its neighbourhood, on finite-dimensional spaces): seminorms
(`ObjKind.IsBlockSeminorm`) which are bounded by a multiple of the norm at each point, hence
continuous (`IsContinuousBlockSeminorm.continuous_blk`). -/
structure IsContinuousBlockSeminorm (κ : ObjKind (N := N) (S := S) E) : Prop
    extends κ.IsBlockSeminorm where
  /-- `[f]_y ≤ C‖f‖`. -/
  le_norm : ∀ U y, ∃ C : ℝ, ∀ f, κ.blk U f y ≤ C * ‖f‖

/-- **The restrictions are compatible with the inclusions**: `1_X(1_Y f) = 1_X f` for `X ⊆ Y` (Core,
`def:block-bounds`: `1_X` sets the values off `X` to zero). -/
def RestCompat (κ : ObjKind (N := N) (S := S) E) : Prop :=
  ∀ X Y f, X ⊆ Y → κ.rest X (κ.rest Y f) = κ.rest X f

namespace IsContinuousBlockSeminorm

variable (h : κ.IsContinuousBlockSeminorm) (U : Config N (SequenceAverages.N0 S))
  (y : WalkLocal.Bp S)
include h

/-- **The block norm at a point is continuous.** -/
theorem continuous_blk : Continuous fun f ↦ κ.blk U f y := by
  obtain ⟨C, hC⟩ := h.le_norm U y
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun f g ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  calc |κ.blk U f y - κ.blk U g y| ≤ κ.blk U (f - g) y :=
        abs_sub_map_le_sub (h.toIsBlockSeminorm.seminorm U y) f g
    _ ≤ C * ‖f - g‖ := hC _
    _ ≤ C.toNNReal * ‖f - g‖ := by gcongr; exact Real.le_coe_toNNReal C

/-- **The block norm of a series is at most the series of the block norms**
(`[Σ_ι f_ι]_y ≤ Σ_ι [f_ι]_y`); if the series does not converge, its sum is `0`. -/
theorem blk_tsum_le {ι : Type*} {t : ι → E} (ht : Summable fun i ↦ κ.blk U (t i) y) :
    κ.blk U (∑' i, t i) y ≤ ∑' i, κ.blk U (t i) y := by
  have h0 : κ.blk U 0 y = 0 := map_zero (h.toIsBlockSeminorm.seminorm U y)
  by_cases hs : Summable t
  · refine le_of_tendsto ((h.continuous_blk U y).continuousAt.tendsto.comp hs.hasSum)
      (Filter.Eventually.of_forall fun u ↦ ?_)
    calc κ.blk U (∑ i ∈ u, t i) y ≤ ∑ i ∈ u, κ.blk U (t i) y :=
          Finset.le_sum_of_subadditive (fun f ↦ κ.blk U f y) h0.le
            (fun f g ↦ h.add_le U f g y) u t
      _ ≤ ∑' i, κ.blk U (t i) y := ht.sum_le_tsum u fun i _ ↦ h.nonneg U (t i) y
  · rw [tsum_eq_zero_of_not_summable hs, h0]
    exact tsum_nonneg fun i ↦ h.nonneg U (t i) y

end IsContinuousBlockSeminorm

/-- **A series converges if the series of its block norms converge** (in a complete space), the
block norms dominating the norm. -/
theorem IsBlockNorm.summable_of_summable_blk [CompleteSpace E] (h : κ.IsBlockNorm)
    (U : Config N (SequenceAverages.N0 S)) {ι : Type*} {t : ι → E}
    (ht : ∀ y, Summable fun i ↦ κ.blk U (t i) y) : Summable t := by
  obtain ⟨C, hC⟩ := h.dominates U
  exact Summable.of_norm_bounded ((summable_sum fun y _ ↦ ht y).mul_left C) fun i ↦ hC (t i)

end CoreLean.WalkFamilies.ObjKind
