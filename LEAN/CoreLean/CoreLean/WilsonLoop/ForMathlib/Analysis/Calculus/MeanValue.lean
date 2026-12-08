import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# First-order Taylor estimate for a map with a Lipschitz derivative

If the derivative `f'` of `f` is `K`-Lipschitz on a convex set `s`, the first-order Taylor remainder
of `f` is quadratic: `‖f y - f x - f' x (y - x)‖ ≤ K / 2 ‖y - x‖²` for `x, y ∈ s`
(`Convex.norm_image_sub_sub_le_of_lipschitzOnWith`).  The constant `K / 2` is sharp (`f x = K x²/2`
on `ℝ`).  Along the segment `t ↦ x + t (y - x)`, the remainder `ψ t` has derivative
`(f' (x + t (y - x)) - f' x) (y - x)`, of norm at most `K t ‖y - x‖²`; the fencing theorem
`image_norm_le_of_norm_deriv_right_le_deriv_boundary` with the boundary `K t² ‖y - x‖² / 2`
bounds `ψ 1`.

A Mathlib candidate, for `Mathlib/Analysis/Calculus/MeanValue.lean`, next to
`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'`.
-/

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝕜 G : Type*}
  [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedSpace 𝕜 E] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G]

/-- **First-order Taylor estimate for a map with a Lipschitz derivative**: if `f` has derivative
`f'` on a convex set `s` and `f'` is `K`-Lipschitz on `s`, then
`‖f y - f x - f' x (y - x)‖ ≤ K / 2 ‖y - x‖²` for `x, y ∈ s`. -/
theorem Convex.norm_image_sub_sub_le_of_lipschitzOnWith {f : E → G} {f' : E → E →L[𝕜] G}
    {K : NNReal} {s : Set E} (hs : Convex ℝ s) (hf : ∀ z ∈ s, HasFDerivWithinAt f (f' z) s z)
    (hf' : LipschitzOnWith K f' s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - f' x (y - x)‖ ≤ K / 2 * ‖y - x‖ ^ 2 := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ G := .restrictScalars ℝ 𝕜 G
  set g := (AffineMap.lineMap x y : ℝ → E)
  have segm : MapsTo g (Icc 0 1) s := hs.mapsTo_lineMap hx hy
  -- the remainder along the segment and its derivative
  set ψ : ℝ → G := fun t ↦ f (g t) - f x - t • f' x (y - x)
  have hD : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt ψ (f' (g t) (y - x) - f' x (y - x)) (Icc 0 1) t := fun t ht ↦ by
    have h1 : HasDerivWithinAt (f ∘ g) (f' (g t) (y - x)) (Icc 0 1) t := by
      simpa using ((hf (g t) (segm ht)).restrictScalars ℝ).comp_hasDerivWithinAt _
        AffineMap.hasDerivWithinAt_lineMap segm
    have h2 := (h1.sub_const (f x)).sub ((hasDerivWithinAt_id t _).smul_const (f' x (y - x)))
    rw [one_smul] at h2
    exact h2
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖f' (g t) (y - x) - f' x (y - x)‖ ≤ K * ‖y - x‖ ^ 2 * t := fun t ht ↦ by
    rw [← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have hL := hf'.dist_le_mul _ (segm (Ico_subset_Icc_self ht)) x hx
    rw [dist_lineMap_left, Real.norm_of_nonneg ht.1, dist_eq_norm, dist_eq_norm x y,
      norm_sub_rev x y] at hL
    calc ‖f' (g t) - f' x‖ * ‖y - x‖ ≤ K * (t * ‖y - x‖) * ‖y - x‖ := by gcongr
      _ = K * ‖y - x‖ ^ 2 * t := by ring
  have hB : ∀ t, HasDerivAt (fun t : ℝ ↦ K / 2 * ‖y - x‖ ^ 2 * (t * t)) (K * ‖y - x‖ ^ 2 * t) t :=
    fun t ↦ by
      have h := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (K / 2 * ‖y - x‖ ^ 2)
      convert h using 1
      ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hD t ht).continuousWithinAt)
    (fun t ht ↦ (hD t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (by simp [ψ, g]) hB hbound (right_mem_Icc.2 zero_le_one)
  simpa [ψ, g, sq] using h
