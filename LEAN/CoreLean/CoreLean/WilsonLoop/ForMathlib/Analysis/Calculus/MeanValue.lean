import CoreLean.WilsonLoop.ForMathlib.Algebra.Group.SecondCentralDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# First-order Taylor estimate for a map with a Lipschitz derivative; second differences

If the derivative `f'` of `f` is `K`-Lipschitz on a convex set `s`, the first-order Taylor remainder
of `f` is quadratic: `‖f y - f x - f' x (y - x)‖ ≤ K / 2 ‖y - x‖²` for `x, y ∈ s`
(`Convex.norm_image_sub_sub_le_of_lipschitzOnWith`).  The constant `K / 2` is sharp (`f x = K x²/2`
on `ℝ`).  Along the segment `t ↦ x + t (y - x)`, the remainder `ψ t` has derivative
`(f' (x + t (y - x)) - f' x) (y - x)`, of norm at most `K t ‖y - x‖²`; the fencing theorem
`image_norm_le_of_norm_deriv_right_le_deriv_boundary` with the boundary `K t² ‖y - x‖² / 2`
bounds `ψ 1`.

Applied at `x + h` and at `x - h`, where the linear terms cancel, it bounds the central second
difference: `‖f (x + h) + f (x - h) - 2 f x‖ ≤ K ‖h‖²`
(`Convex.norm_secondCentralDiff_le_of_lipschitzOnWith`), and `≤ C ‖h‖²` when the second
derivative is bounded by `C` (`Convex.norm_secondCentralDiff_le_of_norm_fderiv_fderiv_le`).
This is the estimate `|Δ²F| ≤ 2|ξ|² sup|D²F|` of the Balaban supplement (proof of
`lem:infrared`, "Bounds on N"), with the better constant `1` in place of `2`.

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

/-- **The central second difference of a map with a Lipschitz derivative**: if `f` has
derivative `f'` on a convex set `s` containing `x + h` and `x - h`, and `f'` is `K`-Lipschitz on
`s`, then `‖f (x + h) + f (x - h) - 2 f x‖ ≤ K ‖h‖²`. -/
theorem Convex.norm_secondCentralDiff_le_of_lipschitzOnWith {f : E → G} {f' : E → E →L[𝕜] G}
    {K : NNReal} {s : Set E} (hs : Convex ℝ s) (hf : ∀ z ∈ s, HasFDerivWithinAt f (f' z) s z)
    (hf' : LipschitzOnWith K f' s) {x h : E} (hp : x + h ∈ s) (hm : x - h ∈ s) :
    ‖secondCentralDiff h f x‖ ≤ K * ‖h‖ ^ 2 := by
  have hx : x ∈ s := by
    convert hs hp hm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) using 1
    module
  have hdecomp : secondCentralDiff h f x =
      (f (x + h) - f x - f' x h) + (f (x - h) - f x - f' x (-h)) := by
    rw [secondCentralDiff, map_neg, two_nsmul]
    abel
  have h₁ := hs.norm_image_sub_sub_le_of_lipschitzOnWith hf hf' hx hp
  have h₂ := hs.norm_image_sub_sub_le_of_lipschitzOnWith hf hf' hx hm
  rw [add_sub_cancel_left] at h₁
  rw [sub_sub_cancel_left, norm_neg] at h₂
  rw [hdecomp]
  linarith [norm_add_le (f (x + h) - f x - f' x h) (f (x - h) - f x - f' x (-h))]

/-- **The central second difference of a map with a bounded second derivative**: if `f` is twice
differentiable on a convex set `s` containing `x + h` and `x - h`, with
`‖D²f‖ ≤ C` on `s`, then `‖f (x + h) + f (x - h) - 2 f x‖ ≤ C ‖h‖²`. -/
theorem Convex.norm_secondCentralDiff_le_of_norm_fderiv_fderiv_le {f : E → G} {s : Set E}
    {C : ℝ} (hs : Convex ℝ s) (hf : ∀ z ∈ s, DifferentiableAt 𝕜 f z)
    (hf' : ∀ z ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 f) z)
    (bound : ∀ z ∈ s, ‖fderiv 𝕜 (fderiv 𝕜 f) z‖ ≤ C) {x h : E} (hp : x + h ∈ s)
    (hm : x - h ∈ s) : ‖secondCentralDiff h f x‖ ≤ C * ‖h‖ ^ 2 := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  have hC : 0 ≤ C := (norm_nonneg _).trans (bound _ hp)
  have hL : LipschitzOnWith ⟨C, hC⟩ (fderiv 𝕜 f) s :=
    hs.lipschitzOnWith_of_nnNorm_fderiv_le hf' fun z hz ↦ bound z hz
  exact hs.norm_secondCentralDiff_le_of_lipschitzOnWith
    (fun z hz ↦ (hf z hz).hasFDerivAt.hasFDerivWithinAt) hL hp hm
