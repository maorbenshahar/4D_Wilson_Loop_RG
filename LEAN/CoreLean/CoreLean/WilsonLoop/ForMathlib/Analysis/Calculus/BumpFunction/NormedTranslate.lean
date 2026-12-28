module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The density of a bump function and its translates

The bump functions `ContDiffBump c` with a fixed ratio `R` of their radii are dilates and translates
of one smooth function of compact support.  So their densities `φ.normed μ` differ from their
translates by a vector `w` in `L¹` by at most `K ‖w‖ / φ.rOut`, with one number `K` for all of them.
This bounds the increments of a bounded function smoothed by `φ`, uniformly in the radius of the
smoothing.

A Mathlib candidate, for `Mathlib/Analysis/Calculus/BumpFunction/Normed.lean`.

## Main statements

* `ContDiffBump.exists_abs_add_sub_le`: `|φ(x + w) - φ(x)| ≤ K ‖w‖ / φ.rOut`.
* `ContDiffBump.exists_integral_abs_normed_add_sub_le`: the bound of the densities in `L¹`.
-/

@[expose] public section

open MeasureTheory Metric Module

namespace ContDiffBump

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [FiniteDimensional ℝ E] {R : ℝ}

/-- **The bump functions with one ratio of the radii are Lipschitz continuous with one constant**,
in the unit of their radius. -/
theorem exists_abs_add_sub_le (hR : 1 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : E) (φ : ContDiffBump c), φ.rOut = R * φ.rIn →
      ∀ x w, |φ (x + w) - φ x| ≤ K * (‖w‖ / φ.rOut) := by
  have hR₀ : 0 < R := one_pos.trans hR
  let φ₀ : ContDiffBump (0 : E) := ⟨1, R, one_pos, hR⟩
  obtain ⟨K, hK⟩ := (φ₀.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport (𝕂 := ℝ)
    φ₀.hasCompactSupport one_ne_zero
  refine ⟨K * R, by positivity, fun c φ hφ x w ↦ ?_⟩
  have h₀ := φ.rIn_pos
  have key (y : E) : φ y = φ₀ (φ.rIn⁻¹ • (y - c)) := by
    rw [φ.apply, φ₀.apply, hφ, mul_div_cancel_right₀ _ h₀.ne']
    simp [φ₀]
  rw [key, key, ← Real.dist_eq]
  refine (hK.dist_le_mul _ _).trans_eq ?_
  rw [dist_eq_norm, ← smul_sub, norm_smul, sub_sub_sub_cancel_right, add_sub_cancel_left,
    norm_inv, Real.norm_of_nonneg h₀.le, hφ]
  field_simp

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The density of a bump function and its translate by `w` differ in `L¹` by at most
`K ‖w‖ / φ.rOut`**, with one number `K` for all the bump functions with one ratio of the radii. -/
theorem exists_integral_abs_normed_add_sub_le (hR : 1 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : E) (φ : ContDiffBump c), φ.rOut = R * φ.rIn →
      ∀ w, ∫ x, |φ.normed μ (x + w) - φ.normed μ x| ∂μ ≤ K * (‖w‖ / φ.rOut) := by
  obtain ⟨K, hK₀, hK⟩ := exists_abs_add_sub_le E hR
  have hR₀ : 0 < R := one_pos.trans hR
  refine ⟨2 * R ^ finrank ℝ E * K, by positivity, fun c φ hφ w ↦ ?_⟩
  have hr := φ.rOut_pos
  set I := ∫ x, φ x ∂μ
  have hI : 0 < I := φ.integral_pos
  set V := μ.real (closedBall c φ.rOut)
  have hV : V ≤ R ^ finrank ℝ E * I :=
    (div_le_iff₀' (by positivity)).1 (φ.measure_closedBall_div_le_integral μ R hφ.le)
  set B := closedBall c φ.rOut ∪ closedBall (c - w) φ.rOut
  have hB : MeasurableSet B := measurableSet_closedBall.union measurableSet_closedBall
  have hBfin : μ B ≠ ⊤ :=
    (measure_union_lt_top measure_closedBall_lt_top measure_closedBall_lt_top).ne
  have hBV : μ.real B ≤ 2 * V := by
    refine (measureReal_union_le _ _).trans_eq ?_
    rw [two_mul, Measure.addHaar_real_closedBall_center μ (c - w),
      ← Measure.addHaar_real_closedBall_center μ c]
  set m := K * (‖w‖ / φ.rOut) / I
  have hm : 0 ≤ m := by positivity
  calc ∫ x, |φ.normed μ (x + w) - φ.normed μ x| ∂μ
      ≤ ∫ x, B.indicator (fun _ ↦ m) x ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
          ((integrable_indicator_iff hB).2 (integrableOn_const hBfin)) (.of_forall fun x ↦ ?_)
        beta_reduce
        by_cases hx : x ∈ B
        · rw [Set.indicator_of_mem hx, φ.normed_def, φ.normed_def, ← sub_div, abs_div,
            abs_of_pos hI]
          exact div_le_div_of_nonneg_right (hK c φ hφ x w) hI.le
        · simp only [B, Set.mem_union, mem_closedBall, not_or, not_le] at hx
          have h₁ : φ.rOut ≤ dist (x + w) c := by
            have : dist x (c - w) = dist (x + w) c := by
              rw [dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub]
            exact this ▸ hx.2.le
          simp only [φ.normed_def, φ.zero_of_le_dist hx.1.le, φ.zero_of_le_dist h₁, sub_self,
            abs_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ hm) x
    _ = μ.real B * m := by rw [integral_indicator_const _ hB, smul_eq_mul]
    _ ≤ 2 * (R ^ finrank ℝ E * I) * m := by gcongr; exact hBV.trans (by gcongr)
    _ = 2 * R ^ finrank ℝ E * K * (‖w‖ / φ.rOut) := by simp only [m]; field_simp

end ContDiffBump
