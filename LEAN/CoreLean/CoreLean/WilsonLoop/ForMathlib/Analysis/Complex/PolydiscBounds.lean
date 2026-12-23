import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates

/-!
# From single-coordinate bounds to estimates on a polydisc

## Main statements

* `ContinuousLinearMap.norm_apply_le_mul_sqrt_card_of_single` gives the linear
  estimate with a factor `√D` in the Euclidean norm of the coordinate sizes.
* `ContinuousLinearMap.opNorm_le_mul_card_of_single` gives the bound with a
  factor `D` for the sup norm.
* `AnalyticOnNhd.norm_sub_le_of_fderiv_single` bounds a difference vanishing
  at the centre by integrating its first derivative along segments.
* `AnalyticOnNhd.norm_fderiv_fderiv_apply_le_of_single` bounds the boundary
  Hessian on a direction with a given comparison of norms.

## Implementation notes

In Core `def:norms` the polydisc uses operator norms. For the linear estimate
the coordinate sizes may be Hilbert–Schmidt norms, with the comparison factor
absorbed in the single-coordinate bound. For the Hessian we keep the comparison
of the squared sup and ℓ² norms explicit.

## References

* Core `prop:box-denominator`, “The exponent”, and `lem:data-action`(ii).
-/

open Metric

variable {ι E F : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedAddCommGroup F] {C : ℝ}

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
  {L : (ι → E) →L[𝕜] F}

private theorem norm_apply_le_sum_of_single {v : ι → E} {u : ι → ℝ}
    (h : ∀ i, ‖L (Pi.single i (v i))‖ ≤ u i) : ‖L v‖ ≤ ∑ i, u i := by
  conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ h i)

/-- Cauchy–Schwarz on the single-coordinate variations, as for the linear term
of Core `prop:box-denominator` with `L = DF(0)` and `u i = |δ(i)|`. -/
theorem norm_apply_le_mul_sqrt_card_of_single {v : ι → E} {u : ι → ℝ}
    (hC : 0 ≤ C) (h : ∀ i, ‖L (Pi.single i (v i))‖ ≤ C * u i) :
    ‖L v‖ ≤ C * Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, u i ^ 2) := by
  refine (norm_apply_le_sum_of_single h).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    simpa using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : ι ↦ 1) u) hC

/-- The sup-norm estimate from single-coordinate bounds in Core
`prop:box-denominator`. It also applies to an empty set of bonds. -/
theorem opNorm_le_mul_card_of_single (hC : 0 ≤ C)
    (h : ∀ (i : ι) (w : E), ‖L (Pi.single i w)‖ ≤ C * ‖w‖) :
    ‖L‖ ≤ C * Fintype.card ι := by
  refine L.opNorm_le_bound (by positivity) fun v ↦ ?_
  refine (norm_apply_le_sum_of_single (v := v) (u := fun _ ↦ C * ‖v‖) fun i ↦
    (h i _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) hC)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end ContinuousLinearMap

namespace AnalyticOnNhd

variable [NormedSpace ℂ E] [NormedSpace ℂ F] {f g : (ι → E) → F} {r : ℝ}

/-- The segment bound of Core `prop:box-denominator` for `f = Φ` and
`g = Φ_{1-ζ}`. The single-bond bound for `f` may depend on the base point,
as in `lem:data-action`(ii). -/
theorem norm_sub_le_of_fderiv_single (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hg : AnalyticOnNhd ℂ g (ball 0 r)) (h₀ : f 0 = g 0) (hC : 0 ≤ C)
    {a : (ι → E) → ℝ} {b : ℝ} (hab : ∀ y ∈ ball 0 r, a y + b ≤ 2 * C)
    (hf' : ∀ y ∈ ball 0 r, ∀ i w, ‖fderiv ℂ f y (Pi.single i w)‖ ≤ a y * ‖w‖)
    (hg' : ∀ y ∈ ball 0 r, ∀ i w, ‖fderiv ℂ g y (Pi.single i w)‖ ≤ b * ‖w‖)
    {v : ι → E} (hv : v ∈ ball 0 r) :
    ‖f v - g v‖ ≤ 2 * (C * Fintype.card ι) * r := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  have hD : ∀ y ∈ ball 0 r, ‖fderiv ℂ (f - g) y‖ ≤ 2 * C * Fintype.card ι := by
    intro y hy
    rw [fderiv_sub (hf y hy).differentiableAt (hg y hy).differentiableAt]
    apply ContinuousLinearMap.opNorm_le_mul_card_of_single (by positivity)
    intro i w
    rw [sub_apply]
    refine (norm_sub_le _ _).trans ((add_le_add (hf' y hy i w) (hg' y hy i w)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hab y hy) (norm_nonneg _)
  have h := (convex_ball (0 : ι → E) r).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy ↦ ((hf.sub hg) y hy).differentiableAt) hD (mem_ball_self (pos_of_mem_ball hv)) hv
  simp only [Pi.sub_apply, h₀, sub_self, sub_zero, mul_assoc] at h ⊢
  exact h.trans (by gcongr; exact (mem_ball_zero_iff.mp hv).le)

/-- Cauchy's estimate applied to the first derivative on the whole polydisc.
In Core `prop:box-denominator`, `s = ‖δ‖₂`, `A` compares the squared norms and
the coupling is taken small enough for `κ = (16 ℓ⁵)⁻¹`. -/
theorem norm_fderiv_fderiv_apply_le_of_single [CompleteSpace F]
    (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ y ∈ ball 0 r, ∀ i w, ‖fderiv ℂ f y (Pi.single i w)‖ ≤ C * ‖w‖)
    {v : ι → E} {A s κ : ℝ} (hv : ‖v‖ ^ 2 ≤ A * s ^ 2)
    (hκ : C * Fintype.card ι / r * A ≤ κ) :
    ‖fderiv ℂ (fderiv ℂ f) 0 v v‖ ≤ κ * s ^ 2 := by
  have hD := norm_fderiv_le_of_forall_mem_ball_norm_le hr hf.fderiv.differentiableOn
    (fun y hy ↦ ContinuousLinearMap.opNorm_le_mul_card_of_single hC (h y hy))
  calc
    _ ≤ ‖fderiv ℂ (fderiv ℂ f) 0‖ * ‖v‖ * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ ≤ C * Fintype.card ι / r * (A * s ^ 2) := by rw [mul_assoc, ← sq]; gcongr
    _ ≤ κ * s ^ 2 := by rw [← mul_assoc]; gcongr

end AnalyticOnNhd
