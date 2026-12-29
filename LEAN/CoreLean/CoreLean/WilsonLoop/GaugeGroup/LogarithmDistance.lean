module

public import CoreLean.RelativeAverageReduce
public import CoreLean.WilsonLoop.GaugeGroup.Logarithm

/-!
# The distance of two logarithms

## Main statements

* `CoreLean.norm_logM_sub_logM_le`: `‖log W - log W'‖ ≤ R/((1 - R)(R - r)) ‖W - W'‖` for `W`, `W'`
  in the ball of the radius `r < R < 1` about `1`.
* `CoreLean.norm_neg_I_smul_logM_mul_expU_sub_le`: a factor `Q` near `1` moves the logarithm of
  `Q e^{iH}` by at most `(7/3)‖Q - 1‖`, for `H` and `Q - 1` small.

## Implementation notes

Upstream's `CoreLean.RelativeAverage.LogM_lip` is the first bound with the constant `12` for
`r = 1/2`.  The room of a boundary field in Core `cor:left-behind-pairs` needs a constant near `2`.

## References

* Core `lem:logarithm`(i), `eq:read-boundary-field`.
-/

@[expose] public section

open Matrix Metric

open scoped Matrix.Norms.L2Operator

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The logarithm is Lipschitz on a ball of a radius `r < 1` about `1`**, by the Cauchy estimate
on the ball of a radius `R ∈ (r, 1)` (Core `lem:logarithm`(i)). -/
theorem norm_logM_sub_logM_le {r R : ℝ} (hrR : r < R) (hR : R < 1) {W W' : Mat}
    (hW : ‖W - 1‖ ≤ r) (hW' : ‖W' - 1‖ ≤ r) :
    ‖LogM W - LogM W'‖ ≤ R / (1 - R) / (R - r) * ‖W - W'‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hW
  have hR' : 0 < 1 - R := sub_pos.2 hR
  have hd : ∀ x ∈ ball (1 : Mat) R, DifferentiableAt ℂ (LogM (N := N)) x := fun x hx ↦
    (analyticOnNhd_LogM (N := N) x ((mem_ball_iff_norm.1 hx).trans hR)).differentiableAt
  have hK : ∀ x ∈ ball (1 : Mat) R, ‖LogM x‖ ≤ R / (1 - R) := fun x hx ↦ by
    have hx' := mem_ball_iff_norm.1 hx
    exact (norm_logM_le_div (hx'.trans hR)).trans
      (div_le_div₀ (hr.trans hrR.le) hx'.le hR' (by linarith))
  have hsub : closedBall (1 : Mat) r ⊆ ball 1 R := closedBall_subset_ball hrR
  refine (convex_closedBall (1 : Mat) r).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ hd x (hsub hx)) (fun x hx ↦ ?_) (mem_closedBall_iff_norm.2 hW')
    (mem_closedBall_iff_norm.2 hW)
  have hx' := mem_closedBall_iff_norm.1 hx
  have hK₀ : 0 ≤ R / (1 - R) := div_nonneg (hr.trans hrR.le) hR'.le
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hK₀ (sub_pos.2 hrR).le) fun v ↦ ?_
  refine (SchwarzCauchy.cauchy_fderiv (fun y hy ↦ (hd y hy).differentiableWithinAt) hK (hsub hx)
    v).trans ?_
  rw [div_mul_eq_mul_div (R / (1 - R))]
  have h : R - r ≤ R - ‖x - 1‖ := by linarith
  exact div_le_div_of_nonneg_left (mul_nonneg hK₀ (norm_nonneg v)) (sub_pos.2 hrR) h

/-- **A factor near `1` moves the logarithm little** (Core `eq:read-boundary-field`): the form
`h' = (1/i) log(Q e^{iH})` is at the distance `(7/3)‖Q - 1‖` of `H`, for `‖H‖ ≤ 1/32` and
`‖Q - 1‖ ≤ 1/64`. -/
theorem norm_neg_I_smul_logM_mul_expU_sub_le [NeZero N] {Q : Mat} {H : Mat} (hH : ‖H‖ ≤ 1 / 32)
    (hQ : ‖Q - 1‖ ≤ 1 / 64) :
    ‖(-Complex.I) • LogM (Q * ((expU (Complex.I • H) : GLN) : Mat)) - H‖ ≤ 7 / 3 * ‖Q - 1‖ := by
  have hI (X : Mat) : ‖Complex.I • X‖ = ‖X‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hE : ‖((expU (Complex.I • H) : GLN) : Mat) - 1‖ ≤ 1 / 31 := by
    have h : Real.exp ‖H‖ ≤ 32 / 31 := (Real.exp_le_exp.2 hH).trans
      ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
    have h₂ := BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (Complex.I • H)
    rw [hI] at h₂
    rw [expU_val]
    linarith
  set E : Mat := ((expU (Complex.I • H) : GLN) : Mat) with hEdef
  have hE₁ : ‖E‖ ≤ 32 / 31 := by
    have h := norm_add_le (E - 1) 1
    rw [sub_add_cancel, norm_one] at h
    linarith
  have hd : ‖Q * E - E‖ ≤ ‖Q - 1‖ * (32 / 31) := by
    rw [show Q * E - E = (Q - 1) * E by noncomm_ring]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hE₁ (norm_nonneg _))
  have hQE : ‖Q * E - 1‖ ≤ 1 / 20 := by
    have h := norm_add_le (Q * E - E) (E - 1)
    rw [sub_add_sub_cancel] at h
    linarith
  have hlog : (-Complex.I) • LogM E = H := by
    rw [hEdef, expU_val, LogM_exp (by
      rw [hI]; exact hH.trans_lt (by linarith [Real.log_two_gt_d9])), smul_smul, neg_mul,
      Complex.I_mul_I, neg_neg, one_smul]
  have h := norm_logM_sub_logM_le (r := 1 / 20) (R := 1 / 2) (by norm_num) (by norm_num) hQE
    (hE.trans (by norm_num))
  calc ‖(-Complex.I) • LogM (Q * E) - H‖ = ‖LogM (Q * E) - LogM E‖ := by
        conv_lhs => rw [← hlog]
        rw [← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]
    _ ≤ 20 / 9 * (‖Q - 1‖ * (32 / 31)) := h.trans (by norm_num at hd ⊢; linarith)
    _ ≤ 7 / 3 * ‖Q - 1‖ := by linarith [norm_nonneg (Q - 1)]

end CoreLean
