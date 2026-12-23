import Mathlib.Analysis.Complex.TaylorSeries
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates

/-!
# Taylor remainders on an open complex ball

## Main statements

* `AnalyticOnNhd.norm_sub_taylor_le_of_half_radius` bounds the remainder after the
  terms of degree less than `k` by `2 M (‖v‖ / r)^k` on the closed half ball.
* `AnalyticOnNhd.norm_taylor_remainder_two_le_of_ball` gives the cubic bound
  `4 C ‖v‖³ / r²` for a function bounded by `2 C r` and vanishing at zero.

## Implementation notes

Taylor's series on the complex line converges at one even on the boundary of
the half ball. The diagonal Cauchy estimate bounds its coefficients using the
whole open ball. No extension across the sphere or third derivative bound
along the segment is needed.

## References

* Core `prop:box-denominator`, “The exponent”, with `C = C_G N_𝔅` and the sup norm.
-/

open Metric

namespace AnalyticOnNhd

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : E → F} {x v : E} {r M : ℝ}

/-- The tail of the Taylor series on a line, including the case `‖v‖ = r / 2`.
Core `prop:box-denominator` uses `x = 0` and `k = 3`. -/
theorem norm_sub_taylor_le_of_half_radius (hf : AnalyticOnNhd ℂ f (ball x r))
    (hr : 0 < r) (hM : ∀ y ∈ ball x r, ‖f y‖ ≤ M) (hv : ‖v‖ ≤ r / 2) (k : ℕ) :
    ‖f (x + v) - ∑ j ∈ Finset.range k,
      (j.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ j f x (fun _ ↦ v)‖ ≤
      2 * M * (‖v‖ / r) ^ k := by
  have hM₀ := (norm_nonneg _).trans (hM x (mem_ball_self hr))
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ f (x + z • v)) (ball 0 2) := by
    intro z hz
    have hz' : ‖z‖ < 2 := by simpa using hz
    have hmem : x + z • v ∈ ball x r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_right hz' (by positivity : 0 < r / 2)).trans_eq (by ring))
    exact ((hf _ hmem).differentiableAt.comp z
      ((differentiableAt_id.smul_const v).const_add x)).differentiableWithinAt
  have ht := Complex.hasSum_taylorSeries_on_ball hd (z := 1) (by simp)
  have hline (j : ℕ) := (hf x (mem_ball_self hr)).contDiffAt.iteratedDeriv_comp_line
    (n := ⊤) v (k := j) le_top
  simp only [sub_zero, one_pow, one_smul, hline] at ht
  have hgeo := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_left (M * (‖v‖ / r) ^ k)
  have hq : ‖v‖ / r ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by linarith)
  refine (((hasSum_nat_add_iff' k).mpr ht).norm_le_of_bounded hgeo ?_).trans_eq (by ring)
  intro n
  have hfac : (0 : ℝ) < (n + k).factorial := by positivity
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ ((n + k).factorial : ℝ)⁻¹ *
        ((n + k).factorial * M * ‖v‖ ^ (n + k) / r ^ (n + k)) :=
      mul_le_mul_of_nonneg_left (hf.norm_iteratedFDeriv_apply_le_of_ball hr hM _ v)
        (by positivity)
    _ = M * (‖v‖ / r) ^ k * (‖v‖ / r) ^ n := by
      rw [mul_assoc M, ← pow_add, add_comm k, div_pow]
      field_simp
    _ ≤ M * (‖v‖ / r) ^ k * (1 / 2) ^ n := by gcongr

/-- The cubic error in Core `prop:box-denominator`. The norm on a finite product
here is the sup norm, so the estimate applies directly to a polydisc. -/
theorem norm_taylor_remainder_two_le_of_ball (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hr : 0 < r) (h₀ : f 0 = 0) {C : ℝ} (hM : ∀ y ∈ ball 0 r, ‖f y‖ ≤ 2 * C * r)
    (hv : ‖v‖ ≤ r / 2) :
    ‖f v - fderiv ℂ f 0 v - (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ f) 0 v v‖ ≤
      4 * C * ‖v‖ ^ 3 / r ^ 2 := by
  have h := hf.norm_sub_taylor_le_of_half_radius hr hM hv 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, iteratedFDeriv_two_apply, h₀, smul_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul] at h
  rw [sub_sub]
  exact h.trans_eq (by field_simp; ring)

end AnalyticOnNhd
