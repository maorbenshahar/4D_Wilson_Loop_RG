import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianFormPiLp

/-!
# Nearly Gaussian integrals on a finite product

## Main statements

* `abs_log_integral_exp_neg_half_pi_le` estimates the Gaussian normalisation.
* `integral_cutoff_mul_exp_neg_half_add_pi_pos_and_abs_log_le` gives positivity and
  the logarithmic bound with the perturbation and the tail explicit.
* `integral_cutoff_mul_exp_neg_half_add_pi_pos_and_abs_log_le_card_mul` absorbs this
  error into a bound proportional to the number of factors.

## Implementation notes

Upstream's `CoreLean.GaussDet.gauss_coords` computes a coordinate integral by a
determinant. Here the two bounds on the form suffice. Transfer only the normalisation
to the Hilbert product. The cut-off, perturbation and tail estimate stay on the space
of functions, with the product of the canonical volumes.

## References

* Core `prop:box-denominator`, “The integral”, and `eq:box-denominator`.
-/

open MeasureTheory Module Real

namespace ProbabilityTheory

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Q : QuadraticForm ℝ (ι → E)} {κ C : ℝ} (hκ : 0 < κ)
  (hl : ∀ x, κ * (∑ i, ‖x i‖ ^ 2) ≤ Q x) (hu : ∀ x, Q x ≤ C * ∑ i, ‖x i‖ ^ 2)

include hκ hl hu

/-- The Gaussian part of the logarithmic bound in Core `prop:box-denominator`, with
coercivity and boundedness in the sum of squared norms. -/
theorem abs_log_integral_exp_neg_half_pi_le :
    |log (∫ x, exp (-Q x / 2))| ≤
      (finrank ℝ E : ℝ) * Fintype.card ι / 2 * (log (2 * π) + max |log κ| |log C|) := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ E)
  have hl' : ∀ x, κ * ‖x‖ ^ 2 ≤ (Q.comp L.toLinearMap) x := by
    intro x
    simpa only [PiLp.norm_sq_eq_of_L2] using! hl x.ofLp
  have hu' : ∀ x, (Q.comp L.toLinearMap) x ≤ C * ‖x‖ ^ 2 := by
    intro x
    simpa only [PiLp.norm_sq_eq_of_L2] using! hu x.ofLp
  have h := abs_log_integral_exp_neg_half_sub_le hκ hl' hu'
  have hd : finrank ℝ (PiLp 2 fun _ : ι ↦ E) = finrank ℝ E * Fintype.card ι := by
    rw [L.toLinearEquiv.finrank_eq, finrank_pi_fintype]
    simp [mul_comm]
  rw [hd, Nat.cast_mul] at h
  rw [PiLp.integral_eq_integral_ofLp, mul_add]
  have hp : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.two_le_pi])
  rw [add_comm]
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)).trans_eq ?_
  rw [abs_of_nonneg (mul_nonneg (by positivity) hp)]

variable {k e : (ι → E) → ℝ} {A : Set (ι → E)} {η δ : ℝ}
  (hk : Measurable k) (he : Measurable e) (hA : MeasurableSet A)
  (hk₀ : ∀ x, k x ∈ Set.Icc (0 : ℝ) 1) (hkA : ∀ x ∈ A, k x = 1)
  (hη : ∀ x, k x ≠ 0 → |e x| ≤ η) (htail : (gaussianOfForm Q).real Aᶜ ≤ δ) (hδ : δ < 1)

include hk he hA hk₀ hkA hη htail hδ

/-- The estimate of Core `prop:box-denominator` before choosing the scales. The error
is at most one as soon as `η - log (1 - δ) ≤ 1`, where `δ` bounds the Gaussian mass
outside the plateau of the cut-off. -/
theorem integral_cutoff_mul_exp_neg_half_add_pi_pos_and_abs_log_le :
    0 < ∫ x, k x * exp (-Q x / 2 + e x) ∧
    |log (∫ x, k x * exp (-Q x / 2 + e x))| ≤
      (finrank ℝ E : ℝ) * Fintype.card ι / 2 * (log (2 * π) + max |log κ| |log C|) +
        (η - log (1 - δ)) := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ E)
  have hl' : ∀ x, κ * ‖x‖ ^ 2 ≤ (Q.comp L.toLinearMap) x := by
    intro x
    simpa only [PiLp.norm_sq_eq_of_L2] using! hl x.ofLp
  -- Pull back positive definiteness along the inverse identification.
  have hQ : Q.PosDef := by
    have hp := QuadraticMap.posDef_of_mul_norm_sq_le hκ hl'
    exact hp.comp_of_injective (f := L.symm.toLinearMap) L.symm.injective
  have := isProbabilityMeasure_gaussianOfForm hQ
  rw [probReal_compl_eq_one_sub hA] at htail
  have hm : 1 - δ ≤ (gaussianOfForm Q).real A := sub_le_comm.mp htail
  have hp := (sub_pos.mpr hδ).trans_le hm
  have hJ := integral_cutoff_mul_exp_neg_half_add_pos hQ hk he hA hk₀ hkA hη hp
  have hr := abs_log_integral_cutoff_mul_exp_neg_half_add_div_le hQ hk he hA hk₀ hkA hη hp
  rw [log_div hJ.ne' (hQ.integral_exp_neg_half_pos volume).ne'] at hr
  refine ⟨hJ, ?_⟩
  rw [add_comm _ (η - _)]
  exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)).trans
    (add_le_add (hr.trans (sub_le_sub_left (log_le_log (sub_pos.mpr hδ) hm) _))
      (abs_log_integral_exp_neg_half_pi_le hκ hl hu))

/-- Bound linear in the number of factors for Core `prop:box-denominator`. An error at
most one suffices for a nonempty product. For an empty product the Core's error and
tail bounds both vanish. -/
theorem integral_cutoff_mul_exp_neg_half_add_pi_pos_and_abs_log_le_card_mul
    (hsmall : η - log (1 - δ) ≤ Fintype.card ι) :
    0 < ∫ x, k x * exp (-Q x / 2 + e x) ∧
    |log (∫ x, k x * exp (-Q x / 2 + e x))| ≤
      Fintype.card ι * ((finrank ℝ E : ℝ) / 2 * (log (2 * π) + max |log κ| |log C|) + 1) := by
  obtain ⟨hJ, hlog⟩ := integral_cutoff_mul_exp_neg_half_add_pi_pos_and_abs_log_le
    hκ hl hu hk he hA hk₀ hkA hη htail hδ
  refine ⟨hJ, hlog.trans ((add_le_add le_rfl hsmall).trans_eq ?_)⟩
  ring

end ProbabilityTheory
