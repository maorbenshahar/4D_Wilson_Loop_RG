import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.PiLp
import CoreLean.WilsonLoop.ForMathlib.Probability.NearGaussianIntegral

/-!
# Gaussian tails on finite Hilbert products

## Main statements

* `PiLp.integral_eq_integral_ofLp` transfers an integral against product volume to the
  Hilbert product without a Jacobian factor.
* `ProbabilityTheory.measureReal_compl_forall_le_gaussianOfForm_le` bounds the Gaussian
  mass outside a product cut-off in terms of the dimension of each factor.

## Implementation notes

Use `Pi.orthonormalBasis` and `OrthonormalBasis.norm_le_card_mul_iSup_norm_inner` to pass
from the cut-off to the coordinate tail. Only the dimension of one factor enters the
exponent. Mathlib's Fernique bounds control the norm of the whole vector and do not
give these constants for a coordinate cut-off.

## References

* Core `prop:box-denominator`, “The integral”.
-/

open MeasureTheory Module Real WithLp
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- Write the integral against product volume as an integral on the Hilbert product
(Core `prop:box-denominator`). -/
theorem PiLp.integral_eq_integral_ofLp {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : (∀ i, E i) → F) :
    (∫ x, f x) = ∫ x : PiLp 2 E, f x.ofLp :=
  volume_preserving_toLp_pi.integral_comp
    (MeasurableEquiv.toLp 2 (∀ i, E i)).measurableEmbedding (fun x ↦ f x.ofLp)

namespace ProbabilityTheory

/-- Gaussian mass outside a product cut-off for any size function dominated by `√N`
times the norm. The covariance can couple the factors, and the index type and the
orthonormal basis may be empty (Core `prop:box-denominator`). -/
theorem measureReal_compl_forall_le_gaussianOfForm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Q : QuadraticForm ℝ (PiLp 2 fun _ : ι ↦ E)}
    {κ N ρ : ℝ} (hκ : 0 < κ) (hl : ∀ x, κ * ‖x‖ ^ 2 ≤ Q x)
    {u : E → ℝ} (hN : 0 ≤ N) (hu : ∀ y, u y ≤ √N * ‖y‖) (hρ : 0 ≤ ρ) :
    (gaussianOfForm Q).real {x | ∀ i, u (x i) ≤ ρ}ᶜ ≤
      2 * finrank ℝ E * Fintype.card ι * exp (-κ * ρ ^ 2 / (2 * N * finrank ℝ E)) := by
  have := isProbabilityMeasure_gaussianOfForm (QuadraticMap.posDef_of_mul_norm_sq_le hκ hl)
  let d := finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let B := Pi.orthonormalBasis (fun _ : ι ↦ b)
  let t := ρ / √(N * d)
  have ht : 0 ≤ t := by
    unfold t
    positivity
  -- No cancellation is needed when the dimension or the norm bound vanishes.
  have hscale : √N * (√d * t) ≤ ρ := by
    rw [← mul_assoc, ← Real.sqrt_mul hN]
    rcases eq_or_ne (√(N * d)) 0 with h | h
    · rwa [h, zero_mul]
    · exact (mul_div_cancel₀ ρ h).le
  refine le_trans (b := (gaussianOfForm Q).real {x | ∃ j, t < |⟪B j, x⟫|})
    (measureReal_mono ?_) ?_
  · intro x hx
    change ∃ j, t < |⟪B j, x⟫|
    by_contra! h
    apply hx
    intro i
    refine (hu (x i)).trans (le_trans ?_ hscale)
    refine mul_le_mul_of_nonneg_left ((b.norm_le_card_mul_iSup_norm_inner (x i)).trans ?_)
      (Real.sqrt_nonneg _)
    rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Real.iSup_le (fun j ↦ ?_) ht) (Real.sqrt_nonneg _)
    -- The (i, j) coordinate in the product basis is the j coordinate of x i.
    have hj := h ⟨i, j⟩
    rw [← B.repr_apply_apply] at hj
    rw [← b.repr_apply_apply, Real.norm_eq_abs]
    exact hj
  · refine (measureReal_exists_lt_abs_inner_gaussianOfForm_le B hκ hl ht).trans_eq ?_
    have ht₂ : t ^ 2 = ρ ^ 2 / (N * d) := by
      unfold t
      rw [div_pow, Real.sq_sqrt (by positivity)]
    rw [ht₂, Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    push_cast
    dsimp [d]
    rw [show -κ * (ρ ^ 2 / (N * finrank ℝ E)) / 2 =
      -κ * ρ ^ 2 / (2 * N * finrank ℝ E) by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring]
    ring

end ProbabilityTheory
