import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ParametricIntegral
import CoreLean.WilsonLoop.ForMathlib.Probability.ExpNormSq

/-!
# Gaussian integrals of holomorphic families

Let the complex form `Q_x`, the functional `w_x` and the integrand `Φ_x` on a finite-dimensional
real space `E` be holomorphic in a parameter `x`, in an open set of a complex normed space of any
dimension.  If `Re Q_x ≥ q‖·‖²` and, locally uniformly in `x`, `|w_x(A)| ≤ C‖A‖` and
`‖Φ_x(A)‖ ≤ W e^{α‖A‖²/2}` with `α < q`, then `∫ e^{-Q_x(A, A)/2 - w_x(A)} Φ_x(A) dμ(A)` is
holomorphic.  In the Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) this gives
`lem:complex-gaussian`(iii) (`ProbabilityTheory.differentiableAt_complexGaussianIntegral`), where
the parameter is the pair `(Q, w)`, and the holomorphy of the conditioned terms of
`lem:activity-term` (`DifferentiableOn.complexGaussianTiltedIntegral`), where the integrand depends
on the parameter as well.

## Main statements

* `ProbabilityTheory.norm_cexp_neg_half_sub_smul_le`: the integrand is dominated by a Gaussian
  function which depends on the bounds only.
* `DifferentiableOn.integral_cexp_neg_half_sub_smul`: the integral is holomorphic.
-/

open MeasureTheory ProbabilityTheory Filter Topology

variable {X E V G : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup G]
  [NormedSpace ℂ G] {U : Set X} {q α : ℝ}

/-- **The dominating function of a Gaussian integral**: if `Re Q ≥ q`, `|w| ≤ C` and
`‖Φ(A)‖ ≤ W e^{α‖A‖²/2}` with `α < q`, the integrand `e^{-Q(A, A)/2 - w(A)} Φ(A)` is at most
`W e^{C²/(q - α)} e^{-(q - α)‖A‖²/4}`; the linear term is absorbed by
`C r ≤ (q - α) r²/4 + C²/(q - α)`. -/
theorem ProbabilityTheory.norm_cexp_neg_half_sub_smul_le (e : E ≃L[ℝ] V) {Q : E →L[ℝ] E →L[ℝ] ℂ}
    {w : E →L[ℝ] ℂ} {Φ : E → G} {C W : ℝ} (hαq : α < q)
    (hQq : ∀ A, q * ‖e A‖ ^ 2 ≤ (Q A A).re) (hwC : ∀ A, ‖w A‖ ≤ C * ‖e A‖)
    (hΦ : ∀ A, ‖Φ A‖ ≤ W * Real.exp (α * ‖e A‖ ^ 2 / 2)) (A : E) :
    ‖Complex.exp (-Q A A / 2 - w A) • Φ A‖ ≤
      W * Real.exp (C ^ 2 / (q - α)) * Real.exp (-((q - α) / 4 * ‖e A‖ ^ 2)) := by
  have hW : 0 ≤ W := by simpa using (norm_nonneg _).trans (hΦ 0)
  have hp : 0 < q - α := sub_pos.2 hαq
  rw [norm_smul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left (hΦ A) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hW
  have h1 : (-Q A A / 2 - w A).re = -(Q A A).re / 2 - (w A).re := by simp
  have h2 : -(w A).re ≤ C * ‖e A‖ :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hwC A))
  have h3 : C * ‖e A‖ ≤ (q - α) / 4 * ‖e A‖ ^ 2 + C ^ 2 / (q - α) := by
    rw [← sub_nonneg]
    have : (q - α) / 4 * ‖e A‖ ^ 2 + C ^ 2 / (q - α) - C * ‖e A‖ =
        ((q - α) * ‖e A‖ - 2 * C) ^ 2 / (4 * (q - α)) := by
      field_simp
      ring
    rw [this]
    positivity
  rw [h1]
  linarith [hQq A]

/-- **A Gaussian integral of a holomorphic family is holomorphic**:
`x ↦ ∫ e^{-Q_x(A, A)/2 - w_x(A)} Φ_x(A) dμ(A)` on an open set `U` on which `Q_x`, `w_x` and `Φ_x`
are holomorphic at every `A`, `Re Q_x ≥ q`, and locally uniformly `|w_x| ≤ C` and
`‖Φ_x(A)‖ ≤ W e^{α‖A‖²/2}`, `α < q`, in the Euclidean norm `‖e A‖`. -/
theorem DifferentiableOn.integral_cexp_neg_half_sub_smul [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (e : E ≃L[ℝ] V)
    {Q : X → E →L[ℝ] E →L[ℝ] ℂ} {w : X → E →L[ℝ] ℂ} {Φ : X → E → G} (hU : IsOpen U)
    (hQ : ∀ A, DifferentiableOn ℂ (fun x ↦ Q x A A) U)
    (hw : ∀ A, DifferentiableOn ℂ (fun x ↦ w x A) U)
    (hΦ : ∀ A, DifferentiableOn ℂ (fun x ↦ Φ x A) U) (hαq : α < q)
    (hQq : ∀ x ∈ U, ∀ A, q * ‖e A‖ ^ 2 ≤ (Q x A A).re)
    (hwC : ∀ x ∈ U, ∃ C, ∀ᶠ y in 𝓝[U] x, ∀ A, ‖w y A‖ ≤ C * ‖e A‖)
    (hΦm : ∀ x ∈ U, AEStronglyMeasurable (Φ x) μ)
    (hΦb : ∀ x ∈ U, ∃ W, ∀ᶠ y in 𝓝[U] x, ∀ A, ‖Φ y A‖ ≤ W * Real.exp (α * ‖e A‖ ^ 2 / 2)) :
    DifferentiableOn ℂ (fun x ↦ ∫ A, Complex.exp (-Q x A A / 2 - w x A) • Φ x A ∂μ) U := by
  refine differentiableOn_integral_of_dominated hU (fun x hx ↦
    (Continuous.aestronglyMeasurable (by fun_prop)).smul (hΦm x hx)) (fun x hx ↦ ?_)
    (.of_forall fun A ↦ ?_)
  · obtain ⟨C, hC⟩ := hwC x hx
    obtain ⟨W, hW⟩ := hΦb x hx
    have h := (hC.and hW).and self_mem_nhdsWithin
    rw [hU.nhdsWithin_eq hx] at h
    exact ⟨_, h, _, (integrable_exp_neg_mul_norm_sq_comp μ (L := e.toLinearEquiv.toLinearMap)
      e.injective (by linarith : 0 < (q - α) / 4)).const_mul (W * Real.exp (C ^ 2 / (q - α))),
      .of_forall fun A y hy ↦
        norm_cexp_neg_half_sub_smul_le e hαq (hQq y hy.2) hy.1.1 hy.1.2 A⟩
  · have h : DifferentiableOn ℂ (fun x ↦ -Q x A A / 2) U := by
      simpa only [div_eq_inv_mul] using (hQ A).fun_neg.const_mul (2⁻¹ : ℂ)
    exact (h.fun_sub (hw A)).cexp.fun_smul (hΦ A)
