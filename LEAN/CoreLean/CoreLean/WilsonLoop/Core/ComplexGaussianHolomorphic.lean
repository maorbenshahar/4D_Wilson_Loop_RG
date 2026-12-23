import CoreLean.WilsonLoop.Core.GaussianConditioning
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ParametricIntegral
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.NormSqForm
import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianFormExp

/-!
# Complex Gaussian integrals of holomorphic families

Let the complex form `Q_x`, the functional `w_x` and the integrand `Φ_x` on a finite-dimensional
real space `E` be holomorphic in a parameter `x`, in an open set of a complex normed space of any
dimension.  If `Re Q_x ≥ q`, `|w_x| ≤ C` and `‖Φ_x(A)‖ ≤ W e^{α‖A‖²/2}` with `α ≤ q/2`, uniformly
in `x`, then the Gaussian integral `∫ e^{-Q_x(A, A)/2 - w_x(A)} Φ_x(A) dA` is holomorphic, and so is
the tilted integral `e^{-⟨w_x, Q_x⁻¹w_x⟩/2} ∫ e^{-w_x} Φ_x dν_{Q_x}`
(`ProbabilityTheory.complexGaussianTiltedIntegral`), the conditioned term of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:conditioned-term`; `lem:activity-term`, the
proof, the holomorphy of the terms).

`lem:complex-gaussian`(iii) (`DifferentiableOn.complexGaussianIntegral`) is the case of an integrand
which does not depend on the parameter; the integrands of the activities do, through the potentials
and the marked factors.

## Main statements

* `DifferentiableOn.integral_cexp_neg_half_sub_smul`: the integral with the Gaussian density.
* `DifferentiableOn.complexGaussianTiltedIntegral`: the tilted integral.  It is the quotient of the
  integral of `Φ_x` by that of the constant function `1`, which does not vanish
  (`ProbabilityTheory.integral_cexp_smul_eq_smul_complexGaussianTiltedIntegral`), so that neither
  the root of the determinant nor the inverse form has to be differentiated.

## References

* Core, `lem:activity-term`, `eq:conditioned-term`, `lem:complex-gaussian`.
-/

open MeasureTheory ProbabilityTheory Complex ContinuousLinearMap Filter

noncomputable section

variable {X E V G : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup G] [NormedSpace ℂ G]
  (μ : Measure E) [μ.IsAddHaarMeasure] (e : E ≃L[ℝ] V) {U : Set X} {Q : X → E →L[ℝ] E →L[ℝ] ℂ}
  {w : X → E →L[ℝ] ℂ} {Φ : X → E → G} {q C W α : ℝ}

/-- `e^{-c‖e A‖²/2}` is integrable for `c > 0`, for a linear isomorphism `e` to a Euclidean
space. -/
private theorem integrable_exp_neg_norm_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun A ↦ Real.exp (-(c * ‖e A‖ ^ 2) / 2)) μ := by
  let N : QuadraticForm ℝ E :=
    (c • LinearMap.BilinMap.toQuadraticMap (innerₗ V)).comp e.toLinearEquiv.toLinearMap
  have hNx : ∀ A, N A = c * ‖e A‖ ^ 2 := fun A ↦ by simp [N]
  have hN : N.PosDef := fun A hA ↦ by
    have : 0 < ‖e A‖ := norm_pos_iff.2 (by simpa using hA)
    rw [hNx]
    positivity
  simpa [hNx] using hN.integrable_exp_neg_half_add μ 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X]
  [NormedSpace ℂ X] in
/-- The integrand is dominated by a Gaussian function, uniformly in the parameter: the linear term
is absorbed by `Cr ≤ q r²/8 + 2C²/q`. -/
private theorem norm_cexp_neg_half_sub_smul_le (hq : 0 < q) {x : X}
    (hQq : ∀ A, q * ‖e A‖ ^ 2 ≤ (Q x A A).re) (hwC : ∀ A, ‖w x A‖ ≤ C * ‖e A‖) (hαq : α ≤ q / 2)
    (hΦ : ∀ A, ‖Φ x A‖ ≤ W * Real.exp (α * ‖e A‖ ^ 2 / 2)) (A : E) :
    ‖cexp (-Q x A A / 2 - w x A) • Φ x A‖ ≤
      W * Real.exp (2 * C ^ 2 / q) * Real.exp (-(q / 4 * ‖e A‖ ^ 2) / 2) := by
  have hW : 0 ≤ W := by simpa using (norm_nonneg _).trans (hΦ 0)
  rw [norm_smul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left (hΦ A) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hW
  have h1 : (-Q x A A / 2 - w x A).re = -(Q x A A).re / 2 - (w x A).re := by simp
  have h2 : -(w x A).re ≤ C * ‖e A‖ :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hwC A))
  have h3 : C * ‖e A‖ ≤ q / 8 * ‖e A‖ ^ 2 + 2 * C ^ 2 / q := by
    rw [← sub_nonneg]
    have : q / 8 * ‖e A‖ ^ 2 + 2 * C ^ 2 / q - C * ‖e A‖ = (q * ‖e A‖ - 4 * C) ^ 2 / (8 * q) := by
      field_simp
      ring
    rw [this]
    positivity
  rw [h1]
  nlinarith [hQq A, mul_le_mul_of_nonneg_right hαq (sq_nonneg ‖e A‖)]

/-- **A Gaussian integral of a holomorphic family is holomorphic** (Core, `lem:activity-term`, the
proof): `x ↦ ∫ e^{-Q_x(A, A)/2 - w_x(A)} Φ_x(A) dμ(A)` on an open set `U` on which `Q_x`, `w_x` and
`Φ_x` are holomorphic at every `A`, `Re Q_x ≥ q`, `|w_x| ≤ C` and `‖Φ_x(A)‖ ≤ W e^{α‖A‖²/2}`,
`α ≤ q/2`, in the Euclidean norm `‖e A‖`. -/
theorem DifferentiableOn.integral_cexp_neg_half_sub_smul (hU : IsOpen U)
    (hQ : ∀ A, DifferentiableOn ℂ (fun x ↦ Q x A A) U)
    (hw : ∀ A, DifferentiableOn ℂ (fun x ↦ w x A) U)
    (hΦ : ∀ A, DifferentiableOn ℂ (fun x ↦ Φ x A) U) (hq : 0 < q)
    (hQq : ∀ x ∈ U, ∀ A, q * ‖e A‖ ^ 2 ≤ (Q x A A).re)
    (hwC : ∀ x ∈ U, ∀ A, ‖w x A‖ ≤ C * ‖e A‖) (hαq : α ≤ q / 2)
    (hΦm : ∀ x ∈ U, AEStronglyMeasurable (Φ x) μ)
    (hΦb : ∀ x ∈ U, ∀ A, ‖Φ x A‖ ≤ W * Real.exp (α * ‖e A‖ ^ 2 / 2)) :
    DifferentiableOn ℂ (fun x ↦ ∫ A, cexp (-Q x A A / 2 - w x A) • Φ x A ∂μ) U := by
  refine differentiableOn_integral_of_dominated hU (fun x hx ↦
    (Continuous.aestronglyMeasurable (by fun_prop)).smul (hΦm x hx))
    (fun x hx ↦ ⟨U, hU.mem_nhds hx, _,
      (integrable_exp_neg_norm_sq μ e (by positivity : 0 < q / 4)).const_mul _,
      .of_forall fun A y hy ↦
        norm_cexp_neg_half_sub_smul_le e hq (hQq y hy) (hwC y hy) hαq (hΦb y hy) A⟩)
    (.of_forall fun A ↦ ?_)
  have h : DifferentiableOn ℂ (fun x ↦ -Q x A A / 2) U := by
    simpa only [div_eq_inv_mul] using (hQ A).fun_neg.const_mul (2⁻¹ : ℂ)
  exact (h.fun_sub (hw A)).cexp.fun_smul (hΦ A)

/-- **The tilted integral of a holomorphic family is holomorphic** (Core, `lem:activity-term`, the
proof, for the conditioned term of `eq:conditioned-term`): under the hypotheses of
`DifferentiableOn.integral_cexp_neg_half_sub_smul`, for symmetric forms,
`x ↦ e^{-⟨w_x, Q_x⁻¹w_x⟩/2} ∫ e^{-w_x} Φ_x dν_{Q_x}` is holomorphic on `U`. -/
theorem DifferentiableOn.complexGaussianTiltedIntegral (hU : IsOpen U)
    (hQ : ∀ A, DifferentiableOn ℂ (fun x ↦ Q x A A) U)
    (hw : ∀ A, DifferentiableOn ℂ (fun x ↦ w x A) U)
    (hΦ : ∀ A, DifferentiableOn ℂ (fun x ↦ Φ x A) U) (hQs : ∀ x ∈ U, (Q x).IsSymmForm)
    (hq : 0 < q) (hQq : ∀ x ∈ U, ∀ A, q * ‖e A‖ ^ 2 ≤ (Q x A A).re)
    (hwC : ∀ x ∈ U, ∀ A, ‖w x A‖ ≤ C * ‖e A‖) (hαq : α ≤ q / 2)
    (hΦm : ∀ x ∈ U, AEStronglyMeasurable (Φ x) μ)
    (hΦb : ∀ x ∈ U, ∀ A, ‖Φ x A‖ ≤ W * Real.exp (α * ‖e A‖ ^ 2 / 2)) :
    DifferentiableOn ℂ
      (fun x ↦ ProbabilityTheory.complexGaussianTiltedIntegral μ (Q x) (w x) (Φ x)) U := by
  have hQ' : ∀ x ∈ U, Q x ∈ complexGaussianForms E := fun x hx ↦ ⟨hQs x hx, fun A hA ↦
    (hQq x hx A).trans_lt' <| by
      have : 0 < ‖e A‖ := norm_pos_iff.2 (by simpa using hA)
      positivity⟩
  have h₁ : DifferentiableOn ℂ (fun x ↦ ∫ A, cexp (-Q x A A / 2 - w x A) ∂μ) U := by
    simpa using DifferentiableOn.integral_cexp_neg_half_sub_smul μ e hU hQ hw
      (Φ := fun _ _ ↦ (1 : ℂ)) (W := 1) (α := 0) (fun _ ↦ differentiableOn_const _) hq hQq hwC
      (by positivity) (fun _ _ ↦ aestronglyMeasurable_const) (by simp)
  have hne : ∀ x ∈ U, ∫ A, cexp (-Q x A A / 2 - w x A) ∂μ ≠ 0 := fun x hx ↦ by
    have hr := complexGaussianRoot_ne_zero μ (hQ' x hx).2
    have := integral_cexp_smul_eq_inv_smul_complexGaussianIntegral μ hr fun A ↦ cexp (-w x A)
    simp_rw [smul_eq_mul, ← Complex.exp_add, ← sub_eq_add_neg] at this
    rw [this, complexGaussianIntegral_cexp_neg μ (hQ' x hx)]
    exact mul_ne_zero (inv_ne_zero hr) (Complex.exp_ne_zero _)
  refine ((h₁.fun_inv hne).fun_smul (DifferentiableOn.integral_cexp_neg_half_sub_smul μ e hU hQ hw
    hΦ hq hQq hwC hαq hΦm hΦb)).congr fun x hx ↦ ?_
  rw [integral_cexp_smul_eq_smul_complexGaussianTiltedIntegral μ (hQ' x hx),
    inv_smul_smul₀ (hne x hx)]
