import CoreLean.WilsonLoop.Core.ComplexGaussianHolomorphic
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.ParametricIntegral

/-!
# Limits of the tilted complex Gaussian integral

The tilted integral `e^{-⟨w, Q⁻¹w⟩/2} ∫ e^{-w} Φ dν_Q`
(`ProbabilityTheory.complexGaussianTiltedIntegral`), the conditioned term of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:conditioned-term`), converges along a filter if the
form, the functional and, at almost every point, the integrand converge with uniform bounds.  It is
the counterpart for limits of `DifferentiableOn.complexGaussianTiltedIntegral`, and serves the last
statement of `lem:activity-term` (the step F of its proof).

## Main statements

* `Filter.Tendsto.complexGaussianTiltedIntegral`: the tilted integrals converge.

## References

* Core, `lem:activity-term` (the proof, step F), `eq:conditioned-term`, `lem:complex-gaussian`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

/-- **The tilted integrals converge** (Core, `lem:activity-term`, the proof, step F, for the
conditioned term of `eq:conditioned-term`): under the hypotheses of
`Filter.Tendsto.integral_cexp_neg_half_sub_smul`, for forms in `𝒬`, the integrals
`e^{-⟨w_x, Q_x⁻¹w_x⟩/2} ∫ e^{-w_x} Φ_x dν_{Q_x}` converge to that of the limits. -/
theorem Filter.Tendsto.complexGaussianTiltedIntegral {X E V G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {l : Filter X} [l.IsCountablyGenerated] (μ : Measure E) [μ.IsAddHaarMeasure] (e : E ≃L[ℝ] V)
    {Q : X → E →L[ℝ] E →L[ℝ] ℂ} {Q₀ : E →L[ℝ] E →L[ℝ] ℂ} {w : X → E →L[ℝ] ℂ} {w₀ : E →L[ℝ] ℂ}
    {Φ : X → E → G} {Φ₀ : E → G} {q α C W : ℝ}
    (hQ : ∀ A, Tendsto (fun x ↦ Q x A A) l (𝓝 (Q₀ A A)))
    (hw : ∀ A, Tendsto (fun x ↦ w x A) l (𝓝 (w₀ A)))
    (hΦ : ∀ᵐ A ∂μ, Tendsto (fun x ↦ Φ x A) l (𝓝 (Φ₀ A)))
    (hQ₀ : Q₀ ∈ complexGaussianForms E) (hQm : ∀ᶠ x in l, Q x ∈ complexGaussianForms E)
    (hq : 0 < q) (hαq : α < q) (hQq : ∀ᶠ x in l, ∀ A, q * ‖e A‖ ^ 2 ≤ (Q x A A).re)
    (hwC : ∀ᶠ x in l, ∀ A, ‖w x A‖ ≤ C * ‖e A‖)
    (hΦm : ∀ᶠ x in l, AEStronglyMeasurable (Φ x) μ)
    (hΦb : ∀ᶠ x in l, ∀ A, ‖Φ x A‖ ≤ W * Real.exp (α * ‖e A‖ ^ 2 / 2)) :
    Tendsto (fun x ↦ ProbabilityTheory.complexGaussianTiltedIntegral μ (Q x) (w x) (Φ x)) l
      (𝓝 (ProbabilityTheory.complexGaussianTiltedIntegral μ Q₀ w₀ Φ₀)) := by
  have h₁ : Tendsto (fun x ↦ ∫ A, Complex.exp (-Q x A A / 2 - w x A) ∂μ) l
      (𝓝 (∫ A, Complex.exp (-Q₀ A A / 2 - w₀ A) ∂μ)) := by
    simpa using Filter.Tendsto.integral_cexp_neg_half_sub_smul μ e hQ hw
      (Φ := fun _ _ ↦ (1 : ℂ)) (Φ₀ := fun _ ↦ 1) (α := 0) (W := 1)
      (.of_forall fun _ ↦ tendsto_const_nhds) hq hQq hwC
      (.of_forall fun _ ↦ aestronglyMeasurable_const) (.of_forall fun _ ↦ by simp)
  rw [complexGaussianTiltedIntegral_eq_inv_smul μ hQ₀]
  exact ((h₁.inv₀ (integral_cexp_neg_half_sub_ne_zero μ hQ₀ w₀)).smul
    (Filter.Tendsto.integral_cexp_neg_half_sub_smul μ e hQ hw hΦ hαq hQq hwC hΦm hΦb)).congr'
      (hQm.mono fun x hx ↦ (complexGaussianTiltedIntegral_eq_inv_smul μ hx (w x) (Φ x)).symm)
