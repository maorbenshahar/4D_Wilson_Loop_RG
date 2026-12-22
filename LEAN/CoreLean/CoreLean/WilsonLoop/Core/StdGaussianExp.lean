import CoreLean.WilsonLoop.Core.GaussianConditioning
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.NormSqForm
import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianFormExp

/-!
# The standard Gaussian integral of the exponential of a form of low rank

The step E of the proof of `lem:activity-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`)
integrates `e^{⟨X, 𝒦X⟩}` against the standard Gaussian measure `μ₀` of all the fields `X`, where
`𝒦` reads `X` through the source on the bonds of `Z₀`, so that its rank is at most `2 dim E₁`, and
has a small norm.  The bound depends on the rank and not on the dimension of the space of the
fields.  This file states it for the standard Gaussian measure `ProbabilityTheory.stdGaussian` of a
finite-dimensional real inner product space, from the statement for the Gaussian measure of a
positive definite form (`ForMathlib/Probability/GaussianFormExp.lean`).

## Main statements

* `ProbabilityTheory.stdGaussian_eq_gaussianOfForm`: `μ₀` is the Gaussian measure of `‖·‖²`.
* `ProbabilityTheory.integral_exp_half_comp_stdGaussian_le`: `∫ e^{K(Lx)/2} dμ₀ ≤ (1-θ)^{-dim F/2}`
  for `L : V → F` and a quadratic form `K` on `F` with `K(Lx) ≤ θ‖x‖²`, `0 ≤ θ < 1`;
  `integrable_exp_half_comp_stdGaussian`: the integral converges.

## References

* Core, `lem:activity-term` (the proof, step E), `lem:data-mean`(iii).
-/

open MeasureTheory Module InnerProductSpace

noncomputable section

namespace ProbabilityTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable (V) in
/-- **The standard Gaussian measure is the Gaussian measure of the form `‖x‖²`**: it has the
density `Z⁻¹ e^{-‖x‖²/2}`. -/
theorem stdGaussian_eq_gaussianOfForm :
    stdGaussian V = gaussianOfForm (LinearMap.BilinMap.toQuadraticMap (innerₗ V)) := by
  have hM := posDef_toQuadraticMap_innerₗ V
  rw [← map_stdGaussian_eq_gaussianOfForm hM (T := ContinuousLinearMap.id ℝ V) fun ℓ ↦ ?_]
  · simp
  · obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℝ V).surjective ℓ
    rw [QuadraticMap.invBilinDual_apply, (QuadraticMap.associatedInv_eq_iff
      hM.nondegenerate_associated (w := y)).2 fun x ↦ ?_]
    · simp
    · rw [associated_toQuadraticMap_innerₗ]
      rfl

/-- `e^{K(Lx)/2}` is integrable for the standard Gaussian measure of `V`, for a linear map
`L : V → F` and a quadratic form `K` on `F` with `K(Lx) ≤ θ‖x‖²`, `θ < 1`. -/
theorem integrable_exp_half_comp_stdGaussian {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K : QuadraticForm ℝ F} {L : V →ₗ[ℝ] F} {θ : ℝ} (hθ : θ < 1)
    (hK : ∀ x, K (L x) ≤ θ * ‖x‖ ^ 2) :
    Integrable (fun x ↦ Real.exp (K (L x) / 2)) (stdGaussian V) := by
  rw [stdGaussian_eq_gaussianOfForm]
  exact integrable_exp_half_gaussianOfForm (K := K.comp L) (posDef_toQuadraticMap_innerₗ V) hθ
    fun x ↦ by simpa using hK x

/-- **The standard Gaussian integral of the exponential of a form which reads the field through a
linear map to a space of small dimension** (Core, `lem:activity-term`, step E):
`∫ e^{K(Lx)/2} dμ₀(x) ≤ (1 - θ)^{-dim F/2}` for `L : V → F` and a quadratic form `K` on `F` with
`K(Lx) ≤ θ‖x‖²`, `0 ≤ θ < 1`.  In the Core `L` is `X ↦ (B₁X, B₂X)`, the real and the imaginary
part of the source, so that `dim F = 2 dim E₁`. -/
theorem integral_exp_half_comp_stdGaussian_le {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] {K : QuadraticForm ℝ F} {L : V →ₗ[ℝ] F} {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ : θ < 1) (hK : ∀ x, K (L x) ≤ θ * ‖x‖ ^ 2) :
    ∫ x, Real.exp (K (L x) / 2) ∂stdGaussian V ≤ (1 - θ) ^ (-(finrank ℝ F / 2 : ℝ)) := by
  rw [stdGaussian_eq_gaussianOfForm]
  exact integral_exp_half_comp_gaussianOfForm_le (posDef_toQuadraticMap_innerₗ V) hθ₀ hθ
    fun x ↦ by simpa using hK x

end ProbabilityTheory
