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
* `ProbabilityTheory.integral_exp_inner_stdGaussian_le`:
  `∫ e^{⟨x, 𝒦x⟩} dμ₀ ≤ (1 - 2ε)^{-r/2}` for `𝒦` symmetric of rank `r` with `‖𝒦‖ ≤ ε < 1/2`;
  `integrable_exp_inner_stdGaussian`: the integral converges;
  `integral_exp_inner_stdGaussian_le_exp`: it is at most `e^{2εr}` for `ε ≤ 1/4`, the form in which
  the Core states it.

## References

* Core, `lem:activity-term` (the proof, step E), `lem:data-mean`(iii).
-/

open MeasureTheory Module InnerProductSpace
open scoped RealInnerProductSpace

noncomputable section

namespace ProbabilityTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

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

section Operator

variable {𝒦 : V →L[ℝ] V} {ε : ℝ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem two_mul_inner_apply_le (hε : ‖𝒦‖ ≤ ε) (x : V) :
    2 * ⟪x, 𝒦 x⟫ ≤ 2 * ε * ‖x‖ ^ 2 := by
  have h := real_inner_le_norm x (𝒦 x)
  nlinarith [norm_nonneg x, 𝒦.le_of_opNorm_le hε x]

/-- `e^{⟨x, 𝒦x⟩}` is integrable for the standard Gaussian measure if `‖𝒦‖ ≤ ε < 1/2`. -/
theorem integrable_exp_inner_stdGaussian (hε : ‖𝒦‖ ≤ ε) (hε' : 2 * ε < 1) :
    Integrable (fun x ↦ Real.exp ⟪x, 𝒦 x⟫) (stdGaussian V) := by
  have h := integrable_exp_half_comp_stdGaussian (L := LinearMap.id) hε'
    (K := LinearMap.BilinMap.toQuadraticMap ((2 : ℝ) • (innerₗ V).compl₂ (𝒦 : V →ₗ[ℝ] V)))
    fun x ↦ by simpa using two_mul_inner_apply_le hε x
  simpa using h

/-- **The standard Gaussian integral of `e^{⟨x, 𝒦x⟩}`** (Core, `lem:activity-term`, step E, where
it is `det(I - 2𝒦)^{-1/2}`): `∫ e^{⟨x, 𝒦x⟩} dμ₀ ≤ (1 - 2ε)^{-r/2}` for a symmetric `𝒦` of rank `r`
with `‖𝒦‖ ≤ ε < 1/2`.  The Core's `𝒦` is positive semidefinite, which is not needed. -/
theorem integral_exp_inner_stdGaussian_le (h𝒦 : (𝒦 : V →ₗ[ℝ] V).IsSymmetric) (hε : ‖𝒦‖ ≤ ε)
    (hε' : 2 * ε < 1) :
    ∫ x, Real.exp ⟪x, 𝒦 x⟫ ∂stdGaussian V ≤
      (1 - 2 * ε) ^ (-(finrank ℝ (LinearMap.range (𝒦 : V →ₗ[ℝ] V)) / 2 : ℝ)) := by
  set K : QuadraticForm ℝ V :=
    LinearMap.BilinMap.toQuadraticMap ((2 : ℝ) • (innerₗ V).compl₂ (𝒦 : V →ₗ[ℝ] V))
  have hKx : ∀ x, K x = 2 * ⟪x, 𝒦 x⟫ := fun x ↦ by simp [K]
  have hker : LinearMap.ker (𝒦 : V →ₗ[ℝ] V) ≤ K.radical := fun x hx ↦ by
    have h0 : 𝒦 x = 0 := hx
    refine QuadraticMap.mem_radical_iff'.2 ⟨by simp [hKx, h0], fun y ↦ ?_⟩
    have h1 : ⟪x, 𝒦 y⟫ = 0 := (h𝒦 x y).symm.trans (by simp [h0])
    simp [hKx, h0, inner_add_left, h1]
  have h := integral_exp_half_gaussianOfForm_le
    (Q := LinearMap.BilinMap.toQuadraticMap (innerₗ V)) (K := K)
    (r := finrank ℝ (LinearMap.range (𝒦 : V →ₗ[ℝ] V))) (posDef_toQuadraticMap_innerₗ V)
    (by linarith [(norm_nonneg 𝒦).trans hε]) hε' (fun x ↦ ?_) ?_
  · rw [← stdGaussian_eq_gaussianOfForm] at h
    simpa [hKx] using h
  · rw [hKx]
    simpa using two_mul_inner_apply_le hε x
  · rw [← (𝒦 : V →ₗ[ℝ] V).finrank_range_add_finrank_ker]
    exact Nat.add_le_add_left (Submodule.finrank_mono hker) _

/-- **`∫ e^{⟨x, 𝒦x⟩} dμ₀ ≤ e^{2εr}`** for a symmetric `𝒦` of rank `r` with `‖𝒦‖ ≤ ε ≤ 1/4` (Core,
`lem:activity-term`, step E: "for `‖2𝒦‖ ≤ 1/2`, … `≤ e^{2 tr 𝒦} ≤ e^{4 dim E₁ ‖𝒦‖}`", with
`r ≤ 2 dim E₁`). -/
theorem integral_exp_inner_stdGaussian_le_exp (h𝒦 : (𝒦 : V →ₗ[ℝ] V).IsSymmetric) (hε : ‖𝒦‖ ≤ ε)
    (hε' : ε ≤ 1 / 4) :
    ∫ x, Real.exp ⟪x, 𝒦 x⟫ ∂stdGaussian V ≤
      Real.exp (2 * ε * finrank ℝ (LinearMap.range (𝒦 : V →ₗ[ℝ] V))) := by
  refine (integral_exp_inner_stdGaussian_le h𝒦 hε (by linarith)).trans
    ((Real.one_sub_rpow_neg_le_exp (by linarith [(norm_nonneg 𝒦).trans hε]) (by linarith)
      (by positivity)).trans_eq ?_)
  ring_nf

end Operator

end ProbabilityTheory
