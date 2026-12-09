import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CoreLean.WilsonLoop.Core.ComplexGaussian
import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexGaussianProd
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.SchurComplement

/-!
# Conditioning a Gaussian measure: `lem:gaussian-conditioning`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:gaussian-conditioning`) integrates the
fluctuation field first on the bonds of a domain, with the field outside held fixed, and then the
field outside, written as the image of the standard Gaussian measure under a square root of the
covariance.  For a positive definite form `Γ` on `E = E₁ × E₂` with the blocks `Γᵢⱼ`, the
covariance `C = Γ⁻¹`, `C₁ = Γ₁₁⁻¹`, a linear map `T : E' → E` of a Euclidean space with
`T Tᵀ = C` and the standard Gaussian measure `μ₀` on `E'`, for every bounded Borel `F` on `E₁`

`∫ F(A₁) dμ_C(A) = ∫ e^{-⟨w, C₁ w⟩/2} ∫ e^{-⟨A₁, w⟩} F(A₁) dν_{Γ₁₁}(A₁) dμ₀(X)`,
`w = Γ₁₂(TX)₂`.

## Main definitions

* `ProbabilityTheory.complexGaussianTiltedIntegral μ Q w F`: the integral
  `e^{-⟨w, Q⁻¹w⟩/2} ∫ e^{-⟨A, w⟩} F(A) dν_Q(A)` of `F` against `ν_Q` tilted by `e^{-⟨·, w⟩}` and
  normalised (`complexGaussianTiltedIntegral_const`).  With `Q = Γ₁₁` and `w = Γ₁₂A₂` it is the
  function `Ψ(A₂)` of the proof of `lem:gaussian-conditioning`, the conditional expectation of
  `F(A₁)` given `A₂`.

## Main statements

* `ProbabilityTheory.charFunDual_gaussianOfForm`: the characteristic function of the Gaussian
  measure `μ_C` of a positive definite form `M`, `ℓ ↦ e^{-⟨ℓ, M⁻¹ℓ⟩/2}`, with the real inverse
  form `⟨ℓ, M⁻¹ℓ⟩ = QuadraticMap.invBilinDual M ℓ ℓ`; `isGaussian_gaussianOfForm`,
  `integral_id_gaussianOfForm`, `covarianceBilinDual_gaussianOfForm`: `μ_C` is a centred Gaussian
  measure in the sense of Mathlib (`ProbabilityTheory.IsGaussian`) with the covariance `M⁻¹`.
* `ProbabilityTheory.map_stdGaussian_eq_gaussianOfForm`: **if `T Tᵀ = M⁻¹`, the image of the
  standard Gaussian measure under `T` is `μ_C`**; `map_stdGaussian_eq_gaussianOfForm_iff`: and
  conversely.
* `ProbabilityTheory.integral_cexp_smul_eq_smul_complexGaussianTiltedIntegral`:
  completing the square, the integral over `A₁` of the proof;
  `aestronglyMeasurable_complexGaussianTiltedIntegral`: `Ψ` is measurable.
* `ProbabilityTheory.complexGaussianTiltedIntegral_complexForm`: **at real data `Ψ` is the
  integral against a translate of a Gaussian measure**,
  `e^{-⟨ℓ, M⁻¹ℓ⟩/2} ∫ e^{-ℓ(A)} F(A) dν_M(A) = ∫ F(A - M⁻¹ℓ) dμ_{M⁻¹}(A)`;
  `QuadraticMap.PosDef.complexGaussianTiltedIntegral_eq_integral_sub_schurShift`: for the blocks,
  the conditional law of `A₁` given `A₂`, centred at `-a(0, A₂)` with the shift `a` of the Schur
  complement; `norm_complexGaussianTiltedIntegral_complexForm_le`: hence `|Ψ| ≤ sup |F|`.
* `ProbabilityTheory.integral_comp_fst_gaussianOfForm_eq_integral_tilted`:
  **the conditioning identity** `∫ F(A₁) dμ_C(A) = ∫ Ψ(A₂) dμ_C(A)`.
* `ProbabilityTheory.integral_comp_fst_gaussianOfForm_eq_integral_stdGaussian`:
  **`eq:gaussian-conditioning`**.
* `ProbabilityTheory.complexGaussianTiltedIntegral_add_flip`: **a real source `Qa` is a
  translation of the integration variable**, `Ψ_Q[w + Qa; F] = Ψ_Q[w; F(· - a)]` (the step of the
  proof of `lem:data-mean`(ii)).
* `ProbabilityTheory.complexGaussianTiltedIntegral_blockDiagonal_bilin`, `…_smul`: **the tilted
  integral of a block-diagonal form factorises**, `Ψ_{Q₁ ⊕ Q₂}[w₁ ⊕ w₂; J(F₁, F₂)] =
  J(Ψ_{Q₁}[w₁; F₁], Ψ_{Q₂}[w₂; F₂])` (the proof of `lem:fluctuation-identity`(iii));
  `complexGaussianTiltedIntegral_map_equiv`,
  `MeasureTheory.MeasurePreserving.complexGaussianTiltedIntegral_comp`: it is invariant under a
  linear change of variables.

## Implementation notes

* **The product.**  The Core decomposes a Euclidean space orthogonally, `E = E₁ ⊕ E₂`; here `E` is
  the product `E₁ × E₂` of two finite-dimensional real normed spaces, with no inner product.  An
  orthogonal decomposition is such a product through a linear isometry, which carries `μ_C` to the
  Gaussian measure of the transported form (`ProbabilityTheory.map_gaussianOfForm`); the use in
  `thm:fluctuation-integral`, the functions on the bonds `T₁ ⊔ T₂`, is a product as it stands.
* **The forms.**  `Γ` is a positive definite quadratic form on `E₁ × E₂`, `μ_C` its Gaussian
  measure `ProbabilityTheory.gaussianOfForm Γ`.  The blocks are `Γ₁₁ = (Γ ∘ inl)^c`, the complex
  form (`QuadraticMap.complexForm`) of the restriction of `Γ` to `E₁`, and the functional
  `Γ₁₂A₂ = Γ^c(inl ·, inr A₂)`, an off-diagonal block of `Γ^c`, real-valued
  (`QuadraticMap.complexForm_bilinearComp_flip_apply`).  `⟨w, C₁ w⟩` is the inverse form
  `Γ₁₁.complexInvForm w` of the complex Gaussian `ν_{Γ₁₁}` (`lem:complex-gaussian`); at real data
  it is the real inverse form (`QuadraticMap.PosDef.complexInvForm_complexForm`).
* **The real splitting.**  The splitting of the density in the proof of the conditioning
  identity, `Γ(A₁, A₂) = Γ₁₁(A₁) + 2 Γ(inl A₁, inr A₂) + Γ(0, A₂)`, is the step before completing
  the square; completing it is `QuadraticForm.apply_add_eq_comp_add_schurShift_add_schurComplement`
  (`ForMathlib/LinearAlgebra/QuadraticForm/SchurComplement.lean`), and the real Gaussian integral
  over `A₁` is `QuadraticForm.integral_exp_neg_half_apply_add`
  (`ForMathlib/Analysis/SpecialFunctions/Gaussian/Splitting.lean`).  Here the integral over `A₁`
  is kept in the Core's form, the complex Gaussian `ν_{Γ₁₁}` tilted by `w`, so that it extends to
  the complex forms and functionals of `thm:fluctuation-integral`; at real data it is the
  integral against the Gaussian measure of `Γ₁₁` translated by the Schur shift
  (`QuadraticMap.PosDef.complexGaussianTiltedIntegral_eq_integral_sub_schurShift`), from which the
  bound `|Ψ| ≤ sup |F|` follows.
* **`T Tᵀ = C`** is stated as the identity of two real quadratic forms on the dual of `E`:
  `‖ℓ ∘ T‖² = ⟨ℓ, Γ⁻¹ℓ⟩` for every functional `ℓ`, with the inverse form
  `QuadraticMap.invBilinDual Γ` of `Γ` on the dual, the covariance of `μ_C`
  (`covarianceBilinDual_gaussianOfForm`); `‖ℓ ∘ T‖` is the norm of the functional `ℓ ∘ T` on the
  Euclidean space `E'`, that is, of the vector `Tᵀℓ`.  Both sides are quadratic forms on the dual,
  so that this is `T Tᵀ = C` (the polarisation identity).  The image of `μ₀` under `T` is proved
  to be `μ_C`, a step of the Core's proof, from the characteristic functions.
* **The measures.**  `E₁` and `E₂` carry additive Haar measures `volume`, whose product is the
  measure of `gaussianOfForm Γ` on `E₁ × E₂`; `ν_{Γ₁₁}` is formed with any additive Haar measure
  `μ₁` on `E₁` and does not depend on it.  `F` takes values in any complete complex normed space,
  and is a.e. strongly measurable (Lebesgue measurable), more than Borel.

## References

* Core, `lem:gaussian-conditioning`, `eq:gaussian-conditioning`, `lem:complex-gaussian`.
* Upstream's matrix versions: `CoreLean.ComplexGauss.gaussian_conditioning`
  (`CoreLean/GaussCond.lean`), the conditioning identity for a symmetric positive definite matrix
  on `ι ⊕ κ`, and `CoreLean.ComplexGauss.stdGaussian_map_eq` (`CoreLean/GaussDensity.lean`), the
  image of the standard Gaussian measure under a square root of a covariance matrix.  The bridge
  deriving them from these statements, through the coordinates of a basis
  (`ProbabilityTheory.map_gaussianOfForm_eq_multivariateGaussian`,
  `CoreLean/WilsonLoop/Core/GaussianFormBridge.lean`), is owed.
-/

open MeasureTheory Complex ContinuousLinearMap

noncomputable section

namespace ProbabilityTheory

/-! ### The characteristic function and the square root of the covariance -/

section CharFun

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **The characteristic function of the Gaussian measure of a positive definite form** `M`:
`∫ e^{iℓ(A)} dμ_C(A) = e^{-⟨ℓ, M⁻¹ℓ⟩/2}`, `C = M⁻¹` the inverse form on the dual
(`QuadraticMap.invBilinDual`); `eq:complex-gaussian` at the imaginary functional `v = -iℓ`. -/
theorem charFunDual_gaussianOfForm {M : QuadraticForm ℝ E} (hM : M.PosDef) (ℓ : StrongDual ℝ E) :
    charFunDual (gaussianOfForm M) ℓ = cexp (-(M.invBilinDual ℓ ℓ : ℂ) / 2) := by
  have hM' := hM.complexForm_mem_complexGaussianForms
  have h := complexGaussianIntegral_cexp_neg volume hM' (-I • (ofRealCLM ∘L ℓ))
  have e : ∀ x, (-I • (ofRealCLM ∘L ℓ)) x = -(ℓ x * I) := fun x ↦ by simp [mul_comm]
  have e' : M.complexForm.complexInvForm (-I • (ofRealCLM ∘L ℓ)) = -(M.invBilinDual ℓ ℓ : ℂ) := by
    rw [complexInvForm_smul hM'.1 hM'.2, hM.complexInvForm_complexForm, neg_sq, I_sq, neg_one_mul]
  rw [complexGaussianIntegral_eq_integral_gaussianOfForm volume M.complexForm_apply_self, e'] at h
  simpa only [e, neg_neg, charFunDual_apply] using h

/-- **The Gaussian measure of a positive definite form is Gaussian** in the sense of Mathlib
(`ProbabilityTheory.IsGaussian`).  Not an instance: positive definiteness is a hypothesis. -/
theorem isGaussian_gaussianOfForm {M : QuadraticForm ℝ E} (hM : M.PosDef) :
    IsGaussian (gaussianOfForm M) :=
  have := isProbabilityMeasure_gaussianOfForm hM
  isGaussian_iff_gaussian_charFunDual.2 ⟨(0 : E), M.invBilinDual,
    hM.isPosSemidef_toBilinForm_invBilinDual, fun ℓ ↦ by
      simp [charFunDual_gaussianOfForm hM, neg_div]⟩

/-- **The Gaussian measure of a positive definite form is centred.** -/
theorem integral_id_gaussianOfForm {M : QuadraticForm ℝ E} (hM : M.PosDef) :
    ∫ x, x ∂gaussianOfForm M = 0 :=
  have := isProbabilityMeasure_gaussianOfForm hM
  (gaussian_charFunDual_congr (m := (0 : E)) hM.isPosSemidef_toBilinForm_invBilinDual fun ℓ ↦ by
    simp [charFunDual_gaussianOfForm hM, neg_div]).1.symm

/-- **The covariance of the Gaussian measure `μ_C` of a positive definite form `M` is the inverse
form** `C = M⁻¹` on the dual: `Cov(ℓ, ℓ') = ⟨ℓ, M⁻¹ℓ'⟩` (Core `def:unit-form`(iii)). -/
theorem covarianceBilinDual_gaussianOfForm {M : QuadraticForm ℝ E} (hM : M.PosDef) :
    covarianceBilinDual (gaussianOfForm M) = M.invBilinDual :=
  have := isProbabilityMeasure_gaussianOfForm hM
  (gaussian_charFunDual_congr (m := (0 : E)) hM.isPosSemidef_toBilinForm_invBilinDual fun ℓ ↦ by
    simp [charFunDual_gaussianOfForm hM, neg_div]).2.symm

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

/-- **The image of the standard Gaussian measure under a square root of the covariance**
(`lem:gaussian-conditioning`, the last step of its proof): if `T Tᵀ = M⁻¹`, stated as
`‖ℓ ∘ T‖² = ⟨ℓ, M⁻¹ℓ⟩` for every functional `ℓ` (`QuadraticMap.invBilinDual`), then the image of
the standard Gaussian measure `μ₀` of `E'` under `T` is the Gaussian measure `μ_C` of `M`. -/
theorem map_stdGaussian_eq_gaussianOfForm {M : QuadraticForm ℝ E} (hM : M.PosDef)
    {T : E' →L[ℝ] E} (hT : ∀ ℓ : StrongDual ℝ E, ‖ℓ ∘L T‖ ^ 2 = M.invBilinDual ℓ ℓ) :
    (stdGaussian E').map T = gaussianOfForm M := by
  have := isProbabilityMeasure_gaussianOfForm hM
  refine Measure.ext_of_charFunDual (funext fun ℓ ↦ ?_)
  rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_gaussianOfForm hM, ← hT,
    Complex.ofReal_pow]

/-- **`T Tᵀ = M⁻¹` exactly when `T` carries the standard Gaussian measure to `μ_C`**: the converse
of `map_stdGaussian_eq_gaussianOfForm`, by comparing the variances of the functionals. -/
theorem map_stdGaussian_eq_gaussianOfForm_iff {M : QuadraticForm ℝ E} (hM : M.PosDef)
    {T : E' →L[ℝ] E} :
    (stdGaussian E').map T = gaussianOfForm M ↔
      ∀ ℓ : StrongDual ℝ E, ‖ℓ ∘L T‖ ^ 2 = M.invBilinDual ℓ ℓ := by
  refine ⟨fun h ℓ ↦ ?_, map_stdGaussian_eq_gaussianOfForm hM⟩
  rw [← variance_dual_stdGaussian, ← covarianceBilinDual_gaussianOfForm hM, ← h,
    covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id,
    variance_map ℓ.continuous.aemeasurable T.continuous.aemeasurable]
  rfl

end CharFun

/-! ### The tilted Gaussian integral -/

section Tilted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- **The normalised integral against `ν_Q` tilted by `e^{-⟨·, w⟩}`**:
`e^{-⟨w, Q⁻¹w⟩/2} ∫ e^{-⟨A, w⟩} F(A) dν_Q(A)`, the integral of `F` against the probability
measure `e^{-⟨A, w⟩} dν_Q(A) / ∫ e^{-⟨A', w⟩} dν_Q(A')` (`eq:complex-gaussian`).  With `Q = Γ₁₁`
and `w = Γ₁₂A₂` it is the function `Ψ(A₂)` of the proof of `lem:gaussian-conditioning`. -/
def complexGaussianTiltedIntegral (μ : Measure E) (Q : E →L[ℝ] E →L[ℝ] ℂ) (w : E →L[ℝ] ℂ)
    (F : E → G) : G :=
  cexp (-Q.complexInvForm w / 2) • complexGaussianIntegral μ Q (fun x ↦ cexp (-w x) • F x)

/-- The tilted integral does not depend on the additive Haar measure. -/
theorem complexGaussianTiltedIntegral_addHaar_eq [BorelSpace E] [FiniteDimensional ℝ E]
    (μ ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] (Q : E →L[ℝ] E →L[ℝ] ℂ)
    (w : E →L[ℝ] ℂ) (F : E → G) :
    complexGaussianTiltedIntegral μ Q w F = complexGaussianTiltedIntegral ν Q w F := by
  rw [complexGaussianTiltedIntegral, complexGaussianTiltedIntegral,
    complexGaussianIntegral_addHaar_eq μ ν]

/-- At `w = 0` the tilted integral is the integral against `ν_Q`. -/
@[simp]
theorem complexGaussianTiltedIntegral_zero (μ : Measure E) (Q : E →L[ℝ] E →L[ℝ] ℂ) (F : E → G) :
    complexGaussianTiltedIntegral μ Q 0 F = complexGaussianIntegral μ Q F := by
  simp [complexGaussianTiltedIntegral]

/-- The tilted integral is linear in `F`: `Ψ[c • F] = c • Ψ[F]`. -/
theorem complexGaussianTiltedIntegral_smul (μ : Measure E) (Q : E →L[ℝ] E →L[ℝ] ℂ)
    (w : E →L[ℝ] ℂ) (c : ℂ) (F : E → G) :
    complexGaussianTiltedIntegral μ Q w (fun x ↦ c • F x) =
      c • complexGaussianTiltedIntegral μ Q w F := by
  simp_rw [complexGaussianTiltedIntegral, smul_comm _ c, complexGaussianIntegral_smul,
    smul_comm c]

/-- The tilted integral is additive in `F` when the integrands are integrable. -/
theorem complexGaussianTiltedIntegral_add {μ : Measure E} {Q : E →L[ℝ] E →L[ℝ] ℂ}
    {w : E →L[ℝ] ℂ} {F F' : E → G}
    (hF : Integrable (fun x ↦ cexp (-Q x x / 2) • cexp (-w x) • F x) μ)
    (hF' : Integrable (fun x ↦ cexp (-Q x x / 2) • cexp (-w x) • F' x) μ) :
    complexGaussianTiltedIntegral μ Q w (fun x ↦ F x + F' x) =
      complexGaussianTiltedIntegral μ Q w F + complexGaussianTiltedIntegral μ Q w F' := by
  simp_rw [complexGaussianTiltedIntegral, complexGaussianIntegral, smul_add,
    integral_add hF hF', smul_add]

/-- The tilted integral of a finite sum is the sum of the tilted integrals when the integrands are
integrable. -/
theorem complexGaussianTiltedIntegral_finsetSum {α : Type*} {μ : Measure E}
    {Q : E →L[ℝ] E →L[ℝ] ℂ} {w : E →L[ℝ] ℂ} (t : Finset α) {F : α → E → G}
    (hF : ∀ i ∈ t, Integrable (fun x ↦ cexp (-Q x x / 2) • cexp (-w x) • F i x) μ) :
    complexGaussianTiltedIntegral μ Q w (fun x ↦ ∑ i ∈ t, F i x) =
      ∑ i ∈ t, complexGaussianTiltedIntegral μ Q w (F i) := by
  simp_rw [complexGaussianTiltedIntegral, complexGaussianIntegral, Finset.smul_sum,
    integral_finsetSum t hF, Finset.smul_sum]

variable [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The tilted integral is normalised**: `Ψ = c` for the constant function `F = c`
(`eq:complex-gaussian`). -/
theorem complexGaussianTiltedIntegral_const [CompleteSpace G] {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ : Q ∈ complexGaussianForms E) (w : E →L[ℝ] ℂ) (c : G) :
    complexGaussianTiltedIntegral μ Q w (fun _ ↦ c) = c := by
  have h : complexGaussianIntegral μ Q (fun x ↦ cexp (-w x) • c) =
      complexGaussianIntegral μ Q (fun x ↦ cexp (-w x)) • c := by
    rw [complexGaussianIntegral, complexGaussianIntegral]
    simp only [← smul_assoc, integral_smul_const]
  rw [complexGaussianTiltedIntegral, h, complexGaussianIntegral_cexp_neg μ hQ w, smul_smul,
    ← Complex.exp_add, neg_div, neg_add_cancel, Complex.exp_zero, one_smul]

/-- **Completing the square** (`lem:gaussian-conditioning`, the integral over `A₁`):
`∫ e^{-Q(A, A)/2 - ⟨A, w⟩} F(A) dA = (∫ e^{-Q(A, A)/2 - ⟨A, w⟩} dA) Ψ`, `Ψ` the tilted integral;
both sides are `det(Q/2π)^{-1/2} ∫ e^{-⟨A, w⟩} F(A) dν_Q(A)`. -/
theorem integral_cexp_smul_eq_smul_complexGaussianTiltedIntegral
    {Q : E →L[ℝ] E →L[ℝ] ℂ} (hQ : Q ∈ complexGaussianForms E) (w : E →L[ℝ] ℂ) (F : E → G) :
    ∫ x, cexp (-Q x x / 2 - w x) • F x ∂μ =
      (∫ x, cexp (-Q x x / 2 - w x) ∂μ) • complexGaussianTiltedIntegral μ Q w F := by
  have hr := complexGaussianRoot_ne_zero μ hQ.2
  have e : ∀ x, cexp (-Q x x / 2 - w x) = cexp (-Q x x / 2) • cexp (-w x) := fun x ↦ by
    rw [sub_eq_add_neg, Complex.exp_add, smul_eq_mul]
  simp_rw [e, smul_assoc, integral_cexp_smul_eq_inv_smul_complexGaussianIntegral μ hr,
    complexGaussianIntegral_cexp_neg μ hQ w, complexGaussianTiltedIntegral, smul_smul]
  rw [smul_eq_mul, mul_assoc, ← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero,
    mul_one]

/-- **The tilted integral is measurable in the functional**: for a continuous linear family
`y ↦ W y` of functionals and an a.e. strongly measurable `F`,
`y ↦ ∫ F d(ν_Q tilted by W y)` is a.e. strongly measurable for every s-finite measure. -/
theorem aestronglyMeasurable_complexGaussianTiltedIntegral [CompleteSpace G]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] (Q : E →L[ℝ] E →L[ℝ] ℂ) (W : Y →L[ℝ] E →L[ℝ] ℂ) {F : E → G}
    (hF : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (fun y ↦ complexGaussianTiltedIntegral μ Q (W y) F) ν := by
  simp only [complexGaussianTiltedIntegral, complexGaussianIntegral]
  refine .smul (Continuous.aestronglyMeasurable ?_) (.const_smul ?_ _)
  · exact Complex.continuous_exp.comp
      (((Q.continuous_complexInvForm.comp W.continuous).neg).div_const 2)
  · refine AEStronglyMeasurable.integral_prod_right'
      (f := fun p : Y × E ↦ cexp (-Q p.2 p.2 / 2) • cexp (-W p.1 p.2) • F p.2) ?_
    exact .smul (Continuous.aestronglyMeasurable (by fun_prop))
      (.smul (Continuous.aestronglyMeasurable (by fun_prop)) hF.comp_snd)

/-- **Translating the integration variable by a real vector** (`lem:data-mean`(ii), the step of its
proof): a source `Q a`, `a ∈ E` real, is the translation of the integrand by `a`,
`Ψ_Q[w + Qa; F] = Ψ_Q[w; F(· - a)]`, for every complex functional `w`.  In the exponent,
`-½⟨w + Qa, Q⁻¹(w + Qa)⟩ - ⟨A, w + Qa⟩ - ½⟨A, QA⟩` is
`-½⟨w, Q⁻¹w⟩ - ⟨A'', w⟩ - ½⟨A'', QA''⟩` at `A = A'' - a`, and the Lebesgue measure is
translation invariant. -/
theorem complexGaussianTiltedIntegral_add_flip {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ : Q ∈ complexGaussianForms E) (w : E →L[ℝ] ℂ) (a : E) (F : E → G) :
    complexGaussianTiltedIntegral μ Q (w + Q.flip a) F =
      complexGaussianTiltedIntegral μ Q w (fun x ↦ F (x - a)) := by
  have e : ∀ x, cexp (-Q (x - a) (x - a) / 2) • cexp (-(w + Q.flip a) (x - a)) • F (x - a) =
      cexp (w a + Q a a / 2) • (cexp (-Q x x / 2) • cexp (-w x) • F (x - a)) := fun x ↦ by
    simp only [smul_smul, ← Complex.exp_add]
    congr 2
    simp only [map_sub, sub_apply, add_apply, flip_apply, hQ.1 a x]
    ring
  rw [complexGaussianTiltedIntegral, complexGaussianIntegral,
    ← integral_sub_right_eq_self _ a]
  simp_rw [e]
  rw [integral_smul, complexInvForm_add_flip hQ.1 hQ.2, smul_comm (complexGaussianRoot μ Q),
    smul_smul, ← Complex.exp_add, complexGaussianTiltedIntegral, complexGaussianIntegral]
  congr 2
  ring

end Tilted

/-! ### Block-diagonal forms and linear changes of variables -/

section BlockDiagonal

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] (μ₁ : Measure E₁) (μ₂ : Measure E₂) [SFinite μ₁] [SFinite μ₂]
  {G₁ G₂ G : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [NormedAddCommGroup G₂]
  [NormedSpace ℂ G₂] [NormedAddCommGroup G] [NormedSpace ℂ G]

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] in
/-- The tilt `e^{-(w₁ ⊕ w₂)(x)}` of a bilinear combination is the bilinear combination of the
tilted factors. -/
theorem cexp_neg_coprod_smul_bilin (J : G₁ →L[ℂ] G₂ →L[ℂ] G) (w₁ : E₁ →L[ℝ] ℂ)
    (w₂ : E₂ →L[ℝ] ℂ) (x : E₁ × E₂) (a : G₁) (b : G₂) :
    cexp (-(w₁.coprod w₂) x) • J a b = J (cexp (-w₁ x.1) • a) (cexp (-w₂ x.2) • b) := by
  rw [map_smul, map_smul, smul_apply, smul_smul, ← Complex.exp_add, coprod_apply, neg_add,
    add_comm]

/-- **The tilted integral of a block-diagonal form factorises**, for a product of a scalar and a
vector function: `Ψ_{Q₁ ⊕ Q₂}[w₁ ⊕ w₂; F₁ F₂] = Ψ_{Q₁}[w₁; F₁] Ψ_{Q₂}[w₂; F₂]` for `Q₁`, `Q₂` in
`𝒬`.  No integrability hypothesis: both sides vanish when a factor is not integrable against its
tilted density. -/
theorem complexGaussianTiltedIntegral_blockDiagonal_smul {Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ}
    {Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ} (hQ₁ : Q₁ ∈ complexGaussianForms E₁)
    (hQ₂ : Q₂ ∈ complexGaussianForms E₂) (w₁ : E₁ →L[ℝ] ℂ) (w₂ : E₂ →L[ℝ] ℂ) (F₁ : E₁ → ℂ)
    (F₂ : E₂ → G) :
    complexGaussianTiltedIntegral (μ₁.prod μ₂) (Q₁.blockDiagonal Q₂) (w₁.coprod w₂)
        (fun x ↦ F₁ x.1 • F₂ x.2) =
      complexGaussianTiltedIntegral μ₁ Q₁ w₁ F₁ • complexGaussianTiltedIntegral μ₂ Q₂ w₂ F₂ := by
  have e : (fun x : E₁ × E₂ ↦ cexp (-(w₁.coprod w₂) x) • (F₁ x.1 • F₂ x.2)) =
      fun x ↦ (cexp (-w₁ x.1) * F₁ x.1) • (cexp (-w₂ x.2) • F₂ x.2) :=
    funext fun x ↦ cexp_neg_coprod_smul_bilin (lsmul ℂ ℂ) w₁ w₂ x _ _
  rw [complexGaussianTiltedIntegral, e, complexGaussianIntegral_blockDiagonal_smul μ₁ μ₂ Q₁ Q₂
    (fun y ↦ cexp (-w₁ y) * F₁ y) (fun y ↦ cexp (-w₂ y) • F₂ y),
    complexInvForm_blockDiagonal hQ₁.1 hQ₁.2 hQ₂.1 hQ₂.2]
  simp only [complexGaussianTiltedIntegral, smul_eq_mul, smul_smul, neg_add, add_div,
    Complex.exp_add]
  congr 1
  ring

variable [CompleteSpace G₁] [CompleteSpace G₂] [CompleteSpace G]

/-- **The tilted integral of a block-diagonal form factorises** (the proof of the Core's
`lem:fluctuation-identity`(iii): "`Q(s)` is the direct sum of the corresponding operators and
`ν_{Q(s)}` the product of their measures"): for `Q₁`, `Q₂` in `𝒬`, functionals `w₁`, `w₂`, a
continuous bilinear `J` and integrands integrable against the tilted densities,
`Ψ_{Q₁ ⊕ Q₂}[w₁ ⊕ w₂; J(F₁, F₂)] = J(Ψ_{Q₁}[w₁; F₁], Ψ_{Q₂}[w₂; F₂])`. -/
theorem complexGaussianTiltedIntegral_blockDiagonal_bilin (J : G₁ →L[ℂ] G₂ →L[ℂ] G)
    {Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ} {Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ} (hQ₁ : Q₁ ∈ complexGaussianForms E₁)
    (hQ₂ : Q₂ ∈ complexGaussianForms E₂) (w₁ : E₁ →L[ℝ] ℂ) (w₂ : E₂ →L[ℝ] ℂ) {F₁ : E₁ → G₁}
    {F₂ : E₂ → G₂} (hF₁ : Integrable (fun x ↦ cexp (-Q₁ x x / 2) • cexp (-w₁ x) • F₁ x) μ₁)
    (hF₂ : Integrable (fun x ↦ cexp (-Q₂ x x / 2) • cexp (-w₂ x) • F₂ x) μ₂) :
    complexGaussianTiltedIntegral (μ₁.prod μ₂) (Q₁.blockDiagonal Q₂) (w₁.coprod w₂)
        (fun x ↦ J (F₁ x.1) (F₂ x.2)) =
      J (complexGaussianTiltedIntegral μ₁ Q₁ w₁ F₁)
        (complexGaussianTiltedIntegral μ₂ Q₂ w₂ F₂) := by
  have e : (fun x : E₁ × E₂ ↦ cexp (-(w₁.coprod w₂) x) • J (F₁ x.1) (F₂ x.2)) =
      fun x ↦ J (cexp (-w₁ x.1) • F₁ x.1) (cexp (-w₂ x.2) • F₂ x.2) :=
    funext fun x ↦ cexp_neg_coprod_smul_bilin J w₁ w₂ x _ _
  rw [complexGaussianTiltedIntegral, e,
    complexGaussianIntegral_blockDiagonal_bilin μ₁ μ₂ J hF₁ hF₂,
    complexInvForm_blockDiagonal hQ₁.1 hQ₁.2 hQ₂.1 hQ₂.2]
  simp only [complexGaussianTiltedIntegral, map_smul, smul_apply, smul_smul, ← Complex.exp_add]
  congr 2
  ring

end BlockDiagonal

section Equiv

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- **The tilted integral under a linear change of variables**: `Ψ_Q[w; F]` for the image measure
`e_* μ` is `Ψ_{Q ∘ e}[w ∘ e; F ∘ e]` for `μ`.  No hypothesis on `Q`. -/
theorem complexGaussianTiltedIntegral_map_equiv (μ : Measure E) (e : E ≃L[ℝ] E')
    (Q : E' →L[ℝ] E' →L[ℝ] ℂ) (w : E' →L[ℝ] ℂ) (F : E' → G) :
    complexGaussianTiltedIntegral (μ.map e) Q w F =
      complexGaussianTiltedIntegral μ
        (Q.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap)
        (w ∘L e.toContinuousLinearMap) (F ∘ e) := by
  rw [complexGaussianTiltedIntegral, complexGaussianTiltedIntegral,
    complexGaussianIntegral_map_equiv, complexInvForm_bilinearComp_equiv]
  rfl

/-- **The tilted integral along a measure-preserving linear equivalence** `e : (E, μ) → (E', ν)`:
`Ψ_{Q ∘ e}[w ∘ e; F ∘ e]` for `μ` is `Ψ_Q[w; F]` for `ν` (as `MeasurePreserving.integral_comp`). -/
theorem _root_.MeasureTheory.MeasurePreserving.complexGaussianTiltedIntegral_comp {μ : Measure E}
    {ν : Measure E'} {e : E ≃L[ℝ] E'} (he : MeasurePreserving e μ ν) (Q : E' →L[ℝ] E' →L[ℝ] ℂ)
    (w : E' →L[ℝ] ℂ) (F : E' → G) :
    complexGaussianTiltedIntegral μ
        (Q.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap)
        (w ∘L e.toContinuousLinearMap) (F ∘ e) =
      complexGaussianTiltedIntegral ν Q w F := by
  rw [← he.map_eq, complexGaussianTiltedIntegral_map_equiv]

end Equiv

/-! ### Real data: the conditional law -/

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **At real data the tilted integral is the integral against a translate of the Gaussian
measure**: for a positive definite form `M` and a real functional `ℓ`,
`e^{-⟨ℓ, M⁻¹ℓ⟩/2} ∫ e^{-ℓ(A)} F(A) dν_M(A) = ∫ F(A - M⁻¹ℓ) dμ_{M⁻¹}(A)`.  With `M = Γ₁₁` and
`ℓ = Γ₁₂A₂` this is the conditional law of `A₁` given `A₂`, the Gaussian measure of `Γ₁₁` centred
at `-Γ₁₁⁻¹Γ₁₂A₂` (`QuadraticMap.PosDef.complexGaussianTiltedIntegral_eq_integral_sub_schurShift`).
No hypothesis on `F`: when an integral does not exist, both sides vanish. -/
theorem complexGaussianTiltedIntegral_complexForm {M : QuadraticForm ℝ E} (hM : M.PosDef)
    (ℓ : StrongDual ℝ E) (F : E → G) :
    complexGaussianTiltedIntegral μ M.complexForm (ofRealCLM ∘L ℓ) F =
      ∫ x, F (x - M.associatedInv ℓ) ∂gaussianOfForm M := by
  have h := hM.nondegenerate_associated
  have e : ∀ x, cexp (-(ofRealCLM ∘L ℓ) x) • F x =
      Real.exp (QuadraticMap.associated M x (-M.associatedInv ℓ)) • F x := fun x ↦ by
    rw [map_neg, QuadraticMap.associated_isSymm ℝ M x, QuadraticMap.associated_associatedInv h,
      ← Complex.coe_smul, Complex.ofReal_exp, comp_apply, ofRealCLM_apply, Complex.ofReal_neg]
  rw [complexGaussianTiltedIntegral, complexGaussianIntegral_eq_integral_gaussianOfForm μ
    M.complexForm_apply_self, hM.complexInvForm_complexForm]
  simp_rw [e]
  rw [integral_exp_associated_smul_gaussianOfForm, QuadraticMap.map_neg,
    ← M.invBilinDual_apply_self h, ← Complex.coe_smul, smul_smul, Complex.ofReal_exp,
    ← Complex.exp_add, Complex.ofReal_div, Complex.ofReal_ofNat, neg_div, neg_add_cancel,
    Complex.exp_zero, one_smul]
  simp_rw [← sub_eq_add_neg]

/-- **The tilted integral is bounded by `sup ‖F‖` at real data** (`lem:gaussian-conditioning`,
the end of its proof): it is the integral of `F` against a probability measure
(`complexGaussianTiltedIntegral_complexForm`). -/
theorem norm_complexGaussianTiltedIntegral_complexForm_le {M : QuadraticForm ℝ E}
    (hM : M.PosDef) (ℓ : StrongDual ℝ E) {F : E → G} {B : ℝ} (hF : ∀ x, ‖F x‖ ≤ B) :
    ‖complexGaussianTiltedIntegral μ M.complexForm (ofRealCLM ∘L ℓ) F‖ ≤ B := by
  have := isProbabilityMeasure_gaussianOfForm hM
  rw [complexGaussianTiltedIntegral_complexForm μ hM]
  simpa using norm_integral_le_of_norm_le_const (μ := gaussianOfForm M)
    (Filter.Eventually.of_forall fun x ↦ hF (x - M.associatedInv ℓ))

end Real

/-! ### The blocks of a form on a product -/

section Blocks

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasureSpace E₁] [BorelSpace E₁] [(volume : Measure E₁).IsAddHaarMeasure]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (μ₁ : Measure E₁) [μ₁.IsAddHaarMeasure]

/-- **The conditional law of `A₁` given `A₂`** (`lem:gaussian-conditioning`): for a positive
definite form `Γ` on `E₁ × E₂`, the tilted integral `Ψ(A₂)` with the blocks `Γ₁₁` and `Γ₁₂A₂` of
`Γ` is the integral against the Gaussian measure of `Γ₁₁ = Γ ∘ inl` centred at `-a(A₂)`, `a` the
shift of the Schur complement of `Γ` along `inl` (`QuadraticForm.schurShift`): completing the
square, `Γ(A₁, A₂) = Γ₁₁(A₁ + a(0, A₂)) + S(0, A₂)`
(`QuadraticForm.apply_add_eq_comp_add_schurShift_add_schurComplement`). -/
theorem _root_.QuadraticMap.PosDef.complexGaussianTiltedIntegral_eq_integral_sub_schurShift
    {Γ : QuadraticForm ℝ (E₁ × E₂)} (hΓ : Γ.PosDef) (F : E₁ → G) (y : E₂) :
    complexGaussianTiltedIntegral μ₁ (Γ.comp (LinearMap.inl ℝ E₁ E₂)).complexForm
      ((Γ.complexForm.bilinearComp (inl ℝ E₁ E₂) (inr ℝ E₁ E₂)).flip y) F =
      ∫ x, F (x - QuadraticForm.schurShift Γ (LinearMap.inl ℝ E₁ E₂) (0, y))
        ∂gaussianOfForm (Γ.comp (LinearMap.inl ℝ E₁ E₂)) := by
  have hΓ₁ := hΓ.comp_of_injective LinearMap.inl_injective
  rw [QuadraticMap.complexForm_bilinearComp_flip_apply,
    ProbabilityTheory.complexGaussianTiltedIntegral_complexForm μ₁ hΓ₁]
  congr! 4
  refine (QuadraticMap.associatedInv_eq_iff hΓ₁.nondegenerate_associated).2 fun x ↦ ?_
  exact QuadraticForm.associated_comp_schurShift hΓ₁.nondegenerate_associated _ x

end Blocks

/-! ### `lem:gaussian-conditioning` -/

section Conditioning

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasureSpace E₁] [BorelSpace E₁] [(volume : Measure E₁).IsAddHaarMeasure]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasureSpace E₂] [BorelSpace E₂] [(volume : Measure E₂).IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  (μ₁ : Measure E₁) [μ₁.IsAddHaarMeasure]

/-- **The conditioning identity** (`lem:gaussian-conditioning`, the first steps of its proof): for
the Gaussian measure `μ_C` of a positive definite form `Γ` on `E₁ × E₂` and a bounded a.e. strongly
measurable `F` on `E₁`, `∫ F(A₁) dμ_C(A) = ∫ Ψ(A₂) dμ_C(A)`, where
`Ψ(A₂) = e^{-⟨w, C₁w⟩/2} ∫ e^{-⟨A₁, w⟩} F(A₁) dν_{Γ₁₁}(A₁)`, `w = Γ₁₂A₂`, is the tilted integral
(`complexGaussianTiltedIntegral`) with the blocks `Γ₁₁ = (Γ ∘ inl)^c` and
`Γ₁₂A₂ = Γ^c(inl ·, inr A₂)` of the complex form of `Γ`.  `ν_{Γ₁₁}` is formed with any additive
Haar measure `μ₁` on `E₁`. -/
theorem integral_comp_fst_gaussianOfForm_eq_integral_tilted
    {Γ : QuadraticForm ℝ (E₁ × E₂)} (hΓ : Γ.PosDef) {F : E₁ → G}
    (hFm : AEStronglyMeasurable F volume) {B : ℝ} (hFB : ∀ x, ‖F x‖ ≤ B) :
    ∫ A, F A.1 ∂gaussianOfForm Γ =
      ∫ A, complexGaussianTiltedIntegral μ₁ (Γ.comp (LinearMap.inl ℝ E₁ E₂)).complexForm
        ((Γ.complexForm.bilinearComp (inl ℝ E₁ E₂) (inr ℝ E₁ E₂)).flip A.2) F
          ∂gaussianOfForm Γ := by
  have hΓ₁ := hΓ.comp_of_injective LinearMap.inl_injective
  have hQ₁eq : Γ.complexForm.bilinearComp (inl ℝ E₁ E₂) (inl ℝ E₁ E₂) =
      (Γ.comp (LinearMap.inl ℝ E₁ E₂)).complexForm := by
    rw [Γ.complexForm_bilinearComp, coe_inl]
  set Q₁ := (Γ.comp (LinearMap.inl ℝ E₁ E₂)).complexForm
  set W := (Γ.complexForm.bilinearComp (inl ℝ E₁ E₂) (inr ℝ E₁ E₂)).flip
  simp_rw [complexGaussianTiltedIntegral_addHaar_eq μ₁ volume]
  set Ψ := fun y ↦ complexGaussianTiltedIntegral volume Q₁ (W y) F
  have hQ₁ : Q₁ ∈ complexGaussianForms E₁ := hΓ₁.complexForm_mem_complexGaussianForms
  have hΨB : ∀ y, ‖Ψ y‖ ≤ B := fun y ↦ by
    simp only [Ψ, W, Q₁, Γ.complexForm_bilinearComp_flip_apply]
    exact norm_complexGaussianTiltedIntegral_complexForm_le volume hΓ₁ _ hFB
  have hΨm : AEStronglyMeasurable Ψ volume :=
    aestronglyMeasurable_complexGaussianTiltedIntegral volume volume Q₁ W hFm
  -- the density `e^{-Γ(A)/2}` splits as `e^{-Γ(0, A₂)/2} e^{-Γ₁₁(A₁, A₁)/2 - ⟨A₁, Γ₁₂A₂⟩}`
  have hρ : ∀ x y, ((Real.exp (-Γ (x, y) / 2) : ℝ) : ℂ) =
      cexp (-Γ (0, y) / 2) * cexp (-Q₁ x x / 2 - W y x) := fun x y ↦ by
    have h : ((Γ (x, y) : ℝ) : ℂ) = Q₁ x x + Γ (0, y) + 2 * W y x := by
      have e : (x, y) = inl ℝ E₁ E₂ x + inr ℝ E₁ E₂ y := by simp
      have e' : ((0 : E₁), y) = inr ℝ E₁ E₂ y := rfl
      rw [← hQ₁eq, e', ← Γ.complexForm_apply_self, ← Γ.complexForm_apply_self, e]
      simp only [map_add, add_apply, bilinearComp_apply, W, flip_apply,
        Γ.isSymmForm_complexForm (inr ℝ E₁ E₂ y) (inl ℝ E₁ E₂ x)]
      ring
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_div, Complex.ofReal_neg, h]
    congr 1
    push_cast
    ring
  have hint : Integrable (fun p : E₁ × E₂ ↦ Real.exp (-Γ p / 2)) (volume.prod volume) :=
    integrable_exp_neg_half_of_posDef hΓ _
  have hcont : Continuous fun p : E₁ × E₂ ↦ Real.exp (-Γ p / 2) :=
    Real.continuous_exp.comp
      (((QuadraticMap.continuous_of_finiteDimensional Γ).neg).div_const 2)
  have hint_smul : ∀ {f : E₁ × E₂ → G}, AEStronglyMeasurable f (volume.prod volume) →
      (∀ p, ‖f p‖ ≤ B) →
      Integrable (fun p ↦ Real.exp (-Γ p / 2) • f p) (volume.prod volume) := fun hf hfB ↦
    (hint.mul_const B).mono' (hcont.aestronglyMeasurable.smul hf)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hfB p) (Real.exp_pos _).le)
  have hdiv : ∀ (a Z : ℝ) (g : G), (a / Z) • g = Z⁻¹ • a • g := fun a Z g ↦ by
    rw [div_eq_inv_mul, mul_smul]
  simp_rw [integral_gaussianOfForm, hdiv]
  rw [integral_smul, integral_smul, Measure.volume_eq_prod,
    integral_prod_symm _ (hint_smul hFm.comp_fst fun p ↦ hFB p.1),
    integral_prod_symm _ (hint_smul hΨm.comp_snd fun p ↦ hΨB p.2)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  -- the integral over `A₁`, by completing the square
  simp only [← Complex.coe_smul, hρ, mul_smul]
  rw [integral_smul, integral_smul, integral_smul_const,
    integral_cexp_smul_eq_smul_complexGaussianTiltedIntegral volume hQ₁]

/-- **`eq:gaussian-conditioning`** (`lem:gaussian-conditioning`): for the Gaussian measure `μ_C`
of a positive definite form `Γ` on `E₁ × E₂`, `C = Γ⁻¹`, a linear map `T : E' → E₁ × E₂` of a
Euclidean space with `T Tᵀ = C` (stated as `‖ℓ ∘ T‖² = ⟨ℓ, Γ⁻¹ℓ⟩` for every functional `ℓ`, with
the inverse form `QuadraticMap.invBilinDual`), the standard Gaussian measure `μ₀` of `E'`, and a
bounded a.e. strongly measurable `F` on `E₁`,
`∫ F(A₁) dμ_C(A) = ∫ e^{-⟨w, C₁w⟩/2} ∫ e^{-⟨A₁, w⟩} F(A₁) dν_{Γ₁₁}(A₁) dμ₀(X)`, `w = Γ₁₂(TX)₂`.
The blocks are `Γ₁₁ = (Γ ∘ inl)^c` and `Γ₁₂A₂ = Γ^c(inl ·, inr A₂)`; `ν_{Γ₁₁}` is formed with any
additive Haar measure `μ₁` on `E₁`. -/
theorem integral_comp_fst_gaussianOfForm_eq_integral_stdGaussian {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] {Γ : QuadraticForm ℝ (E₁ × E₂)} (hΓ : Γ.PosDef) {T : E' →L[ℝ] E₁ × E₂}
    (hT : ∀ ℓ : StrongDual ℝ (E₁ × E₂), ‖ℓ ∘L T‖ ^ 2 = Γ.invBilinDual ℓ ℓ)
    {F : E₁ → G} (hFm : AEStronglyMeasurable F volume) {B : ℝ} (hFB : ∀ x, ‖F x‖ ≤ B) :
    ∫ A, F A.1 ∂gaussianOfForm Γ =
      ∫ X, complexGaussianTiltedIntegral μ₁ (Γ.comp (LinearMap.inl ℝ E₁ E₂)).complexForm
        ((Γ.complexForm.bilinearComp (inl ℝ E₁ E₂) (inr ℝ E₁ E₂)).flip (T X).2) F
          ∂stdGaussian E' := by
  have : (volume : Measure (E₁ × E₂)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [integral_comp_fst_gaussianOfForm_eq_integral_tilted volume hΓ hFm hFB,
    ← map_stdGaussian_eq_gaussianOfForm hΓ hT, integral_map T.continuous.aemeasurable]
  · simp_rw [complexGaussianTiltedIntegral_addHaar_eq μ₁ volume]
  · rw [map_stdGaussian_eq_gaussianOfForm hΓ hT]
    exact ((aestronglyMeasurable_complexGaussianTiltedIntegral volume volume _ _
      hFm).comp_snd (μ := volume)).mono_ac (tilted_absolutelyContinuous _ _)

end Conditioning

end ProbabilityTheory
