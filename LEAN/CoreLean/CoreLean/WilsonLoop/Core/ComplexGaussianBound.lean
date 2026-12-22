import CoreLean.WilsonLoop.Core.ComplexGaussian
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.NormSqForm
import CoreLean.WilsonLoop.ForMathlib.Analysis.Matrix.DetSymmetric
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.PosDef
import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexGaussianTilted
import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexInvFormBound

/-!
# The bound of a complex Gaussian integral without coordinates

`ProbabilityTheory.complexGaussian_bound` is `eq:complex-gaussian-bound` of the Core's
`lem:complex-gaussian`(ii), with the determinants and the inverse of matrices in a basis.  Here is
the form without a basis, and its three factors are bounded: this is the bound of the conditioned
integral `𝖦` in the step E of `lem:activity-term`.

For `Q ∈ 𝒬` and a real quadratic form `K` with `M = Re Q - K` positive definite, a function with
`‖Φ(x)‖ ≤ W e^{K(x)/2}` satisfies

`‖∫ e^{-v} Φ dν_Q‖ ≤ W · (|root(Q)| ∫ e^{-M(x)/2} dx) · e^{½⟨v₁, M⁻¹v₁⟩}`, `v₁ = Re v`.

The middle factor is the Core's `|det Q|^{1/2} det(Re Q - K)^{-1/2}`, for every Haar measure.

## Main statements

* `ProbabilityTheory.ComplexGaussianIntegrable.of_norm_le_exp_half`,
  `ProbabilityTheory.norm_complexGaussianIntegral_le`: the bound above
  (`eq:complex-gaussian-bound`), for any `K`.
* `ProbabilityTheory.norm_complexGaussianRoot_mul_integral_sq`: the square of the middle factor is
  `|det Q_b| / det M_b` in every basis `b`.
* `ProbabilityTheory.norm_complexGaussianRoot_mul_integral_le`: **the determinant factor** is at
  most `κ^{dim E / 2}` if `|Q(x, x)| ≤ κ M(x)`.
* `ProbabilityTheory.half_invBilinDual_re_sub_half_re_complexInvForm_le_of_equiv`: the bound of
  the exponent `𝓔(v)` for the Euclidean norm `‖e x‖` of an equivalence `e : E ≃ V`.
* `ProbabilityTheory.norm_complexGaussianTiltedIntegral_le`: the three factors together, for the
  tilted integral `Ψ_Q[v; Φ] = e^{-⟨v, Q⁻¹v⟩/2} ∫ e^{-v} Φ dν_Q`.

## Implementation notes

* **No coordinates.**  The matrix version is not used: the integral of `e^{-M/2 + ℓ}`
  (`QuadraticMap.PosDef.integral_exp_neg_half_add`) is an exponential moment of the Gaussian
  measure of `M`.  Only the determinant factor uses a basis, in its proof.
* **The Euclidean structure.**  The forms `Q(s)` of the conditioned integral live on the functions
  `S₀ → 𝔤` with the sup norm, and are bounded by the Euclidean norm.  The last two statements take
  the Euclidean structure through an equivalence `e` onto an inner product space (`WithLp.toLp 2`
  there), so that their users need not transport the forms.
* **The determinant factor.**  The Core writes it as `|det(1 + 𝓜)|^{1/2}`,
  `𝓜 = (Q₁ - α')⁻¹(iQ₂ + α')`, and bounds it by `e^{dim E₁ ‖𝓜‖}`.  Here the eigenvalues of
  `M⁻¹Q` are bounded through the values `Q(x, x)` at real `x`
  (`Matrix.norm_det_le_pow_mul_det`), with `κ = 1 + (α + η)/(q - α)`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:complex-gaussian`(ii),
  `eq:complex-gaussian-bound`, `lem:activity-term` (the proof, step E), `lem:data-mean`(iii).
-/

open MeasureTheory Complex ContinuousLinearMap Module

noncomputable section

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The real integral -/

section Real

variable {M : QuadraticForm ℝ E}

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The Gaussian integral with a linear term**:
`∫ e^{-M/2 + ℓ} dμ = e^{½⟨ℓ, M⁻¹ℓ⟩} ∫ e^{-M/2} dμ`, the exponential moments of the Gaussian measure
of `M` (`integral_exp_associated_gaussianOfForm`) for the functional `ℓ = M(·, M⁻¹ℓ)`. -/
theorem _root_.QuadraticMap.PosDef.integral_exp_neg_half_add (hM : M.PosDef)
    (ℓ : StrongDual ℝ E) : ∫ x, Real.exp (-M x / 2 + ℓ x) ∂μ =
      Real.exp (1 / 2 * M.invBilinDual ℓ ℓ) * ∫ x, Real.exp (-M x / 2) ∂μ := by
  let _ : MeasureSpace E := ⟨μ⟩
  have h := hM.nondegenerate_associated
  have hw := integral_exp_associated_gaussianOfForm hM (M.associatedInv ℓ)
  simp_rw [QuadraticMap.associated_isSymm ℝ M _ (M.associatedInv ℓ),
    QuadraticMap.associated_associatedInv h] at hw
  rw [← tilted_eq_gaussianOfForm μ, integral_exp_tilted,
    div_eq_iff (hM.integral_exp_neg_half_pos μ).ne'] at hw
  rw [QuadraticMap.invBilinDual_apply_self h, one_div_mul_eq_div]
  exact hw

/-- `e^{-M/2 + ℓ}` is integrable for a positive definite form `M` and a linear functional `ℓ`. -/
theorem _root_.QuadraticMap.PosDef.integrable_exp_neg_half_add (hM : M.PosDef)
    (ℓ : StrongDual ℝ E) : Integrable (fun x ↦ Real.exp (-M x / 2 + ℓ x)) μ := by
  refine .of_integral_ne_zero ?_
  rw [hM.integral_exp_neg_half_add μ ℓ]
  exact (mul_pos (Real.exp_pos _) (hM.integral_exp_neg_half_pos μ)).ne'

end Real

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {Q : E →L[ℝ] E →L[ℝ] ℂ}

/-! ### The bound of the integral -/

section Bound

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {K : QuadraticForm ℝ E} {Φ : E → F}
  {W : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_cexp_smul_cexp_smul_le (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (K x / 2))
    (v : E →L[ℝ] ℂ) (x : E) : ‖cexp (-Q x x / 2) • cexp (-v x) • Φ x‖ ≤
      W * Real.exp (-(Q.reForm - K) x / 2 + (-(reCLM ∘L v)) x) := by
  rw [norm_smul, norm_smul, Complex.norm_exp, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hΦ x) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm (Real.exp (-v x).re), mul_left_comm, ← Real.exp_add, ← Real.exp_add]
  congr 2
  simp [neg_div]
  ring

/-- **The integral of `lem:complex-gaussian`(ii) converges** (Core), without a basis: `e^{-v} Φ` is
integrable for `ν_Q` if `‖Φ(x)‖ ≤ W e^{K(x)/2}` and `Re Q - K` is positive definite. -/
theorem ComplexGaussianIntegrable.of_norm_le_exp_half (hK : (Q.reForm - K).PosDef)
    (hΦm : AEStronglyMeasurable Φ μ) (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (K x / 2))
    (v : E →L[ℝ] ℂ) : ComplexGaussianIntegrable μ Q (fun x ↦ cexp (-v x) • Φ x) :=
  ((hK.integrable_exp_neg_half_add μ (-(reCLM ∘L v))).const_mul W).mono'
    (.smul (Continuous.aestronglyMeasurable (by fun_prop))
      (.smul (Continuous.aestronglyMeasurable (by fun_prop)) hΦm))
    (.of_forall (norm_cexp_smul_cexp_smul_le hΦ v))

/-- **`eq:complex-gaussian-bound`** (Core, `lem:complex-gaussian`(ii)) without a basis: if
`‖Φ(x)‖ ≤ W e^{K(x)/2}` and `M = Re Q - K` is positive definite,
`‖∫ e^{-v} Φ dν_Q‖ ≤ W (|root(Q)| ∫ e^{-M/2} dμ) e^{½⟨v₁, M⁻¹v₁⟩}`, `v₁ = Re v`.  The Core's case is
`K = α‖·‖²`.  The factor in the brackets is `(|det Q| / det M)^{1/2}`
(`norm_complexGaussianRoot_mul_integral_sq`). -/
theorem norm_complexGaussianIntegral_le (hK : (Q.reForm - K).PosDef)
    (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (K x / 2)) (v : E →L[ℝ] ℂ) :
    ‖complexGaussianIntegral μ Q (fun x ↦ cexp (-v x) • Φ x)‖ ≤
      W * (‖complexGaussianRoot μ Q‖ * ∫ x, Real.exp (-(Q.reForm - K) x / 2) ∂μ) *
        Real.exp (1 / 2 * (Q.reForm - K).invBilinDual (reCLM ∘L v) (reCLM ∘L v)) := by
  rw [complexGaussianIntegral_def, norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
    ((hK.integrable_exp_neg_half_add μ (-(reCLM ∘L v))).const_mul W)
    (.of_forall (norm_cexp_smul_cexp_smul_le hΦ v))) (norm_nonneg _)).trans_eq ?_
  rw [integral_const_mul, hK.integral_exp_neg_half_add μ]
  simp only [map_neg, neg_apply, neg_neg]
  ring

end Bound

/-! ### The determinant factor -/

section Det

variable {M : QuadraticForm ℝ E}

/-- **The determinant factor in a basis**: `(|root(Q)| ∫ e^{-M/2} dμ)² = |det Q_b| / det M_b`. -/
theorem norm_complexGaussianRoot_mul_integral_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hQ : Q ∈ complexGaussianForms E) (hM : M.PosDef) (b : Basis ι ℝ E) :
    (‖complexGaussianRoot μ Q‖ * ∫ x, Real.exp (-M x / 2) ∂μ) ^ 2 =
      ‖(b.complexFormMatrix Q).det‖ /
        (LinearMap.BilinForm.toMatrix b (QuadraticMap.associated M)).det := by
  set R := LinearMap.BilinForm.toMatrix b (QuadraticMap.associated M)
  have hR : (b.complexFormMatrix M.complexForm).det = (R.det : ℂ) := by
    have : b.complexFormMatrix M.complexForm = R.map (algebraMap ℝ ℂ) := by
      ext i j
      simp [R]
    rw [this]
    exact (RingHom.map_det (algebraMap ℝ ℂ) R).symm
  have hs := b.measureReal_parallelepiped_pos μ
  have h1 := congrArg (‖·‖) (complexGaussianRoot_sq_mul μ hQ b)
  have h2 := congrArg (‖·‖) (complexGaussianRoot_sq_mul μ
    hM.complexForm_mem_complexGaussianForms b)
  have hZ := hM.integral_exp_neg_half_pos μ
  have hRpos : 0 < R.det := (hM.posDef_toMatrix_associated b).det_pos
  rw [Matrix.det_smul, hR, complexGaussianRoot_of_real μ M.complexForm_apply_self] at h2
  rw [Matrix.det_smul] at h1
  simp only [norm_mul, norm_pow, Complex.norm_real, norm_inv, Real.norm_of_nonneg hZ.le,
    Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hRpos.le] at h1 h2
  set c := (‖(2 : ℂ)‖ * ‖(Real.pi : ℝ)‖)⁻¹ ^ Fintype.card ι
  have hc : 0 < c := by
    simp only [c, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le]
    positivity
  rw [eq_div_iff hRpos.ne']
  refine mul_left_cancel₀ hc.ne' ?_
  rw [← h1, mul_left_comm, ← h2]
  generalize ∫ x, Real.exp (-M x / 2) ∂μ = Z at hZ ⊢
  field_simp

/-- **The determinant factor `|det Q|^{1/2} det(Q₁ - α')^{-1/2}`** (Core, `lem:activity-term`, the
proof, step E), for any positive definite form `M` in place of `Q₁ - α'`: if `|Q(x, x)| ≤ κ M(x)`,
then `|root(Q)| ∫ e^{-M/2} dμ ≤ κ^{dim E / 2}`. -/
theorem norm_complexGaussianRoot_mul_integral_le (hQ : Q ∈ complexGaussianForms E)
    (hM : M.PosDef) {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ x, ‖Q x x‖ ≤ κ * M x) :
    ‖complexGaussianRoot μ Q‖ * ∫ x, Real.exp (-M x / 2) ∂μ ≤ κ ^ (finrank ℝ E / 2 : ℝ) := by
  classical
  set b := finBasis ℝ E
  have hR := hM.posDef_toMatrix_associated b
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_complexGaussianRoot_mul_integral_sq μ hQ hM b, div_le_iff₀ hR.det_pos,
    ← Real.rpow_natCast, ← Real.rpow_mul hκ, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
    Real.rpow_natCast]
  refine (Matrix.norm_det_le_pow_mul_det (A := b.complexFormMatrix Q) (κ := κ)
    (Matrix.IsSymm.ext fun i j ↦ hQ.1 _ _) hR fun x ↦ ?_).trans_eq (by rw [Fintype.card_fin])
  have hx := h (b.equivFun.symm x)
  rw [QuadraticForm.apply_eq_dotProduct_toMatrix M b,
    LinearEquiv.apply_symm_apply] at hx
  exact (congrArg norm (b.qf_complexFormMatrix Q x)).trans_le hx

end Det

/-! ### The Euclidean norm of an equivalence -/

section Equiv

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : E ≃L[ℝ] V) {q α η : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem smul_innerₗ_comp_apply (α : ℝ) (x : E) :
    (α • (LinearMap.BilinMap.toQuadraticMap (innerₗ V)).comp
      (e.toLinearEquiv : E →ₗ[ℝ] V)) x = α * ‖e x‖ ^ 2 := by
  simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The bound of the exponent `𝓔(v)`** (Core, `lem:activity-term`, step E)
(`ContinuousLinearMap.half_invBilinDual_re_sub_half_re_complexInvForm_le`) **for the Euclidean norm
`‖e x‖`** of an equivalence `e` of `E` with an inner product space; the norms of the functionals
are those of `v ∘ e⁻¹`. -/
theorem half_invBilinDual_re_sub_half_re_complexInvForm_le_of_equiv
    (hQ : Q ∈ complexGaussianForms E) (hq : 0 < q) (hQq : ∀ x, q * ‖e x‖ ^ 2 ≤ (Q x x).re)
    (hα₀ : 0 ≤ α) (hαq : α ≤ q / 2) (hη₀ : 0 ≤ η)
    (hη : ∀ x y, |(Q x y).im| ≤ η * ‖e x‖ * ‖e y‖) (v : E →L[ℝ] ℂ) :
    1 / 2 * (Q.reForm - α • (LinearMap.BilinMap.toQuadraticMap (innerₗ V)).comp
        (e.toLinearEquiv : E →ₗ[ℝ] V)).invBilinDual (reCLM ∘L v) (reCLM ∘L v) -
        1 / 2 * (Q.complexInvForm v).re ≤
      (α + η / 2) / q ^ 2 * (‖reCLM ∘L v ∘L e.symm.toContinuousLinearMap‖ ^ 2 +
        ‖imCLM ∘L v ∘L e.symm.toContinuousLinearMap‖ ^ 2) +
        ‖imCLM ∘L v ∘L e.symm.toContinuousLinearMap‖ ^ 2 / (2 * q) := by
  have : FiniteDimensional ℝ V := e.toLinearEquiv.finiteDimensional
  set Q' := Q.bilinearComp e.symm.toContinuousLinearMap e.symm.toContinuousLinearMap
  have h := half_invBilinDual_re_sub_half_re_complexInvForm_le (Q := Q')
    (bilinearComp_mem_complexGaussianForms hQ e.symm.injective) hq
    (fun x ↦ by simpa [Q'] using hQq (e.symm x)) hα₀ hαq hη₀
    (fun x y ↦ by simpa [Q'] using hη (e.symm x) (e.symm y)) (v ∘L e.symm.toContinuousLinearMap)
  rw [complexInvForm_bilinearComp_equiv] at h
  have hM : Q.reForm - α • (LinearMap.BilinMap.toQuadraticMap (innerₗ V)).comp
      (e.toLinearEquiv : E →ₗ[ℝ] V) =
      (Q'.reForm - α • LinearMap.BilinMap.toQuadraticMap (innerₗ V)).comp
        (e.toLinearEquiv : E →ₗ[ℝ] V) := by
    ext x
    simp [Q']
  have hv : reCLM ∘L v = (reCLM ∘L v ∘L e.symm.toContinuousLinearMap) ∘L
      e.toContinuousLinearMap := by
    ext x
    simp
  rw [hM, hv, QuadraticMap.invBilinDual_comp_equiv]
  exact h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {Φ : E → F} {W : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem posDef_reForm_sub (hq : 0 < q) (hQq : ∀ x, q * ‖e x‖ ^ 2 ≤ (Q x x).re)
    (hαq : α ≤ q / 2) :
    (Q.reForm - α • (LinearMap.BilinMap.toQuadraticMap (innerₗ V)).comp
      (e.toLinearEquiv : E →ₗ[ℝ] V)).PosDef := fun x hx ↦ by
  have hx' : 0 < ‖e x‖ ^ 2 := by
    have := norm_pos_iff.2 ((map_ne_zero_iff e e.injective).2 hx)
    positivity
  rw [_root_.sub_apply, smul_innerₗ_comp_apply, reForm_apply]
  nlinarith [hQq x]

/-- **The integral of the conditioned term converges** (Core, `lem:activity-term`, step E):
`e^{-v} Φ` is integrable for `ν_Q` if `Re Q ≥ q‖e ·‖²` and `‖Φ(x)‖ ≤ W e^{α‖e x‖²/2}`,
`α ≤ q/2`. -/
theorem ComplexGaussianIntegrable.of_norm_le_exp_equiv (hq : 0 < q)
    (hQq : ∀ x, q * ‖e x‖ ^ 2 ≤ (Q x x).re) (hαq : α ≤ q / 2) (hΦm : AEStronglyMeasurable Φ μ)
    (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (α * ‖e x‖ ^ 2 / 2)) (v : E →L[ℝ] ℂ) :
    ComplexGaussianIntegrable μ Q (fun x ↦ cexp (-v x) • Φ x) :=
  .of_norm_le_exp_half μ (posDef_reForm_sub e hq hQq hαq) hΦm
    (fun x ↦ by rw [smul_innerₗ_comp_apply]; exact hΦ x) v

/-- **The bound of the conditioned integral** (Core, `lem:activity-term`, the proof, step E; with
`v = B(s)X`, and `v = B(s)X + iQ(s)ν₀` for `lem:data-mean`(iii)): for `Q ∈ 𝒬` with `Re Q ≥ q`,
`|Im Q| ≤ η` in the Euclidean norm `‖e x‖`, and `‖Φ(x)‖ ≤ W e^{α‖e x‖²/2}`, `0 ≤ α ≤ q/2`,

`‖e^{-⟨v, Q⁻¹v⟩/2} ∫ e^{-v} Φ dν_Q‖ ≤ W e^{dim E (α + η)/q} e^{𝓔}`,
`𝓔 = (α + η/2)/q² (‖v₁‖² + ‖v₂‖²) + ‖v₂‖²/(2q)`.

The second factor is the bound of the determinants, the Core's `e^{dim E₁ ‖𝓜‖}`,
`‖𝓜‖ ≤ 8(η + α')γ_f⁻¹`; at `q = γ_f/4` it is `e^{4 dim E₁ (α' + η)γ_f⁻¹}`. -/
theorem norm_complexGaussianTiltedIntegral_le (hQ : Q ∈ complexGaussianForms E) (hq : 0 < q)
    (hQq : ∀ x, q * ‖e x‖ ^ 2 ≤ (Q x x).re) (hα₀ : 0 ≤ α) (hαq : α ≤ q / 2) (hη₀ : 0 ≤ η)
    (hη : ∀ x y, |(Q x y).im| ≤ η * ‖e x‖ * ‖e y‖)
    (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (α * ‖e x‖ ^ 2 / 2)) (v : E →L[ℝ] ℂ) :
    ‖complexGaussianTiltedIntegral μ Q v Φ‖ ≤
      W * Real.exp (finrank ℝ E * ((α + η) / q)) *
        Real.exp ((α + η / 2) / q ^ 2 * (‖reCLM ∘L v ∘L e.symm.toContinuousLinearMap‖ ^ 2 +
          ‖imCLM ∘L v ∘L e.symm.toContinuousLinearMap‖ ^ 2) +
          ‖imCLM ∘L v ∘L e.symm.toContinuousLinearMap‖ ^ 2 / (2 * q)) := by
  set K : QuadraticForm ℝ E := α • (LinearMap.BilinMap.toQuadraticMap (innerₗ V)).comp
    (e.toLinearEquiv : E →ₗ[ℝ] V)
  have hKx : ∀ x, K x = α * ‖e x‖ ^ 2 := smul_innerₗ_comp_apply e α
  have hM : (Q.reForm - K).PosDef := posDef_reForm_sub e hq hQq hαq
  have hW : 0 ≤ W := by simpa using (norm_nonneg _).trans (hΦ 0)
  have hqα : 0 < q - α := by linarith
  -- the determinant factor
  have hκ : ∀ x, ‖Q x x‖ ≤ (1 + (α + η) / (q - α)) * (Q.reForm - K) x := fun x ↦ by
    have hre : 0 ≤ (Q x x).re := (hQq x).trans' (by positivity)
    have h1 : ‖Q x x‖ ≤ (Q x x).re + η * ‖e x‖ ^ 2 := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_nonneg hre]
      nlinarith [hη x x]
    have h2 : (α + η) * ‖e x‖ ^ 2 ≤ (α + η) / (q - α) * ((Q x x).re - α * ‖e x‖ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hqα]
      nlinarith [mul_le_mul_of_nonneg_left (hQq x) (add_nonneg hα₀ hη₀)]
    rw [_root_.sub_apply, hKx, reForm_apply]
    linarith
  have hdet : ‖complexGaussianRoot μ Q‖ * ∫ x, Real.exp (-(Q.reForm - K) x / 2) ∂μ ≤
      Real.exp (finrank ℝ E * ((α + η) / q)) := by
    refine (norm_complexGaussianRoot_mul_integral_le μ hQ hM (by positivity) hκ).trans ?_
    have h1 : 1 + (α + η) / (q - α) ≤ Real.exp ((α + η) / (q - α)) := by
      linarith [Real.add_one_le_exp ((α + η) / (q - α))]
    refine (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans ?_
    rw [← Real.exp_mul, Real.exp_le_exp, mul_comm, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [div_div, div_le_div_iff₀ (by positivity) hq]
    nlinarith [mul_nonneg (add_nonneg hα₀ hη₀) (by linarith : 0 ≤ q - 2 * α)]
  -- the exponent
  have hexp := half_invBilinDual_re_sub_half_re_complexInvForm_le_of_equiv e hQ hq hQq hα₀ hαq hη₀
    hη v
  have hint := norm_complexGaussianIntegral_le μ (Φ := Φ) (W := W) hM
    (fun x ↦ by rw [hKx]; exact hΦ x) v
  rw [complexGaussianTiltedIntegral, norm_smul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul (mul_le_mul_of_nonneg_left hdet hW) (Real.exp_le_exp.2 ?_)
    (Real.exp_pos _).le (by positivity)
  refine hexp.trans' (le_of_eq ?_)
  simp [neg_div]
  ring

end Equiv

end ProbabilityTheory
