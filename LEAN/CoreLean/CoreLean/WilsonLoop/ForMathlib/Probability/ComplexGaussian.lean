import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianForm

/-!
# Gaussian integrals with a complex form

On a finite-dimensional real vector space `E` with a Lebesgue (additive Haar) measure, a
complex-valued symmetric bilinear form `Q` whose real part is positive definite defines the
normalised Gaussian integral

`∫ f dν_Q = det(Q/2π)^{1/2} ∫ e^{-Q(A, A)/2} f(A) dA`,  `det(Q/2π)^{1/2} = (∫ e^{-Q(A, A)/2} dA)⁻¹`,

the complex Gaussian "measure" `ν_Q` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:complex-gaussian`).  For a real positive definite `Q` it is the Gaussian probability measure
`ProbabilityTheory.gaussianOfForm` of the covariance `Q⁻¹`.

## Main definitions

* `ContinuousLinearMap.IsSymmForm Q`, `ContinuousLinearMap.IsRePosDef Q`: a form
  `Q : E →L[ℝ] E →L[ℝ] ℂ` is symmetric; its real part is positive definite.
* `ProbabilityTheory.complexGaussianForms E`: the set `𝒬` of the symmetric forms whose real part
  is positive definite.
* `ContinuousLinearMap.complexDualMap Q`: the map `w ↦ Q^c(·, w)` from `E^c = E × E` (the pair
  `(w₁, w₂)` standing for `w₁ + i w₂`) to the complex functionals `E →L[ℝ] ℂ`.
* `ContinuousLinearMap.complexInvForm Q v`: the inverse form `⟨v, Q⁻¹ v⟩ = v^c(w)` with
  `Q^c(·, w) = v`, `v^c` the complex-linear extension of `v`.
* `ProbabilityTheory.complexGaussianRoot μ Q`: the root `det(Q/2π)^{1/2}`, defined as the inverse
  of `∫ e^{-Q(A, A)/2} dμ(A)`.
* `ProbabilityTheory.complexGaussianIntegral μ Q f`: the integral `∫ f dν_Q`.

## Main statements

* `ContinuousLinearMap.injective_complexDualMap`, `isInvertible_complexDualMap`: **every
  `Q ∈ 𝒬` is invertible** (`lem:complex-gaussian`(i), the first step of its proof).
* `ContinuousLinearMap.complexInvForm_eq`: `⟨v, Q⁻¹ v⟩ = v^c(w)` for any `w` with
  `Q^c(·, w) = v`.
* `ProbabilityTheory.convex_complexGaussianForms`: `𝒬` is convex.
* `ProbabilityTheory.complexGaussianIntegral_addHaar_eq`: **`ν_Q` does not depend on the additive
  Haar measure `μ`**; `complexGaussianRoot_smul_measure`: the root scales inversely to `μ`.
* `ProbabilityTheory.complexGaussianIntegral_eq_integral_gaussianOfForm`: **at a real form `Q`,
  `ν_Q` is the Gaussian measure `gaussianOfForm`**; `complexGaussianRoot_of_real`: the root is then
  the real number `(∫ e^{-Q(A, A)/2} dμ(A))⁻¹`.

## Implementation notes

* **The complexification.**  `E^c` is not formed.  A `ℂ`-linear map `Q` of `E^c` which is
  symmetric for the bilinear extension of the inner product is determined by the `ℂ`-valued
  `ℝ`-bilinear form `(A, A') ↦ ⟨A, Q A'⟩` on `E`, and a vector `v ∈ E^c` by the `ℂ`-valued
  `ℝ`-linear functional `A ↦ ⟨A, v⟩`; these are the objects used here.  They need no inner product
  and no model of `E^c`, so that the forms with parameters of the Core
  (`def:fluctuation-activities`(iii)) on the functions of a set of bonds with values in `𝔤`, whose
  Euclidean structure is a separate pairing, are forms in this sense.  The spaces
  `E →L[ℝ] E →L[ℝ] ℂ` and `E →L[ℝ] ℂ` are complex normed spaces, so that holomorphy in `(Q, v)`
  (`lem:complex-gaussian`(iii)) makes sense.  Where an element `w = w₁ + i w₂` of `E^c` is needed,
  it is the pair `(w₁, w₂) : E × E`.
* **The measure.**  The Lebesgue measure `dA` is an explicit argument `μ`, so that `ν_Q` is
  defined on spaces without a `MeasureSpace` instance, such as the subspaces of an orthogonal
  decomposition (`lem:gaussian-conditioning`).  For an additive Haar measure `ν_Q` does not depend
  on `μ` (`complexGaussianIntegral_addHaar_eq`).
* **The root.**  The Core defines `det(Q/2π)^{1/2}` as the continuous root on `𝒬` which is positive
  at the real `Q`, and shows that `ν_Q(E) = 1`; here, as upstream (`CoreLean.ComplexGauss.root`),
  the root is defined as `(∫ e^{-Q(A, A)/2} dμ(A))⁻¹`, so that `ν_Q` does not depend on the
  normalisation of `μ`.  That it is `det(Q/2π)^{1/2}` for the Lebesgue measure of a Euclidean
  structure, holomorphic and positive at the real `Q`, is proved in
  `CoreLean/WilsonLoop/Core/ComplexGaussian.lean`.
* **Junk values.**  `Q.complexInvForm v` is `0` when `Q.complexDualMap` is not invertible, and
  `complexGaussianRoot μ Q` is `0` when `e^{-Q(A, A)/2}` is not integrable.

## References

* Core, `lem:complex-gaussian`, `def:fluctuation-activities`.
-/

open MeasureTheory Complex

noncomputable section

/-! ### The forms and their inverses -/

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A form `Q : E →L[ℝ] E →L[ℝ] F` is **symmetric**: `Q(x, y) = Q(y, x)`. -/
def IsSymmForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Q : E →L[ℝ] E →L[ℝ] F) :
    Prop :=
  ∀ x y, Q x y = Q y x

/-- A complex form `Q : E →L[ℝ] E →L[ℝ] ℂ` has **positive definite real part**:
`0 < Re Q(x, x)` for `x ≠ 0`. -/
def IsRePosDef (Q : E →L[ℝ] E →L[ℝ] ℂ) : Prop :=
  ∀ x ≠ 0, 0 < (Q x x).re

/-- A form with positive definite real part has `0 ≤ Re Q(x, x)` for all `x`. -/
theorem IsRePosDef.re_nonneg {Q : E →L[ℝ] E →L[ℝ] ℂ} (hQ : Q.IsRePosDef) (x : E) :
    0 ≤ (Q x x).re := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (hQ x hx).le

/-- The symmetric forms are convex (a subspace). -/
theorem convex_setOf_isSymmForm :
    Convex ℝ {Q : E →L[ℝ] E →L[ℝ] ℂ | Q.IsSymmForm} :=
  fun Q hQ Q' hQ' _ _ _ _ _ ↦ fun x y ↦ by simp [hQ x y, hQ' x y]

/-- The forms with positive definite real part are convex. -/
theorem convex_setOf_isRePosDef : Convex ℝ {Q : E →L[ℝ] E →L[ℝ] ℂ | Q.IsRePosDef} := by
  intro Q hQ Q' hQ' a b ha hb hab x hx
  have h := hQ x hx
  have h' := hQ' x hx
  simp only [add_apply, smul_apply, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
  rcases ha.lt_or_eq with ha | rfl
  · positivity
  · rw [zero_add] at hab
    subst hab
    simpa using h'

/-- **The map `w ↦ Q^c(·, w)`** from `E^c = E × E`, `(w₁, w₂)` standing for `w₁ + i w₂`, to the
complex functionals on `E`: `x ↦ Q(x, w₁) + i Q(x, w₂)`. -/
def complexDualMap (Q : E →L[ℝ] E →L[ℝ] ℂ) : E × E →L[ℝ] E →L[ℝ] ℂ :=
  Q.flip ∘L fst ℝ E E + I • Q.flip ∘L snd ℝ E E

/-- The values of `complexDualMap`. -/
@[simp]
theorem complexDualMap_apply (Q : E →L[ℝ] E →L[ℝ] ℂ) (w : E × E) (x : E) :
    Q.complexDualMap w x = Q x w.1 + I * Q x w.2 := by
  simp [complexDualMap]

/-- **A symmetric form with positive definite real part is injective** on `E^c`
(`lem:complex-gaussian`(i)): if `Q^c(·, w) = 0` for `w = w₁ + i w₂`, then
`Q(w₁, w₁) + Q(w₂, w₂) = Q^c(w̄, w) = 0`, whose real part is positive unless `w = 0`. -/
theorem injective_complexDualMap {Q : E →L[ℝ] E →L[ℝ] ℂ} (hs : Q.IsSymmForm)
    (hp : Q.IsRePosDef) : Function.Injective Q.complexDualMap := by
  rw [← coe_coe, injective_iff_map_eq_zero]
  rintro ⟨w₁, w₂⟩ hw
  have h₁ := congrArg (fun f : E →L[ℝ] ℂ ↦ f w₁) hw
  have h₂ := congrArg (fun f : E →L[ℝ] ℂ ↦ f w₂) hw
  simp only [coe_coe, complexDualMap_apply, zero_apply] at h₁ h₂
  have hsum : Q w₁ w₁ + Q w₂ w₂ = 0 := by
    linear_combination h₁ - I * h₂ - I * hs w₁ w₂ + I_sq * Q w₂ w₂
  have hre := congrArg Complex.re hsum
  rw [Complex.add_re, Complex.zero_re] at hre
  have e₁ : w₁ = 0 := by
    by_contra h
    linarith [hp w₁ h, hp.re_nonneg w₂]
  have e₂ : w₂ = 0 := by
    by_contra h
    linarith [hp w₂ h, hp.re_nonneg w₁]
  simp [e₁, e₂]

/-- **A symmetric form with positive definite real part is invertible**, as a map
`E^c → (E^c)^*` (`lem:complex-gaussian`(i)): it is injective, between spaces of the same real
dimension `2 dim E`. -/
theorem isInvertible_complexDualMap [FiniteDimensional ℝ E] {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hs : Q.IsSymmForm) (hp : Q.IsRePosDef) : Q.complexDualMap.IsInvertible := by
  have hdim : Module.finrank ℝ (E × E) = Module.finrank ℝ (E →L[ℝ] ℂ) := by
    rw [Module.finrank_prod, ← LinearMap.toContinuousLinearMap.finrank_eq,
      Module.finrank_linearMap ℝ ℝ E ℂ, Complex.finrank_real_complex]
    ring
  have hbij : Function.Bijective (Q.complexDualMap : E × E →ₗ[ℝ] E →L[ℝ] ℂ) :=
    ⟨injective_complexDualMap hs hp,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1
        (injective_complexDualMap hs hp)⟩
  exact ⟨(LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, rfl⟩

/-- **The inverse form** `⟨v, Q⁻¹ v⟩` of the Core (`eq:complex-gaussian`), for a complex functional
`v = ⟨·, v⟩` on `E`: `v^c(w) = v(w₁) + i v(w₂)` for the `w = w₁ + i w₂` with `Q^c(·, w) = v`
(`complexInvForm_eq`).  It is `0` when `Q` is not invertible. -/
def complexInvForm (Q : E →L[ℝ] E →L[ℝ] ℂ) (v : E →L[ℝ] ℂ) : ℂ :=
  v (Q.complexDualMap.inverse v).1 + I * v (Q.complexDualMap.inverse v).2

/-- `⟨v, Q⁻¹ v⟩ = v^c(w)` for any `w = w₁ + i w₂` with `Q^c(·, w) = v`. -/
theorem complexInvForm_eq [FiniteDimensional ℝ E] {Q : E →L[ℝ] E →L[ℝ] ℂ} (hs : Q.IsSymmForm)
    (hp : Q.IsRePosDef) {v : E →L[ℝ] ℂ} {w : E × E} (hw : Q.complexDualMap w = v) :
    Q.complexInvForm v = v w.1 + I * v w.2 := by
  rw [complexInvForm, ((isInvertible_complexDualMap hs hp).inverse_apply_eq).2 hw.symm]

/-- `⟨Q^c w, Q⁻¹ Q^c w⟩ = Q^c(w, w) = Q(w₁, w₁) - Q(w₂, w₂) + 2i Q(w₁, w₂)`. -/
theorem complexInvForm_complexDualMap [FiniteDimensional ℝ E] {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hs : Q.IsSymmForm) (hp : Q.IsRePosDef) (w : E × E) :
    Q.complexInvForm (Q.complexDualMap w) = Q w.1 w.1 - Q w.2 w.2 + 2 * I * Q w.1 w.2 := by
  rw [complexInvForm_eq hs hp rfl, complexDualMap_apply, complexDualMap_apply, hs w.2 w.1]
  linear_combination (Q w.2 w.2) * I_sq

/-- The inverse form vanishes at `v = 0`. -/
@[simp]
theorem complexInvForm_zero (Q : E →L[ℝ] E →L[ℝ] ℂ) : Q.complexInvForm 0 = 0 := by
  simp [complexInvForm]

end ContinuousLinearMap

namespace ProbabilityTheory

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Forms

variable (E) in
/-- **The set `𝒬` of the Core** (`lem:complex-gaussian`): the symmetric complex forms
`Q : E →L[ℝ] E →L[ℝ] ℂ`, `Q(A, A') = ⟨A, Q A'⟩`, whose real part is positive definite. -/
def complexGaussianForms : Set (E →L[ℝ] E →L[ℝ] ℂ) :=
  {Q | Q.IsSymmForm} ∩ {Q | Q.IsRePosDef}

/-- Membership in `𝒬`. -/
theorem mem_complexGaussianForms {Q : E →L[ℝ] E →L[ℝ] ℂ} :
    Q ∈ complexGaussianForms E ↔ Q.IsSymmForm ∧ Q.IsRePosDef :=
  Iff.rfl

/-- **`𝒬` is convex** (`lem:complex-gaussian`(i)). -/
theorem convex_complexGaussianForms : Convex ℝ (complexGaussianForms E) :=
  convex_setOf_isSymmForm.inter convex_setOf_isRePosDef

/-- The integrand `e^{-Q(A, A)/2}` at a form with real values `Q(A, A) = M(A)`. -/
theorem cexp_neg_apply_self_div_two_of_real {Q : E →L[ℝ] E →L[ℝ] ℂ} {M : QuadraticForm ℝ E}
    (hQM : ∀ x, Q x x = M x) (x : E) : cexp (-Q x x / 2) = (Real.exp (-M x / 2) : ℂ) := by
  rw [hQM, Complex.ofReal_exp]
  push_cast
  rfl

end Forms

/-! ### The root and the integral -/

section Integral

variable [MeasurableSpace E] (μ : Measure E) {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- **The root `det(Q/2π)^{1/2}`** of the Core (`lem:complex-gaussian`), defined as
`(∫ e^{-Q(A, A)/2} dμ(A))⁻¹` for a measure `μ` on `E`; for the Lebesgue measure of a Euclidean
structure it is the continuous root of `det(Q/2π)` on `𝒬` which is positive at the real `Q`
(`CoreLean/WilsonLoop/Core/ComplexGaussian.lean`). -/
def complexGaussianRoot (Q : E →L[ℝ] E →L[ℝ] ℂ) : ℂ :=
  (∫ x, cexp (-Q x x / 2) ∂μ)⁻¹

/-- **The integral against the complex Gaussian measure** `ν_Q` of the Core
(`lem:complex-gaussian`): `∫ f dν_Q = det(Q/2π)^{1/2} ∫ e^{-Q(A, A)/2} f(A) dμ(A)`, the same for
every additive Haar measure `μ` (`complexGaussianIntegral_addHaar_eq`). -/
def complexGaussianIntegral (Q : E →L[ℝ] E →L[ℝ] ℂ) (f : E → F) : F :=
  complexGaussianRoot μ Q • ∫ x, cexp (-Q x x / 2) • f x ∂μ

/-- The definition of `complexGaussianIntegral`, as an equation. -/
theorem complexGaussianIntegral_def (Q : E →L[ℝ] E →L[ℝ] ℂ) (f : E → F) :
    complexGaussianIntegral μ Q f = complexGaussianRoot μ Q • ∫ x, cexp (-Q x x / 2) • f x ∂μ :=
  rfl

/-- `ν_Q` is linear: `∫ c • f dν_Q = c • ∫ f dν_Q`. -/
theorem complexGaussianIntegral_smul (Q : E →L[ℝ] E →L[ℝ] ℂ) (c : ℂ) (f : E → F) :
    complexGaussianIntegral μ Q (fun x ↦ c • f x) = c • complexGaussianIntegral μ Q f := by
  simp_rw [complexGaussianIntegral, smul_comm _ c, integral_smul, smul_comm c]

/-- **The root scales inversely to the measure**: `root_{cμ}(Q) = c⁻¹ root_μ(Q)`. -/
theorem complexGaussianRoot_smul_measure (c : ENNReal) (Q : E →L[ℝ] E →L[ℝ] ℂ) :
    complexGaussianRoot (c • μ) Q = (c.toReal : ℂ)⁻¹ * complexGaussianRoot μ Q := by
  rw [complexGaussianRoot, complexGaussianRoot, integral_smul_measure, Complex.real_smul, mul_inv]

/-- **`ν_Q` does not change when the measure is multiplied by a positive finite constant.** -/
theorem complexGaussianIntegral_smul_measure {c : ENNReal} (hc : c ≠ 0) (hc' : c ≠ ⊤)
    (Q : E →L[ℝ] E →L[ℝ] ℂ) (f : E → F) :
    complexGaussianIntegral (c • μ) Q f = complexGaussianIntegral μ Q f := by
  have h : (c.toReal : ℂ) ≠ 0 := by exact_mod_cast (ENNReal.toReal_pos hc hc').ne'
  rw [complexGaussianIntegral, complexGaussianRoot_smul_measure, integral_smul_measure,
    ← Complex.coe_smul, smul_smul, mul_comm, ← mul_assoc, mul_inv_cancel₀ h, one_mul,
    complexGaussianIntegral]

/-- **`ν_Q` does not depend on the additive Haar measure**: any two are proportional. -/
theorem complexGaussianIntegral_addHaar_eq [BorelSpace E] [FiniteDimensional ℝ E]
    (ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] (Q : E →L[ℝ] E →L[ℝ] ℂ)
    (f : E → F) : complexGaussianIntegral μ Q f = complexGaussianIntegral ν Q f := by
  have hc := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν).ne'
  rw [Measure.isAddLeftInvariant_eq_smul μ ν, ENNReal.smul_def,
    complexGaussianIntegral_smul_measure _ (by simpa using hc) ENNReal.coe_ne_top]

/-- **The root at a real form** `Q(A, A) = M(A)` is the real number `(∫ e^{-M/2} dμ)⁻¹`. -/
theorem complexGaussianRoot_of_real {Q : E →L[ℝ] E →L[ℝ] ℂ} {M : QuadraticForm ℝ E}
    (hQM : ∀ x, Q x x = M x) :
    complexGaussianRoot μ Q = ((∫ x, Real.exp (-M x / 2) ∂μ)⁻¹ : ℝ) := by
  simp_rw [complexGaussianRoot, cexp_neg_apply_self_div_two_of_real hQM, integral_complex_ofReal,
    Complex.ofReal_inv]

/-- **At a real form `ν_Q` is the measure `μ` tilted by `-Q/2`**: if `Q(A, A) = M(A)` for a real
quadratic form `M`, then `∫ f dν_Q = ∫ f d(μ.tilted (-M/2))`.  No hypothesis on `M`: both sides
vanish when `e^{-M/2}` is not integrable. -/
theorem complexGaussianIntegral_eq_integral_tilted {Q : E →L[ℝ] E →L[ℝ] ℂ}
    {M : QuadraticForm ℝ E} (hQM : ∀ x, Q x x = M x) (f : E → F) :
    complexGaussianIntegral μ Q f = ∫ x, f x ∂μ.tilted fun x ↦ -M x / 2 := by
  simp_rw [complexGaussianIntegral, complexGaussianRoot_of_real μ hQM, integral_tilted,
    cexp_neg_apply_self_div_two_of_real hQM, Complex.coe_smul, div_eq_inv_mul, mul_smul,
    integral_smul]

end Integral

section GaussianOfForm

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [(volume : Measure E).IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **At a real form `ν_Q` is the Gaussian measure** (`lem:complex-gaussian`, "`ν_Q` is the
Gaussian probability measure of the covariance `Q⁻¹` for real `Q`"): if `Q(A, A) = M(A)` for a
real quadratic form `M`, then `∫ f dν_Q = ∫ f dμ_M`, `μ_M = gaussianOfForm M`, for every additive
Haar measure `μ`.  No hypothesis on `M`: both sides vanish when `e^{-M/2}` is not integrable. -/
theorem complexGaussianIntegral_eq_integral_gaussianOfForm (μ : Measure E)
    [μ.IsAddHaarMeasure] {Q : E →L[ℝ] E →L[ℝ] ℂ} {M : QuadraticForm ℝ E}
    (hQM : ∀ x, Q x x = M x) (f : E → F) :
    complexGaussianIntegral μ Q f = ∫ x, f x ∂gaussianOfForm M := by
  rw [complexGaussianIntegral_eq_integral_tilted μ hQM, tilted_eq_gaussianOfForm]

end GaussianOfForm

end ProbabilityTheory
