import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianForm

/-!
# The Gaussian integral of the exponential of a quadratic form of low rank

Let `Q` be a positive definite quadratic form on a finite-dimensional real space `E`, `μ_Q` its
Gaussian probability measure `Z⁻¹ e^{-Q/2} dx` (`ProbabilityTheory.gaussianOfForm`), and `K` a
quadratic form with `K ≤ θ Q`, `0 ≤ θ < 1`, of rank at most `r`.  Then

`∫ e^{K/2} dμ_Q ≤ (1 - θ)^{-r/2}`:

the bound depends on the rank of `K` and not on the dimension of `E`.  The Balaban Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) uses it in the step E of the proof of
`lem:activity-term`, for the standard Gaussian measure of all the fields and a form which reads a
field through its source on a few cubes; the statements for the standard Gaussian measure are in
`CoreLean/WilsonLoop/Core/StdGaussianExp.lean`.

## Main statements

* `ProbabilityTheory.integral_exp_neg_half_sub_le`:
  `∫ e^{-(Q - K)/2} dμ ≤ (1-θ)^{-r/2} ∫ e^{-Q/2} dμ` for every additive Haar measure `μ`;
  `integrable_exp_neg_half_sub`: the integral converges.
* `ProbabilityTheory.integral_exp_half_gaussianOfForm_le`: **`∫ e^{K/2} dμ_Q ≤ (1-θ)^{-r/2}`**;
  `integral_exp_half_comp_gaussianOfForm_le`: the same for `K = K' ∘ L`, `L : E → F` linear, with
  `r = dim F`; `integrable_exp_half_gaussianOfForm`: the integrals converge.
* `QuadraticMap.finrank_le_finrank_add_finrank_radical_comp`: the rank of `K' ∘ L` is at most
  `dim F`.
* `LinearMap.exists_det_eq_pow_finrank_of_isCompl`: the map which is the identity on `N` and the
  multiplication by `c` on a complement `W` has the determinant `c^{dim W}`.
* `QuadraticMap.PosDef.sub_of_le_mul`: `Q - K` is positive definite if `K ≤ θ Q`, `θ < 1`.
* `Real.one_sub_rpow_neg_le_exp`: `(1 - θ)^{-s} ≤ e^{2θs}` for `0 ≤ θ ≤ 1/2`, `s ≥ 0`.

## Implementation notes

* **The rank.**  The rank of `K` is the codimension of its radical (`QuadraticMap.radical`), so
  that "rank at most `r`" is `dim E ≤ r + dim (rad K)`.
* **No sign, no diagonalisation.**  `K` need not be positive semidefinite, as in the Core: its
  negative part only helps.  The Core diagonalises `K` and computes `det(I - 2𝒦)^{-1/2}`.  Here
  `E` is the sum of `N = rad K` and of its orthogonal complement `W` for `Q`, and with `S` the
  identity on `N` and `√(1-θ)` on `W`, `Q(Sx) ≤ Q(x) - K(x)`; the change of variables `S` gives the
  bound, with `det S = (1-θ)^{dim W/2}`.
  (`LinearMap.IsPositive.integral_exp_neg_inner_div_two` is the exact integral, with the
  determinant, for an operator on an inner product space.)

## References

* Core, `lem:activity-term` (the proof, step E).
-/

open MeasureTheory Module

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **The determinant of a dilation of a complement**: if `M = N ⊕ W`, the linear map which is the
identity on `N` and the multiplication by `c` on `W` has the determinant `c^{rank W}`. -/
theorem exists_det_eq_pow_finrank_of_isCompl {N W : Submodule R M} [Module.Free R N]
    [Module.Finite R N] [Module.Free R W] [Module.Finite R W] (h : IsCompl N W) (c : R) :
    ∃ S : M →ₗ[R] M, (∀ x ∈ N, ∀ y ∈ W, S (x + y) = x + c • y) ∧
      LinearMap.det S = c ^ finrank R W := by
  set e := Submodule.prodEquivOfIsCompl N W h
  refine ⟨(e : N × W →ₗ[R] M) ∘ₗ LinearMap.prodMap LinearMap.id (c • LinearMap.id) ∘ₗ
    (e.symm : M →ₗ[R] N × W), fun x hx y hy ↦ ?_, ?_⟩
  · have : e.symm (x + y) = (⟨x, hx⟩, ⟨y, hy⟩) := by
      rw [LinearEquiv.symm_apply_eq]
      simp [e]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      this]
    simp [e]
  · rw [LinearMap.det_conj, LinearMap.det_prodMap]
    simp

end LinearMap

namespace QuadraticMap

/-- **The rank of a pulled back quadratic map** `Q ∘ L`, `L : E → F` linear, is at most `dim F`:
its radical contains the kernel of `L`. -/
theorem finrank_le_finrank_add_finrank_radical_comp {K E F P : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    [AddCommGroup P] [Module K P] (Q : QuadraticMap K F P) (L : E →ₗ[K] F) :
    finrank K E ≤ finrank K F + finrank K (Q.comp L).radical := by
  have h : LinearMap.ker L ≤ (Q.comp L).radical := fun x hx ↦ by
    simp [mem_radical_iff', LinearMap.mem_ker.1 hx]
  rw [← L.finrank_range_add_finrank_ker]
  exact add_le_add (Submodule.finrank_le _) (Submodule.finrank_mono h)

/-- If `K ≤ θ Q` with `θ < 1` and `Q` positive definite, then `Q - K ≥ (1 - θ) Q` is positive
definite. -/
theorem PosDef.sub_of_le_mul {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommGroup M] [Module R M] {Q K : QuadraticForm R M} (hQ : Q.PosDef) {θ : R} (hθ : θ < 1)
    (hK : ∀ x, K x ≤ θ * Q x) : (Q - K).PosDef := fun x hx ↦ by
  rw [sub_apply]
  nlinarith [hK x, hQ x hx]

end QuadraticMap

/-- `(1 - θ)^{-s} ≤ e^{2θs}` for `0 ≤ θ ≤ 1/2` and `s ≥ 0`, from `-log(1 - θ) ≤ 2θ` (Core, the
proof of `lem:activity-term`, step E). -/
theorem Real.one_sub_rpow_neg_le_exp {θ s : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hs : 0 ≤ s) :
    (1 - θ) ^ (-s) ≤ Real.exp (2 * θ * s) := by
  have h1 : 0 < 1 - θ := by linarith
  have h2 : (1 - θ)⁻¹ ≤ 1 + 2 * θ := by
    rw [inv_le_iff_one_le_mul₀ h1]
    nlinarith
  rw [Real.rpow_def_of_pos h1, Real.exp_le_exp]
  nlinarith [Real.one_sub_inv_le_log_of_pos h1]

noncomputable section

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q K : QuadraticForm ℝ E} {θ : ℝ} {r : ℕ}

/-- **The change of variables of a form of low rank**: if `K ≤ θ Q`, `θ < 1`, there is a linear map
`S` with `Q ∘ S ≤ Q - K` and `det S = (1 - θ)^{r/2}`, `r` the rank of `K`: the identity on the
radical of `K` and `√(1 - θ)` on its orthogonal complement for `Q`. -/
theorem _root_.QuadraticMap.PosDef.exists_apply_le_sub_and_det_eq (hQ : Q.PosDef) (hθ : θ < 1)
    (hK : ∀ x, K x ≤ θ * Q x) :
    ∃ S : E →ₗ[ℝ] E, (∀ x, Q (S x) ≤ Q x - K x) ∧
      LinearMap.det S = √(1 - θ) ^ (finrank ℝ E - finrank ℝ K.radical) := by
  set B : LinearMap.BilinForm ℝ E := QuadraticMap.associated Q
  have hB : B.IsRefl := fun x y h ↦ (QuadraticMap.associated_isSymm ℝ Q y x).trans h
  set N := K.radical
  have hN : (B.restrict N).Nondegenerate := by
    have h := (hQ.comp_of_injective N.injective_subtype).nondegenerate_associated
    rwa [QuadraticMap.associated_comp] at h
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hB hN
  obtain ⟨S, hS, hdet⟩ := LinearMap.exists_det_eq_pow_finrank_of_isCompl hc (√(1 - θ))
  refine ⟨S, fun x ↦ ?_, ?_⟩
  · obtain ⟨n, hn, w, hw, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := x))
    have hnw : B n w = 0 := hw n hn
    have hwn : B w n = 0 := hB _ _ hnw
    have e : ∀ a : ℝ, Q (n + a • w) = Q n + a ^ 2 * Q w := fun a ↦ by
      simp only [← QuadraticMap.associated_eq_self_apply ℝ Q, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      change B n n + a * B w n + a * (B n w + a * B w w) = B n n + a ^ 2 * B w w
      rw [hnw, hwn]
      ring
    have h1 := e 1
    rw [one_smul] at h1
    rw [hS n hn w hw, e, h1, (QuadraticMap.mem_radical_iff'.1 hn).2 w,
      Real.sq_sqrt (by linarith)]
    linarith [hK w]
  · rw [hdet, ← Submodule.finrank_add_eq_of_isCompl hc, Nat.add_sub_cancel_left]

section Haar

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- `e^{-(Q - K)/2}` is integrable for `Q` positive definite and `K ≤ θ Q`, `θ < 1`. -/
theorem integrable_exp_neg_half_sub (hQ : Q.PosDef) (hθ : θ < 1) (hK : ∀ x, K x ≤ θ * Q x) :
    Integrable (fun x ↦ Real.exp (-(Q x - K x) / 2)) μ :=
  integrable_exp_neg_half_of_posDef (hQ.sub_of_le_mul hθ hK) μ

/-- **A perturbation of low rank of a Gaussian integral**: for `Q` positive definite and `K ≤ θ Q`,
`0 ≤ θ < 1`, of rank at most `r`, `∫ e^{-(Q - K)/2} dμ ≤ (1 - θ)^{-r/2} ∫ e^{-Q/2} dμ` for every
additive Haar measure `μ`. -/
theorem integral_exp_neg_half_sub_le (hQ : Q.PosDef) (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (hK : ∀ x, K x ≤ θ * Q x) (hr : finrank ℝ E ≤ r + finrank ℝ K.radical) :
    ∫ x, Real.exp (-(Q x - K x) / 2) ∂μ ≤
      (1 - θ) ^ (-(r / 2 : ℝ)) * ∫ x, Real.exp (-Q x / 2) ∂μ := by
  obtain ⟨S, hS, hdet⟩ := hQ.exists_apply_le_sub_and_det_eq hθ hK
  have h1 : 0 < 1 - θ := sub_pos.2 hθ
  set d := finrank ℝ E - finrank ℝ K.radical
  have hdet0 : 0 < LinearMap.det S := hdet ▸ pow_pos (Real.sqrt_pos.2 h1) d
  have hSm : AEMeasurable S μ := S.continuous_of_finiteDimensional.aemeasurable
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet0.ne'
  have hint : Integrable (fun x ↦ Real.exp (-Q x / 2)) (μ.map S) :=
    hmap ▸ (integrable_exp_neg_half_of_posDef hQ μ).smul_measure ENNReal.ofReal_ne_top
  refine (integral_mono (integrable_exp_neg_half_sub μ hQ hθ hK) (hint.comp_aemeasurable hSm)
    fun x ↦ Real.exp_le_exp.2 (by linarith [hS x] : _ ≤ -Q (S x) / 2)).trans ?_
  change ∫ x, Real.exp (-Q (S x) / 2) ∂μ ≤ _
  rw [← integral_map (f := fun y ↦ Real.exp (-Q y / 2)) hSm hint.aestronglyMeasurable, hmap,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x ↦ (Real.exp_pos _).le)
  rw [abs_of_pos (inv_pos.2 hdet0), hdet, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast h1.le,
    ← Real.rpow_neg h1.le]
  refine Real.rpow_le_rpow_of_exponent_ge h1 (by linarith) ?_
  have : (d : ℝ) ≤ r := by exact_mod_cast (by omega : d ≤ r)
  linarith

end Haar

section GaussianOfForm

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- `e^{K/2}` is integrable for the Gaussian measure of a positive definite form `Q` if `K ≤ θ Q`,
`θ < 1`. -/
theorem integrable_exp_half_gaussianOfForm (hQ : Q.PosDef) (hθ : θ < 1)
    (hK : ∀ x, K x ≤ θ * Q x) : Integrable (fun x ↦ Real.exp (K x / 2)) (gaussianOfForm Q) := by
  rw [gaussianOfForm_def, integrable_tilted_iff (integrable_exp_neg_half_of_posDef hQ volume)]
  refine (integrable_exp_neg_half_sub volume hQ hθ hK).congr (.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, ← Real.exp_add]
  ring_nf

/-- **The Gaussian integral of the exponential of a form of low rank** (Core, `lem:activity-term`,
step E): for `Q` positive definite and `K ≤ θ Q`, `0 ≤ θ < 1`, of rank at most `r`,
`∫ e^{K/2} dμ_Q ≤ (1 - θ)^{-r/2}`.  The Core's case is `Q = ‖·‖²` and `K = 2⟨·, 𝒦·⟩`, `𝒦` positive
semidefinite (`integral_exp_inner_stdGaussian_le`); here `K` may be indefinite. -/
theorem integral_exp_half_gaussianOfForm_le (hQ : Q.PosDef) (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (hK : ∀ x, K x ≤ θ * Q x) (hr : finrank ℝ E ≤ r + finrank ℝ K.radical) :
    ∫ x, Real.exp (K x / 2) ∂gaussianOfForm Q ≤ (1 - θ) ^ (-(r / 2 : ℝ)) := by
  have e : ∀ x, (Real.exp (-Q x / 2) / ∫ y, Real.exp (-Q y / 2)) • Real.exp (K x / 2) =
      Real.exp (-(Q x - K x) / 2) / ∫ y, Real.exp (-Q y / 2) := fun x ↦ by
    rw [smul_eq_mul, div_mul_eq_mul_div, ← Real.exp_add]
    ring_nf
  simp_rw [integral_gaussianOfForm, e]
  rw [integral_div, div_le_iff₀ (hQ.integral_exp_neg_half_pos volume)]
  exact integral_exp_neg_half_sub_le volume hQ hθ₀ hθ hK hr

/-- **The Gaussian integral of the exponential of a form which reads the field through a linear map
to a space of small dimension**: `∫ e^{K(Lx)/2} dμ_Q(x) ≤ (1 - θ)^{-dim F/2}` for `L : E → F` and a
quadratic form `K` on `F` with `K ∘ L ≤ θ Q`, `0 ≤ θ < 1`. -/
theorem integral_exp_half_comp_gaussianOfForm_le {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (hQ : Q.PosDef) (hθ₀ : 0 ≤ θ) (hθ : θ < 1) {K : QuadraticForm ℝ F}
    {L : E →ₗ[ℝ] F} (hK : ∀ x, K (L x) ≤ θ * Q x) :
    ∫ x, Real.exp (K (L x) / 2) ∂gaussianOfForm Q ≤ (1 - θ) ^ (-(finrank ℝ F / 2 : ℝ)) :=
  integral_exp_half_gaussianOfForm_le (K := K.comp L) hQ hθ₀ hθ hK
    (K.finrank_le_finrank_add_finrank_radical_comp L)

end GaussianOfForm

end ProbabilityTheory
