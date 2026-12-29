module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Interpolation.PairedReadings
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Complex.ExpMulProd
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# The interpolation distance of an integral

An integral `∫ e^S ∏ f_i dμ` of readings against a measure which is common to the two runs has an
interpolation distance which is linear in those of the exponent `S` and of the insertions `f_i`:
`D_θ(∫ e^S ∏ f_i dμ) ≤ 2 e L₀ m (D_θ(S) + ∑ D_θ(f_i) / m_i)`, where `L₀` bounds `∫ e^{Re S} dμ` at
every test, `‖f_i‖ ≤ m_i` and `m = ∏ m_i`.  This is `eq:integral-distance` of the Supplement, whose
constant `2 e²` is larger.

## Main statements

* `norm_integral_exp_mul_prod_sub_le`: the difference of two such integrals, near two reference
  exponents.
* `pairedDist_integral_le`: `eq:integral-distance`.

## Implementation notes

The tests of the integrand are the pairs `(p, x)` of a test `p` of the integral and a point `x` of
the integration space.  The density `p₀` of the source is part of `μ`.  At a real paired reading
`(p, p')` the substitution of the source is a map `τ` which preserves `μ`; it may depend on
`(p, p')`.  In Mathlib the file would stand next to `Mathlib/MeasureTheory/Integral/Bochner/`.

## References

Supplement, `eq:integral-distance`, `eq:common-integral`.
-/

public section

open Finset MeasureTheory

open scoped ENNReal

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype ι]

/-- `e^{u₀} ∏ (m_i (1 + u_i)) ≤ e ∏ m_i` for `u₀ + ∑ u_i ≤ 1`. -/
private theorem exp_mul_prod_mul_one_add_le {u₀ : ℝ} {m u : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hu : ∀ i, 0 ≤ u i) (h1 : u₀ + ∑ i, u i ≤ 1) :
    Real.exp u₀ * ∏ i, m i * (1 + u i) ≤ Real.exp 1 * ∏ i, m i := by
  have hm' : 0 ≤ ∏ i, m i := prod_nonneg fun i _ ↦ hm i
  calc Real.exp u₀ * ∏ i, m i * (1 + u i)
      = Real.exp u₀ * (∏ i, (1 + u i)) * ∏ i, m i := by rw [prod_mul_distrib]; ring
    _ ≤ Real.exp u₀ * Real.exp (∑ i, u i) * ∏ i, m i := by
        gcongr
        exact Real.prod_one_add_le_exp_sum _ hu
    _ ≤ Real.exp 1 * ∏ i, m i := by
        rw [← Real.exp_add]
        gcongr

/-- Integrability of `e^s ∏ b_i` for bounded insertions and an exponential with a majorant. -/
private theorem integrable_exp_mul_prod {s : X → ℂ} {b : ι → X → ℂ} {H : X → ℝ} {c : ι → ℝ}
    (hs : AEStronglyMeasurable s μ) (hb : ∀ i, AEStronglyMeasurable (b i) μ)
    (hH : Integrable H μ) (hsH : ∀ x, Real.exp (s x).re ≤ H x) (hbc : ∀ i x, ‖b i x‖ ≤ c i) :
    Integrable (fun x ↦ Complex.exp (s x) * ∏ i, b i x) μ := by
  refine (hH.mul_const (∏ i, c i)).mono' ((Complex.continuous_exp.comp_aestronglyMeasurable hs).mul
    (Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦ hb i)) (.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_exp, norm_prod]
  exact mul_le_mul (hsH x) (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hbc i x)
    (prod_nonneg fun _ _ ↦ norm_nonneg _) ((Real.exp_pos _).le.trans (hsH x))

/-- **The difference of two integrals `∫ e^{s_k} ∏ b_{k,i} dμ`** (Supplement, the proof of
`eq:integral-distance`).  The exponents `s_k` are within `u₀` of reference exponents with real
parts `σ_k`, the insertions `b_{k,i}` exceed `m_i` by the factor `1 + u_i` at most, and
`u₀ + ∑ u_i ≤ 1`.  Then differences `δ` of the exponents and `m_i d_i` of the insertions cost
`2 e L₀ (∏ m_i) (δ + ∑ d_i)`. -/
theorem norm_integral_exp_mul_prod_sub_le {s₁ s₂ : X → ℂ} {b₁ b₂ : ι → X → ℂ} {σ₁ σ₂ : X → ℝ}
    {L₀ u₀ δ : ℝ} {m u d : ι → ℝ} (hs₁ : AEStronglyMeasurable s₁ μ)
    (hs₂ : AEStronglyMeasurable s₂ μ) (hb₁ : ∀ i, AEStronglyMeasurable (b₁ i) μ)
    (hb₂ : ∀ i, AEStronglyMeasurable (b₂ i) μ) (hσ₁ : Integrable (fun x ↦ Real.exp (σ₁ x)) μ)
    (hσ₂ : Integrable (fun x ↦ Real.exp (σ₂ x)) μ) (hL₁ : ∫ x, Real.exp (σ₁ x) ∂μ ≤ L₀)
    (hL₂ : ∫ x, Real.exp (σ₂ x) ∂μ ≤ L₀) (hm : ∀ i, 0 ≤ m i) (hu : ∀ i, 0 ≤ u i)
    (hd : ∀ i, 0 ≤ d i) (hδ : 0 ≤ δ) (h1 : u₀ + ∑ i, u i ≤ 1)
    (hsσ₁ : ∀ x, (s₁ x).re ≤ σ₁ x + u₀) (hsσ₂ : ∀ x, (s₂ x).re ≤ σ₂ x + u₀)
    (hbm₁ : ∀ i x, ‖b₁ i x‖ ≤ m i * (1 + u i)) (hbm₂ : ∀ i x, ‖b₂ i x‖ ≤ m i * (1 + u i))
    (hs : ∀ x, ‖s₁ x - s₂ x‖ ≤ δ) (hb : ∀ i x, ‖b₁ i x - b₂ i x‖ ≤ m i * d i) :
    ‖∫ x, Complex.exp (s₁ x) * ∏ i, b₁ i x ∂μ - ∫ x, Complex.exp (s₂ x) * ∏ i, b₂ i x ∂μ‖ ≤
      2 * Real.exp 1 * L₀ * (∏ i, m i) * (δ + ∑ i, d i) := by
  have hΔ : 0 ≤ δ + ∑ i, d i := add_nonneg hδ (sum_nonneg fun i _ ↦ hd i)
  have hc : 0 ≤ ∏ i, m i * (1 + u i) :=
    prod_nonneg fun i _ ↦ mul_nonneg (hm i) (by linarith [hu i])
  have hL₀ : 0 ≤ L₀ := (integral_nonneg fun _ ↦ (Real.exp_pos _).le).trans hL₁
  have hH : Integrable (fun x ↦ Real.exp u₀ * (Real.exp (σ₁ x) + Real.exp (σ₂ x))) μ :=
    (hσ₁.add hσ₂).const_mul _
  have hH₁ (x) : Real.exp (s₁ x).re ≤ Real.exp u₀ * (Real.exp (σ₁ x) + Real.exp (σ₂ x)) := by
    refine (Real.exp_le_exp.2 (hsσ₁ x)).trans ?_
    rw [Real.exp_add, mul_comm]
    gcongr
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hH₂ (x) : Real.exp (s₂ x).re ≤ Real.exp u₀ * (Real.exp (σ₁ x) + Real.exp (σ₂ x)) := by
    refine (Real.exp_le_exp.2 (hsσ₂ x)).trans ?_
    rw [Real.exp_add, mul_comm]
    gcongr
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hbd (i x) : ‖b₁ i x - b₂ i x‖ ≤ m i * (1 + u i) * d i :=
    (hb i x).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (hm i) (by linarith [hu i])) (hd i))
  rw [← integral_sub (integrable_exp_mul_prod hs₁ hb₁ hH hH₁ hbm₁)
    (integrable_exp_mul_prod hs₂ hb₂ hH hH₂ hbm₂)]
  calc _ ≤ ∫ x, Real.exp u₀ * (Real.exp (σ₁ x) + Real.exp (σ₂ x)) *
          ((∏ i, m i * (1 + u i)) * (δ + ∑ i, d i)) ∂μ := by
        refine norm_integral_le_of_norm_le (hH.mul_const _) (.of_forall fun x ↦ ?_)
        rw [← mul_assoc]
        exact Complex.norm_exp_mul_prod_sub_le univ (hH₁ x) (hH₂ x) (hs x) (fun i _ ↦ hbm₁ i x)
          (fun i _ ↦ hbm₂ i x) fun i _ ↦ hbd i x
    _ = (∫ x, Real.exp (σ₁ x) ∂μ + ∫ x, Real.exp (σ₂ x) ∂μ) *
          (Real.exp u₀ * ∏ i, m i * (1 + u i)) * (δ + ∑ i, d i) := by
        rw [integral_mul_const, integral_const_mul, integral_add hσ₁ hσ₂]
        ring
    _ ≤ (L₀ + L₀) * (Real.exp 1 * ∏ i, m i) * (δ + ∑ i, d i) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (add_le_add hL₁ hL₂)
          (exp_mul_prod_mul_one_add_le hm hu h1) (mul_nonneg (Real.exp_pos _).le hc)
          (add_nonneg hL₀ hL₀)) hΔ
    _ = _ := by ring

/-- `‖∫ e^s ∏ b_i dμ‖ ≤ L₀ ∏ m_i` if `∫ e^{Re s} dμ ≤ L₀` and `‖b_i‖ ≤ m_i`. -/
theorem norm_integral_exp_mul_prod_le {s : X → ℂ} {b : ι → X → ℂ} {L₀ : ℝ} {m : ι → ℝ}
    (hs : Integrable (fun x ↦ Real.exp (s x).re) μ) (hL : ∫ x, Real.exp (s x).re ∂μ ≤ L₀)
    (hm : ∀ i, 0 ≤ m i) (hb : ∀ i x, ‖b i x‖ ≤ m i) :
    ‖∫ x, Complex.exp (s x) * ∏ i, b i x ∂μ‖ ≤ L₀ * ∏ i, m i := by
  have hm' : 0 ≤ ∏ i, m i := prod_nonneg fun i _ ↦ hm i
  refine (norm_integral_le_of_norm_le (hs.mul_const (∏ i, m i)) (.of_forall fun x ↦ ?_)).trans ?_
  · rw [norm_mul, Complex.norm_exp, norm_prod]
    gcongr with i
    exact hb i x
  · rw [integral_mul_const]
    gcongr

section PairedDist

variable {P : Type*} {V₀ : Submodule ℂ (lp (fun _ : P × X ↦ ℂ) ∞)}
  {V : ι → Submodule ℂ (lp (fun _ : P × X ↦ ℂ) ∞)} {W : Submodule ℂ (lp (fun _ : P ↦ ℂ) ∞)}
  {Q : Set (P × P)} {Q' : Set ((P × X) × (P × X))} {θ L₀ t : ℝ} {m : ι → ℝ}

private theorem norm_apply_sub_apply_le {Y : Type*} {U : Submodule ℂ (lp (fun _ : Y ↦ ℂ) ∞)}
    (g h : U) (y : Y) : ‖g.1 y - h.1 y‖ ≤ ‖g - h‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero (g - h).1 y

/-- The approximants `s`, `b_i` are close to `S`, `f_i`: the integrals are close at every test, and
the integral of the approximants has a small oscillation over the real paired readings. -/
private theorem norm_sub_add_oscSeminorm_integral_le
    (hQ : ∀ p p', (p, p') ∈ Q →
      ∃ τ : X → X, MeasurePreserving τ μ μ ∧ ∀ x, ((p, x), (p', τ x)) ∈ Q')
    (hV₀ : ∀ (s : V₀) (p : P), AEStronglyMeasurable (fun x ↦ s.1 (p, x)) μ)
    (hV : ∀ i (b : V i) (p : P), AEStronglyMeasurable (fun x ↦ b.1 (p, x)) μ)
    {S : V₀} {f : ∀ i, V i} (hL₀ : 0 ≤ L₀)
    (hS : ∀ p, Integrable (fun x ↦ Real.exp (S.1 (p, x)).re) μ)
    (hSL : ∀ p, ∫ x, Real.exp (S.1 (p, x)).re ∂μ ≤ L₀) (hm : ∀ i, 0 < m i)
    (hf : ∀ i, ‖f i‖ ≤ m i) {F : W}
    (hF : ∀ p, F.1 p = ∫ x, Complex.exp (S.1 (p, x)) * ∏ i, (f i).1 (p, x) ∂μ)
    {s : V₀} {b : ∀ i, V i} {w : W}
    (hw : ∀ p, w.1 p = ∫ x, Complex.exp (s.1 (p, x)) * ∏ i, (b i).1 (p, x) ∂μ)
    (h1 : ‖S - s‖ + ∑ i, (m i)⁻¹ * ‖f i - b i‖ ≤ 1) :
    ‖F - w‖ ≤ 2 * Real.exp 1 * L₀ * (∏ i, m i) * (‖S - s‖ + ∑ i, (m i)⁻¹ * ‖f i - b i‖) ∧
      lp.oscSeminorm ℂ Q w.1 ≤ 2 * Real.exp 1 * L₀ * (∏ i, m i) *
        (lp.oscSeminorm ℂ Q' s.1 + ∑ i, (m i)⁻¹ * lp.oscSeminorm ℂ Q' (b i).1) := by
  have hm₀ (i) : 0 ≤ m i := (hm i).le
  have hm' : 0 ≤ ∏ i, m i := prod_nonneg fun i _ ↦ hm₀ i
  have hu (i) : 0 ≤ (m i)⁻¹ * ‖f i - b i‖ := mul_nonneg (inv_nonneg.2 (hm₀ i)) (norm_nonneg _)
  have hv (i) : 0 ≤ (m i)⁻¹ * lp.oscSeminorm ℂ Q' (b i).1 :=
    mul_nonneg (inv_nonneg.2 (hm₀ i)) (apply_nonneg _ _)
  -- The exponents and the insertions at a single test.
  have hre (q) : (s.1 q).re ≤ (S.1 q).re + ‖S - s‖ := by
    have h := (Complex.abs_re_le_norm _).trans (norm_apply_sub_apply_le S s q)
    rw [Complex.sub_re] at h
    linarith [neg_abs_le ((S.1 q).re - (s.1 q).re)]
  have hfm (i q) : ‖(f i).1 q‖ ≤ m i := (lp.norm_apply_le_norm ENNReal.top_ne_zero _ q).trans (hf i)
  have hbm (i q) : ‖(b i).1 q‖ ≤ m i * (1 + (m i)⁻¹ * ‖f i - b i‖) := by
    rw [mul_add, mul_one, mul_inv_cancel_left₀ (hm i).ne']
    linarith [norm_sub_norm_le ((b i).1 q) ((f i).1 q), hfm i q,
      norm_sub_rev ((b i).1 q) ((f i).1 q), norm_apply_sub_apply_le (f i) (b i) q]
  constructor
  · have hM : 0 ≤ ∑ i, (m i)⁻¹ * ‖f i - b i‖ := sum_nonneg fun i _ ↦ hu i
    refine lp.norm_le_of_forall_le (by positivity) fun p ↦ ?_
    refine (congrArg norm (congrArg₂ (· - ·) (hF p) (hw p))).trans_le ?_
    refine norm_integral_exp_mul_prod_sub_le (hV₀ S p) (hV₀ s p) (fun i ↦ hV i (f i) p)
      (fun i ↦ hV i (b i) p) (hS p) (hS p) (hSL p) (hSL p) hm₀ hu hu (norm_nonneg _) h1
      (fun x ↦ le_add_of_nonneg_right (norm_nonneg _)) (fun x ↦ hre _)
      (fun i x ↦ (hfm i _).trans (le_mul_of_one_le_right (hm₀ i) (by linarith [hu i])))
      (fun i x ↦ hbm i _) (fun x ↦ norm_apply_sub_apply_le S s _) fun i x ↦ ?_
    rw [mul_inv_cancel_left₀ (hm i).ne']
    exact norm_apply_sub_apply_le (f i) (b i) _
  · have hR : 0 ≤ lp.oscSeminorm ℂ Q' s.1 + ∑ i, (m i)⁻¹ * lp.oscSeminorm ℂ Q' (b i).1 :=
      add_nonneg (apply_nonneg _ _) (sum_nonneg fun i _ ↦ hv i)
    refine (lp.oscSeminorm_le_iff (𝕜 := ℂ) (by positivity)).2 fun p p' hpp ↦ ?_
    obtain ⟨τ, hτ, hτQ⟩ := hQ p p' hpp
    have hmeas : AEStronglyMeasurable
        (fun x ↦ Complex.exp (s.1 (p', x)) * ∏ i, (b i).1 (p', x)) μ :=
      (Complex.continuous_exp.comp_aestronglyMeasurable (hV₀ s p')).mul
        (Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦ hV i (b i) p')
    have hsubst {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : X → E}
        (hG : AEStronglyMeasurable G μ) : ∫ x, G x ∂μ = ∫ x, G (τ x) ∂μ := by
      rw [← integral_map hτ.aemeasurable (hτ.map_eq.symm ▸ hG), hτ.map_eq]
    rw [hw p, hw p', hsubst hmeas]
    refine norm_integral_exp_mul_prod_sub_le (hV₀ s p) ((hV₀ s p').comp_measurePreserving hτ)
      (fun i ↦ hV i (b i) p) (fun i ↦ (hV i (b i) p').comp_measurePreserving hτ) (hS p)
      (hτ.integrable_comp_of_integrable (hS p')) (hSL p)
      ((hsubst (hS p').aestronglyMeasurable).symm.trans_le (hSL p')) hm₀ hu hv (apply_nonneg _ _) h1
      (fun x ↦ hre _) (fun x ↦ hre _) (fun i x ↦ hbm i _) (fun i x ↦ hbm i _)
      (fun x ↦ lp.norm_sub_le_oscSeminorm (𝕜 := ℂ) (hτQ x) _) fun i x ↦ ?_
    rw [mul_inv_cancel_left₀ (hm i).ne']
    exact lp.norm_sub_le_oscSeminorm (𝕜 := ℂ) (hτQ x) _

/-- One choice of approximants `s`, `b_i` bounds the K-functional of the integral. -/
private theorem kFunctional_integral_le_cost
    (hQ : ∀ p p', (p, p') ∈ Q →
      ∃ τ : X → X, MeasurePreserving τ μ μ ∧ ∀ x, ((p, x), (p', τ x)) ∈ Q')
    (hV₀ : ∀ (s : V₀) (p : P), AEStronglyMeasurable (fun x ↦ s.1 (p, x)) μ)
    (hV : ∀ i (b : V i) (p : P), AEStronglyMeasurable (fun x ↦ b.1 (p, x)) μ)
    (S : V₀) (f : ∀ i, V i) (hL₀ : 0 ≤ L₀)
    (hS : ∀ p, Integrable (fun x ↦ Real.exp (S.1 (p, x)).re) μ)
    (hSL : ∀ p, ∫ x, Real.exp (S.1 (p, x)).re ∂μ ≤ L₀) (hm : ∀ i, 0 < m i)
    (hf : ∀ i, ‖f i‖ ≤ m i) (F : W)
    (hF : ∀ p, F.1 p = ∫ x, Complex.exp (S.1 (p, x)) * ∏ i, (f i).1 (p, x) ∂μ) (ht : 0 ≤ t)
    (s : V₀) (b : ∀ i, V i) (w : W)
    (hw : ∀ p, w.1 p = ∫ x, Complex.exp (s.1 (p, x)) * ∏ i, (b i).1 (p, x) ∂μ) :
    kFunctional (normSeminorm ℂ W) ((lp.oscSeminorm ℂ Q).comp W.subtype) t F ≤
      2 * Real.exp 1 * L₀ * (∏ i, m i) * ((‖S - s‖ + t * lp.oscSeminorm ℂ Q' s.1) +
        ∑ i, (m i)⁻¹ * (‖f i - b i‖ + t * lp.oscSeminorm ℂ Q' (b i).1)) := by
  have hm' : 0 ≤ ∏ i, m i := prod_nonneg fun i _ ↦ (hm i).le
  have hcost : (‖S - s‖ + t * lp.oscSeminorm ℂ Q' s.1) +
      ∑ i, (m i)⁻¹ * (‖f i - b i‖ + t * lp.oscSeminorm ℂ Q' (b i).1) =
        (‖S - s‖ + ∑ i, (m i)⁻¹ * ‖f i - b i‖) +
          t * (lp.oscSeminorm ℂ Q' s.1 + ∑ i, (m i)⁻¹ * lp.oscSeminorm ℂ Q' (b i).1) := by
    simp only [mul_add, sum_add_distrib, mul_sum, mul_left_comm t]
    ring
  have hv : 0 ≤ lp.oscSeminorm ℂ Q' s.1 + ∑ i, (m i)⁻¹ * lp.oscSeminorm ℂ Q' (b i).1 :=
    add_nonneg (apply_nonneg _ _) (sum_nonneg fun i _ ↦
      mul_nonneg (inv_nonneg.2 (hm i).le) (apply_nonneg _ _))
  rw [hcost]
  rcases le_total (‖S - s‖ + ∑ i, (m i)⁻¹ * ‖f i - b i‖) 1 with h1 | h1
  · obtain ⟨hM, hR⟩ := norm_sub_add_oscSeminorm_integral_le hQ hV₀ hV hL₀ hS hSL hm hf hF hw h1
    refine (kFunctional_le ht F w).trans
      ((add_le_add hM (mul_le_mul_of_nonneg_left hR ht)).trans_eq ?_)
    ring
  · -- The approximant zero suffices.
    have hFn : ‖F‖ ≤ L₀ * ∏ i, m i := lp.norm_le_of_forall_le (by positivity) fun p ↦
      (congrArg norm (hF p)).trans_le (norm_integral_exp_mul_prod_le (hS p) (hSL p)
        (fun i ↦ (hm i).le)
        fun i x ↦ (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _).trans (hf i))
    refine (kFunctional_le_left ht F).trans (hFn.trans ?_)
    have he : 1 ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc L₀ * ∏ i, m i = 1 * (L₀ * ∏ i, m i) * 1 := by ring
      _ ≤ 2 * Real.exp 1 * (L₀ * ∏ i, m i) * ((‖S - s‖ + ∑ i, (m i)⁻¹ * ‖f i - b i‖) +
          t * (lp.oscSeminorm ℂ Q' s.1 + ∑ i, (m i)⁻¹ * lp.oscSeminorm ℂ Q' (b i).1)) := by
        gcongr
        exact h1.trans (le_add_of_nonneg_right (mul_nonneg ht hv))
      _ = _ := by ring

/-- **The interpolation distance of an integral** (Supplement, `eq:integral-distance`):
`D_θ(∫ e^S ∏ f_i dμ) ≤ 2 e L₀ (∏ m_i) (D_θ(S) + ∑ D_θ(f_i) / m_i)`.  Here

* `L₀` bounds `∫ e^{Re S} dμ` at every test, and `m_i` bounds `f_i`;
* `V₀`, `V i` and `W` are the approximants of the exponent, of the insertions and of the integral.
  The first two are measurable in the integration variable (`hV₀`, `hV`), and integration maps
  them to the third (`hW`);
* at a real paired reading `(p, p')` of the integral a substitution `τ` which preserves `μ` gives
  real paired readings of the integrand (`hQ`).

The constant of the source is `2 e² L₀ ∏ m_i`. -/
theorem pairedDist_integral_le (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hQ : ∀ p p', (p, p') ∈ Q →
      ∃ τ : X → X, MeasurePreserving τ μ μ ∧ ∀ x, ((p, x), (p', τ x)) ∈ Q')
    (hV₀ : ∀ (s : V₀) (p : P), AEStronglyMeasurable (fun x ↦ s.1 (p, x)) μ)
    (hV : ∀ i (b : V i) (p : P), AEStronglyMeasurable (fun x ↦ b.1 (p, x)) μ)
    (hW : ∀ (s : V₀) (b : ∀ i, V i), ∃ w : W, ∀ p,
      w.1 p = ∫ x, Complex.exp (s.1 (p, x)) * ∏ i, (b i).1 (p, x) ∂μ)
    (S : V₀) (f : ∀ i, V i) (hL₀ : 0 ≤ L₀)
    (hS : ∀ p, Integrable (fun x ↦ Real.exp (S.1 (p, x)).re) μ)
    (hSL : ∀ p, ∫ x, Real.exp (S.1 (p, x)).re ∂μ ≤ L₀) (hf : ∀ i, ‖f i‖ ≤ m i) (F : W)
    (hF : ∀ p, F.1 p = ∫ x, Complex.exp (S.1 (p, x)) * ∏ i, (f i).1 (p, x) ∂μ) :
    pairedDist W Q θ F ≤ 2 * Real.exp 1 * L₀ * (∏ i, m i) *
      (pairedDist V₀ Q' θ S + ∑ i, pairedDist (V i) Q' θ (f i) / m i) := by
  have hm₀ (i) : 0 ≤ m i := (norm_nonneg _).trans (hf i)
  by_cases h0 : ∃ i, m i = 0
  · -- An insertion which vanishes.
    obtain ⟨i, hi⟩ := h0
    have hfi : f i = 0 := norm_le_zero_iff.1 (hi ▸ hf i)
    have hF0 : F = 0 := Subtype.ext <| lp.ext <| funext fun p ↦ by
      rw [hF p]
      simp [prod_eq_zero (mem_univ i), hfi]
    rw [hF0, prod_eq_zero (mem_univ i) hi, mul_zero, zero_mul]
    exact (interpDist_zero _ _ θ).le
  push Not at h0
  have hm (i) : 0 < m i := (hm₀ i).lt_of_ne' (h0 i)
  have hC : 0 ≤ 2 * Real.exp 1 * L₀ * ∏ i, m i :=
    mul_nonneg (by positivity) (prod_nonneg fun i _ ↦ hm₀ i)
  set C := 2 * Real.exp 1 * L₀ * ∏ i, m i
  refine interpDist_le fun t ht ↦ ?_
  -- The infima over the approximants, at fixed `t`.
  have hK : kFunctional (normSeminorm ℂ W) ((lp.oscSeminorm ℂ Q).comp W.subtype) t F ≤
      C * kFunctional (normSeminorm ℂ V₀) ((lp.oscSeminorm ℂ Q').comp V₀.subtype) t S +
        ∑ i, C * (m i)⁻¹ * kFunctional (normSeminorm ℂ (V i))
          ((lp.oscSeminorm ℂ Q').comp (V i).subtype) t (f i) := by
    rw [← sub_le_iff_le_add']
    refine le_sum_mul_kFunctional (fun i ↦ mul_nonneg hC (inv_nonneg.2 (hm₀ i))) fun b ↦ ?_
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_mul_kFunctional hC fun s ↦ ?_
    obtain ⟨w, hw⟩ := hW s b
    rw [sub_le_iff_le_add]
    refine (kFunctional_integral_le_cost hQ hV₀ hV S f hL₀ hS hSL hm hf F hF ht.le s b w
      hw).trans_eq ?_
    rw [mul_add, mul_sum]
    exact congrArg₂ _ rfl (sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm)
  refine hK.trans ?_
  calc _ ≤ C * (t ^ θ * pairedDist V₀ Q' θ S) +
        ∑ i, C * (m i)⁻¹ * (t ^ θ * pairedDist (V i) Q' θ (f i)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left
          (kFunctional_le_rpow_mul_interpDist hθ ht.le S) hC) (sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (kFunctional_le_rpow_mul_interpDist hθ ht.le (f i))
              (mul_nonneg hC (inv_nonneg.2 (hm₀ i))))
    _ = _ := by
        simp only [mul_add, mul_sum, div_eq_mul_inv]
        refine congrArg₂ _ (by ring) (sum_congr rfl fun i _ ↦ by ring)

end PairedDist
