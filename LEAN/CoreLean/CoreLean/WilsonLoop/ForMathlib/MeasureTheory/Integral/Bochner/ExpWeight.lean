module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ExpSub
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Comparing two integrals with exponential weights

Two integrals `∫ p e^S f` and `∫ q e^T g` against the same measure, with cutoffs `p, q ≥ 0`, are
compared by the difference of the exponents on the common part and by the shells on which the
cutoffs differ.

## Main statements

* `MeasureTheory.norm_integral_mul_exp_smul_sub_le_of_abs_sub_le`: the tool "integrating" of the
  Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `lem:quantitative-tools`(ii)):
  for real exponents with `|T - S| ≤ D` where `p + q > 0` and a common factor `‖f‖ ≤ 1`, the
  difference is at most `(e^D - 1) ∫ p e^S + e^D ∫ |q - p| e^S`.
  `MeasureTheory.abs_integral_mul_exp_sub_le_of_abs_sub_le` is the case without the factor.
* `MeasureTheory.norm_integral_ofReal_mul_exp_smul_sub_le`: `eq:common-integral` of the Supplement,
  for complex exponents and two factors `f, g` bounded by `M`: with `p₀ = min p q`, the difference
  is at most `∫ p₀ e^{Re S} ‖g - f‖ + M ∫ p₀ |T - S| (e^{Re S} + e^{Re T})` plus `M` times the
  integrals of the two excesses `(p - p₀) e^{Re S}` and `(q - p₀) e^{Re T}`.

## Implementation notes

* The upper bound `1` of the cutoffs in the source is not used.
* The exponents enter only where the cutoffs do not vanish, and the factors `f`, `g` are bounded
  only on the supports of `p` and `q`: in the source the exponents are logarithms on these supports.
* The factors take values in a normed space (complex-valued in `lem:quantitative-tools`(ii)).
* The integrals on the right which are not bounded by the two absolute integrals `∫ p e^{Re S}`,
  `∫ q e^{Re T}` have to be assumed finite: a divergent integral is `0` in Mathlib.
* `MeasureTheory.norm_integral_smul_sub_le` (`Weighted.lean`) compares two weighted integrals with
  the `L¹` distance of the weights; here the weights are resolved into cutoff and exponential.

A Mathlib candidate, for `Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`.
-/

public section

open Real

/-! ### The pointwise bounds -/

/-- The integrand of `lem:quantitative-tools`(ii): for `p, q ≥ 0` and `|y - x| ≤ D` unless
`p = q = 0`, `|q e^y - p e^x| ≤ (e^D - 1) (p e^x) + e^D (|q - p| e^x)`. -/
theorem Real.abs_mul_exp_sub_mul_exp_le {p q x y D : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : 0 < p + q → |y - x| ≤ D) :
    |q * exp y - p * exp x| ≤ (exp D - 1) * (p * exp x) + exp D * (|q - p| * exp x) := by
  rcases (add_nonneg hp hq).eq_or_lt with h₀ | h₀
  · obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg hp hq).1 h₀.symm
    simp
  have hD : 0 ≤ exp D - 1 := sub_nonneg.2 (one_le_exp ((abs_nonneg _).trans (h h₀)))
  calc |q * exp y - p * exp x| = |q * (exp y - exp x) + (q - p) * exp x| := by ring_nf
    _ ≤ q * |exp y - exp x| + |q - p| * exp x := by
        simpa only [abs_mul, abs_exp, abs_of_nonneg hq] using
          abs_add_le (q * (exp y - exp x)) ((q - p) * exp x)
    _ ≤ (p + |q - p|) * ((exp D - 1) * exp x) + |q - p| * exp x := by
        gcongr
        · linarith [le_abs_self (q - p)]
        · exact abs_exp_sub_exp_le_of_abs_sub_le (h h₀)
    _ = _ := by ring

/-- The integrand of `eq:common-integral`: the common part `min p q` of the cutoffs, on which the
factors and the exponentials are compared, and the two excesses. -/
theorem Complex.norm_ofReal_mul_exp_smul_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {p q M : ℝ} {z w : ℂ} {u v : E} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : p ≠ 0 → ‖u‖ ≤ M) (hv : q ≠ 0 → ‖v‖ ≤ M) :
    ‖((q : ℂ) * exp w) • v - ((p : ℂ) * exp z) • u‖ ≤
      min p q * rexp z.re * ‖v - u‖ + M * (min p q * ‖w - z‖ * (rexp z.re + rexp w.re)) +
        M * ((p - min p q) * rexp z.re + (q - min p q) * rexp w.re) := by
  set m := min p q
  have hm : 0 ≤ m := le_min hp hq
  have hmp : 0 ≤ p - m := sub_nonneg.2 (min_le_left p q)
  have hmq : 0 ≤ q - m := sub_nonneg.2 (min_le_right p q)
  -- a factor is multiplied by a weight which vanishes with its cutoff
  have key : ∀ {c d : ℝ} {x : E}, 0 ≤ c → c ≤ d → (d ≠ 0 → ‖x‖ ≤ M) → c * ‖x‖ ≤ c * M :=
    fun {c d x} hc hcd hx ↦ by
      rcases hc.eq_or_lt with rfl | hc'
      · simp
      · exact mul_le_mul_of_nonneg_left (hx (hc'.trans_le hcd).ne') hc
  have h₁ : ‖((m : ℂ) * exp z) • (v - u)‖ = m * rexp z.re * ‖v - u‖ := by
    rw [norm_smul, norm_mul, norm_exp, Complex.norm_of_nonneg hm]
  have h₂ : ‖((m : ℂ) * (exp w - exp z)) • v‖ ≤
      M * (m * ‖w - z‖ * (rexp z.re + rexp w.re)) := by
    have hexp : ‖exp w - exp z‖ ≤ ‖w - z‖ * (rexp z.re + rexp w.re) := by
      refine (norm_exp_sub_exp_le w z).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact max_le (le_add_of_nonneg_left (exp_nonneg _)) (le_add_of_nonneg_right (exp_nonneg _))
    calc ‖((m : ℂ) * (exp w - exp z)) • v‖ = ‖exp w - exp z‖ * (m * ‖v‖) := by
          rw [norm_smul, norm_mul, Complex.norm_of_nonneg hm]; ring
      _ ≤ (‖w - z‖ * (rexp z.re + rexp w.re)) * (m * ‖v‖) := by gcongr
      _ ≤ (‖w - z‖ * (rexp z.re + rexp w.re)) * (m * M) :=
          mul_le_mul_of_nonneg_left (key hm (min_le_right p q) hv) (by positivity)
      _ = _ := by ring
  have h₃ : ∀ {c d : ℝ} {x : E} (a : ℂ), 0 ≤ c → c ≤ d → (d ≠ 0 → ‖x‖ ≤ M) →
      ‖((c : ℂ) * exp a) • x‖ ≤ M * (c * rexp a.re) := fun {c d x} a hc hcd hx ↦ by
    calc ‖((c : ℂ) * exp a) • x‖ = rexp a.re * (c * ‖x‖) := by
          rw [norm_smul, norm_mul, norm_exp, Complex.norm_of_nonneg hc]; ring
      _ ≤ rexp a.re * (c * M) := mul_le_mul_of_nonneg_left (key hc hcd hx) (exp_nonneg _)
      _ = _ := by ring
  have hsplit : ((q : ℂ) * exp w) • v - ((p : ℂ) * exp z) • u =
      ((m : ℂ) * exp z) • (v - u) + ((m : ℂ) * (exp w - exp z)) • v +
        ((((q - m : ℝ) : ℂ) * exp w) • v - (((p - m : ℝ) : ℂ) * exp z) • u) := by
    push_cast
    module
  rw [hsplit]
  refine (norm_add₃_le ..).trans ?_
  have h₄ := norm_sub_le ((((q - m : ℝ) : ℂ) * exp w) • v) ((((p - m : ℝ) : ℂ) * exp z) • u)
  have h₅ := h₃ w hmq (sub_le_self q hm) hv
  have h₆ := h₃ z hmp (sub_le_self p hm) hu
  rw [mul_add M ((p - m) * _)]
  linarith

/-! ### The integrals -/

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : Ω → ℝ}

section RealExponent

variable {S T : Ω → ℝ} {D : ℝ}

/-- The shell integral of `lem:quantitative-tools`(ii) is finite if the integrals of the two runs
are. -/
theorem integrable_abs_sub_mul_exp (hpm : AEMeasurable p μ) (hqm : AEMeasurable q μ)
    (hSm : AEMeasurable S μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hq : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hST : ∀ᵐ x ∂μ, 0 < p x + q x → |T x - S x| ≤ D)
    (hpS : Integrable (fun x ↦ p x * exp (S x)) μ) (hqT : Integrable (fun x ↦ q x * exp (T x)) μ) :
    Integrable (fun x ↦ |q x - p x| * exp (S x)) μ := by
  have hm : AEMeasurable (fun x ↦ |q x - p x|) μ :=
    continuous_abs.measurable.comp_aemeasurable (hqm.sub hpm)
  refine (hpS.add (hqT.const_mul (exp D))).mono' (hm.mul hSm.exp).aestronglyMeasurable ?_
  filter_upwards [hp, hq, hST] with x hpx hqx hx
  rw [Real.norm_of_nonneg (by positivity)]
  have h₁ : |q x - p x| ≤ q x + p x := by
    simpa only [abs_of_nonneg, hpx, hqx] using abs_sub (q x) (p x)
  have h₂ : q x * exp (S x) ≤ exp D * (q x * exp (T x)) := by
    rcases hqx.eq_or_lt with h₀ | h₀
    · simp [← h₀]
    rw [mul_left_comm, ← exp_add]
    gcongr
    linarith [neg_le_of_abs_le (hx (by positivity))]
  calc |q x - p x| * exp (S x) ≤ (q x + p x) * exp (S x) := by gcongr
    _ ≤ p x * exp (S x) + exp D * (q x * exp (T x)) := by linarith

/-- **Integrating** (Supplement, `lem:quantitative-tools`(ii), with a common factor): let `p, q ≥ 0`
and `|T - S| ≤ D` where `p + q > 0`, let `∫ p e^S` and `∫ q e^T` be finite, and let `‖f‖ ≤ 1`.  Then
`‖∫ q e^T f - ∫ p e^S f‖ ≤ (e^D - 1) ∫ p e^S + e^D ∫ |q - p| e^S`. -/
theorem norm_integral_mul_exp_smul_sub_le_of_abs_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Ω → E} (hpm : AEMeasurable p μ) (hqm : AEMeasurable q μ)
    (hSm : AEMeasurable S μ) (hfm : AEStronglyMeasurable f μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (hST : ∀ᵐ x ∂μ, 0 < p x + q x → |T x - S x| ≤ D)
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1) (hpS : Integrable (fun x ↦ p x * exp (S x)) μ)
    (hqT : Integrable (fun x ↦ q x * exp (T x)) μ) :
    ‖(∫ x, (q x * exp (T x)) • f x ∂μ) - ∫ x, (p x * exp (S x)) • f x ∂μ‖ ≤
      (exp D - 1) * (∫ x, p x * exp (S x) ∂μ) + exp D * ∫ x, |q x - p x| * exp (S x) ∂μ := by
  have hshell := integrable_abs_sub_mul_exp hpm hqm hSm hp hq hST hpS hqT
  have hsmul : ∀ {g : Ω → ℝ}, Integrable g μ → Integrable (fun x ↦ g x • f x) μ := fun {g} hg ↦
    hg.mono (hg.1.smul hfm) <| hf.mono fun x hx ↦ by
      simpa only [norm_smul] using mul_le_of_le_one_right (norm_nonneg (g x)) hx
  rw [← integral_sub (hsmul hqT) (hsmul hpS), ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hpS.const_mul _) (hshell.const_mul _)]
  refine norm_integral_le_of_norm_le ((hpS.const_mul _).add (hshell.const_mul _)) ?_
  filter_upwards [hp, hq, hST, hf] with x hpx hqx hx hfx
  rw [← sub_smul, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hfx).trans (abs_mul_exp_sub_mul_exp_le hpx hqx hx)

/-- **Integrating** (Supplement, `lem:quantitative-tools`(ii)): for `p, q ≥ 0` and `|T - S| ≤ D`
where `p + q > 0`, `|∫ q e^T - ∫ p e^S| ≤ (e^D - 1) ∫ p e^S + e^D ∫ |q - p| e^S` if `∫ p e^S` and
`∫ q e^T` are finite. -/
theorem abs_integral_mul_exp_sub_le_of_abs_sub_le (hpm : AEMeasurable p μ)
    (hqm : AEMeasurable q μ) (hSm : AEMeasurable S μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (hST : ∀ᵐ x ∂μ, 0 < p x + q x → |T x - S x| ≤ D)
    (hpS : Integrable (fun x ↦ p x * exp (S x)) μ)
    (hqT : Integrable (fun x ↦ q x * exp (T x)) μ) :
    |(∫ x, q x * exp (T x) ∂μ) - ∫ x, p x * exp (S x) ∂μ| ≤
      (exp D - 1) * (∫ x, p x * exp (S x) ∂μ) + exp D * ∫ x, |q x - p x| * exp (S x) ∂μ := by
  simpa using norm_integral_mul_exp_smul_sub_le_of_abs_sub_le (f := fun _ ↦ (1 : ℝ)) hpm hqm hSm
    aestronglyMeasurable_const hp hq hST (by simp) hpS hqT

end RealExponent

section ComplexExponent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S T : Ω → ℂ} {f g : Ω → E} {M : ℝ}

/-- An integral `∫ p e^S f` converges absolutely if `∫ p e^{Re S}` does and `f` is bounded on the
support of `p ≥ 0`. -/
theorem integrable_ofReal_mul_exp_smul (hpm : AEMeasurable p μ) (hSm : AEMeasurable S μ)
    (hfm : AEStronglyMeasurable f μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hf : ∀ᵐ x ∂μ, p x ≠ 0 → ‖f x‖ ≤ M) (hpS : Integrable (fun x ↦ p x * exp (S x).re) μ) :
    Integrable (fun x ↦ ((p x : ℂ) * Complex.exp (S x)) • f x) μ := by
  refine (hpS.const_mul M).mono' ((((Complex.measurable_ofReal.comp_aemeasurable hpm).mul
    hSm.cexp).aestronglyMeasurable).smul hfm) ?_
  filter_upwards [hp, hf] with x hpx hfx
  rw [norm_smul, norm_mul, Complex.norm_exp, Complex.norm_of_nonneg hpx, mul_comm M]
  rcases eq_or_ne (p x) 0 with h₀ | h₀
  · simp [h₀]
  · exact mul_le_mul_of_nonneg_left (hfx h₀) (by positivity)

/-- **The change of an integral on the common part and on the excesses** (Supplement,
`eq:common-integral`): let `p, q ≥ 0`, `p₀ = min p q`, let `f` and `g` be bounded by `M` on the
supports of `p` and `q`, and let `∫ p e^{Re S}`, `∫ q e^{Re T}` and
`∫ p₀ |T - S| (e^{Re S} + e^{Re T})` be finite.  Then `‖∫ q e^T g - ∫ p e^S f‖` is at most
`∫ p₀ e^{Re S} ‖g - f‖ + M ∫ p₀ |T - S| (e^{Re S} + e^{Re T})
  + M (∫ (p - p₀) e^{Re S} + ∫ (q - p₀) e^{Re T})`. -/
theorem norm_integral_ofReal_mul_exp_smul_sub_le (hpm : AEMeasurable p μ) (hqm : AEMeasurable q μ)
    (hSm : AEMeasurable S μ) (hTm : AEMeasurable T μ) (hfm : AEStronglyMeasurable f μ)
    (hgm : AEStronglyMeasurable g μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hq : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hf : ∀ᵐ x ∂μ, p x ≠ 0 → ‖f x‖ ≤ M) (hg : ∀ᵐ x ∂μ, q x ≠ 0 → ‖g x‖ ≤ M)
    (hpS : Integrable (fun x ↦ p x * exp (S x).re) μ)
    (hqT : Integrable (fun x ↦ q x * exp (T x).re) μ)
    (hST : Integrable (fun x ↦
      min (p x) (q x) * ‖T x - S x‖ * (exp (S x).re + exp (T x).re)) μ) :
    ‖(∫ x, ((q x : ℂ) * Complex.exp (T x)) • g x ∂μ) -
        ∫ x, ((p x : ℂ) * Complex.exp (S x)) • f x ∂μ‖ ≤
      (∫ x, min (p x) (q x) * exp (S x).re * ‖g x - f x‖ ∂μ) +
        M * (∫ x, min (p x) (q x) * ‖T x - S x‖ * (exp (S x).re + exp (T x).re) ∂μ) +
        M * ((∫ x, (p x - min (p x) (q x)) * exp (S x).re ∂μ) +
          ∫ x, (q x - min (p x) (q x)) * exp (T x).re ∂μ) := by
  have hSe : AEMeasurable (fun x ↦ exp (S x).re) μ :=
    (Complex.measurable_re.comp_aemeasurable hSm).exp
  have hTe : AEMeasurable (fun x ↦ exp (T x).re) μ :=
    (Complex.measurable_re.comp_aemeasurable hTm).exp
  have hm : AEMeasurable (fun x ↦ min (p x) (q x)) μ := hpm.min hqm
  -- the integrands on the right
  have h₁ : Integrable (fun x ↦ min (p x) (q x) * exp (S x).re * ‖g x - f x‖) μ := by
    refine (hpS.const_mul (|M| + |M|)).mono'
      ((hm.mul hSe).aestronglyMeasurable.mul (hgm.sub hfm).norm) ?_
    filter_upwards [hp, hq, hf, hg] with x hpx hqx hfx hgx
    rw [Real.norm_of_nonneg (by positivity), mul_comm (|M| + |M|)]
    rcases (le_min hpx hqx).eq_or_lt with h₀ | h₀
    · rw [← h₀, zero_mul, zero_mul]
      positivity
    obtain ⟨hp₀, hq₀⟩ := lt_min_iff.1 h₀
    gcongr
    · exact min_le_left _ _
    · exact (norm_sub_le _ _).trans (add_le_add ((hgx hq₀.ne').trans (le_abs_self M))
        ((hfx hp₀.ne').trans (le_abs_self M)))
  have hexc : ∀ {r e : Ω → ℝ}, AEMeasurable r μ → AEMeasurable e μ → (∀ x, 0 ≤ e x) →
      (∀ x, min (p x) (q x) ≤ r x) → Integrable (fun x ↦ r x * e x) μ →
      Integrable (fun x ↦ (r x - min (p x) (q x)) * e x) μ := fun {r e} hrm hem he hr hi ↦ by
    refine hi.mono' ((hrm.sub hm).mul hem).aestronglyMeasurable ?_
    filter_upwards [hp, hq] with x hpx hqx
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 (hr x)) (he x))]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (le_min hpx hqx)) (he x)
  have h₂ := hexc hpm hSe (fun _ ↦ exp_nonneg _) (fun _ ↦ min_le_left _ _) hpS
  have h₃ := hexc hqm hTe (fun _ ↦ exp_nonneg _) (fun _ ↦ min_le_right _ _) hqT
  have h₁₂ := h₁.fun_add (hST.const_mul M)
  have h₂₃ := (h₂.fun_add h₃).const_mul M
  rw [← integral_sub (integrable_ofReal_mul_exp_smul hqm hTm hgm hq hg hqT)
      (integrable_ofReal_mul_exp_smul hpm hSm hfm hp hf hpS),
    ← integral_add h₂ h₃, ← integral_const_mul, ← integral_const_mul,
    ← integral_add h₁ (hST.const_mul M), ← integral_add h₁₂ h₂₃]
  refine norm_integral_le_of_norm_le (h₁₂.fun_add h₂₃) ?_
  filter_upwards [hp, hq, hf, hg] with x hpx hqx hfx hgx
  exact Complex.norm_ofReal_mul_exp_smul_sub_le hpx hqx hfx hgx

end ComplexExponent

end MeasureTheory
