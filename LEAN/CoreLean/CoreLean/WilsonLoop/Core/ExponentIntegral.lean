module

public import CoreLean.WilsonLoop.Core.ExponentSplitting
public import CoreLean.WilsonLoop.Core.PolarisationDictionary
public import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexGaussian
public import CoreLean.WilsonLoop.ForMathlib.Probability.NearGaussianIntegralPi
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensity
public import CoreLean.WilsonLoop.GaugeGroup.LieSpaceGaussian
public import CoreLean.WilsonLoop.Proof.SoftTestFunctionProd
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The integral of an exponent with small gradient

Core `prop:box-denominator`, "The integral": for `F = Φ - Φ_{1-ζ}` with the properties of
`IsExponentSplitting`, the integral of `e^{-F(gB)/g²}` with the cut-offs and the Haar densities is
nearly Gaussian, with the form `H₂ = D²F(0)`.

## Main definitions

* `CoreLean.WilsonLoop.secondOrderForm`: `Re D²F(0)[δ, δ]` as a quadratic form on real fields.
* `CoreLean.WilsonLoop.complexSecondOrderForm`: `D²F(0)[δ, δ']` as a complex form on real fields.

## Main statements

* `CoreLean.WilsonLoop.IsExponentSplitting.norm_neg_div_add_complexSecondOrderForm_le`: the linear
  and the cubic term of `η_E`; `IsExponentSplitting.abs_neg_re_div_add_secondOrderForm_le` is its
  real part.
* `CoreLean.WilsonLoop.IsExponentSplitting.integral_pos_and_abs_log_le`: the integral is positive,
  and its logarithm is at most `½ d D (log 2π + max{|log κ''|, |log C_H|}) + 1`.

## Implementation notes

* The real fields are functions `ι → V`, with a real linear map `j : V → E` in the place of the
  inclusion `𝔤 → 𝔤^c`.  In the integral the exponent is real there, so that only the real part of
  `D²F(0)` enters; the complex form is that of "The extension".
  The second derivative as a bilinear map is Mathlib's `bilinearIteratedFDerivTwo`.
* The bounds of `H₂` are in the norm of `𝔤` of `def:group`(ii), those of `F` and the cut-off in the
  operator norm.

## References

* Core, `prop:box-denominator` ("The exponent", "The integral"), `lem:haar-density`.
-/

@[expose] public section

open MeasureTheory Module

noncomputable section

namespace CoreLean.WilsonLoop

section Form

variable {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The form `H₂` of the second order** (Core `prop:box-denominator`, "The exponent"):
`Re D²F(0)[δ, δ]` on the real fields `δ : ι → V`, embedded by `j`. -/
def secondOrderForm (F : (ι → E) → ℂ) (j : V →L[ℝ] E) : QuadraticForm ℝ (ι → V) :=
  (Complex.reLm.compQuadraticMap'
    (LinearMap.BilinMap.toQuadraticMap (bilinearIteratedFDerivTwo ℂ F 0))).comp
      (j.toLinearMap.compLeft ι)

@[simp]
theorem secondOrderForm_apply (F : (ι → E) → ℂ) (j : V →L[ℝ] E) (δ : ι → V) :
    secondOrderForm F j δ =
      (fderiv ℂ (fderiv ℂ F) 0 (fun b ↦ j (δ b)) fun b ↦ j (δ b)).re :=
  rfl

/-- **The complex form of the second order** (Core `prop:box-denominator`, "The extension"):
`D²F(0)[δ, δ']` on the real fields `δ, δ' : ι → V`, embedded by `j`.  Its real part is the form `H₂`
(`reForm_complexSecondOrderForm`). -/
def complexSecondOrderForm (F : (ι → E) → ℂ) (j : V →L[ℝ] E) :
    (ι → V) →L[ℝ] (ι → V) →L[ℝ] ℂ :=
  ((fderiv ℂ (fderiv ℂ F) 0).bilinearRestrictScalars ℝ).bilinearComp
    (ContinuousLinearMap.piMap fun _ ↦ j) (ContinuousLinearMap.piMap fun _ ↦ j)

@[simp]
theorem complexSecondOrderForm_apply (F : (ι → E) → ℂ) (j : V →L[ℝ] E) (δ δ' : ι → V) :
    complexSecondOrderForm F j δ δ' =
      fderiv ℂ (fderiv ℂ F) 0 (fun b ↦ j (δ b)) fun b ↦ j (δ' b) :=
  rfl

theorem reForm_complexSecondOrderForm (F : (ι → E) → ℂ) (j : V →L[ℝ] E) :
    (complexSecondOrderForm F j).reForm = secondOrderForm F j :=
  rfl

theorem isSymmForm_complexSecondOrderForm {F : (ι → E) → ℂ} (hF : AnalyticAt ℂ F 0)
    (j : V →L[ℝ] E) : (complexSecondOrderForm F j).IsSymmForm := fun _ _ ↦
  (hF.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) _ _

variable [DecidableEq ι] {Φ Ψ : (ι → E) → ℂ} {r α C_G C κ : ℝ}

/-- **The linear and the cubic term of `η_E`** (Core `prop:box-denominator`, "The integral" and "The
extension"): for a real field `x` with `‖x‖_∞ ≤ 2ρ` and `4gρ ≤ r`, the exponent `-F(gx)/g²` differs
from `-D²F(0)[x, x]/2` by at most `2 C α κ D ρ g⁻¹ + 32 C_G D (gρ)³ (g² r²)⁻¹`. -/
theorem IsExponentSplitting.norm_neg_div_add_complexSecondOrderForm_le
    (h : IsExponentSplitting Φ Ψ r α C_G C κ) (hC : C * κ ≤ C_G) (hr : α + r ≤ 1)
    (j : V →L[ℝ] E) {g ρ : ℝ} (hg : 0 < g) (hρ : 0 ≤ ρ) (hgr : 4 * (g * ρ) ≤ r) {x : ι → V}
    (hx : ∀ b, ‖j (x b)‖ ≤ 2 * ρ) :
    ‖-(Φ (fun b ↦ j (g • x b)) - Ψ fun b ↦ j (g • x b)) / (g : ℂ) ^ 2 +
        complexSecondOrderForm (fun B ↦ Φ B - Ψ B) j x x / 2‖ ≤
      2 * C * α * κ * Fintype.card ι * ρ / g +
        32 * C_G * Fintype.card ι * (g * ρ) ^ 3 / (g ^ 2 * r ^ 2) := by
  have hr₀ := h.radius_pos
  have hG := h.left_nonneg
  let y : ι → E := fun b ↦ j (x b)
  have hB : (fun b ↦ j (g • x b)) = (g : ℂ) • y :=
    funext fun b ↦ (map_smul j g _).trans (algebraMap_smul ℂ g _).symm
  have hn (b) : ‖((g : ℂ) • y) b‖ ≤ 2 * (g * ρ) := by
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hg.le]
    exact (mul_le_mul_of_nonneg_left (hx b) hg.le).trans_eq (by ring)
  have hn' : ‖(g : ℂ) • y‖ ≤ 2 * (g * ρ) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 hn
  have h₁ := h.norm_fderiv_sub_zero_le ((g : ℂ) • y)
  have hc : 0 ≤ C * α * κ :=
    mul_nonneg (mul_nonneg h.right_nonneg h.size_nonneg) h.factor_nonneg
  have hs : Real.sqrt (Fintype.card ι) * Real.sqrt (∑ b, ‖((g : ℂ) • y) b‖ ^ 2) ≤
      Fintype.card ι * (2 * (g * ρ)) := by
    have : ∑ b, ‖((g : ℂ) • y) b‖ ^ 2 ≤ Fintype.card ι * (2 * (g * ρ)) ^ 2 := by
      refine (Finset.sum_le_sum fun b _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hn b) 2).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt this) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity), ← mul_assoc,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  replace h₁ := h₁.trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hs hc))
  have h₂ := h.norm_remainder_le_four_mul hC hr (B := (g : ℂ) • y) (by linarith)
  replace h₂ := h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hn' hr₀.le) 3) (by positivity))
  rw [hB]
  rw [map_smul (fderiv ℂ (fderiv ℂ fun B ↦ Φ B - Ψ B) 0), smul_apply, map_smul (fderiv ℂ
    (fderiv ℂ fun B ↦ Φ B - Ψ B) 0 y)] at h₂
  rw [complexSecondOrderForm_apply]
  change ‖_ + fderiv ℂ (fderiv ℂ fun B ↦ Φ B - Ψ B) 0 y y / 2‖ ≤ _
  set F := Φ ((g : ℂ) • y) - Ψ ((g : ℂ) • y)
  set T := fderiv ℂ (fun B ↦ Φ B - Ψ B) 0 ((g : ℂ) • y)
  set H := fderiv ℂ (fderiv ℂ fun B ↦ Φ B - Ψ B) 0 y y
  clear_value F T H
  have hg' : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg.ne'
  have key : -F / (g : ℂ) ^ 2 + H / 2 =
      -(T + (F - T - (2 : ℂ)⁻¹ • (g : ℂ) • (g : ℂ) • H)) / (g : ℂ) ^ 2 := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [key, norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hg.le,
    div_le_iff₀ (by positivity)]
  refine (norm_add_le_of_le h₁ h₂).trans_eq ?_
  field_simp
  ring

/-- **The linear and the cubic term of `η_E`** in the real case (Core `prop:box-denominator`, "The
integral"): the real part of `IsExponentSplitting.norm_neg_div_add_complexSecondOrderForm_le`. -/
theorem IsExponentSplitting.abs_neg_re_div_add_secondOrderForm_le
    (h : IsExponentSplitting Φ Ψ r α C_G C κ) (hC : C * κ ≤ C_G) (hr : α + r ≤ 1)
    (j : V →L[ℝ] E) {g ρ : ℝ} (hg : 0 < g) (hρ : 0 ≤ ρ) (hgr : 4 * (g * ρ) ≤ r) {x : ι → V}
    (hx : ∀ b, ‖j (x b)‖ ≤ 2 * ρ) :
    |-(Φ (fun b ↦ j (g • x b)) - Ψ fun b ↦ j (g • x b)).re / g ^ 2 +
        secondOrderForm (fun B ↦ Φ B - Ψ B) j x / 2| ≤
      2 * C * α * κ * Fintype.card ι * ρ / g +
        32 * C_G * Fintype.card ι * (g * ρ) ^ 3 / (g ^ 2 * r ^ 2) := by
  refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans
    (h.norm_neg_div_add_complexSecondOrderForm_le hC hr j hg hρ hgr hx))
  rw [Complex.add_re, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.neg_re,
    Complex.div_ofNat_re]
  rfl

end Form

section Integral

open GaugeGroup
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ Ψ : (ι → G.lieCSubmodule hG) → ℂ}
  {r α C_G C κ : ℝ}

omit [CompactSpace G.carrier] in
/-- The real part of `F` at the real fields `gx` is measurable on a set on which `gx` stays in the
polydisc. -/
private theorem IsExponentSplitting.measurable_indicator_re
    (h : IsExponentSplitting Φ Ψ r α C_G C κ) {g : ℝ} {T : Set (ι → LieSpace hG)}
    (hT : MeasurableSet T) (hTr : ∀ x ∈ T, ∀ b, ‖LieSpace.val (g • x b)‖ ≤ r) :
    Measurable (T.indicator fun x ↦ (Φ (fun b ↦ LieSpace.toLieC hG (g • x b)) -
      Ψ fun b ↦ LieSpace.toLieC hG (g • x b)).re) := by
  have hj : Continuous fun (x : ι → LieSpace hG) b ↦ LieSpace.toLieC hG (g • x b) :=
    continuous_pi fun b ↦ (LieSpace.toLieC hG).continuous.comp ((continuous_apply b).const_smul g)
  have hF := h.analyticOnNhd_sub.continuousOn.comp hj.continuousOn (s := T) fun x hx ↦
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg h.radius_pos.le).2 (hTr x hx))
  classical
  rw [← Set.piecewise_eq_indicator]
  exact (Complex.continuous_re.comp_continuousOn hF).measurable_piecewise continuousOn_const hT

/-- **The integral of the box** (Core `prop:box-denominator`, "The integral").  Let
`F = Φ - Φ_{1-ζ}` be real at real fields, `f` its values there, and let `H₂ = Re D²F(0)` satisfy
`κ₂ ‖δ‖₂² ≤ H₂(δ, δ) ≤ C_H ‖δ‖₂²`.  Let `c` (the Core's `M₀ ε_n`) be the radius of the cut-offs, and
suppose that the three terms of `η_E` add up to at most `1/4` and that the Gaussian mass outside the
plateau of the cut-offs is at most `1/2`.  Then the integral `𝒥` (`J`) is positive, and
`|log 𝒥| ≤ ½ d D (log 2π + max{|log κ₂|, |log C_H|}) + 1`, with `D` bonds and `d = dim 𝔤`. -/
theorem IsExponentSplitting.integral_pos_and_abs_log_le
    (h : IsExponentSplitting Φ Ψ r α C_G C κ) (hC : C * κ ≤ C_G) (hr : α + r ≤ 1)
    {f : (ι → LieSpace hG) → ℝ}
    (hf : ∀ B : ι → LieSpace hG, (∀ b, ‖LieSpace.val (B b)‖ ≤ r) →
      (f B : ℂ) = Φ (fun b ↦ LieSpace.toLieC hG (B b)) - Ψ fun b ↦ LieSpace.toLieC hG (B b))
    {κ₂ C_H : ℝ} (hκ₂ : 0 < κ₂)
    (hl : ∀ δ, κ₂ * ∑ b, ‖δ b‖ ^ 2 ≤
      secondOrderForm (fun B ↦ Φ B - Ψ B) (LieSpace.toLieC hG) δ)
    (hu : ∀ δ, secondOrderForm (fun B ↦ Φ B - Ψ B) (LieSpace.toLieC hG) δ ≤
      C_H * ∑ b, ‖δ b‖ ^ 2)
    {κs g c η : ℝ} (hκs : 0 < κs) (hκs' : κs ≤ 1) (hg : 0 < g) (hc : 0 < c) (hcr : 4 * c ≤ r)
    (hlog : 2 * c < Real.log 2)
    (hσ : ∀ X : ι → LieSpace hG, (∀ b, ‖LieSpace.val (X b)‖ ≤ 2 * c) →
      |∑ b, Real.log (haarDensity hG (X b) / haarDensityZero hG)| ≤ η)
    (hη : 2 * C * α * κ * Fintype.card ι * (c / g) / g +
      32 * C_G * Fintype.card ι * c ^ 3 / (g ^ 2 * r ^ 2) + η ≤ 1 / 4)
    (htail : 2 * (finrank ℝ (LieSpace hG) : ℝ) * Fintype.card ι *
      Real.exp (-(κ₂ * (c / g) ^ 2 / (2 * N * finrank ℝ (LieSpace hG)))) ≤ 1 / 2)
    {J : ℝ} (hJ : J = ∫ B : ι → LieSpace hG,
      (∏ b, softChiReal κs (‖LieSpace.val (g • B b)‖ / c)) * Real.exp (-f (g • B) / g ^ 2) *
        ∏ b, haarDensity hG (g • B b) / haarDensityZero hG) :
    0 < J ∧ |Real.log J| ≤ 1 / 2 * (finrank ℝ (LieSpace hG) : ℝ) * Fintype.card ι *
      (Real.log (2 * Real.pi) + max |Real.log κ₂| |Real.log C_H|) + 1 := by
  let Q := secondOrderForm (fun B ↦ Φ B - Ψ B) (LieSpace.toLieC hG)
  have hQ : Measurable Q := (QuadraticMap.continuous_of_finiteDimensional Q).measurable
  let k (x : ι → LieSpace hG) : ℝ := ∏ b, softChiReal κs (‖LieSpace.val (g • x b)‖ / c)
  let e (x : ι → LieSpace hG) : ℝ := -(f (g • x)) / g ^ 2 + Q x / 2 +
    ∑ b, Real.log (haarDensity hG (g • x b) / haarDensityZero hG)
  -- The support of the cut-offs, a closed set on which the exponent is continuous.
  let T : Set (ι → LieSpace hG) := {x | ∀ b, ‖LieSpace.val (g • x b)‖ ≤ 2 * c}
  have hv (b : ι) : Continuous fun x : ι → LieSpace hG ↦ LieSpace.val (g • x b) :=
    LieSpace.continuous_val.comp ((continuous_apply b).const_smul g)
  have hT : MeasurableSet T := by
    simp only [T, Set.ofPred_forall]
    exact MeasurableSet.iInter fun b ↦ measurableSet_le (hv b).norm.measurable measurable_const
  have hkT (x) (hx : k x ≠ 0) : x ∈ T := fun b ↦
    (norm_lt_of_prod_softChiReal_ne_zero (B := fun b ↦ LieSpace.val (g • x b)) hκs hc hx b).le.trans
      (mul_le_mul_of_nonneg_right (by linarith) hc.le)
  have hk : Measurable k := Finset.measurable_prod _ fun b _ ↦
    (continuous_softChiReal κs).measurable.comp ((hv b).norm.measurable.div_const c)
  have hfT (x) (hx : x ∈ T) : (Φ (fun b ↦ LieSpace.toLieC hG (g • x b)) -
      Ψ fun b ↦ LieSpace.toLieC hG (g • x b)).re = f (g • x) := by
    rw [← Complex.ofReal_re (f (g • x)), hf (g • x) fun b ↦ (hx b).trans (by linarith)]
    rfl
  have he : Measurable (T.indicator e) := by
    have hw : Measurable fun x : ι → LieSpace hG ↦
        ∑ b, Real.log (haarDensity hG (g • x b) / haarDensityZero hG) :=
      Finset.measurable_sum _ fun b _ ↦ Real.measurable_log.comp
        (((measurable_haarDensity hG).comp ((continuous_apply b).const_smul g).measurable).div_const
          _)
    have hu' := h.measurable_indicator_re hT fun x hx b ↦ (hx b).trans (by linarith)
    have hm := (((hu'.neg.div_const (g ^ 2)).add (hQ.div_const 2)).add hw).indicator hT
    refine (congrArg Measurable (Set.indicator_congr fun x hx ↦ ?_)).mpr hm
    simp only [e, Pi.add_apply, Pi.neg_apply, Set.indicator_of_mem hx, hfT x hx]
  have heT (x) (hx : k x ≠ 0) : |T.indicator e x| ≤ 1 / 4 := by
    have hxT := hkT x hx
    rw [Set.indicator_of_mem hxT]
    have h₁ := h.abs_neg_re_div_add_secondOrderForm_le hC hr (LieSpace.toLieC hG) hg
      (ρ := c / g) (by positivity) (by rwa [mul_div_cancel₀ _ hg.ne']) (x := x) fun b ↦ by
        have := hxT b
        rw [map_smul, norm_smul, Real.norm_of_nonneg hg.le] at this
        rw [← mul_div_assoc, le_div_iff₀' hg]
        exact this
    rw [mul_div_cancel₀ _ hg.ne'] at h₁
    rw [hfT x hxT] at h₁
    exact (abs_add_le _ _).trans ((add_le_add h₁ (hσ (g • x) hxT)).trans hη)
  let A : Set (ι → LieSpace hG) := {x | ∀ b, ‖LieSpace.val (x b)‖ ≤ c / g}
  have hA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun b ↦ measurableSet_le
      (LieSpace.continuous_val.comp (continuous_apply b)).norm.measurable measurable_const
  have hJ' : J = ∫ x, k x * Real.exp (-Q x / 2 + T.indicator e x) := by
    refine hJ.trans (integral_congr_ae (.of_forall fun x ↦ ?_))
    by_cases hx : k x = 0
    · change k x * _ * _ = k x * _
      rw [hx, zero_mul, zero_mul, zero_mul]
    · have hxT := hkT x hx
      have hpos (b : ι) : 0 < haarDensity hG (g • x b) / haarDensityZero hG :=
        div_pos (haarDensity_pos ((mem_chartBall hG).2 ((hxT b).trans_lt hlog)))
          (haarDensityZero_pos hG)
      change k x * _ * _ = k x * _
      rw [Set.indicator_of_mem hxT, mul_assoc, ← Real.exp_log (Finset.prod_pos fun b _ ↦ hpos b),
        Real.log_prod fun b _ ↦ (hpos b).ne', ← Real.exp_add]
      congr 2
      simp only [e]
      ring
  rw [hJ']
  refine ProbabilityTheory.integral_cutoff_mul_exp_neg_half_add_pi_pos_and_abs_log_le_add_one hκ₂ hl
    hu hk he hA (fun x ↦ ⟨?_, ?_⟩) (fun x hx ↦ ?_) heT
    ((LieSpace.measureReal_compl_forall_norm_val_le_gaussianOfForm_le hκ₂ hl
      (by positivity)).trans htail) (by norm_num) ?_
  · exact Finset.prod_nonneg fun b _ ↦ softChiReal_nonneg _ _
  · exact Finset.prod_le_one₀ (fun b _ ↦ softChiReal_nonneg _ _) fun b _ ↦ softChiReal_le_one _ _
  · refine Finset.prod_eq_one fun b _ ↦ softChiReal_eq_one hκs ?_
    rw [map_smul, norm_smul, Real.norm_of_nonneg hg.le, div_le_one hc]
    exact (le_div_iff₀' hg).1 (hx b)
  · have : Real.log (1 - 1 / 2) = -Real.log 2 := by rw [← Real.log_inv]; norm_num
    linarith [Real.log_two_lt_d9]

end Integral

end CoreLean.WilsonLoop
