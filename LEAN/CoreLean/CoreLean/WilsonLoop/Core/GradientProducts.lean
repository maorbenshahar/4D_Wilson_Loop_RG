module

public import CoreLean.CubicBound
public import CoreLean.WilsonLoop.Core.CurvatureDefectReal
public import CoreLean.WilsonLoop.Core.TwoLatticeProducts
public import CoreLean.WilsonLoop.GaugeGroup.Adjoint
import CoreLean.GridOps
import CoreLean.JacF
import CoreLean.VertexWeakTools
import CoreLean.WilsonLoop.Core.CovariantLinearMaps
import CoreLean.WilsonLoop.GaugeGroup.AdUnitary
import CoreLean.WilsonLoop.Lattice.Form1SupNorm
import BakerCampbellHausdorff.ExpTaylor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Local curvature products in the gradients of two runs

## Main definitions and statements

`gradientCoeff` and `hessCommCoeff` act on the same two plaquettes per transverse
direction. `gradAction_sub_Ds2` and `hessOp'_eq_products` identify the products.
`norm_gradientCoeff_expansion` controls the linearisation in a flat gauge.

## Implementation notes

Both products use the orientation `νμ` of `Ds2`. Reversing the plane reverses the
order of the four signed exponents and negates the curvature. The Hessian calculation
collects the terms of `hessBilCommPart` against a test field before shifting the sums.

## References

Supplement `prop:two-run-gradients`, `eq:gradient-products`, `eq:local-form-product`.
Core `lem:cubic-gradient`, `eq:current`, `lem:hessian`, `eq:hessian-form`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset BakerCampbellHausdorff NormedSpace

namespace CoreLean.WilsonLoop

open LatticePaths RelativeAverage

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Op" => (Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ)

/-- Core `lem:cubic-gradient`. The argument of `Eop` already includes the factor `i`. -/
theorem Eop_eq_integral (Z : Mat) :
    Eop Z = ∫ t in (0 : ℝ)..1, exp (t • ad ℂ Z) := by
  let T := ad ℂ Z
  let f (k : ℕ) := (k.factorial : ℂ)⁻¹ • T ^ k
  have h : HasSum (fun k ↦ ∫ t in (0 : ℝ)..1, t ^ k • f k)
      (∫ t in (0 : ℝ)..1, exp (t • T)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun k t ↦ t ^ k • f k) (fun k _ ↦ ‖f k‖)
      (fun k ↦ (by fun_prop : Continuous fun t : ℝ ↦ t ^ k • f k).aestronglyMeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun t ht ↦ ?_)
      (Filter.Eventually.of_forall fun _ _ ↦ norm_expSeries_summable' (𝕂 := ℂ) T)
      intervalIntegrable_const (Filter.Eventually.of_forall fun t _ ↦ ?_)
    · rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_smul, norm_pow, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)
    · simpa only [f, smul_pow, smul_comm (t ^ _)] using
        exp_series_hasSum_exp' (𝕂 := ℂ) (t • T)
  refine (hasSum_expSubOneDiv (𝕂 := ℂ) T).unique (h.congr_fun fun k ↦ ?_)
  rw [intervalIntegral.integral_smul_const, integral_pow]
  simp [f, ← Complex.coe_smul, smul_smul, Nat.factorial_succ, mul_comm]

/-- The two coefficients of Supplement `eq:gradient-products`, with `true` for the
plaquette based one step back, `false` for the one at the given site. -/
def gradientCoeff (a : ℂ) (U : Config N n) (A : Form1 N n) (μ ν : Fin 4) (x : Site n)
    (back : Bool) : Op :=
  let E := Eop (-((Complex.I * a) • A μ x))
  let y := x - unit n ν
  if back then a⁻¹ • (E * AdL (expMul a A U ν y)⁻¹ - AdL (U ν y)⁻¹)
  else -a⁻¹ • (E - 1)

/-- The sum over the six terms at a bond in Supplement `eq:local-form-product`. -/
def bondProduct (c : Fin 4 → Fin 4 → Site n → Bool → Op) (R : Form2 N n) : Form1 N n :=
  fun μ x ↦ ∑ ν, if ν ≠ μ then
    c μ ν x true (R ν μ (x - unit n ν)) + c μ ν x false (R ν μ x) else 0

/-- Supplement `eq:gradient-products` with Core `eq:current`. -/
theorem gradAction_sub_Ds2 [NeZero N] (a : ℂ) (hG : G.LieInput) (U : Config N n)
    (A : Form1 N n) :
    gradAction a hG U A - Ds2 a U (curv a hG (expMul a A U)) =
      bondProduct (gradientCoeff a U A) (curv a hG (expMul a A U)) := by
  funext μ x
  simp only [Pi.sub_apply, gradAction, current, Ds2, bondProduct, map_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · simp only [Dbw, gradientCoeff, Config.val, Bool.false_eq_true, ↓reduceIte, map_smul,
      map_sub, smul_apply, sub_apply,
      mul_apply_eq_comp, one_apply_eq_self, AdL_apply, neg_apply, neg_smul, smul_sub]
    abel
  · simp

/-- The action terms of Supplement `eq:gradient-representation`. The moved field
`A` and the argument `A'` of the Hessian are independent. -/
theorem gradAction_sub_current_sub_hessOp [NeZero n] [NeZero N] (a : ℂ) (hG : G.LieInput)
    (U : Config N n) (A A' : Form1 N n) :
    gradAction a hG U A - current a hG U - hessOp a hG U A' =
      Ds2 a U (curv a hG (expMul a A U) - curv a hG U - D1 a U A') +
        bondProduct (gradientCoeff a U A) (curv a hG (expMul a A U)) - hessOp' a hG U A' := by
  rw [← gradAction_sub_Ds2]
  simp only [← Ds2LinearMap_apply, map_sub, current, hessOp]
  abel

/-- Supplement `eq:local-form-product`. Each direction has three transverse directions
and two offsets. -/
abbrev GradientIndex := Σ μ : Fin 4, {ν : Fin 4 // ν ≠ μ} × Bool

/-- Offset of a term of Supplement `eq:gradient-products` in lattice units. -/
def GradientIndex.offset (i : GradientIndex) : Fin 4 → ℤ :=
  if i.2.2 then Pi.single i.2.1.1 (-1) else 0

/-- The offsets lie in the unit box of Supplement `eq:local-form-product`. -/
theorem GradientIndex.bound (i : GradientIndex) (ρ : Fin 4) : |i.offset ρ| ≤ 1 := by
  unfold GradientIndex.offset
  split
  · exact GridMaps.abs_single_le_one _ _ (by norm_num)
  · simp

/-- Size of the family in Supplement `prop:two-run-gradients`. -/
theorem card_gradientIndex : Fintype.card GradientIndex = 24 := by
  simp [GradientIndex, Fintype.card_sigma, Fintype.card_subtype_compl]

/-- Supplement `eq:local-form-product` with the same 24 triples in both products. -/
theorem bondProduct_eq_sum [NeZero n] (c : Fin 4 → Fin 4 → Site n → Bool → Op) (R : Form2 N n)
    (μ : Fin 4) (x : Site n) :
    bondProduct c R μ x = ∑ i : GradientIndex with i.1 = μ,
      ((c i.1 i.2.1.1 x i.2.2).toLinearMap.restrictScalars ℝ)
        (R i.2.1.1 i.1 (ofs x i.offset)) := by
  rw [sum_filter, Fintype.sum_sigma]
  simp only [← ite_sum_zero, sum_ite_eq', mem_univ, ↓reduceIte, Fintype.sum_prod_type,
    Fintype.sum_bool, GradientIndex.offset, Bool.false_eq_true, ofs_zero,
    ← GridMaps.sub_unit_eq_ofs]
  rw [bondProduct, ← sum_filter]
  exact sum_subtype _ (p := fun ν ↦ ν ≠ μ) (by simp) _

/-- The common triples of Supplement `eq:local-form-product` on either lattice. -/
def GradientIndex.shift (i : GradientIndex) : ProductShift :=
  ⟨i.1, i.2.1.1, i.1, i.2.1.2, i.offset, i.bound⟩

/-- Both products have the form required by Supplement `lem:two-lattice-products`. -/
theorem bondProduct_eq_localFormProduct [NeZero n]
    (c : Fin 4 → Fin 4 → Site n → Bool → Op) (R : Form2 N n) :
    bondProduct c R = localFormProduct GradientIndex.shift
      (fun i x ↦ (c i.1 i.2.1.1 x i.2.2).toLinearMap.restrictScalars ℝ) R := by
  funext μ x
  exact bondProduct_eq_sum c R μ x

variable {U : Config N n} {A : Form1 N n} {a : ℝ}

/-- Real data give real coefficients in Supplement `eq:gradient-products`. -/
theorem gradientCoeff_mem_lie (hG : G.LieInput) (a : ℝ)
    (hU : ∀ μ x, U μ x ∈ G.carrier) (hA : ∀ μ x, A μ x ∈ G.lie)
    (μ ν : Fin 4) (x : Site n) (b : Bool) {Z : Mat} (hZ : Z ∈ G.lie) :
    gradientCoeff a U A μ ν x b Z ∈ G.lie := by
  have hE {Y : Mat} (hy : Y ∈ G.lie) : Eop (-((Complex.I * a) • A μ x)) Y ∈ G.lie := by
    let T := ad ℂ (-((Complex.I * a) • A μ x))
    have hp (k : ℕ) : (T ^ k) Y ∈ G.lie := by
      induction k with
      | zero => simpa using hy
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]
        change (ad ℂ (-((Complex.I * a) • A μ x))) ((T ^ k) Y) ∈ _
        rw [ad_neg, ad_smul, neg_apply, smul_apply, mul_comm Complex.I, mul_smul]
        exact G.neg_mem_lie (G.smul_mem_lie (hG.bracket_mem _ (hA μ x) _ ih) a)
    have hs := (hasSum_expSubOneDiv (𝕂 := ℂ) T).mapL (ContinuousLinearMap.apply ℂ Mat Y)
    refine (G.lieSubmodule hG).isClosed_of_finiteDimensional.mem_of_tendsto
      hs.tendsto_sum_nat (Filter.Eventually.of_forall fun m ↦ (G.lieSubmodule hG).sum_mem ?_)
    intro k _
    simp only [ContinuousLinearMap.apply_apply, smul_apply]
    simpa using G.smul_mem_lie (hp k) (k.succ.factorial : ℝ)⁻¹
  unfold gradientCoeff
  dsimp only
  split
  · rw [smul_apply, ← Complex.ofReal_inv]
    refine G.smul_mem_lie (hG.sub_mem (hE (G.Ad_mem_lie (G.carrier.inv_mem ?_) hZ))
      (G.Ad_mem_lie (G.carrier.inv_mem (hU _ _)) hZ)) _
    exact G.carrier.mul_mem ((hA _ _).2 a) (hU _ _)
  · rw [smul_apply, ← Complex.ofReal_inv, ← Complex.ofReal_neg]
    exact G.smul_mem_lie (hG.sub_mem (hE hZ) hZ) _

private theorem exp_ad_eq_AdL (Z : Mat) : exp (ad ℂ Z) = AdL (expU Z) := by
  ext1 Z'
  rw [exp_ad_apply, AdL_apply, Ad, expU_inv, expU_val, expU_val]

private theorem unitary_move {X : Mat} (h : IsSelfAdjoint X) (s : ℝ) :
    IsU (expU ((Complex.I * s) • X)) := by
  rw [mul_smul, Complex.coe_smul]
  exact isU_expU_I_smul (IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff]) h)

/-- First-order bounds for the two maps of Supplement `prop:two-run-gradients`.
The integral average gains a factor of two in the first estimate. -/
theorem norm_Eop_AdL_bounds (ha : 0 < a) {X : Mat} (h : IsSelfAdjoint X)
    {M : ℝ} (hm : ‖X‖ ≤ M) :
    ‖Eop (-((Complex.I * a) • X)) - 1‖ ≤ a * M ∧
    ‖Eop (-((Complex.I * a) • X)) - 1 + (a : ℂ) • (Complex.I / 2) • ad ℂ X‖ ≤
      2 * (a * M) ^ 2 ∧
    ‖AdL (expU (-((Complex.I * a) • X))) - 1‖ ≤ 2 * (a * M) ∧
    ‖AdL (expU (-((Complex.I * a) • X))) - 1 + (a : ℂ) • Complex.I • ad ℂ X‖ ≤
      2 * (a * M) ^ 2 := by
  let T := ad ℂ (-((Complex.I * a) • X))
  have ht : ‖T‖ ≤ 2 * (a * M) := by
    refine (norm_ad_le (𝕂 := ℂ) _).trans ?_
    rw [norm_neg, norm_smul, norm_mul, Complex.norm_I, Complex.norm_of_nonneg ha.le, one_mul]
    gcongr
  have hc (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) : ‖exp (t • T)‖ ≤ 1 := by
    have e : t • T = ad ℂ ((Complex.I * ((-t * a : ℝ) : ℂ)) • X) := by
      unfold T
      rw [← Complex.coe_smul, ← ad_smul, smul_neg, smul_smul, ← neg_smul]
      push_cast
      ring_nf
    rw [e, exp_ad_eq_AdL]
    exact norm_AdL_le_one (unitary_move h _)
  let R (k : ℕ) := ∫ t in (0 : ℝ)..1, (1 - t) ^ k • exp (t • T)
  have hr (k : ℕ) : ((k : ℝ) + 1) * ‖R k‖ ≤ 1 := by
    simpa only [expRem, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < k + 1), R] using norm_expRem_le_one k T hc
  have h₀ : Eop (-((Complex.I * a) • X)) = R 0 := by simp [R, T, Eop_eq_integral]
  have h₁ : R 0 - 1 = T * R 1 := by
    simpa [R, sub_eq_iff_eq_add', add_comm] using smul_integral_pow_smul_exp 0 T
  have h₂ : R 1 - (2 : ℂ)⁻¹ • (1 : Op) = (2 : ℂ)⁻¹ • (T * R 2) := by
    have e : (2 : ℂ) • R 1 = 1 + T * R 2 := by
      simpa [R, two_smul, one_add_one_eq_two] using smul_integral_pow_smul_exp 1 T
    rw [← sub_eq_of_eq_add' e, smul_sub, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  have hr₁ : ‖R 1‖ ≤ 1 / 2 := by have h := hr 1; norm_num at h; linarith
  have hr₂ : ‖R 2‖ ≤ 1 := by have h := hr 2; norm_num at h; linarith
  have he : ‖R 0 - 1‖ ≤ a * M := by
    rw [h₁]
    exact (norm_mul_le_of_le ht hr₁).trans (by linarith)
  have hd : (a : ℂ) • Complex.I • ad ℂ X = -T := by
    unfold T
    rw [ad_neg, ad_smul, neg_neg, smul_smul, mul_comm]
  rw [h₀, ← exp_ad_eq_AdL, hd]
  change _ ∧ _ ∧ ‖exp T - 1‖ ≤ _ ∧ ‖exp T - 1 + -T‖ ≤ _
  have hx : exp T - 1 = T * R 0 := by simpa [R] using (mul_integral_exp_smul T).symm
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [h₁, show (a : ℂ) • (Complex.I / 2) • ad ℂ X = -(T * ((2 : ℂ)⁻¹ • 1)) by
        rw [mul_smul_comm, mul_one, ← smul_neg, ← hd]; module,
      ← sub_eq_add_neg, ← mul_sub, h₂]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    have ht' := norm_mul_le_of_le ht hr₂
    have hm' := (norm_nonneg _).trans hm
    exact (mul_le_mul ht (mul_le_mul_of_nonneg_left ht' (by norm_num)) (by positivity)
      (by positivity)).trans (by linarith)
  · rw [hx]
    exact (norm_mul_le_of_le ht (show ‖R 0‖ ≤ 1 by simpa using hr 0)).trans (by simp)
  · rw [hx, ← sub_eq_add_neg, show T * R 0 - T = T * (R 0 - 1) by rw [mul_sub, mul_one]]
    exact (norm_mul_le_of_le ht he).trans (by linarith)

private theorem norm_inverse_error {V : GLN} (hV : IsU V) :
    ‖AdL V⁻¹ - 1‖ ≤ ‖AdL V - 1‖ := by
  have e : AdL V⁻¹ - 1 = AdL V⁻¹ * (1 - AdL V) := by
    rw [mul_sub, mul_one, JacZ.AdL_mul, inv_mul_cancel, JacF.AdL_one]
  rw [e]
  simpa only [one_mul, norm_sub_rev (1 : Op)] using
    norm_mul_le_of_le (norm_AdL_le_one hV.inv) (le_refl ‖(1 : Op) - AdL V‖)

private theorem scaled_back (ha : 0 < a) (U : Config N n) (A : Form1 N n)
    (μ ν : Fin 4) (x : Site n) :
    (a : ℂ) • gradientCoeff a U A μ ν x true =
      (Eop (-((Complex.I * a) • A μ x)) - 1) * AdL (expMul a A U ν (x - unit n ν))⁻¹ +
      AdL (U ν (x - unit n ν))⁻¹ *
        (AdL (expU (-((Complex.I * a) • A ν (x - unit n ν)))) - 1) := by
  simp only [gradientCoeff, ↓reduceIte, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne'),
    sub_mul, one_mul, mul_sub, mul_one, JacZ.AdL_mul, expMul, mul_inv_rev, expU_inv]
  abel

private theorem scaled_base (ha : 0 < a) (U : Config N n) (A : Form1 N n)
    (μ ν : Fin 4) (x : Site n) :
    (a : ℂ) • gradientCoeff a U A μ ν x false = -(Eop (-((Complex.I * a) • A μ x)) - 1) := by
  simp [gradientCoeff, smul_neg, neg_smul, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne')]

section Bounds

variable [NeZero n]

/-- Supplement `eq:gradient-products`. Unitary transports allow arbitrary field size. -/
theorem norm_gradientCoeff_le (ha : 0 < a) (hU : U.IsGaugeField)
    (hA : ∀ μ x, IsSelfAdjoint (A μ x)) (μ ν : Fin 4) (x : Site n) (b : Bool) :
    ‖gradientCoeff a U A μ ν x b‖ ≤ 6 * ‖A‖ := by
  let y := x - unit n ν
  have hm := Form1.norm_apply_le A
  obtain ⟨he, _, _, _⟩ := norm_Eop_AdL_bounds ha (hA μ x) (hm μ x)
  obtain ⟨_, _, hd, _⟩ := norm_Eop_AdL_bounds ha (hA ν y) (hm ν y)
  have hv : IsU (U ν y) := hU ν y
  have ht : IsU (expMul a A U ν y) := (unitary_move (hA ν y) a).mul hv
  apply le_of_mul_le_mul_left _ ha
  rw [← Complex.norm_of_nonneg ha.le, ← norm_smul, Complex.norm_of_nonneg ha.le]
  cases b
  · rw [scaled_base ha, norm_neg]
    linarith [mul_nonneg ha.le (norm_nonneg A)]
  · rw [scaled_back ha]
    refine (norm_add_le _ _).trans ((add_le_add
      (norm_mul_le_of_le he (norm_AdL_le_one ht.inv))
      (norm_mul_le_of_le (norm_AdL_le_one hv.inv) hd)).trans ?_)
    linarith [mul_nonneg ha.le (norm_nonneg A)]

/-- The two first-order approximations in Supplement `prop:two-run-gradients`,
with the flatness error at the incoming bond explicit. -/
theorem norm_gradientCoeff_expansion (ha : 0 < a) (hU : U.IsGaugeField)
    (hA : ∀ μ x, IsSelfAdjoint (A μ x)) (μ ν : Fin 4) (x : Site n) {ε : ℝ}
    (hu : ‖AdL (U ν (x - unit n ν)) - 1‖ ≤ ε)
    (hw : ‖AdL (expMul a A U ν (x - unit n ν)) - 1‖ ≤ ε) :
    ‖gradientCoeff a U A μ ν x true + (Complex.I / 2) • ad ℂ (A μ x) +
      Complex.I • ad ℂ (A ν (x - unit n ν))‖ +
    ‖gradientCoeff a U A μ ν x false - (Complex.I / 2) • ad ℂ (A μ x)‖ ≤
      8 * (a * ‖A‖ ^ 2 + ε * ‖A‖) := by
  let y := x - unit n ν
  have hm := Form1.norm_apply_le A
  obtain ⟨he, he', _, _⟩ := norm_Eop_AdL_bounds ha (hA μ x) (hm μ x)
  obtain ⟨_, _, hd, hd'⟩ := norm_Eop_AdL_bounds ha (hA ν y) (hm ν y)
  have hv : IsU (U ν y) := hU ν y
  have ht : IsU (expMul a A U ν y) := (unitary_move (hA ν y) a).mul hv
  have hi := (norm_inverse_error hv).trans hu
  have hj := (norm_inverse_error ht).trans hw
  apply le_of_mul_le_mul_left _ ha
  rw [mul_add, ← Complex.norm_of_nonneg ha.le, ← norm_smul, ← norm_smul,
    Complex.norm_of_nonneg ha.le, smul_add, smul_add, smul_sub, scaled_base ha, scaled_back ha,
    ← neg_add', norm_neg]
  have decomp (E W V D X Y : Op) :
      E * W + V * D + X + Y = (E + X) + (D + Y) + (E * (W - 1) + (V - 1) * D) := by
    rw [mul_sub, sub_mul, mul_one, one_mul]
    abel
  rw [decomp]
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add he' hd'))
    ((norm_add_le _ _).trans (add_le_add (norm_mul_le_of_le he hj)
      (norm_mul_le_of_le hi hd))))) he').trans ?_
  have hε := (norm_nonneg _).trans hu
  linarith only [show 0 ≤ a ^ 2 * ‖A‖ ^ 2 by positivity, show 0 ≤ a * ε * ‖A‖ by positivity]

end Bounds

/-- Signed sum of the other three exponents in Core `eq:product-exponents`, read in
the order `3,4,1,2` in the plane `νμ`. For the bond at the first corner the sign of
its own exponent is included here. The argument `y` is the plaquette base. -/
def hessSignedSum (U : Config N n) (A : Form1 N n) (μ ν : Fin 4) (y : Site n)
    (back : Bool) : Mat :=
  let T := Ad (U μ y) (A ν (y + unit n μ))
  if back then A ν y - T - A μ y
  else T + A ν y + Ad (U ν y) (A μ (y + unit n ν))

/-- The coefficient of the curvature at one incidence in Supplement
`prop:two-run-gradients`. The site is the first corner of the plaquette. -/
def commAtCorner (U : Config N n) (A : Form1 N n) (μ ν : Fin 4) (y : Site n)
    (back : Bool) : Op :=
  -(Complex.I / 2) • ((if back then AdL (U ν y)⁻¹ else 1) *
    ad ℂ (hessSignedSum U A μ ν y back))

/-- Supplement `prop:two-run-gradients`, commutator coefficient at a bond. -/
def hessCommCoeff (U : Config N n) (A : Form1 N n) (μ ν : Fin 4) (x : Site n)
    (back : Bool) : Op :=
  commAtCorner U A μ ν (if back then x - unit n ν else x) back

private theorem signed_mem {P : Set (Matrix (Fin N) (Fin N) ℂ)}
    (add : ∀ {X Y}, X ∈ P → Y ∈ P → X + Y ∈ P)
    (sub : ∀ {X Y}, X ∈ P → Y ∈ P → X - Y ∈ P)
    (hu : ∀ μ x, ∀ {X}, X ∈ P → Ad (U μ x) X ∈ P) (ha : ∀ μ x, A μ x ∈ P)
    (μ ν : Fin 4) (y : Site n) (b : Bool) : hessSignedSum U A μ ν y b ∈ P := by
  cases b
  · exact add (add (hu _ _ (ha _ _)) (ha _ _)) (hu _ _ (ha _ _))
  · exact sub (sub (ha _ _) (hu _ _ (ha _ _))) (ha _ _)

private theorem corner_apply (U : Config N n) (A : Form1 N n) (μ ν : Fin 4)
    (y : Site n) (b : Bool) (Z : Mat) :
    commAtCorner U A μ ν y b Z =
      -(Complex.I / 2) • (if b then Ad (U ν y)⁻¹ (brk (hessSignedSum U A μ ν y b) Z)
        else brk (hessSignedSum U A μ ν y b) Z) := by
  cases b <;> rfl

/-- Real Lie-algebra preservation of the commutator in `prop:two-run-gradients`. -/
theorem hessCommCoeff_mem_lie (hG : G.LieInput)
    (hU : ∀ μ x, U μ x ∈ G.carrier) (hA : ∀ μ x, A μ x ∈ G.lie)
    (μ ν : Fin 4) (x : Site n) (b : Bool) {Z : Mat} (hZ : Z ∈ G.lie) :
    hessCommCoeff U A μ ν x b Z ∈ G.lie := by
  unfold hessCommCoeff
  generalize (if b then x - unit n ν else x) = y
  have hs := signed_mem (P := G.lie) (fun h k ↦ hG.add_mem _ h _ k) hG.sub_mem
    (fun ρ z _ h ↦ G.Ad_mem_lie (hU ρ z) h) hA μ ν y b
  have hb : -(Complex.I / 2) • brk (hessSignedSum U A μ ν y b) Z ∈ G.lie := by
    rw [neg_smul, div_eq_inv_mul, mul_smul, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_inv]
    exact G.neg_mem_lie (G.smul_mem_lie (hG.bracket_mem _ hs _ hZ) _)
  rw [corner_apply]
  split
  · rw [← Ad_smul]
    exact G.Ad_mem_lie (G.carrier.inv_mem (hU _ _)) hb
  · exact hb

/-- The factor three counts the other exponents in Core `eq:product-exponents`. -/
theorem norm_hessCommCoeff_le [NeZero n] (hU : U.IsGaugeField) (A : Form1 N n)
    (μ ν : Fin 4) (x : Site n) (b : Bool) :
    ‖hessCommCoeff U A μ ν x b‖ ≤ 3 * ‖A‖ := by
  unfold hessCommCoeff
  generalize (if b then x - unit n ν else x) = y
  have hm := Form1.norm_apply_le A
  have ht (ρ σ) : ‖Ad (U ρ y) (A σ (y + unit n ρ))‖ ≤ ‖A‖ := by
    rw [← AdL_apply, norm_AdL_apply (hU ρ y)]
    exact hm _ _
  have hs : ‖hessSignedSum U A μ ν y b‖ ≤ 3 * ‖A‖ := by
    unfold hessSignedSum
    split
    · exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
        (add_le_add (hm _ _) (ht _ _))) (hm _ _)).trans (by linarith))
    · exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
        (add_le_add (ht _ _) (hm _ _))) (ht _ _)).trans (by linarith))
  have hd := (norm_ad_le (𝕂 := ℂ) _).trans (mul_le_mul_of_nonneg_left hs zero_le_two)
  rw [commAtCorner, norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
  split
  · have hv : IsU (U ν y) := hU _ _
    linarith only [norm_mul_le_of_le (norm_AdL_le_one hv.inv) hd]
  · rw [one_mul]
    linarith only [hd]

private def cornerBracket (U : Config N n) (A B : Form1 N n) (μ ν : Fin 4) (y : Site n) :=
  brk (B μ y) (hessSignedSum U A μ ν y false) +
    brk (Ad (U ν y) (B μ (y + unit n ν))) (hessSignedSum U A μ ν y true)

private theorem commPBil_eq_corners (U : Config N n) (A B : Form1 N n)
    (μ ν : Fin 4) (y : Site n) :
    commPBil (pexp B U ν μ y) (pexp A U ν μ y) =
      (2 : ℂ)⁻¹ • (cornerBracket U A B ν μ y - cornerBracket U A B μ ν y) := by
  simp only [commPBil, plaqPairs, pexp, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, Matrix.cons_val, cornerBracket, hessSignedSum, ↓reduceIte,
    Bool.false_eq_true, Ad_neg, brk, neg_mul, mul_neg, add_mul, mul_add, sub_mul, mul_sub]
  congr 1
  abel

private def cornerPair (a : ℂ) (U : Config N n) (A B : Form1 N n) (R : Form2 N n)
    (μ ν : Fin 4) (y : Site n) : ℂ :=
  a ^ 4 * ntr (B μ y * commAtCorner U A μ ν y false (R ν μ y)) +
    a ^ 4 * ntr (B μ (y + unit n ν) * commAtCorner U A μ ν y true (R ν μ y))

private theorem pair1_eq_corners [NeZero n] (a : ℂ) (U : Config N n) (A B : Form1 N n)
    (R : Form2 N n) :
    pair1 a B (bondProduct (hessCommCoeff U A) R) =
      ∑ x, ∑ μ, ∑ ν, if ν ≠ μ then cornerPair a U A B R μ ν x else 0 := by
  simp only [pair1, pair0, bondProduct, mul_sum, ntr_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [sum_comm, sum_comm (f := fun x ν ↦ if ν ≠ μ then cornerPair a U A B R μ ν x else 0)]
  refine sum_congr rfl fun ν _ ↦ ?_
  by_cases h : ν ≠ μ
  · simp only [ite_eq_left h, ↓reduceIte, hessCommCoeff, Bool.false_eq_true, cornerPair, mul_add,
      ntr_add', sum_add_distrib]
    rw [add_comm]
    refine congrArg (_ + ·) (Fintype.sum_equiv (Equiv.subRight (unit n ν)) _ _ ?_)
    intro x
    simp
  · simp [h, ntr]

private theorem signed_mem_lieC (hG : G.LieInput)
    (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) (hA : ∀ μ x, A μ x ∈ G.lieC)
    (μ ν : Fin 4) (y : Site n) (b : Bool) : hessSignedSum U A μ ν y b ∈ G.lieC := by
  exact signed_mem (P := G.lieC) (G.lieCSubmodule hG).add_mem (G.lieCSubmodule hG).sub_mem
    (fun ρ z _ h ↦ G.Ad_mem_lieC_of_mem_lieCStabilizer (hU ρ z) h) hA μ ν y b

private theorem trace_corners [NeZero N] (hG : G.LieInput) {a : ℂ} (ha : a ≠ 0)
    (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) (hA : ∀ μ x, A μ x ∈ G.lieC)
    {B : Form1 N n} (hB : ∀ μ x, B μ x ∈ G.lieC) (μ ν : Fin 4) (y : Site n) :
    cornerPair a U A B (curv a hG U) μ ν y =
      -(Complex.I / 2) * a ^ 2 * ntr (cornerBracket U A B μ ν y * imW (plaq U ν μ y)) := by
  have hb : cornerBracket U A B μ ν y ∈ G.lieC :=
    (G.lieCSubmodule hG).add_mem
      (GaugeGroup.commutator_mem_lieC hG (hB _ _) (signed_mem_lieC hG hU hA _ _ _ _))
      (GaugeGroup.commutator_mem_lieC hG
        (G.Ad_mem_lieC_of_mem_lieCStabilizer (hU _ _) (hB _ _))
        (signed_mem_lieC hG hU hA _ _ _ _))
  simp only [cornerPair, corner_apply, Bool.false_eq_true, ↓reduceIte, mul_smul_comm,
    ntr_smul, ← ntr_Ad_mul, ← ntr_brk_mul, ← mul_add, ← ntr_add', ← add_mul]
  rw [← cornerBracket, curv, mul_smul_comm, ntr_smul, ntr_mul_proj hG hb]
  field_simp

private theorem hessProduct_mem (hG : G.LieInput) (a : ℂ)
    (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) (hA : ∀ μ x, A μ x ∈ G.lieC)
    (μ : Fin 4) (x : Site n) :
    bondProduct (hessCommCoeff U A) (curv a hG U) μ x ∈ G.lieC := by
  apply (G.lieCSubmodule hG).sum_mem
  intro ν _
  split
  case isFalse => exact (G.lieCSubmodule hG).zero_mem
  have hc (y : Site n) (b : Bool) :
      commAtCorner U A μ ν y b (curv a hG U ν μ y) ∈ G.lieC := by
    have hb := GaugeGroup.commutator_mem_lieC hG (signed_mem_lieC hG hU hA μ ν y b)
      ((G.lieCSubmodule hG).smul_mem ((a ^ 2)⁻¹) (proj_mem hG (imW (plaq U ν μ y))))
    rw [corner_apply]
    apply (G.lieCSubmodule hG).smul_mem
    split
    · exact G.Ad_mem_lieC_of_mem_lieCStabilizer (G.lieCStabilizer.inv_mem (hU _ _)) hb
    · exact hb
  exact (G.lieCSubmodule hG).add_mem (hc _ true) (hc _ false)

variable [NeZero n] [NeZero N] (hG : G.LieInput)

/-- The local product represents the commutator part of Core `eq:hessian-form`. -/
theorem pair1_hessCommProduct {a : ℂ} (ha : a ≠ 0)
    (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) (hA : ∀ μ x, A μ x ∈ G.lieC)
    {B : Form1 N n} (hB : ∀ μ x, B μ x ∈ G.lieC) :
    pair1 a B (bondProduct (hessCommCoeff U A) (curv a hG U)) = hessBilCommPart a U B A := by
  rw [pair1_eq_corners, hessBilCommPart]
  refine sum_congr rfl fun x _ ↦ ?_
  let f := fun μ ν ↦ cornerPair a U A B (curv a hG U) μ ν x
  have split (μ ν) : (if ν ≠ μ then f μ ν else 0) =
      (if μ < ν then f μ ν else 0) + (if ν < μ then f μ ν else 0) := by
    rcases lt_trichotomy μ ν with h | rfl | h
    · simp [h, h.asymm, h.ne']
    · simp
    · simp [h, h.asymm, h.ne]
  change ∑ μ, ∑ ν, (if ν ≠ μ then f μ ν else 0) = _
  simp only [split, sum_add_distrib]
  rw [sum_comm (f := fun μ ν ↦ if ν < μ then f μ ν else 0)]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  split
  · unfold f
    rw [trace_corners hG ha hU hA hB, trace_corners hG ha hU hA hB,
      commPBil_eq_corners, plaq_swap U μ ν, imW_inv, mul_neg, ntr_neg, smul_mul_assoc,
      ntr_smul, sub_mul, ntr_sub]
    ring
  · simp

/-- Supplement `prop:two-run-gradients`, the operator identity for the curvature
part of the Hessian. The last summand is the real plaquette remainder. -/
theorem hessOp'_eq_products {a : ℂ} (ha : a ≠ 0)
    (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) (hA : ∀ μ x, A μ x ∈ G.lieC) :
    hessOp' a hG U A = bondProduct (hessCommCoeff U A) (curv a hG U) +
      fun μ x ↦ piProj hG (Ds2 a U (hessRealZ a U A) μ x) := by
  funext μ x
  refine congrArg Subtype.val (trPairing_injective hG
    (a₁ := ⟨_, hessOp'_mem a hG U A μ x⟩)
    (a₂ := ⟨_, (G.lieCSubmodule hG).add_mem (hessProduct_mem hG a hU hA μ x)
      (proj_mem hG (Ds2 a U (hessRealZ a U A) μ x))⟩) ?_)
  ext Z
  change ntr (Z.val * hessOp' a hG U A μ x) = ntr (Z.val * (_ + piProj hG _))
  apply mul_left_cancel₀ (pow_ne_zero 4 ha)
  rw [hessOp'_spec a hG ha U A μ x Z.property, hessBil_comm, hessBil_eq_realPart_add,
    hessBilRealPart_eq_pair2, pair2_comm, pair2_D1 _ _ _ _ (fun ρ σ _ ↦ hessRealZ_swap _ _ _ ρ σ),
    ← pair1_hessCommProduct hG ha hU hA (single1_mem hG μ x Z.property), pair1_single1,
    pair1_single1, mul_add, ntr_add', ntr_mul_proj hG Z.property, mul_add, add_comm]

/-- The real part in Supplement `prop:two-run-gradients` gains three powers of
the spacing ratio, by the quadratic cancellation in Core `eq:real-imaginary`. -/
theorem norm_hessRealRemainder_le (ha : 0 < a) (hU : U.IsGaugeField)
    {J α r : ℝ} (hJ : 0 < J)
    (hp : ∀ ν μ x, ν ≠ μ → hs ((plaq U ν μ x : Mat) - 1) ≤ α * (a / J) ^ 2)
    (hd : ∀ ν μ x, ν ≠ μ → ‖D1 a U A ν μ x‖ ≤ r / J ^ 2) :
    J ^ 3 * ‖(fun μ x ↦ piProj hG (Ds2 a U (hessRealZ a U A) μ x) : Form1 N n)‖ ≤
      3 * Real.sqrt N ^ 3 * α ^ 2 * r * (a / J) ^ 3 := by
  let K := (Real.sqrt N * (α * (a / J) ^ 2)) ^ 2 / 2 * (r / J ^ 2)
  have hk (ν μ x) (h : ν ≠ μ) : ‖hessRealZ a U A ν μ x‖ ≤ K :=
    (norm_hessRealZ_le _ _ _ hU (hp ν μ x h)).trans
      (mul_le_mul_of_nonneg_left (hd ν μ x h) (by positivity))
  have hk₀ := (norm_nonneg _).trans (hk 0 1 0 (by norm_num))
  suffices ‖(fun μ x ↦ piProj hG (Ds2 a U (hessRealZ a U A) μ x) : Form1 N n)‖ ≤
      Real.sqrt N * (3 * (a⁻¹ * (K + K))) by
    refine (mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ J ^ 3)).trans (le_of_eq ?_)
    unfold K
    field_simp
    ring
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x ↦ (opNorm_proj_le hG _).trans ?_
  refine mul_le_mul_of_nonneg_left (norm_sum_ne_le fun ν h ↦ ?_) (Real.sqrt_nonneg _)
  have hv : IsU (U ν (x - unit n ν)) := hU _ _
  rw [Dbw, norm_smul, norm_inv, Complex.norm_of_nonneg ha.le]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ (hk ν μ x h)))
    (by positivity)
  change ‖AdL (U ν (x - unit n ν))⁻¹ _‖ ≤ K
  rw [norm_AdL_apply hv.inv]
  exact hk _ _ _ h

end CoreLean.WilsonLoop
