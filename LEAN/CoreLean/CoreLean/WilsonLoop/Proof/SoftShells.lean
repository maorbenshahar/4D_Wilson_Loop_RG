import CoreLean.WilsonLoop.Core.ROperationParams
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.PosPart
import CoreLean.WilsonLoop.Proof.SoftTestFunction

/-!
# Shells of the soft test functions of two runs

## Main results

* `smul_sub_smul_eq_min_smul_add_posPart` splits the difference of the integrands into
  the common part and the two shells ([WL] `eq:three-piece`).
* `softChi_shell_bounds` bounds the change of a passed or failed test ([WL] `lem:soft-shells`).
* `posPart_sub_le_soft_shell` and `soft_shell_bound` give [WL] `eq:soft-shell-bound` before
  and after multiplication by the remaining density.
* `cascade_softChi_shell_bounds` and `cascade_soft_shell_bound` give the cost at the width
  of Core `def:cascade`.

## Implementation notes

The indices in `s` are the soft tests, with failures in `P`. We use `Finset.powersetWeight`
as in `softTerm_eq_powersetWeight`, allowing the thresholds and widths to vary with the index.
This includes products containing both ordinary and cascade tests. The product `c` of the
common factors can be any nonnegative number. We factor it out before estimating the shell,
since it can be strictly between zero and one even on the support of the first product.

Upstream's `CoreLean.Threshold.cutoff_difference` estimates an absolute difference with
exponential weights. Here the two arguments may be infinite and the positive part retains
the strict sharp tests of just one run.

## References

* [WL] `sec:shells`, `eq:three-piece`, `lem:soft-shells`, `eq:soft-shell-bound`.
* Core `def:cascade`, `eq:cascade`.
-/

open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop

/-- [WL] `eq:three-piece` for modules over linearly ordered rings, in particular real and
complex normed spaces with real scalars. The coefficients need no sign or size restrictions. -/
theorem smul_sub_smul_eq_min_smul_add_posPart {R E : Type*} [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] [AddCommGroup E] [Module R E] (a b : R) (x y : E) :
    a • x - b • y = min a b • (x - y) + (a - b)⁺ • x - (b - a)⁺ • y := by
  have hp (u v : R) : (u - v)⁺ = u - min u v := by
    rw [inf_eq_sub_posPart_sub, sub_sub_cancel]
  rw [hp, hp b a, min_comm b a, smul_sub, sub_smul, sub_smul]
  abel

section Test

variable {κ : ℝ} {t f g : ℝ≥0∞} {δ : ℝ≥0}

/-- [WL] `lem:soft-shells` with the smaller comparison region where at least one cutoff
is positive. The difference `absDiff` uses the convention of `lem:soft-decomposition`(iii). -/
theorem abs_softChi_div_sub_le (hκ : 0 < κ) (ht0 : t ≠ 0) (htop : t ≠ ∞)
    (h : min f g < (1 + ENNReal.ofReal κ) * t → absDiff f g ≤ δ * t) :
    |softChi κ (f / t) - softChi κ (g / t)| ≤ δ / κ := by
  by_cases hlt : min f g < (1 + ENNReal.ofReal κ) * t
  · apply (ENNReal.ofReal_le_ofReal_iff (div_nonneg δ.coe_nonneg hκ.le)).mp
    rw [ENNReal.ofReal_div_of_pos hκ, ENNReal.ofReal_coe_nnreal]
    refine (ofReal_abs_softChi_sub_le hκ _ _).trans (ENNReal.div_le_div_right ?_ _)
    rw [ENNReal.absDiff_div ht0]
    exact ENNReal.div_le_of_le_mul (h hlt)
  · have vanish : ∀ {x : ℝ≥0∞}, (1 + ENNReal.ofReal κ) * t ≤ x → softChi κ (x / t) = 0 :=
      fun hx ↦ softChi_eq_zero hκ ((ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl htop)).2 hx)
    obtain ⟨hf, hg⟩ := le_min_iff.mp (not_lt.mp hlt)
    rw [vanish hf, vanish hg, sub_self, abs_zero]
    exact div_nonneg δ.coe_nonneg hκ.le

/-- [WL] `lem:soft-shells` for a passed and a failed test with the comparison region of
the source, including infinite arguments. -/
theorem softChi_shell_bounds (hκ : 0 < κ) (ht0 : t ≠ 0) (htop : t ≠ ∞)
    (h : min f g < (1 + 2 * ENNReal.ofReal κ) * t → absDiff f g ≤ δ * t) :
    |softChi κ (f / t) - softChi κ (g / t)| ≤ δ / κ ∧
      |(1 - softChi κ (f / t)) - (1 - softChi κ (g / t))| ≤ δ / κ := by
  rw [sub_sub_sub_cancel_left, abs_sub_comm (softChi κ (g / t)), and_self]
  refine abs_softChi_div_sub_le hκ ht0 htop fun hlt ↦ h (hlt.trans_le ?_)
  rw [two_mul]
  exact mul_le_mul_left (add_le_add_right le_self_add _) _

end Test

section Family

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} (P : Finset ι)
    {κ : ι → ℝ} {t f g : ι → ℝ≥0∞} {δ : ι → ℝ≥0} {c : ℝ}
    (hc : 0 ≤ c) (hκ : ∀ i ∈ s, 0 < κ i) (ht0 : ∀ i ∈ s, t i ≠ 0)
    (htop : ∀ i ∈ s, t i ≠ ∞)
    (h : ∀ i ∈ s, min (f i) (g i) < (1 + 2 * ENNReal.ofReal (κ i)) * t i →
      absDiff (f i) (g i) ≤ δ i * t i)

include hc hκ ht0 htop h in
/-- [WL] `eq:soft-shell-bound` for the products alone, with a common factor `c` and
index-dependent widths and thresholds. The sharp indicators on the right are strict for
both the failed tests in `P` and the passed tests outside `P`. -/
theorem posPart_sub_le_soft_shell :
    (c * s.powersetWeight (fun i ↦ softChi (κ i) (f i / t i)) P -
      c * s.powersetWeight (fun i ↦ softChi (κ i) (g i / t i)) P)⁺ ≤
    (∑ i ∈ s, δ i / κ i) * (c * ∏ i ∈ s,
      if i ∈ P then (if t i < f i then 1 else 0)
      else if f i < (1 + ENNReal.ofReal (κ i)) * t i then 1 else 0) := by
  let w (u : ι → ℝ≥0∞) (i : ι) :=
    if i ∈ P then 1 - softChi (κ i) (u i / t i) else softChi (κ i) (u i / t i)
  have hw (u : ι → ℝ≥0∞) (i : ι) : w u i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold w
    split_ifs
    exacts [⟨one_sub_softChi_nonneg _ _, one_sub_softChi_le_one _ _⟩, softChi_mem_Icc _ _]
  have hdiff (i : ι) (hi : i ∈ s) : |w f i - w g i| ≤ δ i / κ i := by
    obtain ⟨hp, hf⟩ := softChi_shell_bounds (hκ i hi) (ht0 i hi) (htop i hi) (h i hi)
    unfold w
    split_ifs
    exacts [hf, hp]
  have hs := s.posPart_prod_sub_prod_le
    (fun i _ ↦ (abs_of_nonneg (hw f i).1).trans_le (hw f i).2) (fun i _ ↦ hw g i)
  have hpos (x : ℝ) : (c * x)⁺ = c * x⁺ := by
    rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ hc, mul_zero]
  rw [← mul_sub, hpos, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (hs.trans ?_) hc
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum hdiff)
    (Finset.prod_nonneg fun i _ ↦ ?_)).trans_eq ?_
  · split_ifs <;> norm_num
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp only [← (hw f i).1.lt_iff_ne']
  by_cases hiP : i ∈ P
  · simp [w, hiP, one_sub_softChi_div_pos_iff (hκ i hi) (ht0 i hi) (htop i hi)]
  · simp [w, hiP, softChi_div_pos_iff (hκ i hi) (ht0 i hi) (htop i hi)]

include hc hκ ht0 htop h in
/-- [WL] `eq:soft-shell-bound` with the remaining nonnegative density of run A. -/
theorem soft_shell_bound {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    (c * s.powersetWeight (fun i ↦ softChi (κ i) (f i / t i)) P -
      c * s.powersetWeight (fun i ↦ softChi (κ i) (g i / t i)) P)⁺ * ϱ ≤
    (∑ i ∈ s, δ i / κ i) * (c * ∏ i ∈ s,
      if i ∈ P then (if t i < f i then 1 else 0)
      else if f i < (1 + ENNReal.ofReal (κ i)) * t i then 1 else 0) * ϱ :=
  mul_le_mul_of_nonneg_right (posPart_sub_le_soft_shell P hc hκ ht0 htop h) hϱ

end Family

section Cascade

variable (R : ROperationParams) {κ : ℝ}

/-- The shell cost at the width of Core `def:cascade` in units of the ordinary width
([WL] `lem:soft-shells`). -/
theorem ROperationParams.div_cascadeSoftness (δ κ : ℝ) :
    δ / R.cascadeSoftness κ = (R.depth + 1) * δ / κ := by
  rw [cascadeSoftness, div_div_eq_mul_div, mul_comm]

/-- [WL] `lem:soft-shells` for one passed or failed test of the cascade (Core `def:cascade`). -/
theorem cascade_softChi_shell_bounds {t f g : ℝ≥0∞} {δ : ℝ≥0} (hκ : 0 < κ)
    (ht0 : t ≠ 0) (htop : t ≠ ∞)
    (h : min f g < (1 + 2 * ENNReal.ofReal (R.cascadeSoftness κ)) * t →
      absDiff f g ≤ δ * t) :
    |softChi (R.cascadeSoftness κ) (f / t) - softChi (R.cascadeSoftness κ) (g / t)| ≤
        (R.depth + 1) * (δ : ℝ) / κ ∧
      |(1 - softChi (R.cascadeSoftness κ) (f / t)) -
        (1 - softChi (R.cascadeSoftness κ) (g / t))| ≤ (R.depth + 1) * (δ : ℝ) / κ := by
  simpa only [R.div_cascadeSoftness] using
    softChi_shell_bounds (R.cascadeSoftness_pos hκ) ht0 htop h

/-- [WL] `eq:soft-shell-bound` for the products at the width of Core `def:cascade`. Each
test costs `(N + 1) δ / κ`, where `N` is the depth of the operation. -/
theorem cascade_soft_shell_bound {ι : Type*} [DecidableEq ι] {s : Finset ι} (P : Finset ι)
    {t f g : ι → ℝ≥0∞} {δ : ι → ℝ≥0} {c : ℝ} (hc : 0 ≤ c) (hκ : 0 < κ)
    (ht0 : ∀ i ∈ s, t i ≠ 0) (htop : ∀ i ∈ s, t i ≠ ∞)
    (h : ∀ i ∈ s, min (f i) (g i) < (1 + 2 * ENNReal.ofReal (R.cascadeSoftness κ)) * t i →
      absDiff (f i) (g i) ≤ δ i * t i) :
    (c * s.powersetWeight (fun i ↦ softChi (R.cascadeSoftness κ) (f i / t i)) P -
      c * s.powersetWeight (fun i ↦ softChi (R.cascadeSoftness κ) (g i / t i)) P)⁺ ≤
    (∑ i ∈ s, (R.depth + 1) * (δ i : ℝ) / κ) * (c * ∏ i ∈ s,
      if i ∈ P then (if t i < f i then 1 else 0)
      else if f i < (1 + ENNReal.ofReal (R.cascadeSoftness κ)) * t i then 1 else 0) := by
  simpa only [R.div_cascadeSoftness] using
    posPart_sub_le_soft_shell P hc (fun _ _ ↦ R.cascadeSoftness_pos hκ) ht0 htop h

end Cascade

end CoreLean.WilsonLoop
