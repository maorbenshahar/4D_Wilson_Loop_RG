module

public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.GaugeGroup.TwistFunction

/-!
# Undoing a move in a gauge on the covering space

## Main statement

`HasGaugeOn.of_expMul` transfers a gauge of a moved field to the original field,
increasing the bound by at most five times the size of the move.

## Implementation notes

Both the gauge transformation and the logarithm live on the covering space. No
injectivity of the projection or extension of a gauge across a boundary is required.

## References

Core `lem:last-test-background`(ii), (E2), `eq:product-lipschitz`, `eq:adjoint-lipschitz`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The product on one bond or on two parallel bonds, keeping the old bound `s`
with coefficient one (Core `eq:product-lipschitz`). -/
private theorem gauge_product_le {X Y X' Y' : Mat} {a d r s : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (hr : r ≤ 1 / 256) (hs : s ≤ 1 / 256)
    (hX : a * ‖X‖ ≤ r) (hY : a * ‖Y‖ ≤ s) (hX' : a * ‖X'‖ ≤ r) (hY' : a * ‖Y'‖ ≤ s)
    (hx : d * ‖X' - X‖ ≤ 2 * r) (hy : d * ‖Y' - Y‖ ≤ s) :
    d * ‖(a : ℂ)⁻¹ • psi ((a : ℂ) • X') ((a : ℂ) • Y') -
      (a : ℂ)⁻¹ • psi ((a : ℂ) • X) ((a : ℂ) • Y)‖ ≤ s + 5 * r := by
  have hr₀ := (by positivity : 0 ≤ a * ‖X‖).trans hX
  have hs₀ := (by positivity : 0 ≤ a * ‖Y'‖).trans hY'
  have h := norm_inv_smul_psi_sub_sub_sub_le ha (hX.trans (by linarith))
    (hY.trans (by linarith)) (hX'.trans (by linarith)) (hY'.trans (by linarith))
  have h₁ := (norm_le_insert' (_ - _ - (X' - X)) (Y' - Y)).trans (add_le_add_right h _)
  have h₂ := (norm_le_insert' (_ - _) (X' - X)).trans (add_le_add_right h₁ _)
  refine (mul_le_mul_of_nonneg_left h₂ hd).trans ?_
  linarith only [hx, hy, hr₀, mul_le_mul (hY'.trans hs) hx (by positivity) (by norm_num),
    mul_le_mul hX (hy.trans hs) (by positivity) hr₀]

/-- The plain difference of a field in a small gauge, from its covariant difference
(Core `lem:last-test-background`(ii), `eq:adjoint-lipschitz`). -/
private theorem plain_difference_le {a t r : ℝ} (ha : 0 < a) (hat : a ≤ t) {X Y A : Mat}
    (hA : t * ‖A‖ ≤ 1 / 32) (hY : t * ‖Y‖ ≤ r)
    (h : t ^ 2 / a * ‖Ad (expU ((Complex.I * a) • A)) Y - X‖ ≤ r) :
    t ^ 2 / a * ‖Y - X‖ ≤ 2 * r := by
  have ht := ha.trans_le hat
  have he : ‖(a : ℂ) • A‖ = a * ‖A‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have h₁ := norm_Ad_exp_sub_le (he.trans_le
    ((mul_le_mul_of_nonneg_right hat (norm_nonneg _)).trans hA)) Y
  rw [mul_smul] at h
  rw [he, norm_sub_rev] at h₁
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub Y
    (Ad (expU (Complex.I • (a : ℂ) • A)) Y) X) (by positivity)).trans ?_
  rw [mul_add, two_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_) h
  rw [show t ^ 2 / a * (6 * (a * ‖A‖) * ‖Y‖) = 6 * (t * ‖A‖) * (t * ‖Y‖) by field_simp]
  exact (mul_le_of_le_one_left (by positivity) (by linarith)).trans hY

/-- **Undo the real move on any part of a lifted cube** (Core `lem:last-test-background`(ii),
(E2)). The form is read only on bonds in `D`, the gradient only on whole cells there.
The gauge is the same and the new form is the logarithm of
`exp(-ia₀ Ad_v H) exp(ia₀ A)` divided by `ia₀`. -/
theorem HasGaugeOn.of_expMul {S : Scales} (hG : G.LieInput) {D : Set (Fin 4 → ℤ)}
    {U : Config N S.size} {H : Form1 N S.size} {t r s : ℝ} (ht : S.spacing 0 ≤ t)
    (hr : r ≤ 1 / 256) (hs : s ≤ 1 / 256)
    (hmem : ∀ μ z, z ∈ D → z + Pi.single μ 1 ∈ D → H μ (ofs 0 z) ∈ G.lie)
    (hH : ∀ z ∈ D, unitNorm U H t (ofs 0 z) ≤ r)
    (hg : HasGaugeOn G (S.spacing 0) (expMul (S.spacing 0) H U) D t s) :
    HasGaugeOn G (S.spacing 0) U D t (s + 5 * r) := by
  obtain ⟨v, A, hb, hc⟩ := hg
  set a := S.spacing 0
  have ha := S.spacing_pos 0
  have ht₀ := ha.trans_le ht
  let B := fun μ z ↦ -Ad (v z) (H μ (ofs 0 z))
  let F := fun μ z ↦ (a : ℂ)⁻¹ • psi ((a : ℂ) • B μ z) ((a : ℂ) • A μ z)
  have hB (μ) (z) (hz : z ∈ D) : t * ‖B μ z‖ ≤ r := by
    dsimp only [B]
    rw [norm_neg, G.opNorm_Ad (v z).2]
    exact (mul_norm_le_unitNorm ht₀.le μ).trans (hH z hz)
  have small {X : Mat} {p : ℝ} (h : t * ‖X‖ ≤ p) : a * ‖X‖ ≤ p :=
    (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans h
  have bond (μ z) (hz : z ∈ D) (hz' : z + Pi.single μ 1 ∈ D) :
      F μ z ∈ G.lie ∧
      (v z : GLN) * U μ (ofs 0 z) * (v (z + Pi.single μ 1) : GLN)⁻¹ =
        expU ((Complex.I * a) • F μ z) ∧ t * ‖F μ z‖ ≤ s + 5 * r := by
    obtain ⟨hm, he, hA⟩ := hb μ z hz hz'
    have h₁ := small (hB μ z hz)
    have h₂ := small hA
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [F]
      rw [← Complex.ofReal_inv]
      refine G.smul_mem_lie (psi_mem_lie_of_lieInput hG
        (G.smul_mem_lie (G.neg_mem_lie (G.Ad_mem_lie (v z).2 (hmem μ z hz hz'))) a)
        (G.smul_mem_lie hm a) ?_) _
      rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
      exact (add_le_add (h₁.trans hr) (h₂.trans hs)).trans_lt (by norm_num)
    · dsimp only [F]
      rw [expU_inv_smul_psi ha (h₁.trans_lt (by linarith)) (h₂.trans_lt (by linarith)), ← he]
      simp only [B, expMul, smul_neg, ← expU_inv, ← Ad_smul, ← expU_conj]
      unfold a
      group
    · have h₃ := gauge_product_le (X := 0) (Y := 0) ha ht₀.le hr hs
        (by simpa using (by positivity : 0 ≤ a * ‖B μ z‖).trans h₁)
        (by simpa using (by positivity : 0 ≤ a * ‖A μ z‖).trans h₂)
        h₁ h₂ (by rw [sub_zero]; linarith [hB μ z hz, show 0 ≤ t * ‖B μ z‖ by positivity])
        (by rwa [sub_zero])
      rw [smul_zero, psi_zero_right (by simp), smul_zero, sub_zero] at h₃
      exact h₃
  refine ⟨v, F, bond, fun μ ν z hz hzν hzμ hzμν ↦ ?_⟩
  set w := z + Pi.single μ 1
  have scale (Z : Mat) : t ^ 2 * ‖(a : ℂ)⁻¹ • Z‖ = t ^ 2 / a * ‖Z‖ := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
      ← mul_assoc, div_eq_mul_inv]
  have hA := hc μ ν z hz hzν hzμ hzμν
  rw [scale] at hA ⊢
  refine gauge_product_le ha (by positivity) hr hs (small (hB ν z hz))
    (small (hb ν z hz hzν).2.2) (small (hB ν w hzμ)) (small (hb ν w hzμ hzμν).2.2) ?_ hA
  obtain ⟨_, he, hf⟩ := bond μ z hz hzμ
  refine plain_difference_le ha ht (hf.trans (by linarith)) (hB ν w hzμ) ?_
  rw [← he]
  have h := (sq_mul_norm_gradU_le_unitNorm ht₀.le (μ, ν)).trans (hH z hz)
  rw [Transports.gradU, Dfw, scale] at h
  dsimp only [B, w]
  rw [Ad_neg, neg_sub_neg, norm_sub_rev, Ad_mul, Ad_mul, ← Ad_mul _ (v _ : GLN),
    inv_mul_cancel, Ad_one, ← Ad_sub, G.opNorm_Ad (v z).2, ofs_add_single_one]
  exact h

end CoreLean.WilsonLoop
