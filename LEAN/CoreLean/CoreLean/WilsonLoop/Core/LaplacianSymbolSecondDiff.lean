import CoreLean.MomentumPhi
import CoreLean.WilsonLoop.Core.SecondDiffClass
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.CubicLattice
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Trigonometric.ChordDefect

/-!
# The symbol of the lattice Laplacian in the calculus of second differences

The symbol `s(p) = Σ_μ 4 sin²(p_μ/2) = Σ_μ |e^{ip_μ} - 1|²` of the Laplacian of the unit lattice is
upstream's `MomentumSymbols.Del0`.  The proof of `lem:infrared` of the Balaban supplement uses
`s(p) = |p|² + O(|p|⁴)`, in the form that `r_s(ℓ + ξ) ∈ DC(4)` for the defect
`r_s(p) = |p|² - s(p)`, and a lower bound `s(p) ≥ c |p|²` on a cube larger than the Brillouin
zone; together they give `h_s(ℓ + ξ) ∈ DC(0)` for the defect `h_s(p) = 1/s(p) - 1/|p|²` of the
propagator.

## Main definitions

* `invDel0Defect p`: `h_s(p) = 1/s(p) - 1/|p|²`.

## Main statements

* `MomentumSymbols.Del0_eq_sum_cos`, `MomentumSymbols.Del0_neg`, `MomentumSymbols.Del0_nonneg`,
  `MomentumSymbols.contDiff_Del0`, `MomentumSymbols.continuous_Del0`, `contDiff_Del0_ofLp`.
* `Del0_ofLp_le_norm_sq`: `s(p) ≤ |p|²` for every `p`.
* `norm_sq_div_pi_sq_le_Del0_ofLp`: `|p|²/π² ≤ s(p)` when all `|p_μ| ≤ 4π/3` (the source has
  `(36/25π²) |p|²` for `|p_μ| ≤ 5π/4`; in the Brillouin zone `MomentumSymbols.Del0_bounds` gives
  `4/π²`).
* `abs_norm_sq_sub_Del0_ofLp_le`: `|r_s(p)| ≤ |p|⁴/12`.
* `secondDiffClassWith_norm_sq_sub_Del0_add`: `r_s(ℓ + ξ) ∈ DC(4)` on `|ξ| ≤ |ℓ|/2`.
* `secondDiffClass_Del0_add`: `s(ℓ + ξ) ∈ DC(2)` on the inner regions.
* `norm_sq_div_le_Del0_add`: `|ℓ|²/(4π²) ≤ s(ℓ + ξ)` on the inner region of radius `8π/9`.
* `secondDiffClass_invDel0Defect_add`: `h_s(ℓ + ξ) ∈ DC(0)` on the inner regions of radius at
  most `8π/9` (the source uses the radius `π/2`).

## References

* Balaban supplement, Section "The Polarisation of the Bare Lattice" (`s(ℓ)`), and the proof of
  `lem:infrared`, "A calculus of second differences".
-/

open Complex Set EuclideanSpace
open scoped Real

noncomputable section

namespace CoreLean.MomentumSymbols

/-- `Δ₀(p) = Σ_μ (2 - 2 cos p_μ)`. -/
theorem Del0_eq_sum_cos (p : Fin 4 → ℝ) : Del0 p = ∑ μ, (2 - 2 * Real.cos (p μ)) := by
  simp only [Del0, Real.norm_exp_I_mul_ofReal_sub_one_sq]

/-- `Δ₀` is even. -/
@[simp]
theorem Del0_neg (p : Fin 4 → ℝ) : Del0 (-p) = Del0 p := by
  simp only [Del0_eq_sum_cos, Pi.neg_apply, Real.cos_neg]

theorem Del0_nonneg (p : Fin 4 → ℝ) : 0 ≤ Del0 p :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem contDiff_Del0 {n : WithTop ℕ∞} : ContDiff ℝ n Del0 := by
  simp only [funext Del0_eq_sum_cos]
  fun_prop

theorem continuous_Del0 : Continuous Del0 :=
  contDiff_Del0.continuous (n := 0)

end CoreLean.MomentumSymbols

namespace CoreLean.WilsonLoop

open CoreLean.MomentumSymbols

/-- The defect `|p|² - s(p)` of the symbol of the lattice Laplacian, by coordinates. -/
theorem norm_sq_sub_Del0_ofLp (p : EuclideanSpace ℝ (Fin 4)) :
    ‖p‖ ^ 2 - Del0 p.ofLp = ∑ μ, (p μ ^ 2 - ‖cexp (I * p μ) - 1‖ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Del0, ← Finset.sum_sub_distrib]
  simp only [Real.norm_eq_abs, sq_abs]

/-- **`s(p) ≤ |p|²`** for every `p`. -/
theorem Del0_ofLp_le_norm_sq (p : EuclideanSpace ℝ (Fin 4)) : Del0 p.ofLp ≤ ‖p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Del0]
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (Real.norm_exp_I_mul_ofReal_sub_one_le) 2

/-- **A lower bound of the symbol of the lattice Laplacian beyond the Brillouin zone**
(Balaban supplement, proof of `lem:infrared`: "`s(p) ≥ (36/25π²) |p|²` when all
`|p_μ| ≤ 5π/4`"): `|p|²/π² ≤ s(p)` when all `|p_μ| ≤ 4π/3`. -/
theorem norm_sq_div_pi_sq_le_Del0_ofLp {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ cube (Fin 4) (4 * π / 3)) : ‖p‖ ^ 2 / π ^ 2 ≤ Del0 p.ofLp := by
  rw [EuclideanSpace.norm_sq_eq, Del0, Finset.sum_div]
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact Real.sq_div_pi_sq_le_norm_exp_I_mul_ofReal_sub_one_sq (hp μ)

/-- `Σ_μ p_μ⁴ ≤ |p|⁴`. -/
private theorem sum_pow_four_le (p : EuclideanSpace ℝ (Fin 4)) : ∑ μ, p μ ^ 4 ≤ ‖p‖ ^ 4 := by
  have h (μ : Fin 4) : p μ ^ 4 ≤ ‖p‖ ^ 2 * p μ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le p μ) 2
    rw [Real.norm_eq_abs, sq_abs] at this
    nlinarith [sq_nonneg (p μ)]
  refine (Finset.sum_le_sum fun μ _ ↦ h μ).trans_eq ?_
  rw [← Finset.mul_sum, show ‖p‖ ^ 4 = ‖p‖ ^ 2 * ‖p‖ ^ 2 by ring, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- **The defect of the symbol of the lattice Laplacian is of order four**:
`|r_s(p)| = ||p|² - s(p)| ≤ |p|⁴/12`. -/
theorem abs_norm_sq_sub_Del0_ofLp_le (p : EuclideanSpace ℝ (Fin 4)) :
    |‖p‖ ^ 2 - Del0 p.ofLp| ≤ ‖p‖ ^ 4 / 12 := by
  rw [norm_sq_sub_Del0_ofLp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun μ _ ↦
    Real.abs_sq_sub_norm_exp_I_mul_ofReal_sub_one_sq_le (p μ)).trans ?_
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (sum_pow_four_le p) (by norm_num)

/-- **`r_s(ℓ + ξ) ∈ DC(4)`** on `|ξ| ≤ |ℓ|/2`, for the defect `r_s(p) = |p|² - s(p)` of the
symbol of the lattice Laplacian (Balaban supplement, proof of `lem:infrared`, "A calculus of
second differences"), with the constant `14`. -/
theorem secondDiffClassWith_norm_sq_sub_Del0_add :
    SecondDiffClassWith 14 4
      {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) | ‖p.2‖ ≤ ‖p.1‖ / 2}
      fun ℓ ξ ↦ ‖ℓ + ξ‖ ^ 2 - Del0 (ℓ + ξ).ofLp := by
  refine ⟨fun ℓ ξ h ↦ ?_, fun ℓ ξ h ↦ ?_, fun ℓ ξ h ↦ ?_⟩ <;>
    simp only [Set.mem_ofPred_eq] at h <;>
    have hξ := norm_nonneg ξ <;>
    have hℓ := norm_nonneg ℓ <;>
    have hcξ (μ : Fin 4) : |ξ μ| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ μ <;>
    have hcℓ (μ : Fin 4) : |ℓ μ| ≤ ‖ℓ‖ := PiLp.norm_apply_le ℓ μ
  · have hs : ‖ℓ + ξ‖ ≤ 3 / 2 * ‖ℓ‖ := (norm_add_le _ _).trans (by linarith)
    rw [Real.norm_eq_abs, zpow_ofNat]
    refine (abs_norm_sq_sub_Del0_ofLp_le _).trans ?_
    have := pow_le_pow_left₀ (norm_nonneg _) hs 4
    nlinarith [pow_nonneg hℓ 4]
  · rw [Real.norm_eq_abs, add_zero, norm_sq_sub_Del0_ofLp, norm_sq_sub_Del0_ofLp,
      ← Finset.sum_sub_distrib, show (4 : ℤ) - 1 = 3 by norm_num, zpow_ofNat]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (μ : Fin 4) : |(ℓ + ξ) μ ^ 2 - ‖cexp (I * ((ℓ + ξ) μ : ℝ)) - 1‖ ^ 2 -
        (ℓ μ ^ 2 - ‖cexp (I * (ℓ μ : ℝ)) - 1‖ ^ 2)| ≤ 27 / 8 * (‖ξ‖ * ‖ℓ‖ ^ 3) := by
      rw [PiLp.add_apply]
      refine (Real.abs_chordDefect_add_sub_le _ _).trans ?_
      have h₁ : |ℓ μ| + |ξ μ| ≤ 3 / 2 * ‖ℓ‖ := by linarith [hcξ μ, hcℓ μ]
      have h₂ := pow_le_pow_left₀ (by positivity) h₁ 3
      calc |ξ μ| * (|ℓ μ| + |ξ μ|) ^ 3 ≤ ‖ξ‖ * (3 / 2 * ‖ℓ‖) ^ 3 :=
            mul_le_mul (hcξ μ) h₂ (by positivity) hξ
        _ = _ := by ring
    refine (Finset.sum_le_sum fun μ _ ↦ hterm μ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : 0 ≤ ‖ξ‖ * ‖ℓ‖ ^ 3 := by positivity
    push_cast
    linarith
  · rw [Real.norm_eq_abs, secondCentralDiff_apply, zero_add, zero_sub, add_zero, two_nsmul,
      ← sub_eq_add_neg, show (4 : ℤ) - 2 = 2 by norm_num, zpow_ofNat]
    simp only [norm_sq_sub_Del0_ofLp]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (μ : Fin 4) : |(ℓ + ξ) μ ^ 2 - ‖cexp (I * ((ℓ + ξ) μ : ℝ)) - 1‖ ^ 2 +
        ((ℓ - ξ) μ ^ 2 - ‖cexp (I * ((ℓ - ξ) μ : ℝ)) - 1‖ ^ 2) -
        (ℓ μ ^ 2 - ‖cexp (I * (ℓ μ : ℝ)) - 1‖ ^ 2 + (ℓ μ ^ 2 - ‖cexp (I * (ℓ μ : ℝ)) - 1‖ ^ 2))| ≤
        25 / 24 * (‖ξ‖ ^ 2 * ‖ℓ‖ ^ 2) := by
      rw [PiLp.add_apply, PiLp.sub_apply, ← two_mul]
      refine (Real.abs_chordDefect_add_add_sub_le _ _).trans ?_
      have h₁ : ξ μ ^ 2 ≤ ‖ξ‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcξ μ) 2
      have h₂ : ℓ μ ^ 2 ≤ ‖ℓ‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcℓ μ) 2
      have h₃ : ‖ξ‖ ^ 2 ≤ ‖ℓ‖ ^ 2 / 4 := by nlinarith
      have h₄ : ξ μ ^ 4 ≤ ‖ξ‖ ^ 2 * (‖ℓ‖ ^ 2 / 4) := by
        calc ξ μ ^ 4 = ξ μ ^ 2 * ξ μ ^ 2 := by ring
          _ ≤ ‖ξ‖ ^ 2 * (‖ℓ‖ ^ 2 / 4) := mul_le_mul h₁ (h₁.trans h₃) (sq_nonneg _) (sq_nonneg _)
      have h₅ : ℓ μ ^ 2 * ξ μ ^ 2 ≤ ‖ℓ‖ ^ 2 * ‖ξ‖ ^ 2 :=
        mul_le_mul h₂ h₁ (sq_nonneg _) (sq_nonneg _)
      linarith
    refine (Finset.sum_le_sum fun μ _ ↦ hterm μ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : 0 ≤ ‖ξ‖ ^ 2 * ‖ℓ‖ ^ 2 := by positivity
    push_cast
    linarith

/-- `p ↦ s(p)` is smooth on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_Del0_ofLp {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : EuclideanSpace ℝ (Fin 4) ↦ Del0 p.ofLp :=
  contDiff_Del0.comp (PiLp.contDiff_ofLp (p := 2))

/-- **`s(ℓ + ξ) ∈ DC(2)`** on the inner region `{0 < |ℓ| ≤ R, |ξ| ≤ |ℓ|/2}` (Balaban
supplement, proof of `lem:infrared`, "A calculus of second differences"):
`s(ℓ + ξ) = |ℓ + ξ|² - r_s(ℓ + ξ)` with `|ℓ + ξ|² ∈ DC(2)` and `r_s(ℓ + ξ) ∈ DC(4) ⊂ DC(2)`. -/
theorem secondDiffClass_Del0_add (R : ℝ) :
    SecondDiffClass 2
      {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
        0 < ‖p.1‖ ∧ ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ ‖p.1‖ / 2}
      fun ℓ ξ ↦ Del0 (ℓ + ξ).ofLp := by
  have hS := isSecondDiffRegion_inner (E := EuclideanSpace ℝ (Fin 4))
    (X := EuclideanSpace ℝ (Fin 4)) R
  have hsub : {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
      0 < ‖p.1‖ ∧ ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ ‖p.1‖ / 2} ⊆ {p | ‖p.2‖ ≤ ‖p.1‖ / 2} :=
    fun _ h ↦ h.2.2
  have hr := (secondDiffClassWith_norm_sq_sub_Del0_add.mono hsub).secondDiffClass
    |>.of_le_of_norm_le hS (show (2 : ℤ) ≤ 4 by norm_num) fun _ _ h ↦ h.2.1
  exact ((secondDiffClassWith_norm_add_sq.mono hsub).secondDiffClass.sub hr).congr hS
    fun _ _ _ ↦ sub_sub_cancel _ _

/-- **A lower bound of `s(ℓ + ξ)`** on the inner region `{0 < |ℓ| ≤ R, |ξ| ≤ |ℓ|/2}` with
`R ≤ 8π/9`: `|ℓ|² / (4π²) ≤ s(ℓ + ξ)`, since `ℓ + ξ` lies in the cube `|p_μ| ≤ 4π/3`
(`norm_sq_div_pi_sq_le_Del0_ofLp`) and `|ℓ + ξ| ≥ |ℓ|/2`. -/
theorem norm_sq_div_le_Del0_add {R : ℝ} (hR : R ≤ 8 * π / 9)
    {ℓ ξ : EuclideanSpace ℝ (Fin 4)} (h : 0 < ‖ℓ‖ ∧ ‖ℓ‖ ≤ R ∧ ‖ξ‖ ≤ ‖ℓ‖ / 2) :
    ‖ℓ‖ ^ 2 / (4 * π ^ 2) ≤ Del0 (ℓ + ξ).ofLp := by
  have hu : ‖ℓ + ξ‖ ≤ 3 / 2 * ‖ℓ‖ := (norm_add_le _ _).trans (by linarith)
  have hl : ‖ℓ‖ / 2 ≤ ‖ℓ + ξ‖ := by
    have := norm_sub_le (ℓ + ξ) ξ
    rw [add_sub_cancel_right] at this
    linarith
  have hc : ℓ + ξ ∈ cube (Fin 4) (4 * π / 3) := fun μ ↦
    (PiLp.norm_apply_le (ℓ + ξ) μ).trans (by linarith)
  refine le_trans ?_ (norm_sq_div_pi_sq_le_Del0_ofLp hc)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (by positivity) hl 2, Real.pi_pos, sq_nonneg π]

/-- **The defect of the inverse symbol** `h_s(p) = 1/s(p) - 1/|p|²` of the Laplacian of the unit
lattice (Balaban supplement, proof of `lem:infrared`), so that `1/s = 1/|·|² + h_s`. -/
def invDel0Defect (p : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (Del0 p.ofLp)⁻¹ - (‖p‖ ^ 2)⁻¹

/-- `1/s = 1/|·|² + h_s`. -/
theorem inv_Del0_eq (p : EuclideanSpace ℝ (Fin 4)) :
    (Del0 p.ofLp)⁻¹ = (‖p‖ ^ 2)⁻¹ + invDel0Defect p := by
  rw [invDel0Defect, add_sub_cancel]

/-- **`h_s(ℓ + ξ) ∈ DC(0)`** for `h_s(p) = 1/s(p) - 1/|p|²` (Balaban supplement, proof of
`lem:infrared`, "A calculus of second differences"), on the inner region
`{0 < |ℓ| ≤ R, |ξ| ≤ |ℓ|/2}` with `R ≤ 8π/9`: `h_s(p) = r_s(p) / (s(p) |p|²)` with
`r_s(ℓ + ξ) ∈ DC(4)`, and `s(ℓ + ξ)`, `|ℓ + ξ|²` in `DC(2)` and bounded below by multiples of
`|ℓ|²`, so that their reciprocals are in `DC(-2)`.  The source states it with `R = π/2`. -/
theorem secondDiffClass_invDel0Defect_add {R : ℝ} (hR : R ≤ 8 * π / 9) :
    SecondDiffClass 0
      {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
        0 < ‖p.1‖ ∧ ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ ‖p.1‖ / 2}
      fun ℓ ξ ↦ invDel0Defect (ℓ + ξ) := by
  have hS := isSecondDiffRegion_inner (E := EuclideanSpace ℝ (Fin 4))
    (X := EuclideanSpace ℝ (Fin 4)) R
  have hsub : {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
      0 < ‖p.1‖ ∧ ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ ‖p.1‖ / 2} ⊆ {p | ‖p.2‖ ≤ ‖p.1‖ / 2} :=
    fun _ h ↦ h.2.2
  have hl {ℓ ξ : EuclideanSpace ℝ (Fin 4)} (h : ‖ξ‖ ≤ ‖ℓ‖ / 2) : ‖ℓ‖ / 2 ≤ ‖ℓ + ξ‖ := by
    have := norm_sub_le (ℓ + ξ) ξ
    rw [add_sub_cancel_right] at this
    linarith
  -- `1/s(ℓ + ξ) ∈ DC(-2)`
  obtain ⟨Cs, hs⟩ := secondDiffClass_Del0_add R
  have hsinv := SecondDiffClassWith.inv hS hs (c := 1 / (4 * π ^ 2)) (by positivity)
    fun ℓ ξ h ↦ by
      rw [Real.norm_of_nonneg (Del0_nonneg _), zpow_ofNat, one_div_mul_eq_div]
      exact norm_sq_div_le_Del0_add hR h
  have h := (secondDiffClassWith_norm_sq_sub_Del0_add.mono hsub).secondDiffClass.mul hS
    (hsinv.secondDiffClass.mul hS (secondDiffClassWith_inv_norm_add_sq hS hsub).secondDiffClass)
  rw [show (4 : ℤ) + (-2 + -2) = 0 by norm_num] at h
  refine h.congr hS fun ℓ ξ h ↦ ?_
  have hp : 0 < ‖ℓ + ξ‖ := (half_pos h.1).trans_le (hl h.2.2)
  have hℓ := h.1
  have hs₀ : 0 < Del0 (ℓ + ξ).ofLp := (by positivity : 0 < ‖ℓ‖ ^ 2 / (4 * π ^ 2)).trans_le
    (norm_sq_div_le_Del0_add hR h)
  rw [invDel0Defect]
  field_simp

end CoreLean.WilsonLoop
