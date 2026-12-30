module

public import CoreLean.RetainedJetCancellation
public import CoreLean.WilsonLoop.Core.CellCancellationFar
public import CoreLean.WilsonLoop.Core.CellCancellationWeighted
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.AffineOneForm

/-!
# The relevant part and the jet of a sum of cell functions

The Supplement's `lem:cell-cancellation` and `lem:cell-jet-cancellation`: the cancellation of Core,
`lem:near-cancellation` and `lem:jet-cancellation`, for a sum `𝔚 = ∑_□' 𝔚_□'` over cells of side `M`
of functions which are gauge invariant cell by cell, and whose second derivatives at zero are small
on the linear forms of constant curvature.

## Main definitions

* `RetainedNear.NearCellBound`: the bound of a near cell, at the end of Step 6.
* `RetainedNear.CellCancellationBound`: `eq:cell-cancellation`.
* `RetainedNear.CellJetCancellationBound`: the conclusions of `lem:cell-jet-cancellation`.

## Main statements

* `RetainedNear.exists_nearCellBound_cellSum`: Steps 3, 4 and 6 of the proof of
  `lem:cell-cancellation`, not yet proved.
* `RetainedNear.NearCellBound.cellCancellationBound`: Step 7, the sum over the cells.
* `RetainedNear.exists_cellCancellationBound`: `lem:cell-cancellation`, from the previous two.
* `RetainedNear.CellCancellationBound.cellJetCancellationBound`: the proof of
  `lem:cell-jet-cancellation` from `lem:cell-cancellation`.
* `RetainedNear.exists_cellJetCancellationBound`: `lem:cell-jet-cancellation`.

## Implementation notes

The number `C_cc`, "at most a power of `1/δ` times a number of `G`", is `C (1/δ)^p` with `C` and `p`
chosen after the gauge group and before `δ`.

In Step 6 the Supplement bounds the products with an outer bound by `C (1 + M)³ α α'`. Two outer
bounds, `C (1 + M)² α'` and `C (1 + M)² α`, have the product `C (1 + M)⁴ α α'`, so
`NearCellBound` has one more power of `2 + M` at `ε_R`. Step 7 absorbs it, and
`eq:cell-cancellation` is that of the source.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:cell-cancellation`, `eq:cell-cancellation`,
  `lem:cell-jet-cancellation`.
* Core (`BALABAN_CORE.tex`), `lem:near-cancellation`, `lem:jet-cancellation`.
-/

public section

open Metric Finset

open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean.RetainedNear

open VanishingMoments

universe u v

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The statements -/

/-- **The bound of a near cell** (Supplement, `lem:cell-cancellation`, the end of Step 6), with the
number `C`: `|D𝔚_□'(B)[δB]|` is at most
`C (1 + C_Φ/r)⁴ (2 + M)^19 Φ⁰ α α' (ϑ M² h² + h^{4+β} + (2 + M) ε_R)`, `ε_R = ϑ + e^{-δR/8}`. The
source has `ε_R` in the place of `(2 + M) ε_R`; see the implementation notes. -/
@[expose] def NearCellBound (hG : G.LieInput) (δ C : ℝ) : Prop :=
  ∀ {q : P} {R h r CΦ Φ0 ϑ α α' β : ℝ} {M : ℕ} {Ed : Type u} [Fintype Ed] {Γ : NCGraph q R Ed}
    {ι : Type v} [Fintype ι] {cells : ι → Z4} {Xs : ι → Set P} {Wf : ι → V hG Ed → ℂ}
    {Φx : ι → ℝ} {B δB : V hG Ed} {k : Z4}, CellNumbers M R h δ r CΦ Φ0 ϑ α α' β →
    CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx → CellData Γ h α α' β B δB →
    2 ^ 12 * R * h * α ≤ r → IsNearCell q R M k →
    ‖fderiv ℂ (cellSum cells Wf k) B δB‖ ≤ C * (1 + CΦ / r) ^ 4 * (2 + M) ^ 19 * Φ0 * α * α' *
      (ϑ * M ^ 2 * h ^ 2 + h ^ (4 + β) + (2 + M) * (ϑ + Real.exp (-δ * R / 8)))

/-- **`eq:cell-cancellation`** (Supplement, `lem:cell-cancellation`) with the number `C`: under the
hypotheses (a′), (b′), (c′) and for data `B`, `δB` with `2¹² R h α ≤ r`, `|D𝔚(B)[δB]|` is at most
`C (1 + C_Φ/r)⁴ (2 + M)^21 Φ⁰ α α' (h^β + h⁻⁴ ε_R)`, `ε_R = ϑ + e^{-δR/8}`. -/
@[expose] def CellCancellationBound (hG : G.LieInput) (δ C : ℝ) : Prop :=
  ∀ {q : P} {R h r CΦ Φ0 ϑ α α' β : ℝ} {M : ℕ} {Ed : Type u} [Fintype Ed] {Γ : NCGraph q R Ed}
    {ι : Type v} [Fintype ι] {cells : ι → Z4} {Xs : ι → Set P} {Wf : ι → V hG Ed → ℂ}
    {Φx : ι → ℝ} {B δB : V hG Ed}, CellNumbers M R h δ r CΦ Φ0 ϑ α α' β →
    CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx → CellData Γ h α α' β B δB →
    2 ^ 12 * R * h * α ≤ r →
    ‖fderiv ℂ (Wsum Wf) B δB‖ ≤ C * (1 + CΦ / r) ^ 4 * (2 + M) ^ 21 * Φ0 * α * α' *
      (h ^ β + (h⁻¹) ^ 4 * (ϑ + Real.exp (-δ * R / 8)))

/-- **The conclusions of `lem:cell-jet-cancellation`** (Supplement) with the number `C`, for data
without the condition `2¹² R h α ≤ r`: Core, `eq:jet-cancellation`, with the bound of
`eq:cell-cancellation` as the first term of its bracket, and Core, `eq:jet-remainder`, if
`h α ≤ r / 2`. Here `p_{k+1} = pTerm 𝔚 B δB k`. -/
@[expose] def CellJetCancellationBound (hG : G.LieInput) (δ C : ℝ) : Prop :=
  ∀ {q : P} {R h r CΦ Φ0 ϑ α α' β : ℝ} {M : ℕ} {Ed : Type u} [Fintype Ed] {Γ : NCGraph q R Ed}
    {ι : Type v} [Fintype ι] {cells : ι → Z4} {Xs : ι → Set P} {Wf : ι → V hG Ed → ℂ}
    {Φx : ι → ℝ} {B δB : V hG Ed}, CellNumbers M R h δ r CΦ Φ0 ϑ α α' β →
    CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx → CellData Γ h α α' β B δB →
    ‖pTerm (Wsum Wf) B δB 1 + pTerm (Wsum Wf) B δB 2 + pTerm (Wsum Wf) B δB 3‖ ≤
      41 * max 1 ((2 ^ 12 * R * h * α / r) ^ 2) *
        (C * (1 + CΦ / r) ^ 4 * (2 + M) ^ 21 * Φ0 * α * α' *
          (h ^ β + (h⁻¹) ^ 4 * (ϑ + Real.exp (-δ * R / 8))) +
            CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α') ∧
    (h * α ≤ r / 2 → ‖fderiv ℂ (Wsum Wf) B δB - (pTerm (Wsum Wf) B δB 1 +
      pTerm (Wsum Wf) B δB 2 + pTerm (Wsum Wf) B δB 3)‖ ≤
        2 ^ 13 * (CΦ / r) * Φ0 * R ^ 4 * h * α' * (h * α / r) ^ 4)

/-! ### The near cells -/

/-- **The near cells** (Supplement, `lem:cell-cancellation`, Steps 3, 4 and 6): `NearCellBound`
holds with a number which is at most a power of `1/δ` times a number of `G`.

Step 2 (`CellHyp.norm_iteratedFDeriv_cellSum_le`) and Step 5
(`IsGaugeInvariantAt.iteratedFDeriv_two_onBonds_eval`) are proved. What remains is Step 3, the
passage to the gauge in which `B` vanishes at `y` and the expansion of `D𝔚_□'` to the fourth order;
Step 4, the splitting of the data in this gauge into affine parts and remainders; and Step 6, the
insertion of the bounds. -/
theorem exists_nearCellBound_cellSum (hG : G.LieInput) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧
      ∀ δ, 0 < δ → δ ≤ 1 → NearCellBound.{u, v} hG δ (C * (1 / δ) ^ p) := by
  have _ := @CellHyp.norm_iteratedFDeriv_cellSum_le.{u, v}
  have _ := @IsGaugeInvariantAt.iteratedFDeriv_two_onBonds_eval.{u}
  have _ := @AffineOneForm.norm_potential_sub_le.{0, 0}
  sorry

/-- **The number of the near cells** (Supplement, `lem:cell-cancellation`, Step 7) is at most
`2⁸ h⁻⁴`, for `h = M / R ≤ 1/4`. -/
theorem card_le_of_isNearCell {q : P} {R : ℝ} {M : ℕ} (hM : 1 ≤ M) (hMR : 4 * M ≤ R)
    {K : Finset Z4} (hK : ∀ k ∈ K, IsNearCell q R M k) :
    (#K : ℝ) ≤ 2 ^ 8 * ((M / R)⁻¹) ^ 4 := by
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast hM
  set q' : P := WithLp.toLp 2 fun i ↦ q i / M - 1 / 2
  have hsub : K ⊆ boxQR q' (3 * R / (2 * M) + 1 / 2) := fun k hk ↦ by
    obtain ⟨x, hx, z, hz, hxz⟩ := hK k hk
    refine mem_boxQR.2 fun i ↦ ?_
    have h₁ := abs_lt.1 (hxz i)
    have h₂ := abs_le.1 (hz i)
    have h₃ := hx i
    have e : (k i : ℝ) - (q i / M - 1 / 2) = (M * k i - q i) / M + 1 / 2 := by field_simp; ring
    have e' : 3 * R / (2 * M) = (3 / 2 * R) / M := by field_simp
    have h₄ : (M * k i - q i) / M ≤ (3 / 2 * R) / M := by gcongr; linarith
    have h₅ : -((3 / 2 * R) / M) - 1 ≤ (M * k i - q i) / M := by
      rw [← neg_div, div_sub_one hM₀.ne']
      exact div_le_div_of_nonneg_right (by linarith) hM₀.le
    change |(k i : ℝ) - (q i / M - 1 / 2)| ≤ _
    rw [e, e', abs_le]
    constructor <;> linarith
  have hRM : 4 ≤ R / M := by rwa [le_div_iff₀ hM₀]
  calc (#K : ℝ) ≤ #(boxQR q' (3 * R / (2 * M) + 1 / 2)) := by exact_mod_cast card_le_card hsub
    _ ≤ (2 * (3 * R / (2 * M) + 1 / 2) + 1) ^ 4 := card_boxQR q' (by
        have : 0 ≤ R := by linarith
        positivity)
    _ = (3 * (R / M) + 2) ^ 4 := by congr 1; field_simp; ring
    _ ≤ (4 * (R / M)) ^ 4 := by gcongr; linarith
    _ = _ := by rw [inv_div, mul_pow]; norm_num

/-- The arithmetic of Step 7 for the near cells: `2⁸ h⁻⁴` times the bound of a near cell. -/
private theorem near_arith {h ϑ ε m β : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hϑ : 0 ≤ ϑ) (hϑε : ϑ ≤ ε)
    (hm : 0 ≤ m) :
    (h⁻¹) ^ 4 * ((2 + m) ^ 19 * (ϑ * m ^ 2 * h ^ 2 + h ^ (4 + β) + (2 + m) * ε)) ≤
      2 * ((2 + m) ^ 21 * (h ^ β + (h⁻¹) ^ 4 * ε)) := by
  have hε := hϑ.trans hϑε
  have hβ : (h⁻¹) ^ 4 * h ^ (4 + β) = h ^ β := by
    rw [Real.rpow_add hh, ← mul_assoc, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
      ← mul_pow, inv_mul_cancel₀ hh.ne', one_pow, one_mul]
  have h₁ : ϑ * m ^ 2 * h ^ 2 ≤ (2 + m) ^ 2 * ε := by
    calc ϑ * m ^ 2 * h ^ 2 ≤ ε * (2 + m) ^ 2 * 1 := by
          gcongr
          · linarith
          · exact pow_le_one₀ hh.le hh₁
      _ = _ := by ring
  have h₂ : (2 + m) * ε ≤ (2 + m) ^ 2 * ε := by
    gcongr
    nlinarith
  have h₃ : h ^ β ≤ (2 + m) ^ 2 * h ^ β :=
    le_mul_of_one_le_left (Real.rpow_nonneg hh.le _) (by nlinarith)
  calc _ = (2 + m) ^ 19 * (h ^ β + (h⁻¹) ^ 4 * (ϑ * m ^ 2 * h ^ 2 + (2 + m) * ε)) := by
        rw [← hβ]; ring
    _ ≤ (2 + m) ^ 19 * (2 * ((2 + m) ^ 2 * h ^ β) + (h⁻¹) ^ 4 * (2 * ((2 + m) ^ 2 * ε))) := by
        have h₄ : 0 ≤ (2 + m) ^ 2 * h ^ β := by positivity
        exact mul_le_mul_of_nonneg_left (add_le_add (by linarith)
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity)
    _ = _ := by ring

/-- The arithmetic of Step 7 for the far cells: `R⁴ h² = M⁴ h⁻²`. -/
private theorem far_arith {R h ε m β : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hε : 0 ≤ ε) (hm : 0 ≤ m)
    (hRh : R * h = m) :
    R ^ 4 * h ^ 2 * ε ≤ (2 + m) ^ 21 * (h ^ β + (h⁻¹) ^ 4 * ε) := by
  have h₁ : R ^ 4 * h ^ 2 = m ^ 4 * (h⁻¹) ^ 2 := by
    rw [← hRh]
    field_simp
  have h₂ : m ^ 4 ≤ (2 + m) ^ 21 :=
    (pow_le_pow_left₀ hm (by linarith) 4).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h₃ : (h⁻¹) ^ 2 ≤ (h⁻¹) ^ 4 := pow_le_pow_right₀ ((one_le_inv₀ hh).2 hh₁) (by norm_num)
  calc R ^ 4 * h ^ 2 * ε ≤ (2 + m) ^ 21 * (h⁻¹) ^ 4 * ε := by rw [h₁]; gcongr
    _ = (2 + m) ^ 21 * ((h⁻¹) ^ 4 * ε) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hh.le _))
        (by positivity)

/-- The sum of the bounds of the near and the far cells. -/
private theorem near_add_far (C a b c d d' e : ℝ) :
    2 ^ 9 * C * (a * b * c * (d * d') * e) + 2 ^ 13 * (a * b * c * (d * d') * e) =
      (2 ^ 9 * C + 2 ^ 13) * a * b * c * d * d' * e := by
  ring

section Step7

variable {hG : G.LieInput} {q : P} {R h δ r CΦ Φ0 ϑ α α' β C : ℝ} {M : ℕ} {Ed : Type u}
  [Fintype Ed] {Γ : NCGraph q R Ed} {ι : Type v} [Fintype ι] {cells : ι → Z4} {Xs : ι → Set P}
  {Wf : ι → V hG Ed → ℂ} {Φx : ι → ℝ} {B δB : V hG Ed}

/-- **The sum over the near cells** (Supplement, `lem:cell-cancellation`, Step 7). -/
theorem NearCellBound.norm_sum_near_le (hC : 0 ≤ C) (hnear : NearCellBound.{u, v} hG δ C)
    (hn : CellNumbers M R h δ r CΦ Φ0 ϑ α α' β) (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx)
    (hd : CellData Γ h α α' β B δB) (hsm : 2 ^ 12 * R * h * α ≤ r) {K : Finset Z4}
    (hK : ∀ k ∈ K, IsNearCell q R M k) :
    ‖∑ k ∈ K, fderiv ℂ (cellSum cells Wf k) B δB‖ ≤
      2 ^ 9 * C * ((1 + CΦ / r) ^ 4 * (2 + M) ^ 21 * Φ0 * (α * α') *
        (h ^ β + (h⁻¹) ^ 4 * (ϑ + Real.exp (-δ * R / 8)))) := by
  have hh := hn.h_pos
  have hcard := card_le_of_isNearCell hn.one_le_M hn.four_mul_le hK
  rw [← hn.h_eq] at hcard
  have hT : 0 ≤ C * (1 + CΦ / r) ^ 4 * Φ0 * (α * α') :=
    mul_nonneg (mul_nonneg (mul_nonneg hC (pow_nonneg (by linarith [hn.CΦ_div_nonneg]) 4))
      hn.Φ0_pos.le) (mul_nonneg hn.α_pos.le hn.α'_pos.le)
  have harith := near_arith (β := β) hh (hn.h_le.trans (by norm_num)) hn.ϑ_nonneg
    (le_add_of_nonneg_right (Real.exp_pos (-δ * R / 8)).le) (Nat.cast_nonneg M)
  have hF : 0 ≤ (2 + (M : ℝ)) ^ 19 * (ϑ * M ^ 2 * h ^ 2 + h ^ (4 + β) +
      (2 + M) * (ϑ + Real.exp (-δ * R / 8))) := by
    have := hn.ϑ_nonneg
    positivity
  calc _ ≤ ∑ _k ∈ K, C * (1 + CΦ / r) ^ 4 * Φ0 * (α * α') * ((2 + (M : ℝ)) ^ 19 *
        (ϑ * M ^ 2 * h ^ 2 + h ^ (4 + β) + (2 + M) * (ϑ + Real.exp (-δ * R / 8)))) :=
        norm_sum_le_of_le _ fun k hk ↦ (hnear hn H hd hsm (hK k hk)).trans_eq (by ring)
    _ ≤ 2 ^ 8 * (h⁻¹) ^ 4 * (C * (1 + CΦ / r) ^ 4 * Φ0 * (α * α') * ((2 + (M : ℝ)) ^ 19 *
        (ϑ * M ^ 2 * h ^ 2 + h ^ (4 + β) + (2 + M) * (ϑ + Real.exp (-δ * R / 8))))) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hT hF)
    _ = 2 ^ 8 * (C * (1 + CΦ / r) ^ 4 * Φ0 * (α * α')) * ((h⁻¹) ^ 4 * ((2 + (M : ℝ)) ^ 19 *
        (ϑ * M ^ 2 * h ^ 2 + h ^ (4 + β) + (2 + M) * (ϑ + Real.exp (-δ * R / 8))))) := by ring
    _ ≤ 2 ^ 8 * (C * (1 + CΦ / r) ^ 4 * Φ0 * (α * α')) * (2 * ((2 + (M : ℝ)) ^ 21 *
        (h ^ β + (h⁻¹) ^ 4 * (ϑ + Real.exp (-δ * R / 8))))) :=
        mul_le_mul_of_nonneg_left harith (mul_nonneg (by norm_num) hT)
    _ = _ := by ring

/-- The bound of the far cells (`CellHyp.norm_sum_far_le`) in the form of `eq:cell-cancellation`
(Supplement, `lem:cell-cancellation`, Step 7). -/
theorem CellHyp.norm_sum_far_le' (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx)
    (hn : CellNumbers M R h δ r CΦ Φ0 ϑ α α' β) (hd : CellData Γ h α α' β B δB)
    (hα : h * α ≤ r) {K : Finset Z4} (hK : ∀ k ∈ K, ¬IsNearCell q R M k) :
    ‖∑ k ∈ K, fderiv ℂ (cellSum cells Wf k) B δB‖ ≤
      2 ^ 13 * ((1 + CΦ / r) ^ 4 * (2 + M) ^ 21 * Φ0 * (α * α') *
        (h ^ β + (h⁻¹) ^ 4 * (ϑ + Real.exp (-δ * R / 8)))) := by
  have hCr := hn.CΦ_div_nonneg
  have hαα' : 0 ≤ α * α' := mul_nonneg hn.α_pos.le hn.α'_pos.le
  have hΦ0 := hn.Φ0_pos.le
  have hε : 0 ≤ ϑ + Real.exp (-δ * R / 8) := add_nonneg hn.ϑ_nonneg (Real.exp_pos _).le
  have hsq : (CΦ / r) ^ 2 ≤ (1 + CΦ / r) ^ 4 :=
    (pow_le_pow_left₀ hCr (by linarith) 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have harith := far_arith (β := β) hn.h_pos (hn.h_le.trans (by norm_num)) hε (Nat.cast_nonneg M)
    hn.R_mul_h
  have hR : 0 ≤ R ^ 4 * h ^ 2 * (ϑ + Real.exp (-δ * R / 8)) := by positivity
  calc _ ≤ 2 ^ 13 * ((CΦ / r) ^ 2 * Φ0 * (α * α') *
        (R ^ 4 * h ^ 2 * (ϑ + Real.exp (-δ * R / 8)))) :=
        (H.norm_sum_far_le hn hd hα K hK).trans_eq (by ring)
    _ ≤ 2 ^ 13 * ((1 + CΦ / r) ^ 4 * Φ0 * (α * α') * ((2 + (M : ℝ)) ^ 21 *
        (h ^ β + (h⁻¹) ^ 4 * (ϑ + Real.exp (-δ * R / 8))))) := by gcongr
    _ = _ := by ring

/-- **`eq:cell-cancellation` from the bound of a near cell** (Supplement, `lem:cell-cancellation`,
Step 7): the sum over the near cells, at most `2⁸ h⁻⁴` in number, and the far cells. -/
theorem NearCellBound.norm_fderiv_Wsum_le (hC : 0 ≤ C) (hnear : NearCellBound.{u, v} hG δ C)
    (hn : CellNumbers M R h δ r CΦ Φ0 ϑ α α' β) (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx)
    (hd : CellData Γ h α α' β B δB) (hsm : 2 ^ 12 * R * h * α ≤ r) :
    ‖fderiv ℂ (Wsum Wf) B δB‖ ≤ (2 ^ 9 * C + 2 ^ 13) * (1 + CΦ / r) ^ 4 * (2 + M) ^ 21 * Φ0 *
      α * α' * (h ^ β + (h⁻¹) ^ 4 * (ϑ + Real.exp (-δ * R / 8))) := by
  classical
  have hhα : 0 ≤ h * α := mul_nonneg hn.h_pos.le hn.α_pos.le
  have hα : h * α ≤ r := by nlinarith [hn.four_le_R]
  have hB : B ∈ ball 0 (2 * r) :=
    mem_ball_zero_iff.2 (by linarith [hd.data.norm_le hhα, hn.r_pos])
  rw [H.fderiv_Wsum_eq_sum_cellSum hB, _root_.sum_apply,
    ← sum_filter_add_sum_filter_not _ (IsNearCell q R M)]
  refine (norm_add_le _ _).trans ((add_le_add
    (hnear.norm_sum_near_le hC hn H hd hsm fun _ hk ↦ (mem_filter.1 hk).2)
    (H.norm_sum_far_le' hn hd hα fun _ hk ↦ (mem_filter.1 hk).2)).trans_eq (near_add_far ..))

end Step7

/-- **Step 7 of the proof of `lem:cell-cancellation`** (Supplement): the bound of a near cell with
the number `C` gives `eq:cell-cancellation` with the number `2⁹ C + 2¹³`. -/
theorem NearCellBound.cellCancellationBound {hG : G.LieInput} {δ C : ℝ} (hC : 0 ≤ C)
    (hnear : NearCellBound.{u, v} hG δ C) :
    CellCancellationBound.{u, v} hG δ (2 ^ 9 * C + 2 ^ 13) :=
  fun hn H hd hsm ↦ NearCellBound.norm_fderiv_Wsum_le hC hnear hn H hd hsm

/-- The bound is monotone in its number. -/
theorem CellCancellationBound.mono {hG : G.LieInput} {δ C C' : ℝ}
    (h : CellCancellationBound.{u, v} hG δ C) (hC : C ≤ C') :
    CellCancellationBound.{u, v} hG δ C' := by
  intro q R h' r CΦ Φ0 ϑ α α' β M Ed _ Γ ι _ cells Xs Wf Φx B δB hn H hd hsm
  refine (h hn H hd hsm).trans ?_
  have := hn.CΦ_div_nonneg
  have := hn.Φ0_pos
  have := hn.α_pos
  have := hn.α'_pos
  have := hn.h_pos
  have := hn.ϑ_nonneg
  gcongr

/-- **The relevant part of a sum of cell functions** (Supplement, `lem:cell-cancellation`): there is
a number `C_cc`, at most a power of `1/δ` times a number of `G`, for which `eq:cell-cancellation`
holds. -/
theorem exists_cellCancellationBound (hG : G.LieInput) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧
      ∀ δ, 0 < δ → δ ≤ 1 → CellCancellationBound.{u, v} hG δ (C * (1 / δ) ^ p) := by
  obtain ⟨C, p, hC, h⟩ := exists_nearCellBound_cellSum.{u, v} hG
  refine ⟨2 ^ 9 * C + 2 ^ 13, p, by positivity, fun δ hδ₀ hδ₁ ↦
    CellCancellationBound.mono
      (NearCellBound.cellCancellationBound (by positivity) (h δ hδ₀ hδ₁)) ?_⟩
  have : 1 ≤ (1 / δ) ^ p := one_le_pow₀ ((one_le_div hδ₀).2 hδ₁)
  linarith

/-! ### The jet -/

section Jet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {W : E → ℂ}
  {B δB : E} {r b K : ℝ}

/-- The function `g(ε) = DW(ε B)[δB]` on the disc `|ε| ≤ r / b`, for `‖B‖ ≤ b`: it is holomorphic,
bounded by `K`, zero at zero, and its coefficients are the terms `pTerm W B δB k` (Core, the proof
of `lem:jet-cancellation`). -/
private theorem jet_function (hW : AnalyticOnNhd ℂ W (ball 0 (2 * r))) (hW₀ : fderiv ℂ W 0 = 0)
    (hr : 0 < r) (hb : 0 < b) (hB : ‖B‖ ≤ b) (hK : ∀ B'', ‖B''‖ ≤ r → ‖fderiv ℂ W B'' δB‖ ≤ K) :
    ∃ ρ : ℝ≥0, (ρ : ℝ) = r / b ∧ 0 < ρ ∧
      DifferentiableOn ℂ (fun ε : ℂ ↦ fderiv ℂ W (ε • B) δB) (closedBall 0 ρ) ∧
      (∀ z ∈ sphere (0 : ℂ) ρ, ‖fderiv ℂ W (z • B) δB‖ ≤ K) ∧
      fderiv ℂ W ((0 : ℂ) • B) δB = 0 ∧
      ∀ k, Jet.cf (fun ε : ℂ ↦ fderiv ℂ W (ε • B) δB) ρ k = pTerm W B δB k := by
  have hρ : 0 < r / b := div_pos hr hb
  have hmem {ε : ℂ} (hε : ‖ε‖ ≤ r / b) : ‖ε • B‖ ≤ r := by
    rw [norm_smul]
    calc ‖ε‖ * ‖B‖ ≤ r / b * b := by gcongr
      _ = r := div_mul_cancel₀ r hb.ne'
  have hρB : r / b * ‖B‖ ≤ r := by
    calc r / b * ‖B‖ ≤ r / b * b := by gcongr
      _ = r := div_mul_cancel₀ r hb.ne'
  refine ⟨⟨r / b, hρ.le⟩, rfl, hρ, fun ε hε ↦ ?_, fun z hz ↦ ?_, by simp [hW₀], fun k ↦ ?_⟩
  · have hε' := hmem (mem_closedBall_zero_iff.1 hε)
    have h₁ : DifferentiableAt ℂ (fun x ↦ fderiv ℂ W x δB) (ε • B) :=
      (hW.fderiv _ (mem_ball_zero_iff.2 (by linarith))).differentiableAt.clm_apply
        (differentiableAt_const δB)
    exact (h₁.comp ε (differentiableAt_id.smul_const B)).differentiableWithinAt
  · exact hK _ (hmem (mem_sphere_zero_iff_norm.1 hz).le)
  · exact cf_eq_jet hW B δB hρ (hρB.trans_lt (by linarith)) k

/-- **The remainder of the jet** (Core, `lem:jet-cancellation`, `eq:jet-remainder`), for a function
`W` holomorphic for `‖x‖ < 2 r` with `DW(0) = 0`, `|DW(x)[δB]| ≤ K` for `‖x‖ ≤ r`, and
`‖B‖ ≤ b ≤ r / 2`. -/
theorem norm_fderiv_sub_pTerm_le (hW : AnalyticOnNhd ℂ W (ball 0 (2 * r)))
    (hW₀ : fderiv ℂ W 0 = 0) (hr : 0 < r) (hb : 0 < b) (hB : ‖B‖ ≤ b)
    (hK : ∀ B'', ‖B''‖ ≤ r → ‖fderiv ℂ W B'' δB‖ ≤ K) (hbr : b ≤ r / 2) :
    ‖fderiv ℂ W B δB - (pTerm W B δB 1 + pTerm W B δB 2 + pTerm W B δB 3)‖ ≤
      2 * K * (b / r) ^ 4 := by
  obtain ⟨ρ, hρ, hρ₀, hd, hs, h₀, hcf⟩ := jet_function hW hW₀ hr hb hB hK
  have h := Jet.jet_remainder hρ₀ (by rw [hρ, le_div_iff₀ hb]; linarith) hd hs h₀
  rw [hcf, hcf, hcf, one_smul, hρ, div_eq_mul_inv, ← inv_pow, inv_div] at h
  exact h

/-- **The jet of a function with a bound for small data** (Core, `lem:jet-cancellation`,
`eq:jet-cancellation`), for `W`, `r`, `b` and `K` as in `norm_fderiv_sub_pTerm_le` without
`b ≤ r / 2`: if `|DW(ε B)[δB]| ≤ ε A` for `0 < ε ≤ ε₀`, where `ε₀ ≤ 1` and `ε₀ ≤ r / (2 b)`, then
the terms of the orders two to four have a sum of at most `41 (A + 2 K ε₀³ (b / r)⁴) / ε₀²`. -/
theorem norm_pTerm_add_le (hW : AnalyticOnNhd ℂ W (ball 0 (2 * r))) (hW₀ : fderiv ℂ W 0 = 0)
    (hr : 0 < r) (hb : 0 < b) (hB : ‖B‖ ≤ b)
    (hK : ∀ B'', ‖B''‖ ≤ r → ‖fderiv ℂ W B'' δB‖ ≤ K) {ε₀ A : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1)
    (hε₂ : ε₀ ≤ r / b / 2)
    (hA : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ‖fderiv ℂ W ((ε : ℂ) • B) δB‖ ≤ ε * A) :
    ‖pTerm W B δB 1 + pTerm W B δB 2 + pTerm W B δB 3‖ ≤
      41 * (A + 2 * K * ε₀ ^ 3 * (b / r) ^ 4) / ε₀ ^ 2 := by
  obtain ⟨ρ, hρ, hρ₀, hd, hs, h₀, hcf⟩ := jet_function hW hW₀ hr hb hB hK
  have h := Jet.jet_cancellation hρ₀ hd hs h₀ hε₀ hε₁ (hρ ▸ hε₂) hA
  rw [hcf, hcf, hcf, hρ, div_eq_mul_inv (2 * K * ε₀ ^ 3), ← inv_pow, inv_div] at h
  exact h

end Jet

/-- The arithmetic of the small factors: `2 K ε₀³ (hα / r)⁴ ≤ (C_Φ / r²) Φ⁰ R h² α α'` for
`ε₀ ≤ r / (2¹² R h α)` and `K = 2¹² (C_Φ / r) Φ⁰ R⁴ h α'`. -/
private theorem jet_arith {R h r CΦ Φ0 α α' ε₀ : ℝ} (hR : 0 < R) (hh : 0 < h) (hr : 0 < r)
    (hCΦ : 0 ≤ CΦ) (hΦ0 : 0 ≤ Φ0) (hα : 0 < α) (hα' : 0 ≤ α') (hε₀ : 0 ≤ ε₀)
    (hε : ε₀ ≤ r / (2 ^ 12 * R * h * α)) :
    2 * (2 ^ 12 * (CΦ / r) * Φ0 * R ^ 4 * (h * α')) * ε₀ ^ 3 * (h * α / r) ^ 4 ≤
      CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α' := by
  calc _ ≤ 2 * (2 ^ 12 * (CΦ / r) * Φ0 * R ^ 4 * (h * α')) * (r / (2 ^ 12 * R * h * α)) ^ 3 *
        (h * α / r) ^ 4 := by gcongr
    _ = CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α' / 2 ^ 23 := by field_simp
    _ ≤ _ := div_le_self (by positivity) (by norm_num)

/-- **The proof of `lem:cell-jet-cancellation` from `lem:cell-cancellation`** (Supplement), with the
same number: the bound of `lem:cell-cancellation` at the data `ε B` and `δB` for small `ε`. -/
theorem CellCancellationBound.cellJetCancellationBound {hG : G.LieInput} {δ C : ℝ}
    (hC : CellCancellationBound.{u, v} hG δ C) : CellJetCancellationBound.{u, v} hG δ C := by
  intro _ R h r CΦ Φ0 ϑ α α' β M _ _ Γ _ _ _ _ Wf _ B δB hn H hd
  have hh := hn.h_pos
  have hr := hn.r_pos
  have hα := hn.α_pos
  have hR : 0 < R := by linarith [hn.four_le_R]
  have hhα : 0 < h * α := mul_pos hh hα
  have hB := hd.data.norm_le hhα.le
  have hW := H.analyticOnNhd_Wsum
  have hW₀ := H.fderiv_Wsum_zero hr
  have hK (B'') (hB'' : ‖B''‖ ≤ r) := H.norm_fderiv_Wsum_le hn hd hB''
  refine ⟨?_, fun hsmall ↦ (norm_fderiv_sub_pTerm_le hW hW₀ hr hhα hB hK hsmall).trans_eq
    (by ring)⟩
  -- the small factors
  have hc : 0 < 2 ^ 12 * R * h * α := by positivity
  obtain ⟨ε₀, hε₀, hε₁, hεc, hεinv⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ε₀ ≤ r / (2 ^ 12 * R * h * α) ∧ 1 / ε₀ ^ 2 ≤ max 1 ((2 ^ 12 * R * h * α / r) ^ 2) := by
    refine ⟨min 1 (r / (2 ^ 12 * R * h * α)), lt_min one_pos (div_pos hr hc), min_le_left _ _,
      min_le_right _ _, ?_⟩
    rcases min_choice 1 (r / (2 ^ 12 * R * h * α)) with h | h <;> rw [h]
    · simp
    · rw [one_div, ← inv_pow, inv_div]
      exact le_max_right _ _
  have hε₂ : ε₀ ≤ r / (h * α) / 2 := by
    refine hεc.trans ?_
    rw [div_div]
    exact div_le_div_of_nonneg_left hr.le (by positivity) (by nlinarith [hn.four_le_R])
  set A := C * (1 + CΦ / r) ^ 4 * (2 + M) ^ 21 * Φ0 * α * α' *
    (h ^ β + (h⁻¹) ^ 4 * (ϑ + Real.exp (-δ * R / 8))) with hA
  have hεA (ε : ℝ) (hε : 0 < ε) (hεε₀ : ε ≤ ε₀) :
      ‖fderiv ℂ (Wsum Wf) ((ε : ℂ) • B) δB‖ ≤ ε * A := by
    have hsm : 2 ^ 12 * R * h * (ε * α) ≤ r := by
      have := (le_div_iff₀ hc).1 (hεε₀.trans hεc)
      linarith
    refine (hC (hn.smul hε (hεε₀.trans hε₁)) H
      ⟨hd.data.smul Γ hε.le, hd.dataVariation, hd.eq_zero⟩ hsm).trans_eq ?_
    rw [hA]
    ring
  have hA₀ : 0 ≤ A := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hεA ε₀ hε₀ le_rfl)) hε₀
  have hCΦ : 0 ≤ CΦ := by linarith [hn.one_le_CΦ]
  have harith := jet_arith hR hh hr hCΦ hn.Φ0_pos.le hα hn.α'_pos.le hε₀.le hεc
  have hT : 0 ≤ CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α' :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hn.Φ0_pos.le) hR.le)
      (sq_nonneg h)) hα.le) hn.α'_pos.le
  calc _ ≤ 41 * (A + 2 * (2 ^ 12 * (CΦ / r) * Φ0 * R ^ 4 * (h * α')) * ε₀ ^ 3 *
          (h * α / r) ^ 4) / ε₀ ^ 2 := norm_pTerm_add_le hW hW₀ hr hhα hB hK hε₀ hε₁ hε₂ hεA
    _ ≤ 41 * (A + CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α') / ε₀ ^ 2 := by gcongr
    _ = 41 * (1 / ε₀ ^ 2) * (A + CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α') := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεinv (by norm_num))
        (add_nonneg hA₀ hT)

/-- **The jet of a sum of cell functions** (Supplement, `lem:cell-jet-cancellation`): there is a
number `C_cc`, at most a power of `1/δ` times a number of `G`, for which `eq:cell-cancellation`
holds under the hypotheses of `lem:cell-cancellation`, and for which, without the condition `2¹² R h
α ≤ r`, the terms of the orders two to four and the remainder have the bounds of Core,
`lem:jet-cancellation`. -/
theorem exists_cellJetCancellationBound (hG : G.LieInput) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ δ, 0 < δ → δ ≤ 1 →
      CellCancellationBound.{u, v} hG δ (C * (1 / δ) ^ p) ∧
        CellJetCancellationBound.{u, v} hG δ (C * (1 / δ) ^ p) := by
  obtain ⟨C, p, hC, h⟩ := exists_cellCancellationBound.{u, v} hG
  exact ⟨C, p, hC, fun δ hδ₀ hδ₁ ↦ ⟨h δ hδ₀ hδ₁,
    CellCancellationBound.cellJetCancellationBound (h δ hδ₀ hδ₁)⟩⟩

end CoreLean.RetainedNear

end
