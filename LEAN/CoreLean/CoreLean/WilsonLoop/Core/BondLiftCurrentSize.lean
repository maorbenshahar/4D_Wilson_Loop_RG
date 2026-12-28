module

public import CoreLean.CurvatureProduct
public import CoreLean.RetainedUnitCurrent
public import CoreLean.TW12
public import CoreLean.WalkGRemainder
public import CoreLean.WilsonLoop.Core.BondLiftAdjoint
public import CoreLean.WilsonLoop.Core.CompLiftCurl

/-!
# The size of the lift of a current

Core `def:chain-fields` puts the source of the third field on the bonds of a layer by the lifts
`μ(c) = I_c^TJ(U)`, and the proof of `lem:cut-source-size` bounds them by `R³‖μ‖_∞ ≤ Cr`, where `R`
is the spacing of the layer and `U = e^{iX}` a field with `R|A| ≤ r` and `R²|∇A| ≤ r`, `X = a₀A`.

The current is `J = D_U^*F` with `R²|F| ≤ Cr`.  One difference of the fine lattice would cost the
factor `a₀⁻¹` instead of `R⁻¹`, so it is moved to the lift: `⟨I_c^TJ, Z⟩ = ⟨F, D_U I_c Z⟩`, and the
curl of the lift costs `R⁻¹` only (`Core/CompLiftCurl.lean`).

## Main statements

* `CoreLean.WilsonLoop.norm_curv_UX_le`: the bound of the curvature `F(e^{iX})`.
* `CoreLean.WilsonLoop.norm_pair1_Ds2_le`: `|⟨A, D_U^*F⟩| ≤ |a|⁴ ‖F‖_∞ Σ‖D_UA‖`.
* `CoreLean.WilsonLoop.exists_norm_bondLiftAdjoint_current_le`: `R³‖I_c^TJ(e^{iX})‖ ≤ Cr`.

## References

* Core `lem:cut-source-size`, `def:chain-fields`, `def:current`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Lattices SequenceIndex SequenceAverages SequenceOperators PairConcrete
  MultiscaleAverages ConcretePairing RelativeAverage

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A matrix is bounded by its pairing with its adjoint. -/
theorem sq_norm_le_mul_norm_ntr_conjTranspose [NeZero N] (X : Mat) :
    ‖X‖ ^ 2 ≤ N * ‖ntr (X * Xᴴ)‖ := by
  have h1 := opNorm_le_sqrt_mul_hs X
  have h2 : hs X ^ 2 ≤ ‖ntr (X * Xᴴ)‖ := by
    rw [hs, Real.sq_sqrt (hs2_nonneg X), hs2, ntr_mul_comm]
    exact Complex.re_le_norm _
  calc ‖X‖ ^ 2 ≤ (Real.sqrt N * hs X) ^ 2 := pow_le_pow_left₀ (norm_nonneg X) h1 2
    _ = N * hs X ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)

section Curvature

variable [NeZero n]

/-- **The imaginary part of a plaquette of `e^{iX}`** is bounded by the increments of `X` and the
square of its size. -/
theorem norm_imW_plaq_UX_le [NeZero N] {X : Form1 N n} {η : ℝ} (hX : ‖X‖ ≤ 1 / 32)
    (hη : ∀ ρ z σ, ‖X ρ (z + unit _ σ) - X ρ z‖ ≤ η) (μ ν : Fin 4) (x : Site n) :
    ‖imW (plaq (UX X) μ ν x)‖ ≤ 2 * η + 16 * ‖X‖ ^ 2 := by
  have hY (ρ z) : ‖X ρ z‖ ≤ ‖X‖ := (norm_le_pi_norm (X ρ) z).trans (norm_le_pi_norm X ρ)
  have hp : plaq (UX X) μ ν x = expU (Complex.I • X μ x) * expU (Complex.I • X ν (x + unit n μ)) *
      expU (Complex.I • -X μ (x + unit n ν)) * expU (Complex.I • -X ν x) := by
    rw [plaq_eq]
    simp only [UX, moveC, oneC, mul_one, smul_neg, expU_inv]
  have h := norm_imW_four_le (X μ x) (X ν (x + unit n μ)) (-X μ (x + unit n ν)) (-X ν x)
  rw [← hp, norm_neg, norm_neg] at h
  have hX0 := norm_nonneg X
  have hcomm {A B : Mat} (hA : ‖A‖ ≤ ‖X‖) (hB : ‖B‖ ≤ ‖X‖) : ‖A * B - B * A‖ ≤ 2 * ‖X‖ ^ 2 := by
    have h1 := (norm_mul_le A B).trans (mul_le_mul hA hB (norm_nonneg _) hX0)
    have h2 := (norm_mul_le B A).trans (mul_le_mul hB hA (norm_nonneg _) hX0)
    linarith [norm_sub_le (A * B) (B * A)]
  have h₁ := hY μ x
  have h₂ := hY ν (x + unit n μ)
  have h₃ : ‖-X μ (x + unit n ν)‖ ≤ ‖X‖ := by rw [norm_neg]; exact hY _ _
  have h₄ : ‖-X ν x‖ ≤ ‖X‖ := by rw [norm_neg]; exact hY _ _
  have hC := norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le (hcomm h₁ h₂) (hcomm h₁ h₃)) (hcomm h₁ h₄)) (hcomm h₂ h₃)) (hcomm h₂ h₄))
      (hcomm h₃ h₄)
  have hI : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
  have hS : ‖X μ x + X ν (x + unit n μ) + -X μ (x + unit n ν) + -X ν x‖ ≤ 2 * η := by
    rw [show X μ x + X ν (x + unit n μ) + -X μ (x + unit n ν) + -X ν x =
      (X ν (x + unit n μ) - X ν x) - (X μ (x + unit n ν) - X μ x) by abel]
    linarith [norm_sub_le (X ν (x + unit n μ) - X ν x) (X μ (x + unit n ν) - X μ x),
      hη ν x μ, hη μ x ν]
  set s := ‖X μ x‖ + ‖X ν (x + unit n μ)‖ + ‖X μ (x + unit n ν)‖ + ‖X ν x‖
  have hs0 : 0 ≤ s := by positivity
  have hs : s ≤ 4 * ‖X‖ := by linarith [hY μ (x + unit n ν), hY ν x]
  have hφ : phi3 s ≤ ‖X‖ ^ 2 := by
    refine (phi3_le_fifth hs0 (by linarith)).trans ?_
    have h5 := pow_le_pow_left₀ hs0 hs 3
    have h6 : ‖X‖ ^ 3 ≤ ‖X‖ ^ 2 * (1 / 32) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hX (sq_nonneg _)
    nlinarith [sq_nonneg ‖X‖]
  refine (norm_le_insert' _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hS (norm_smul_le _ _))) (h.trans hφ)).trans ?_)
  rw [hI]
  linarith [sq_nonneg ‖X‖]

/-- **The curvature of `e^{iX}`** (Core, the proof of `lem:cut-source-size`: "the
plaquettes by `Cr(t/R)²`"): `|a|²‖F‖ ≤ √N(2η + 16‖X‖²)` for increments of `X` of at most `η`.
For `R‖X‖ ≤ |a|r` and `R²η ≤ |a|²r` this is `R²‖F‖ ≤ Cr`. -/
theorem norm_curv_UX_le [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (a : ℂ) {X : Form1 N n}
    {η : ℝ} (hX : ‖X‖ ≤ 1 / 32) (hη : ∀ ρ z σ, ‖X ρ (z + unit _ σ) - X ρ z‖ ≤ η) (μ ν : Fin 4)
    (x : Site n) : ‖curv a hG (UX X) μ ν x‖ ≤
      (‖a‖ ^ 2)⁻¹ * (Real.sqrt N * (2 * η + 16 * ‖X‖ ^ 2)) := by
  rw [curv, norm_smul, norm_inv, norm_pow]
  exact mul_le_mul_of_nonneg_left ((WalkGSeries.norm_piProj_le hG _).trans
    (mul_le_mul_of_nonneg_left (norm_imW_plaq_UX_le hX hη μ ν x) (Real.sqrt_nonneg _)))
      (by positivity)

/-- **Summation by parts with the `L¹` norm of the curl**: `|⟨A, D_U^*F⟩| ≤ |a|⁴ ‖F‖_∞ Σ‖D_UA‖`. -/
theorem norm_pair1_Ds2_le [NeZero N] (a : ℂ) (U : Config N n) (A : Form1 N n) {F : Form2 N n}
    (hF : ∀ μ ν, μ ≠ ν → F ν μ = fun x ↦ -F μ ν x) {f : ℝ} (hf : ∀ μ ν x, ‖F μ ν x‖ ≤ f) :
    ‖pair1 a A (Ds2 a U F)‖ ≤ ‖a‖ ^ 4 * f * (D1 a U A).sumNorm := by
  have hf0 : 0 ≤ f := (norm_nonneg _).trans (hf 0 0 0)
  rw [← pair2_D1 a U A F hF, pair2, Form2.sumNorm, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun μ _ ↦ ?_
  rw [Finset.mul_sum]
  refine norm_sum_le_of_le _ fun ν _ ↦ ?_
  split_ifs with h
  · rw [pair0, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun x _ ↦ ?_
    rw [norm_mul, norm_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((RetainedUnit.norm_ntr_le_mul _ _).trans ?_) (by positivity)
    rw [mul_comm f]
    exact mul_le_mul_of_nonneg_left (hf μ ν x) (norm_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ norm_nonneg _)

end Curvature

/-- The `L¹` norm of a datum on one bond. -/
theorem sumNorm_bondSingle {S : SeqDom} (c : LBond S) (Z : Mat) :
    (bondSingle S c Z).sumNorm = ‖Z‖ := by
  rw [Form1.sumNorm, Finset.sum_eq_single c.1.2.2, Finset.sum_eq_single (crd S c.1.1 c.1.2.1)]
  · rw [bondSingle_apply, Pi.single_eq_same, Pi.single_eq_same]
  · intro y _ hy
    rw [bondSingle_apply, Pi.single_eq_same, Pi.single_eq_of_ne hy, norm_zero]
  · simp
  · intro μ _ hμ
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [bondSingle_apply, Pi.single_eq_of_ne hμ, Pi.zero_apply, norm_zero]
  · simp

/-- **The estimate `R³‖μ‖_∞ ≤ Cr` of the lifts of the current** (Core, the proof of
`lem:cut-source-size`): there are `r₀ > 0` and `K`, depending on `G` and `L = 2h + 1` only, such
that for a bond `c` of a layer of spacing `R = L^ja₀` and a field `U = e^{iX}` with `X = a₀A`,
`R|A| ≤ r` and `R²|∂A| ≤ r`, for `r ≤ r₀`, the datum `μ(c) = I_c^TJ(U)` has `R³‖μ(c)‖ ≤ Kr`. -/
theorem exists_norm_bondLiftAdjoint_current_le [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] {h : ℕ} (hh : 1 ≤ h) :
    ∃ r₀ > (0 : ℝ), ∃ K > (0 : ℝ), ∀ {S : SeqDom}, SequenceAverages.hS S = h → ∀ (hG : G.LieInput)
      (c : LBond S) {X : Form1 N (SequenceAverages.N0 S)} {r : ℝ}, r ≤ r₀ →
      (S.L : ℝ) ^ c.1.1 * ‖X‖ ≤ r →
      (∀ ρ z σ, ((S.L : ℝ) ^ c.1.1) ^ 2 * ‖X ρ (z + unit _ σ) - X ρ z‖ ≤ r) →
      c.ac ^ 3 * ‖bondLiftAdjoint hG (UX X) (current (aC S) hG (UX X)) c‖ ≤ K * r := by
  obtain ⟨r₀, hr₀, K, hK, H⟩ := exists_sumNorm_D1_compLift_le (N := N) G G.isClosed_mats hh
  refine ⟨min r₀ (1 / 32), by positivity, N * (K * (Real.sqrt N * 18)) + 1, by positivity,
    fun {S} hS hG c {X r} hr hX hη ↦ ?_⟩
  subst hS
  have hr0 : 0 ≤ r := le_trans (by positivity) hX
  set P : ℝ := (S.L : ℝ) ^ c.1.1 with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hP0 : 0 < P := by linarith
  have ha := a0_pos S
  set a := a0 S
  have hac : c.ac = P * a := WalkFamilies.sp_eq_a0 _
  have ha' : ‖aC S‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  set U : Config N (SequenceAverages.N0 S) := UX X
  set μ := bondLiftAdjoint hG U (current (aC S) hG U) c with hμ
  -- the size of `X` and of the curvature
  have hXP : ‖X‖ ≤ r * P⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hP0, mul_comm]
    exact hX
  have hX32 : ‖X‖ ≤ 1 / 32 := hXP.trans ((mul_le_of_le_one_right hr0 (inv_le_one_of_one_le₀
    hP1)).trans (hr.trans (min_le_right _ _)))
  have hr1 : r ≤ 1 := hr.trans ((min_le_right _ _).trans (by norm_num))
  have hf (κ ν : Fin 4) (x : Site (SequenceAverages.N0 S)) : ‖curv (aC S) hG U κ ν x‖ ≤
      (a ^ 2)⁻¹ * (Real.sqrt N * (18 * (r * (P ^ 2)⁻¹))) := by
    have h1 := norm_curv_UX_le hG (aC S) hX32 (η := r * (P ^ 2)⁻¹) (fun ρ z σ ↦ by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact hη ρ z σ) κ ν x
    rw [ha'] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      (by positivity))
    have h2 : ‖X‖ ^ 2 ≤ r * (P ^ 2)⁻¹ := by
      refine (pow_le_pow_left₀ (norm_nonneg X) hXP 2).trans ?_
      rw [mul_pow, inv_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  -- the pairing with the adjoint of `μ`
  have hZ : μᴴ ∈ G.lieC := GaugeGroup.conjTranspose_mem_lieC (bondLiftAdjoint_mem_lieC hG _ c)
  have hpair := pairForm1_bondLift (U := U) hG (current (aC S) hG U) c hZ
  rw [pairForm1_symm, pairForm1_apply, current] at hpair
  have h1 := norm_pair1_Ds2_le (aC S) U (bondLift S U c μᴴ)
    (fun κ ν _ ↦ curv_antisymm (aC S) hG U κ ν) hf
  have h2 : (D1 (aC S) U (bondLift S U c μᴴ)).sumNorm ≤ _ :=
    H rfl c.2.1 (hr.trans (min_le_left _ _)) hX hη (aC S) (bondSingle S c μᴴ)
  rw [sumNorm_bondSingle, norm_inv, ha', Matrix.l2_opNorm_conjTranspose, ← hP] at h2
  have h3 := sq_norm_le_mul_norm_ntr_conjTranspose μ
  rw [hpair, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by rw [hac]; positivity), ha',
    hac] at h1
  have h4 : (P * a) * ‖μ‖ * ((P * a) ^ 3 * ‖μ‖) ≤
      (P * a) * ‖μ‖ * (N * (K * (Real.sqrt N * 18)) * r) := by
    have h5 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
      (Nat.cast_nonneg (α := ℝ) N)
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (P * a) ^ 4)
    calc (P * a) * ‖μ‖ * ((P * a) ^ 3 * ‖μ‖) = (P * a) ^ 4 * ‖μ‖ ^ 2 := by ring
      _ ≤ _ := h6
      _ = N * ((P * a) ^ 4 * ‖ntr (μ * μᴴ)‖) := by ring
      _ ≤ _ := h5
      _ = _ := by field_simp
  rw [hac]
  rcases (norm_nonneg μ).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    positivity
  · refine (le_of_mul_le_mul_left h4 (by positivity)).trans ?_
    linarith

end CoreLean.WilsonLoop
