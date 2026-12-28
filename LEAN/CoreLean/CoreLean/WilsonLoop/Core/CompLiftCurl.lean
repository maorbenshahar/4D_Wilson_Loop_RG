module

public import CoreLean.WilsonLoop.Core.LiftSums

/-!
# The curl of the lift through all scales

Core `def:chain-fields` lifts a datum on a bond of `T^{(J)}` successively to the fine lattice, at
the averages of a configuration `U`.  This file bounds the curl `D_U` of the lift for a field
`U = e^{iX}` with `L^J‖X‖ ≤ r` and increments at most `rL^{-2J}` over the bonds, for `r` below a
number of `L`, `N` and the gauge group:

`Σ‖D_U I C‖ ≤ K L^{4J} (L^J a)⁻¹ Σ‖C‖`,

as if there were one scale only.  This is the sum over the scales in the proof of Core
`lem:cut-source-size`, in the dual form (`Core/LiftSums.lean`): with `R = L^J a` and `t = L^j a` the
factors of the scales are `1 + Crt/R`, and `∏_t (1 + Crt/R) ≤ e^{CrL/(L-1)}`.

## Main statements

* `CoreLean.MultiscaleAverages.sumNorm_D1_UX_le`: one difference costs `48|a|⁻¹`.
* `CoreLean.MultiscaleAverages.exists_sumNorm_D1_compLift_le`: the bound through all scales.

## Implementation notes

The product of the factors is not written out: with `w_j = L^{j-J}` the bound at the scale `j` has
the factor `1 + Krw_j`, and `(1 + Krw_j)(1 + Crw_j) ≤ 1 + Krw_{j+1}` since `L ≥ 3`.

## References

* Core `lem:cut-source-size`, `def:chain-fields`, `prop:relative-average-order`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

namespace MultiscaleAverages

open Lattices LatticePaths BlockPaths RelativeAverage AverageHolo RetainedUnit

variable {h m k j : ℕ}

/-- One difference of a `1`-form at `e^{iX}`, in the `L¹` norm. -/
theorem sumNorm_D1_UX_le [NeZero N] {X : Form1 N (nn h m k j)} (hX : ‖X‖ ≤ 1 / 4) (a : ℂ)
    (C : Form1 N (nn h m k j)) : (D1 a (UX X) C).sumNorm ≤ 48 * ‖a⁻¹‖ * C.sumNorm := by
  have hval (μ ν : Fin 4) (x : Site (nn h m k j)) : ‖D1 a (UX X) C μ ν x‖ ≤
      3 * ‖a⁻¹‖ * ((‖C ν x‖ + ‖C ν (x + unit _ μ)‖) + (‖C μ x‖ + ‖C μ (x + unit _ ν)‖)) := by
    have hD (κ ρ : Fin 4) : ‖Dfw a (UX X) κ (C ρ) x‖ ≤
        3 * ‖a⁻¹‖ * (‖C ρ x‖ + ‖C ρ (x + unit _ κ)‖) := by
      rw [Dfw, norm_smul]
      have h1 := norm_Ad_UX_sub_le hX κ x (C ρ (x + unit _ κ))
      have h2 := norm_le_norm_add_norm_sub' (Ad (UX (N := N) X κ x) (C ρ (x + unit _ κ)))
        (C ρ (x + unit _ κ))
      have h3 := norm_sub_le (Ad (UX (N := N) X κ x) (C ρ (x + unit _ κ))) (C ρ x)
      have h4 := mul_le_mul_of_nonneg_right (by linarith : 8 * ‖X‖ ≤ 2)
        (norm_nonneg (C ρ (x + unit _ κ)))
      have h5 := mul_le_mul_of_nonneg_left (h3.trans (by linarith [norm_nonneg (C ρ x)] :
        _ ≤ 3 * (‖C ρ x‖ + ‖C ρ (x + unit _ κ)‖))) (norm_nonneg a⁻¹)
      linarith
    refine (norm_sub_le _ _).trans ((add_le_add (hD μ ν) (hD ν μ)).trans_eq (by ring))
  refine (Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦
    Finset.sum_le_sum fun x _ ↦ hval μ ν x).trans_eq ?_
  simp only [← Finset.mul_sum, Form1.sum_plaquette]
  ring

/-- The numbers of the step from one scale to the next in `exists_sumNorm_D1_compLift_le`. -/
private theorem step_le {K κ s Q L b x y n₁ n₂ : ℝ} (hs : 0 ≤ s) (hκ : 0 ≤ κ) (hκK : 4 * κ ≤ K)
    (hK : K * s ≤ 1) (hQ : 0 ≤ Q) (hL : 3 ≤ L) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : n₁ ≤ Q * ((1 + κ * s) * y)) (h₂ : n₂ ≤ Q * ((1 + κ * s) * x + κ * s * b * y)) :
    (1 + K * s) * n₂ + K * s * b * n₁ ≤
      Q * ((1 + K * (L * s)) * x + K * (L * s) * b * y) := by
  have hK0 : 0 ≤ K := by linarith
  have hKs : 0 ≤ K * s := by positivity
  have hκs : 0 ≤ κ * s := by positivity
  have hκs' : κ * s ≤ K * s / 4 := by nlinarith
  have hLs : 3 * (K * s) ≤ K * (L * s) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 1 + K * s)
  have h4 := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ K * s * b)
  have h5 : (1 + K * s) * (1 + κ * s) ≤ 1 + K * (L * s) := by nlinarith
  have h6 : (1 + K * s) * (κ * s) + K * s * (1 + κ * s) ≤ K * (L * s) := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h5 hx)
    (mul_le_mul_of_nonneg_right h6 (mul_nonneg hb hy))) hQ
  linarith

/-- **The averages of a slowly varying field at the scales `j ≤ J`** (Core, the proof of
`lem:cut-source-size`: "at spacing `t ≤ R` the links differ from `1` by at most `Crt/R` and the
plaquettes by `Cr(t/R)²`"): for a form `X` of the fine lattice with `L^J‖X‖ ≤ r` and increments at
most `rL^{-2J}`, the average `M^j(e^{iX})` is `e^{iX_j}` with `‖X_j‖ ≤ K r w_j` and increments at
most `K r w_j²`, where `w_j = L^{j-J}` is the ratio `t/R`. -/
theorem exists_levelLog_scale_bounds [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (hh : 1 ≤ h) : ∃ r₀ > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {S : SeqDom}, SequenceAverages.hS S = h →
      ∀ {J : ℕ}, J ≤ S.k → ∀ {X : Form1 N (nn (SequenceAverages.hS S) S.mT S.k 0)} {r : ℝ},
      r ≤ r₀ → (S.L : ℝ) ^ J * ‖X‖ ≤ r →
      (∀ ρ z σ, ((S.L : ℝ) ^ J) ^ 2 * ‖X ρ (z + unit _ σ) - X ρ z‖ ≤ r) →
      ∀ j ≤ J, Mpow (SequenceAverages.hS S) S.mT S.k (fun _ ↦ True) logM (UX X) j =
          UX (levelLog (SequenceAverages.hS S) S.mT S.k X j) ∧
        ‖levelLog (SequenceAverages.hS S) S.mT S.k X j‖ ≤
          K * (r * ((S.L : ℝ) ^ j * ((S.L : ℝ) ^ J)⁻¹)) ∧
        ∀ ρ z σ, ‖levelLog (SequenceAverages.hS S) S.mT S.k X j ρ (z + unit _ σ) -
          levelLog (SequenceAverages.hS S) S.mT S.k X j ρ z‖ ≤
            K * (r * ((S.L : ℝ) ^ j * ((S.L : ℝ) ^ J)⁻¹) ^ 2) := by
  obtain ⟨c, hc, K, hK, hlev⟩ := exists_levelLog_bounds (N := N) G hG hh
  refine ⟨c, hc, K, hK, fun {S} hS {J} hJ {X r} hrc hX hη j hj ↦ ?_⟩
  subst hS
  have hr0 : 0 ≤ r := le_trans (by positivity) hX
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLh : ((2 * SequenceAverages.hS S + 1 : ℕ) : ℝ) = S.L := by rw [← SequenceAverages.L_eq]
  have hP0 : 0 < (S.L : ℝ) ^ J := by positivity
  have hXj : (S.L : ℝ) ^ j * ‖X‖ ≤ r * ((S.L : ℝ) ^ j * ((S.L : ℝ) ^ J)⁻¹) := by
    have h1 : ‖X‖ ≤ r * ((S.L : ℝ) ^ J)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hP0, mul_comm]
      exact hX
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  have hXc : ((2 * SequenceAverages.hS S + 1 : ℕ) : ℝ) ^ j * ‖X‖ ≤ c := by
    rw [hLh]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hj) (norm_nonneg X)).trans
      (hX.trans hrc)
  obtain ⟨h1, h2, -⟩ := hlev rfl (hj.trans hJ) hXc
  rw [hLh] at h2
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left hXj hK), fun ρ z σ ↦ ?_⟩
  have h3 := norm_levelLog_add_unit_sub_le (hj.trans hJ) hK
    (fun {_ _} h4 h5 ↦ (hlev rfl (hj.trans hJ) h4).2.2 h5) hXc (η := r * (((S.L : ℝ) ^ J)⁻¹) ^ 2)
    (fun ρ z σ ↦ by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact hη ρ z σ) ρ z σ
  rw [hLh] at h3
  exact h3.trans_eq (by ring)

/-- **The induction over the scales** for the curl of the lift: `w_j` is the ratio `t/R` of the
spacings, and `b = R⁻¹`.  The factor of the scale `j` is `1 + Krw_j`. -/
private theorem sumNorm_D1_compLift_le_of_scales [NeZero N] {S : SeqDom} {J : ℕ} (hJ : J ≤ S.k)
    {X : Form1 N (nn (SequenceAverages.hS S) S.mT S.k 0)} {a : ℂ} {r K₀ K₁ K b : ℝ} {w : ℕ → ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hKr : 4 * (K * r) ≤ 1)
    (hK : 4 * (K₀ * (K₁ ^ 2 + K₁)) ≤ K) (hb0 : 0 ≤ b) (hw0 : ∀ j, 0 < w j)
    (hw1 : ∀ j ≤ J, w j ≤ 1) (hw : ∀ j, w (j + 1) = S.L * w j)
    (hunit : ∀ j, ‖((S.L : ℂ) ^ j * a)⁻¹‖ * w j = b)
    (hform : ∀ j ≤ J, Mpow (SequenceAverages.hS S) S.mT S.k (fun _ ↦ True) logM (UX X) j =
          UX (levelLog (SequenceAverages.hS S) S.mT S.k X j) ∧
        ‖levelLog (SequenceAverages.hS S) S.mT S.k X j‖ ≤ K₁ * (r * w j) ∧
        ∀ ρ z σ, ‖levelLog (SequenceAverages.hS S) S.mT S.k X j ρ (z + unit _ σ) -
          levelLog (SequenceAverages.hS S) S.mT S.k X j ρ z‖ ≤ K₁ * (r * w j ^ 2))
    (hstep : ∀ {j : ℕ}, j < S.k → 6 * SequenceAverages.hS S + 4 ≤
        nn (SequenceAverages.hS S) S.mT S.k j →
      ∀ {X : Form1 N (nn (SequenceAverages.hS S) S.mT S.k j)} {δ η : ℝ}, ‖X‖ ≤ δ →
      (∀ ρ z σ, ‖X ρ (z + unit _ σ) - X ρ z‖ ≤ η) → K₀ * δ ≤ 1 → K₀ * (δ ^ 2 + η) ≤ 1 →
      ∀ (a : ℂ) (C : Form1 N (nn (SequenceAverages.hS S) S.mT S.k (j + 1))),
        (stepLift (SequenceAverages.hS S) S.mT S.k j (UX X) C).sumNorm ≤
          ((2 * SequenceAverages.hS S + 1 : ℕ) : ℝ) ^ 4 * ((1 + K₀ * δ) * C.sumNorm) ∧
        (D1 a (UX X) (stepLift (SequenceAverages.hS S) S.mT S.k j (UX X) C)).sumNorm ≤
          ((2 * SequenceAverages.hS S + 1 : ℕ) : ℝ) ^ 4 * ((1 + K₀ * δ) *
            (D1 (((2 * SequenceAverages.hS S + 1 : ℕ) : ℂ) * a)
              (Mcfg (SequenceAverages.hS S) S.mT S.k (fun _ ↦ True) logM j (UX X)) C).sumNorm +
            K₀ * (δ ^ 2 + η) * ‖a⁻¹‖ * C.sumNorm)) :
    ∀ j ≤ J, ∀ C : Form1 N (nn (SequenceAverages.hS S) S.mT S.k j),
      (D1 a (UX X) (compLift (SequenceAverages.hS S) S.mT S.k (UX X) j C)).sumNorm ≤
        ((S.L : ℝ) ^ 4) ^ j * ((1 + K * (r * w j)) * (D1 ((S.L : ℂ) ^ j * a)
          (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ ↦ True) logM (UX X) j) C).sumNorm +
            K * (r * w j) * b * C.sumNorm) := by
  have hLh : ((2 * SequenceAverages.hS S + 1 : ℕ) : ℝ) = S.L := by rw [← SequenceAverages.L_eq]
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hκ : 0 ≤ K₀ * (K₁ ^ 2 + K₁) := by positivity
  have hK0 : 0 ≤ K := by linarith
  intro j
  induction j with
  | zero =>
    intro _ C
    have h1 := (D1 a (UX X) C).sumNorm_nonneg
    have h2 := C.sumNorm_nonneg
    have h3 : 0 ≤ K * (r * w 0) := by have := hw0 0; positivity
    have h4 : (D1 ((S.L : ℂ) ^ 0 * a) (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ ↦ True) logM
        (UX X) 0) C).sumNorm = (D1 a (UX X) C).sumNorm := by
      rw [pow_zero, one_mul]
      rfl
    rw [h4, pow_zero, one_mul]
    change (D1 a (UX X) C).sumNorm ≤ _
    have h5 := mul_nonneg h3 h1
    have h6 := mul_nonneg (mul_nonneg h3 hb0) h2
    linarith
  | succ j ih =>
    intro hj C
    have hj' : j ≤ J := by omega
    obtain ⟨h1, h2, h3⟩ := hform j hj'
    have hwj := hw0 j
    have hrw0 : 0 ≤ r * w j := by positivity
    have hrw1 : r * w j ≤ r := mul_le_of_le_one_right hr0 (hw1 j hj')
    have hKrw := mul_le_mul_of_nonneg_left hrw1 hK0
    have hκr := mul_le_mul_of_nonneg_right hK hrw0
    have hε : (K₁ * (r * w j)) ^ 2 + K₁ * (r * w j ^ 2) ≤ (K₁ ^ 2 + K₁) * (r * w j) * w j := by
      have h4 : r ^ 2 ≤ r := by nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ K₁ ^ 2 * w j ^ 2)
      linarith
    have hδ' : K₀ * (K₁ * (r * w j)) ≤ K₀ * (K₁ ^ 2 + K₁) * (r * w j) := by
      have h4 := mul_nonneg hK₀ (mul_nonneg (sq_nonneg K₁) hrw0)
      linarith
    have hε' : K₀ * ((K₁ * (r * w j)) ^ 2 + K₁ * (r * w j ^ 2)) ≤
        K₀ * (K₁ ^ 2 + K₁) * (r * w j) * w j :=
      (mul_le_mul_of_nonneg_left hε hK₀).trans_eq (by ring)
    have hn : 6 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k j := by
      have h4 : 2 ≤ S.mT + (S.k - j) := by have := S.one_le_mT; omega
      have h5 := Nat.pow_le_pow_right (by omega : 0 < 2 * SequenceAverages.hS S + 1) h4
      have h6 := S.three_le_L
      rw [SequenceAverages.L_eq] at h6
      rw [nn]
      nlinarith
    obtain ⟨h4, h5⟩ := hstep (by omega : j < S.k) hn h2 h3 (by linarith)
      (hε'.trans ((mul_le_of_le_one_right (by positivity) (hw1 j hj')).trans (by linarith)))
        ((S.L : ℂ) ^ j * a) C
    rw [← h1] at h4 h5
    have hLc : ((2 * SequenceAverages.hS S + 1 : ℕ) : ℂ) * ((S.L : ℂ) ^ j * a) =
        (S.L : ℂ) ^ (j + 1) * a := by
      rw [← SequenceAverages.L_eq, pow_succ]
      ring
    rw [hLc, hLh] at h5
    rw [hLh] at h4
    have hx := (D1 ((S.L : ℂ) ^ (j + 1) * a) (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ ↦ True)
      logM (UX X) (j + 1)) C).sumNorm_nonneg
    have hy := C.sumNorm_nonneg
    have h6 := step_le (K := K) (κ := K₀ * (K₁ ^ 2 + K₁)) (s := r * w j) (Q := (S.L : ℝ) ^ 4)
      (L := S.L) (b := b) hrw0 hκ hK (by linarith) (by positivity) hL3 hb0 hx hy
      (h4.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hy)
        (by positivity)))
      (h5.trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (by linarith) hx) (mul_le_mul_of_nonneg_right ?_ hy))
          (by positivity)))
    · have hww : r * w (j + 1) = S.L * (r * w j) := by
        rw [hw]
        ring
      rw [compLift_succ, LinearMap.comp_apply, hww, pow_succ, mul_assoc]
      exact (ih hj' _).trans (mul_le_mul_of_nonneg_left h6 (by positivity))
    · rw [← hunit j]
      have := mul_le_mul_of_nonneg_right hε' (norm_nonneg ((S.L : ℂ) ^ j * a)⁻¹)
      linarith

/-- **The curl of the lift through all scales** (Core, the proof of `lem:cut-source-size`, in the
dual form): there are `r₀ > 0` and `K`, depending on `G` and `L = 2h + 1` only, such that for a form
`X` of the fine lattice with `L^J‖X‖ ≤ r` and increments at most `rL^{-2J}` over the bonds,
`r ≤ r₀`, the lift `I C` of a form `C` of `T^{(J)}` at the averages of `U = e^{iX}` has
`Σ‖D_U I C‖ ≤ K L^{3J}|a|⁻¹ Σ‖C‖`, with the spacing `a` of the fine lattice. -/
theorem exists_sumNorm_D1_compLift_le [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (hh : 1 ≤ h) : ∃ r₀ > (0 : ℝ), ∃ K > (0 : ℝ), ∀ {S : SeqDom}, SequenceAverages.hS S = h →
      ∀ {J : ℕ}, J ≤ S.k → ∀ {X : Form1 N (nn (SequenceAverages.hS S) S.mT S.k 0)} {r : ℝ},
      r ≤ r₀ → (S.L : ℝ) ^ J * ‖X‖ ≤ r →
      (∀ ρ z σ, ((S.L : ℝ) ^ J) ^ 2 * ‖X ρ (z + unit _ σ) - X ρ z‖ ≤ r) →
      ∀ (a : ℂ) (C : Form1 N (nn (SequenceAverages.hS S) S.mT S.k J)),
        (D1 a (UX X) (compLift (SequenceAverages.hS S) S.mT S.k (UX X) J C)).sumNorm ≤
          K * ((S.L : ℝ) ^ J) ^ 3 * ‖a⁻¹‖ * C.sumNorm := by
  obtain ⟨c, hc, K₁, hK₁, hlev⟩ := exists_levelLog_scale_bounds (N := N) G hG hh
  obtain ⟨K₀, hK₀, hstep⟩ := exists_sumNorm_stepLift_le N h
  have hκ : 0 ≤ K₀ * (K₁ ^ 2 + K₁) := by positivity
  refine ⟨min (min 1 c) (1 / (4 * (4 * (K₀ * (K₁ ^ 2 + K₁)) + K₁ + 1))), by positivity, 97,
    by norm_num, fun {S} hS {J} hJ {X r} hr hX hη a C ↦ ?_⟩
  subst hS
  have hr0 : 0 ≤ r := le_trans (by positivity) hX
  have hr1 : r ≤ 1 := hr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrc : r ≤ c := hr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrK := (le_div_iff₀ (by positivity)).1 (hr.trans (min_le_right _ _))
  have hκr := mul_nonneg hκ hr0
  have hK₁r := mul_nonneg hK₁ hr0
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hP0 : 0 < (S.L : ℝ) ^ J := by positivity
  have hform := hlev rfl hJ hrc hX hη
  have hnorm (j : ℕ) : ‖((S.L : ℂ) ^ j * a)⁻¹‖ = ‖a⁻¹‖ * ((S.L : ℝ) ^ j)⁻¹ := by
    rw [norm_inv, norm_mul, norm_pow, Complex.norm_natCast, norm_inv, _root_.mul_inv_rev]
  have hwJ : (S.L : ℝ) ^ J * ((S.L : ℝ) ^ J)⁻¹ = 1 := mul_inv_cancel₀ hP0.ne'
  have h4 := sumNorm_D1_compLift_le_of_scales hJ (a := a) (b := ‖((S.L : ℂ) ^ J * a)⁻¹‖)
    (K := 4 * (K₀ * (K₁ ^ 2 + K₁))) (w := fun j ↦ (S.L : ℝ) ^ j * ((S.L : ℝ) ^ J)⁻¹)
    hr0 hr1 hK₀.le hK₁ (by linarith) le_rfl (norm_nonneg _) (fun j ↦ by positivity)
    (fun j hj ↦ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hj) (by positivity)).trans_eq
      hwJ) (fun j ↦ by rw [pow_succ]; ring)
    (fun j ↦ by
      have hj : (S.L : ℝ) ^ j ≠ 0 := by positivity
      rw [hnorm, hnorm]
      field_simp) hform hstep J le_rfl C
  -- the scale of the datum
  obtain ⟨h1, h2, -⟩ := hform J le_rfl
  rw [hwJ, mul_one] at h2
  have h3 := sumNorm_D1_UX_le (h2.trans (by linarith)) ((S.L : ℂ) ^ J * a) C
  rw [← h1] at h3
  simp only [hwJ, mul_one] at h4
  have hbC : 0 ≤ ‖((S.L : ℂ) ^ J * a)⁻¹‖ * C.sumNorm := mul_nonneg (norm_nonneg _) C.sumNorm_nonneg
  have h6 := mul_le_mul_of_nonneg_left h3
    (by linarith : 0 ≤ 1 + 4 * (K₀ * (K₁ ^ 2 + K₁)) * r)
  have h7 := mul_le_mul_of_nonneg_right (by linarith : 4 * (K₀ * (K₁ ^ 2 + K₁)) * r ≤ 1) hbC
  refine (h4.trans (mul_le_mul_of_nonneg_left (by linarith :
    _ ≤ 97 * (‖((S.L : ℂ) ^ J * a)⁻¹‖ * C.sumNorm)) (by positivity))).trans_eq ?_
  rw [hnorm, show ((S.L : ℝ) ^ 4) ^ J = ((S.L : ℝ) ^ J) ^ 3 * (S.L : ℝ) ^ J by ring]
  linear_combination (97 * ((S.L : ℝ) ^ J) ^ 3 * ‖a⁻¹‖ * C.sumNorm) * hwJ

end MultiscaleAverages

end CoreLean
