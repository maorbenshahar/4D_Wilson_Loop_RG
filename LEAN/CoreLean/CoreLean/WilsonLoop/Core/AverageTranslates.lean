module

public import CoreLean.CubeSmallField
public import CoreLean.LipSteps
public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.AverageTranslation
public import CoreLean.WilsonLoop.Core.LinearGauge
public import CoreLean.WilsonLoop.Core.MovedAverageLevels
public import CoreLean.WilsonLoop.Core.SequenceTranslation

/-!
# The averages of a slowly varying field

Let `X` be a small complex `1`-form on the fine lattice, and `M^l(e^{iX})` the averages of
`e^{iX}`.  They are `e^{iX_l}` with `‖X_l‖ ≤ K L^l ‖X‖` (Core
`prop:relative-average-order`), and `X_l` is Lipschitz in `X` with the same constant.  The averages
commute with the translations, so the increments of `X_l` over a bond of `T^{(l)}` are at most
`K L^{2l}` times those of `X` over a bond of the fine lattice.

The proof of Core `lem:cut-source-size` uses this as follows: "at spacing `t ≤ R` the links differ
from `1` by at most `Crt/R` and the plaquettes by `Cr(t/R)²`, by (b) and the relative average
estimate applied also to the translates by `t`".

## Main definitions

* `CoreLean.MultiscaleAverages.levelLog h m k X l`: the form `X_l = (1/i) log M^l(e^{iX})`.

## Main statements

* `CoreLean.MultiscaleAverages.exists_levelLog_bounds`: **`M^l(e^{iX}) = e^{iX_l}`, with
  `‖X_l‖ ≤ K L^l‖X‖` and `‖X_l - X'_l‖ ≤ K L^l‖X - X'‖`**.
* `CoreLean.MultiscaleAverages.norm_levelLog_add_unit_sub_le`: the increments of `X_l`.

## References

* Core `prop:relative-average-order`, `lem:average`(iv), `lem:cut-source-size`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- A form whose increments over the bonds are at most `η` varies by at most `η d₁(x, x')`. -/
theorem norm_sub_le_mul_d1 {E : Type*} [NormedAddCommGroup E] {n : ℕ} [NeZero n] {f : Site n → E}
    {η : ℝ} (hf : ∀ z σ, ‖f (z + unit n σ) - f z‖ ≤ η) (x x' : Site n) :
    ‖f x - f x'‖ ≤ η * Blocks.d1 x x' := by
  have h := LipSteps.lip_of_steps (fun z ↦ ‖f z - f x'‖) (m := η) (fun z σ ↦
    (abs_norm_sub_norm_le _ _).trans (by rw [sub_sub_sub_cancel_right]; exact hf z σ)) x x'
  rwa [sub_self, norm_zero, sub_zero, abs_norm] at h

namespace MultiscaleAverages

open Lattices LatticePaths BlockPaths RelativeAverage AverageHolo LevelsBridge StraightExtension
  SequenceAverages

variable (h m k : ℕ)

/-- **The form `X_l = (1/i) log M^l(e^{iX})`** of the average of the order `l` of `e^{iX}`. -/
def levelLog (X : Form1 N (nn h m k 0)) (l : ℕ) : Form1 N (nn h m k l) := fun μ y ↦
  (-Complex.I) • LogM ((Mpow h m k (fun _ ↦ True) logM (UX X) l μ y :
    (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)

/-- The forms of the levels commute with the translations. -/
theorem levelLog_translate {J : ℕ} (hJ : J ≤ k) (t : ∀ j, Site (nn h m k j))
    (ht : ∀ j < J, up h m k j (t (j + 1)) = t j) (X : Form1 N (nn h m k 0)) {j : ℕ} (hj : j ≤ J) :
    levelLog h m k (translateForm (t 0) X) j = translateForm (t j) (levelLog h m k X j) := by
  have e : UX (N := N) (translateForm (t 0) X) = translate (UX X) (t 0) := by
    rw [UX, UX, ← translate_moveC_translateForm, translate_oneC]
  funext μ y
  simp only [levelLog, translateForm_apply]
  rw [e, Mpow_translate h m k _ _ hJ t ht _ j hj]
  rfl

variable {h m k}

/-- **The averages of two exponentials at a bond** (Core `prop:relative-average-order`(vi),
upstream's induction in `exists_Mpow_moveC_moveC_eq`): they differ by the factors `e^{iY}e^{iB}` and
`e^{-iZ}`, with `‖Y‖, ‖B‖, ‖Z‖ ≤ K L^l‖X - X'‖`. -/
theorem exists_Mpow_UX_eq_mul [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {S : SeqDom}, hS S = h → ∀ {l : ℕ}, l ≤ S.k →
      ∀ {X X' : Form1 N (nn (hS S) S.mT S.k 0)}, ((2 * hS S + 1 : ℕ) : ℝ) ^ l * ‖X‖ ≤ c →
        ((2 * hS S + 1 : ℕ) : ℝ) ^ l * ‖X'‖ ≤ c → ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k l)),
          ∃ Y B Z : Mat, (∀ W ∈ ({Y, B, Z} : Set Mat),
            ‖W‖ ≤ K * (((2 * hS S + 1 : ℕ) : ℝ) ^ l * ‖X - X'‖)) ∧
            Mpow (hS S) S.mT S.k (fun _ ↦ True) logM (UX X) l μ y =
              expU (Complex.I • Y) * (expU (Complex.I • B) *
                Mpow (hS S) S.mT S.k (fun _ ↦ True) logM (UX X') l μ y) *
                  (expU (Complex.I • Z))⁻¹ := by
  obtain ⟨c, hc, K, hK, H⟩ := exists_Mpow_moveC_moveC_eq (N := N) G hG hh
  refine ⟨min (c / 18) (1 / 32), by positivity, 9 * K, by positivity,
    fun {S} hS {l} hl {X X'} hX hX' μ y ↦ ?_⟩
  set q : ℝ := ((2 * SequenceAverages.hS S + 1 : ℕ) : ℝ) ^ l with hq
  have hq1 : 1 ≤ q := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * SequenceAverages.hS S + 1))
  have hq0 : 0 < q := by linarith
  have hsmall {A : Form1 N (nn (SequenceAverages.hS S) S.mT S.k 0)}
      (hA : q * ‖A‖ ≤ min (c / 18) (1 / 32)) :
      ‖A‖ ≤ 1 / 32 := by nlinarith [norm_nonneg A, hA.trans (min_le_right _ _)]
  have hval (A : Form1 N (nn (SequenceAverages.hS S) S.mT S.k 0)) (ρ z) : ‖A ρ z‖ ≤ ‖A‖ :=
    (norm_le_pi_norm (A ρ) z).trans (norm_le_pi_norm A ρ)
  -- the quotient of the two exponentials
  set Ψ : Form1 N (nn (SequenceAverages.hS S) S.mT S.k 0) := fun ρ z ↦ psi (X ρ z) (-X' ρ z)
  have hΨ : ‖Ψ‖ ≤ 9 * ‖X - X'‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ρ ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z ↦ ?_
    have h1 := (hval X ρ z).trans (hsmall hX)
    have h2 := (hval X' ρ z).trans (hsmall hX')
    have h3 := CubeSmallField.psi_lip9 (X := X' ρ z) (Y := -X' ρ z) (X' := X ρ z) (Y' := -X' ρ z)
      h2 (by rwa [norm_neg]) h1 (by rwa [norm_neg])
    rw [WilsonLoop.psi_neg_self, sub_zero, sub_self, norm_zero, add_zero] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (hval (X - X') ρ z) (by norm_num))
  have hUX : UX (N := N) X = moveC (moveC oneC X') Ψ := by
    funext ρ z
    have h1 := (hval X ρ z).trans (hsmall hX)
    have h2 := (hval X' ρ z).trans (hsmall hX')
    refine Units.ext ?_
    simp only [UX, moveC, oneC, mul_one, Units.val_mul, expU_val, Ψ]
    rw [exp_I_psi (by rw [norm_neg]; linarith [log_two_gt_eighth]), smul_neg, mul_assoc]
    have h3 := congrArg Units.val (inv_mul_cancel (expU (Complex.I • X' ρ z)))
    rw [Units.val_mul, expU_inv, expU_val, expU_val, Units.val_one] at h3
    rw [h3, mul_one]
  have hreg (A : Form1 N (nn (SequenceAverages.hS S) S.mT S.k 0)) {t : ℝ} (hA : q * ‖A‖ ≤ t) :
      NormLeOnRegion (SequenceAverages.hS S) S.mT S.k (RetainedUnit.cOf _ _ _ y) l μ A
        (t * q⁻¹) := fun ρ x _ _ ↦ by
    rw [← div_eq_mul_inv, le_div_iff₀ hq0, mul_comm]
    exact (mul_le_mul_of_nonneg_left (hval A _ _) hq0.le).trans hA
  have hd : q * ‖X - X'‖ ≤ c / 9 := by
    have h1 := mul_le_mul_of_nonneg_left (norm_sub_le X X') hq0.le
    have h2 := hX.trans (min_le_left _ _)
    have h3 := hX'.trans (min_le_left _ _)
    linarith
  obtain ⟨Y, B, Z, hY, hB, hZ, e⟩ := H hS μ hl (RetainedUnit.cOf _ _ _ y)
    (U := oneC) (X' := X') (X := Ψ) (α := 0) (t' := c) (t := 9 * (q * ‖X - X'‖))
    (fun _ _ ↦ G.carrier.one_mem) le_rfl hc.le hc.le le_rfl (by positivity) (by linarith)
    (fun ν κ x _ _ _ _ ↦ by simp [plaq_oneC, CoreLean.SupportCont.hs_zero])
    (hreg X' (hX'.trans ((min_le_left _ _).trans (by linarith))))
    (hreg Ψ ((mul_le_mul_of_nonneg_left hΨ hq0.le).trans_eq (by ring)))
  refine ⟨Y, B, Z, ?_, ?_⟩
  · have hr : K * (9 * (q * ‖X - X'‖)) = 9 * K * (q * ‖X - X'‖) := by ring
    rw [hr] at hY hB hZ
    rintro W (rfl | rfl | rfl) <;> assumption
  · rw [RetainedUnit.baseOf_top] at e
    rw [hUX]
    exact e

/-- **The averages of `e^{iX}`** (Core `prop:relative-average-order`): there are `c > 0` and `K`,
depending on `G` and `L = 2h + 1` only, such that `M^l(e^{iX}) = e^{iX_l}` with
`‖X_l‖ ≤ K L^l‖X‖`, for `L^l‖X‖ ≤ c`, and `X_l` is Lipschitz in `X` with the constant `K L^l`. -/
theorem exists_levelLog_bounds [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (hh : 1 ≤ h) : ∃ c > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {S : SeqDom}, hS S = h → ∀ {l : ℕ}, l ≤ S.k →
      ∀ {X : Form1 N (nn (hS S) S.mT S.k 0)}, ((2 * hS S + 1 : ℕ) : ℝ) ^ l * ‖X‖ ≤ c →
        Mpow (hS S) S.mT S.k (fun _ ↦ True) logM (UX X) l = UX (levelLog (hS S) S.mT S.k X l) ∧
        ‖levelLog (hS S) S.mT S.k X l‖ ≤ K * (((2 * hS S + 1 : ℕ) : ℝ) ^ l * ‖X‖) ∧
        ∀ {X' : Form1 N (nn (hS S) S.mT S.k 0)}, ((2 * hS S + 1 : ℕ) : ℝ) ^ l * ‖X'‖ ≤ c →
          ‖levelLog (hS S) S.mT S.k X l - levelLog (hS S) S.mT S.k X' l‖ ≤
            K * (((2 * hS S + 1 : ℕ) : ℝ) ^ l * ‖X - X'‖) := by
  obtain ⟨c, hc, K, hK, H⟩ := exists_Mpow_UX_eq_mul (N := N) G hG hh
  refine ⟨min c (1 / (128 * (K + 1))), by positivity, 1024 * K, by positivity,
    fun {S} hS {l} hl {X} hX ↦ ?_⟩
  set q : ℝ := ((2 * SequenceAverages.hS S + 1 : ℕ) : ℝ) ^ l with hq
  have hq0 : 0 ≤ q := by positivity
  have hKs {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 2 * min c (1 / (128 * (K + 1)))) : K * t ≤ 1 / 64 := by
    have h1 : t ≤ 1 / (64 * (K + 1)) := ht.trans
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two).trans_eq
        (by field_simp; norm_num))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  -- the factors change a matrix near `1` by little
  have hfac {Y B Z M : Mat} {ε : ℝ} (hW : ∀ W ∈ ({Y, B, Z} : Set Mat), ‖W‖ ≤ ε) (hε : ε ≤ 1 / 64)
      (hM : ‖M‖ ≤ 2) : ‖((expU (Complex.I • Y) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) *
        (((expU (Complex.I • B) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) * M) *
          (((expU (Complex.I • Z))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - M‖ ≤ 32 * ε := by
    have hY := hW Y (by simp)
    have hB := hW B (by simp)
    have hZ := hW Z (by simp)
    have hε0 := (norm_nonneg _).trans hY
    have h1 {W : Mat} (hW : ‖W‖ ≤ ε) :
        ‖((expU (Complex.I • W) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ 2 * ε :=
      (norm_expU_I_smul_sub_one_le_two_mul (hW.trans (by linarith))).trans (by linarith)
    have hZ' : ‖(((expU (Complex.I • Z))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ 2 * ε := by
      rw [expU_inv, ← smul_neg]
      exact h1 (by rwa [norm_neg])
    set EY := ((expU (Complex.I • Y) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)
    set EB := ((expU (Complex.I • B) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)
    set EZ := (((expU (Complex.I • Z))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)
    have h2 {E : Mat} (hE : ‖E - 1‖ ≤ 2 * ε) : ‖E‖ ≤ 5 / 4 := by
      have h3 := norm_le_norm_add_norm_sub' E 1
      have h4 : ‖(1 : Mat)‖ = 1 := norm_one
      linarith
    have e : EY * (EB * M) * EZ - M =
        (EY - 1) * (EB * M) * EZ + (EB - 1) * M * EZ + M * (EZ - 1) := by noncomm_ring
    rw [e]
    have a1 : ‖(EY - 1) * (EB * M) * EZ‖ ≤ 2 * ε * (5 / 4 * 2) * (5 / 4) := by
      refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (h1 hY) ((norm_mul_le _ _).trans (mul_le_mul (h2 (h1 hB)) hM (norm_nonneg _)
          (by norm_num))) (norm_nonneg _) (by positivity))) (h2 hZ') (norm_nonneg _)
            (by positivity))
    have a2 : ‖(EB - 1) * M * EZ‖ ≤ 2 * ε * 2 * (5 / 4) :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (h1 hB) hM (norm_nonneg _) (by positivity))) (h2 hZ') (norm_nonneg _)
          (by positivity))
    have a3 : ‖M * (EZ - 1)‖ ≤ 2 * (2 * ε) :=
      (norm_mul_le _ _).trans (mul_le_mul hM hZ' (norm_nonneg _) (by norm_num))
    have := norm_add₃_le (a := (EY - 1) * (EB * M) * EZ) (b := (EB - 1) * M * EZ)
      (c := M * (EZ - 1))
    linarith
  -- the averages are near `1`
  have hone (μ y) : Mpow (SequenceAverages.hS S) S.mT S.k (fun _ ↦ True) logM
      (UX (N := N) 0) l μ y = 1 := by
    rw [UX, moveC_zero, mpow_oneC]
    rfl
  have hnear {A : Form1 N (nn (SequenceAverages.hS S) S.mT S.k 0)}
      (hA : q * ‖A‖ ≤ min c (1 / (128 * (K + 1)))) (μ y) :
      ‖((Mpow (SequenceAverages.hS S) S.mT S.k (fun _ ↦ True) logM (UX A) l μ y :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ 32 * (K * (q * ‖A‖)) ∧
          K * (q * ‖A‖) ≤ 1 / 128 := by
    have hA0 : 0 ≤ q * ‖A‖ := by positivity
    have hs : K * (q * ‖A‖) ≤ 1 / 128 := by
      have := hKs (t := 2 * (q * ‖A‖)) (by positivity) (by linarith)
      linarith
    obtain ⟨Y, B, Z, hW, e⟩ := H hS hl (X := A) (X' := 0) (hA.trans (min_le_left _ _))
      (by rw [norm_zero, mul_zero]; exact hc.le) μ y
    rw [sub_zero] at hW
    rw [hone, mul_one] at e
    have h1 := hfac (M := 1) hW (hs.trans (by norm_num)) (by rw [norm_one]; norm_num)
    rw [mul_one] at h1
    refine ⟨?_, hs⟩
    rw [e]
    simpa only [Units.val_mul] using h1
  refine ⟨?_, ?_, fun {X'} hX' ↦ ?_⟩
  · funext μ y
    obtain ⟨h1, h2⟩ := hnear hX μ y
    refine Units.ext ?_
    simp only [UX, moveC, oneC, mul_one, expU_val, levelLog, smul_smul, mul_neg, Complex.I_mul_I,
      neg_neg, one_smul]
    exact (exp_LogM (h1.trans_lt (by linarith))).symm
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun y ↦ ?_
    obtain ⟨h1, h2⟩ := hnear hX μ y
    rw [levelLog, norm_smul, norm_neg, Complex.norm_I, one_mul]
    have h3 := RegularAverages.norm_LogM_le (h1.trans (by linarith))
    have h4 : 0 ≤ K * (q * ‖X‖) := by positivity
    linarith
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun y ↦ ?_
    obtain ⟨h1, h2⟩ := hnear hX μ y
    obtain ⟨h1', h2'⟩ := hnear hX' μ y
    obtain ⟨Y, B, Z, hW, e⟩ := H hS hl (hX.trans (min_le_left _ _))
      (hX'.trans (min_le_left _ _)) μ y
    have hd : q * ‖X - X'‖ ≤ 2 * min c (1 / (128 * (K + 1))) := by
      have := mul_le_mul_of_nonneg_left (norm_sub_le X X') hq0
      linarith
    have h3 := hfac hW (hKs (by positivity) hd) (M := ((Mpow (SequenceAverages.hS S) S.mT S.k
      (fun _ ↦ True) logM (UX X') l μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) (by
        have h4 := norm_le_norm_add_norm_sub' ((Mpow (SequenceAverages.hS S) S.mT S.k
          (fun _ ↦ True) logM (UX X') l μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) 1
        have h5 : ‖(1 : Mat)‖ = 1 := norm_one
        linarith)
    rw [Pi.sub_apply, Pi.sub_apply, levelLog, levelLog, ← smul_sub, norm_smul, norm_neg,
      Complex.norm_I, one_mul]
    refine (LogM_lip (h1.trans (by linarith)) (h1'.trans (by linarith))).trans ?_
    have h6 : 0 ≤ K * (q * ‖X - X'‖) := by positivity
    rw [e]
    simp only [Units.val_mul]
    linarith

/-- **The increments of the averages** (Core, the proof of `lem:cut-source-size`: "the relative
average estimate applied also to the translates by `t`"): if the increments of `X` over the bonds
are at most `η`, then those of `X_l` are at most `K L^{2l} η`, with the numbers of
`exists_levelLog_bounds`. -/
theorem norm_levelLog_add_unit_sub_le {S : SeqDom} {l : ℕ} (hl : l ≤ S.k) {c K η : ℝ} (hK : 0 ≤ K)
    (H : ∀ {X X' : Form1 N (nn (hS S) S.mT S.k 0)}, ((2 * hS S + 1 : ℕ) : ℝ) ^ l * ‖X‖ ≤ c →
      ((2 * hS S + 1 : ℕ) : ℝ) ^ l * ‖X'‖ ≤ c →
        ‖levelLog (hS S) S.mT S.k X l - levelLog (hS S) S.mT S.k X' l‖ ≤
          K * (((2 * hS S + 1 : ℕ) : ℝ) ^ l * ‖X - X'‖))
    {X : Form1 N (nn (hS S) S.mT S.k 0)} (hX : ((2 * hS S + 1 : ℕ) : ℝ) ^ l * ‖X‖ ≤ c)
    (hη : ∀ ρ z σ, ‖X ρ (z + unit _ σ) - X ρ z‖ ≤ η) (ρ : Fin 4)
    (z : Site (nn (hS S) S.mT S.k l)) (σ : Fin 4) :
    ‖levelLog (hS S) S.mT S.k X l ρ (z + unit _ σ) - levelLog (hS S) S.mT S.k X l ρ z‖ ≤
      K * ((((2 * hS S + 1 : ℕ) : ℝ) ^ l) ^ 2 * η) := by
  set q : ℝ := ((2 * hS S + 1 : ℕ) : ℝ) ^ l with hq
  have hq0 : 0 ≤ q := by positivity
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 0)
  -- the translation by one bond of the level `l`
  set t : ∀ j, Site (nn (hS S) S.mT S.k j) := fun j ↦ (2 * hS S + 1) ^ (l - j) • unit _ σ
  have ht (j : ℕ) (hj : j < l) : up (hS S) S.mT S.k j (t (j + 1)) = t j := by
    have e := map_nsmul (RetainedUnit.upHom (hS S) S.mT S.k j (hj.trans_le hl))
      ((2 * hS S + 1) ^ (l - (j + 1))) (unit _ σ)
    simp only [RetainedUnit.upHom, AddMonoidHom.mk'_apply] at e
    rw [e, RetainedUnit.up_unit, smul_smul, ← pow_succ]
    congr 2
    omega
  have htl : t l = unit _ σ := by simp [t]
  set X' := translateForm (t 0) X
  have hX' : ‖X'‖ ≤ ‖X‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun ρ ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun z ↦
      (norm_le_pi_norm (X ρ) _).trans (norm_le_pi_norm X ρ)
  have hdiff : ‖X - X'‖ ≤ q * η := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ρ ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z ↦ ?_
    have key (i : ℕ) (w : Site (nn (hS S) S.mT S.k 0)) :
        ‖X ρ (w + i • unit _ σ) - X ρ w‖ ≤ i * η := by
      induction i with
      | zero => simp
      | succ i ih =>
        have h1 := hη ρ (w + i • unit _ σ) σ
        have h2 := norm_add_le (X ρ (w + i • unit _ σ + unit _ σ) - X ρ (w + i • unit _ σ))
          (X ρ (w + i • unit _ σ) - X ρ w)
        rw [sub_add_sub_cancel] at h2
        rw [succ_nsmul, ← add_assoc]
        push_cast
        linarith
    have h1 := key ((2 * hS S + 1) ^ l) (z - t 0)
    simp only [t, Nat.sub_zero, sub_add_cancel] at h1
    rw [hq]
    exact_mod_cast h1
  have h1 := H hX ((mul_le_mul_of_nonneg_left hX' hq0).trans hX)
  rw [levelLog_translate _ _ _ hl t ht X le_rfl, htl] at h1
  have h2 := ((norm_le_pi_norm ((levelLog (hS S) S.mT S.k X l -
    translateForm (unit _ σ) (levelLog (hS S) S.mT S.k X l)) ρ) (z + unit _ σ)).trans
      (norm_le_pi_norm _ ρ)).trans h1
  simp only [Pi.sub_apply, translateForm_apply, add_sub_cancel_right] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ hK)
  have := mul_le_mul_of_nonneg_left hdiff hq0
  linarith

end MultiscaleAverages

end CoreLean
