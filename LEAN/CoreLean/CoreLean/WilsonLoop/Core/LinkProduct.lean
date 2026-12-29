module

public import CoreLean.RetainedTwoMoves
public import CoreLean.WalkLocalDomainsOpen
public import CoreLean.WilsonLoop.Core.ChangeOfBackground
public import CoreLean.WilsonLoop.Core.GaugedDifference
public import CoreLean.WilsonLoop.Core.LogMoveField
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Units
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj

/-!
# The product connecting two gauged moves — Core `lem:chain-far`

## Main statements

`DomainSeq.gaugedMove_eq_gauge_linkDifferenceForm` gives the exact transformation of the
plain configuration. `DomainSeq.unitNorm_linkDifferenceForm_le` transfers the estimate of
`eq:link-difference` to the relative field, including its gradient over the plain configuration.

## Implementation notes

Write `P` for the plain field. Apply the four-point estimate for `Ψ` to the two ends of
a bond after parallel transport. Its small factor is the sum of the two arguments, here
`a₀(K - P)`. The gauge acts at the initial end even for the gradient, by covariance.

## References

Core, `lem:product`, `lem:covariance`(ii), `eq:chain-far-configuration`,
`eq:chain-far-configuration-bound`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Transports LatticeKappa RetainedVariational PairConcrete AverageHolo

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {U : Config N S.size}
  {K P : Form1 N S.size} {a : ℝ} {x : Site S.size}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

private theorem norm_relative_psi_sub_le {X Y X' Y' : Mat} (ha : 0 < a)
    (hX : a * ‖X‖ ≤ 1 / 256) (hY : a * ‖Y‖ ≤ 1 / 256)
    (hX' : a * ‖X'‖ ≤ 1 / 256) (hY' : a * ‖Y'‖ ≤ 1 / 256) :
    ‖(a : ℂ)⁻¹ • psi ((a : ℂ) • X') ((a : ℂ) • -Y') -
      (a : ℂ)⁻¹ • psi ((a : ℂ) • X) ((a : ℂ) • -Y)‖ ≤
      288 * max (a * ‖X - Y‖) (a * ‖X' - Y'‖) * (‖X' - X‖ + ‖X' - Y' - (X - Y)‖) +
        6 * ‖X' - Y' - (X - Y)‖ := by
  have hn (Z : Mat) : ‖(a : ℂ) • Z‖ = a * ‖Z‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have h := CoreLean.norm_psi_sub_psi_le (X := (a : ℂ) • X) (Y := (a : ℂ) • -Y)
    (X' := (a : ℂ) • X') (Y' := (a : ℂ) • -Y') (by rw [hn]; linarith)
    (by rw [hn, norm_neg]; linarith) (by rw [hn]; linarith) (by rw [hn, norm_neg]; linarith)
  simp only [← smul_add, ← smul_sub, ← sub_eq_add_neg, hn] at h
  rw [← smul_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
    inv_mul_le_iff₀ ha]
  exact h.trans_eq (by ring)

private theorem sq_mul_norm_gradU_relative_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hK : unitNorm U K a x ≤ 1 / 256) (hP : unitNorm U P a x ≤ 1 / 256) (μ ν : Fin 4) :
    a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U (movedForm (S.spacing 0) K (-P)) (μ, ν) x‖ ≤
      10 * unitNorm U (K - P) a x := by
  have h₀ := S.spacing_pos 0
  have hpos := h₀.le.trans ha
  let z := x + unit _ μ
  let u := U μ x
  have h₁ (F : Form1 N S.size) : S.spacing 0 * ‖F ν x‖ ≤ unitNorm U F a x :=
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (mul_norm_le_unitNorm hpos ν)
  have h₂ (F : Form1 N S.size) : S.spacing 0 * ‖Ad u (F ν z)‖ ≤ unitNorm U F a x := by
    rw [G.opNorm_Ad (hU μ x)]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (mul_norm_add_unit_le hU ha μ ν)
  have h := norm_relative_psi_sub_le h₀ ((h₁ K).trans hK) ((h₁ P).trans hP)
    ((h₂ K).trans hK) ((h₂ P).trans hP)
  have e : Ad u (K ν z) - Ad u (P ν z) = Ad u ((K - P) ν z) := (Ad_sub _ _ _).symm
  have f : K ν x - P ν x = (K - P) ν x := rfl
  have g : -Ad u (P ν z) = Ad u ((-P) ν z) := (Ad_neg _ _).symm
  rw [e, f, g, ← Ad_smul, ← Ad_smul, ← Ad_psi, ← Ad_smul] at h
  change ‖Ad (U μ x) (movedForm (S.spacing 0) K (-P) ν (x + unit _ μ)) -
    movedForm (S.spacing 0) K (-P) ν x‖ ≤ _ at h
  dsimp only [u, z] at h
  rw [norm_Ad_sub_eq, norm_Ad_sub_eq, norm_Ad_sub_eq, ← mul_add, mul_left_comm,
    mul_left_comm 6, ← mul_add, mul_le_mul_iff_right₀ h₀] at h
  set t := unitNorm U (K - P) a x
  have ht : 0 ≤ t := unitNorm_nonneg hpos
  have ht' : t ≤ 2 / 256 := (unitNorm_sub_le hpos).trans (by linarith)
  have hmax := max_le (h₁ (K - P)) (h₂ (K - P))
  have hE := sq_mul_norm_gradU_le_unitNorm (U := U) (c := K - P) (x := x) hpos (μ, ν)
  have hsum := add_le_add ((sq_mul_norm_gradU_le_unitNorm hpos (μ, ν)).trans hK)
    (hE.trans ht')
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg a)).trans ?_
  linarith only [mul_le_mul hmax hsum (by positivity) ht, hE, ht]

/-- **The product logarithm and its first differences** (Core, `lem:chain-far`, “The two
third configurations”). The factor 12 includes the variation of the plain field. -/
theorem unitNorm_movedForm_neg_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hK : unitNorm U K a x ≤ 1 / 256) (hP : unitNorm U P a x ≤ 1 / 256) :
    unitNorm U (movedForm (S.spacing 0) K (-P)) a x ≤ 12 * unitNorm U (K - P) a x := by
  have h₀ := S.spacing_pos 0
  have hpos := h₀.le.trans ha
  have ht : 0 ≤ unitNorm U (K - P) a x := unitNorm_nonneg hpos
  rw [show (12 : ℝ) = 2 + 10 by norm_num, add_mul]
  refine unitNorm_le_add hpos (by positivity) (by positivity) (fun ν ↦ ?_)
    fun ⟨μ, ν⟩ ↦ sq_mul_norm_gradU_relative_le hU ha hK hP μ ν
  have hn (Z : Mat) : ‖(S.spacing 0 : ℂ) • Z‖ = S.spacing 0 * ‖Z‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
  have small (F : Form1 N S.size) : ‖(S.spacing 0 : ℂ) • F ν x‖ ≤ unitNorm U F a x :=
    (hn _).trans_le ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
      (mul_norm_le_unitNorm hpos ν))
  have h := RetainedAdmissiblePair.norm_psi_of_difference _ _ ((small P).trans hP)
    ((small K).trans hK)
  rw [← smul_sub, hn] at h
  rw [movedForm_apply, Pi.neg_apply, Pi.neg_apply, smul_neg, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg h₀.le, mul_left_comm, inv_mul_le_iff₀ h₀]
  refine (mul_le_mul_of_nonneg_left h hpos).trans ?_
  have k := mul_norm_le_unitNorm (U := U) (c := K - P) (x := x) hpos ν
  simp only [Pi.sub_apply] at k
  linarith only [mul_le_mul_of_nonneg_left k h₀.le]

namespace DomainSeq

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- The relative field `D_c = Ad_{wᵖ} D₀` of `eq:chain-far-configuration`, with the product
logarithm in units of the fine spacing. -/
def linkDifferenceForm (U : Config N S.size) (K P : Form1 N S.size) : Form1 N S.size :=
  AdF1 (D.moveGauge P U) (movedForm (S.spacing 0) K (-P))

open RetainedSmallField.SignedPerm

private theorem relative_move_of_size_eq {T : Lattices.SeqDom} {n : ℕ} [NeZero n]
    (hn : n = SequenceAverages.N0 T) {b : ℝ} (hb : 0 < b) (hc : (b : ℂ) = aC T)
    (V : Config N n) (K P : Form1 N n) (w v : Site n → GLN)
    (hk : ∀ i y, b * ‖K i y‖ ≤ 1 / 256) (hp : ∀ i y, b * ‖P i y‖ ≤ 1 / 256) :
    (moveC V ((b : ℂ) • K)).gauge w =
      (expMul (b : ℂ) (AdF1 v (movedForm b K (-P))) ((moveC V ((b : ℂ) • P)).gauge v)).gauge
        (w * v⁻¹) := by
  subst n
  have sm (F : Form1 N (SequenceAverages.N0 T)) (hf : ∀ i y, b * ‖F i y‖ ≤ 1 / 256)
      (i) (y) : ‖aC T • F i y‖ ≤ 1 / 256 := by
    rw [← hc, norm_smul, Complex.norm_real, Real.norm_of_nonneg hb.le]
    exact hf i y
  have h := (retained_two_moves_relative (S := T) V P K v w (sm P hp) (sm K hk)).1
  have hform : movedForm b K (-P) = retainedTwoMovesRelativeForm T P K := by
    funext μ y
    rw [movedForm_apply, retainedTwoMovesRelativeForm, Pi.neg_apply, Pi.neg_apply, smul_neg, hc]
  rw [expMul_eq_moveC, hform, hc]
  exact h

/-- **Core `eq:chain-far-configuration`** for the two gauged moves. -/
theorem gaugedMove_eq_gauge_linkDifferenceForm
    (hK : ∀ μ y, S.spacing 0 * ‖K μ y‖ ≤ 1 / 256) (hP : ∀ μ y, S.spacing 0 * ‖P μ y‖ ≤ 1 / 256) :
    D.gaugedMove K U =
      (expMul (S.spacing 0 : ℂ) (D.linkDifferenceForm U K P) (D.gaugedMove P U)).gauge
        (D.moveGauge K U * (D.moveGauge P U)⁻¹) := by
  rw [gaugedMove_eq_gauge, gaugedMove_eq_gauge]
  exact relative_move_of_size_eq (T := D.toSeqDom) D.size_eq_N0 (S.spacing_pos 0)
    (by rw [aC, D.a0_toSeqDom]) U K P _ _ hK hP

private theorem unitNorm_gauge_le_two [NeZero N] {v : Site S.size → GLN} (ha : 0 ≤ a)
    (hv : ‖(v x : Mat) - 1‖ ≤ 1 / 4) :
    unitNorm (U.gauge v) (AdF1 v K) a x ≤ 2 * unitNorm U K a x := by
  have hn {ι : Type} [Fintype ι] (f : ι → Mat) : ‖fun i ↦ Ad (v x) (f i)‖ ≤ 2 * ‖f‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (WalkFamilies.norm_Ad_le' _ _).trans
      (mul_le_mul (Units.norm_mul_norm_inv_le_two norm_one.le _ hv) (norm_le_pi_norm f i)
        (norm_nonneg _) zero_le_two)
  simp only [unitNorm, gradU_gauge, AdF1, mul_add, mul_left_comm 2 a, mul_left_comm 2 (a ^ 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hn _) ha)
    (mul_le_mul_of_nonneg_left (hn _) (sq_nonneg _))

/-- **Core `eq:chain-far-configuration-bound`, field part**. The norm uses the plain gauged
move for parallel transport. The hypothesis on its gauge is supplied by `eq:gauged-difference`. -/
theorem unitNorm_linkDifferenceForm_le [NeZero N] (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hK : unitNorm U K a x ≤ 1 / 256) (hP : unitNorm U P a x ≤ 1 / 256)
    (hv : ‖(D.moveGauge P U x : Mat) - 1‖ ≤ 1 / 4) :
    unitNorm (D.gaugedMove P U) (D.linkDifferenceForm U K P) a x ≤
      32 * unitNorm U (K - P) a x := by
  have hpos := (S.spacing_pos 0).le.trans ha
  have h := unitNorm_expMul_le (A := P) (c := movedForm (S.spacing 0) K (-P)) hU ha
    (τ := 1 / 256) (by norm_num) (fun μ ↦ (mul_norm_le_unitNorm hpos μ).trans hP)
  rw [gaugedMove_eq_gauge, ← expMul_eq_moveC]
  refine (unitNorm_gauge_le_two hpos hv).trans ?_
  linarith only [h, unitNorm_movedForm_neg_le hU ha hK hP,
    unitNorm_nonneg (U := U) (c := K - P) (x := x) hpos]

private theorem norm_inv_quotient_sub_one_le [NeZero N] {w v : GLN}
    (hw : ‖(w : Mat) - 1‖ ≤ 1 / 4) (hv : ‖(v : Mat) - 1‖ ≤ 1 / 4) :
    ‖(((w * v⁻¹)⁻¹ : GLN) : Mat) - 1‖ ≤ 4 * ‖((w * v⁻¹ : GLN) : Mat) - 1‖ := by
  have hi : ‖(((w * v⁻¹)⁻¹ : GLN) : Mat)‖ ≤ 4 := by
    rw [mul_inv_rev, inv_inv, Units.val_mul]
    exact (norm_mul_le _ _).trans ((mul_le_mul (norm_le_one_add_of_norm_sub_one_le norm_one.le hv)
      (norm_inv_le_two (hw.trans (by norm_num))) (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have h := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hi
    (norm_nonneg (((w * v⁻¹ : GLN) : Mat) - 1)))
  rwa [mul_sub, Units.inv_mul, mul_one, norm_sub_rev] at h

/-- **Core `eq:chain-far-configuration-bound`** at one site. Any majorant `M` from the link
and gauge estimates transfers with factor 32, hence also with the printed factor `2^7`.
In particular this preserves the exponential rate. -/
theorem unitNorm_linkDifferenceForm_add_le [NeZero N] {M : ℝ}
    (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hK : unitNorm U K a x ≤ 1 / 256) (hP : unitNorm U P a x ≤ 1 / 256)
    (hw : ‖(D.moveGauge K U x : Mat) - 1‖ ≤ 1 / 4) (hv : ‖(D.moveGauge P U x : Mat) - 1‖ ≤ 1 / 4)
    (h : unitNorm U (K - P) a x +
      ‖((D.moveGauge K U x * (D.moveGauge P U x)⁻¹ : GLN) : Mat) - 1‖ ≤ M) :
    unitNorm (D.gaugedMove P U) (D.linkDifferenceForm U K P) a x +
      max ‖((D.moveGauge K U x * (D.moveGauge P U x)⁻¹ : GLN) : Mat) - 1‖
        ‖(((D.moveGauge K U x * (D.moveGauge P U x)⁻¹)⁻¹ : GLN) : Mat) - 1‖ ≤ 32 * M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 32))
  rw [mul_add]
  refine add_le_add (D.unitNorm_linkDifferenceForm_le hU ha hK hP hv) (max_le ?_ ?_)
  · exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  · exact (norm_inv_quotient_sub_one_le hw hv).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

/-- Both factors are holomorphic in any analytic family of fields and gauges. -/
theorem analyticAt_linkDifferenceForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : E → Form1 N S.size} {z : E} {μ : Fin 4}
    (hK : AnalyticAt ℂ (fun t ↦ A t μ x) z) (hP : AnalyticAt ℂ (fun t ↦ B t μ x) z)
    (hw : AnalyticAt ℂ (fun t ↦ (D.moveGauge (A t) U x : Mat)) z)
    (hv : AnalyticAt ℂ (fun t ↦ (D.moveGauge (B t) U x : Mat)) z)
    (hs : S.spacing 0 * ‖A z μ x‖ + S.spacing 0 * ‖B z μ x‖ < Real.log 2) :
    AnalyticAt ℂ (fun t ↦ D.linkDifferenceForm U (A t) (B t) μ x) z ∧
      AnalyticAt ℂ (fun t ↦
        ((D.moveGauge (A t) U x * (D.moveGauge (B t) U x)⁻¹ : GLN) : Mat)) z := by
  have h := analyticAt_movedForm (S.spacing_pos 0) (A := A) (𝔄 := fun t ↦ -B t)
    hK hP.neg (by simpa using hs)
  exact ⟨(hv.fun_mul h).fun_mul hv.val_units_inv, hw.fun_mul hv.val_units_inv⟩

/-- The relative field and gauge are real for real input fields and gauges. -/
theorem linkDifferenceForm_mem_lie (hG : G.LieInput) {μ : Fin 4}
    (hK : K μ x ∈ G.lie) (hP : P μ x ∈ G.lie)
    (hw : D.moveGauge K U x ∈ G.carrier) (hv : D.moveGauge P U x ∈ G.carrier)
    (hs : S.spacing 0 * ‖K μ x‖ + S.spacing 0 * ‖P μ x‖ < 1 / 10) :
    D.linkDifferenceForm U K P μ x ∈ G.lie ∧
      D.moveGauge K U x * (D.moveGauge P U x)⁻¹ ∈ G.carrier :=
  ⟨G.Ad_mem_lie hv (movedForm_mem_lie hG (S.spacing_pos 0) (A := K) (𝔄 := -P) hK
    (G.neg_mem_lie hP) (by simpa using hs)), G.carrier.mul_mem hw (G.carrier.inv_mem hv)⟩

end DomainSeq

end CoreLean.WilsonLoop
