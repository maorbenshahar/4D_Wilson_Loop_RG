module

public import CoreLean.FT1
public import CoreLean.NearCancellationR
public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.ChainFarLink
public import CoreLean.WilsonLoop.Core.ProductForm

/-!
# Hölder continuity of the relative logarithm — Core `lem:chain-far`

## Main statement

`sq_mul_gradIncrement_relative_le` keeps the small factor measuring the difference
of the fields, including in the nonlinear remainder.

## Implementation notes

Apply Cauchy to a transported first difference of the logarithm of the product
along the line `P + t • (K - P)`. The increment vanishes at zero. On the disc
use the absolute estimate of `lem:product` at the fixed unit of the patch.

## References

Core `eq:chain-far-bound`, `lem:product`, `eq:unit-norms`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ChainFar

open Blocks Transports LatticeKappa LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {U : Config N S.size}
  {A K P E : Form1 N S.size} {x z : Site S.size} {γ : List (Bond S.size)} {a q m : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private theorem unit_line (ha : 0 ≤ a) (w : ℂ) :
    unitNorm U (P + w • E) a x ≤ unitNorm U P a x + ‖w‖ * unitNorm U E a x := by
  rw [← sub_neg_eq_add]
  refine (unitNorm_sub_le ha).trans_eq ?_
  have e : (fun i ↦ gradU (S.spacing 0 : ℂ) U (w • E) i x) =
      w • (fun i ↦ gradU (S.spacing 0 : ℂ) U E i x) :=
    funext fun i ↦ RetainedSmallField.gradU_smul _ _ _ w i x
  rw [unitNorm_neg, unitNorm, unitNorm, unitNorm, e,
    show (fun μ ↦ (w • E) μ x) = w • fun μ ↦ E μ x from rfl, norm_smul, norm_smul]
  ring

private theorem increment_line (w : ℂ) :
    gradIncrement U (P + w • E) x z γ ≤
      gradIncrement U P x z γ + ‖w‖ * gradIncrement U E x z γ := by
  rw [← sub_neg_eq_add]
  refine gradIncrement_sub_le.trans_eq ?_
  rw [gradIncrement_neg]
  congr 1
  unfold gradIncrement
  simp only [RetainedSmallField.gradU_smul, Ad_smul, ← smul_sub]
  exact norm_smul w (fun i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U E i z) -
    gradU (S.spacing 0 : ℂ) U E i x)

private theorem analytic_grad_line (hU : IsGField G U) (ha : S.spacing 0 ≤ a) {w : ℂ}
    (hw : unitNorm U (P + w • E) a x ≤ 1 / 128) (hp : unitNorm U P a x ≤ 1 / 128)
    (i : Fin 4 × Fin 4) :
    AnalyticAt ℂ (fun t : ℂ ↦ gradU (S.spacing 0 : ℂ) U
      (movedForm (S.spacing 0) (P + t • E) (-P)) i x) w := by
  have hv (y : Site S.size) (hy : ∀ B : Form1 N S.size, a * ‖B i.2 y‖ ≤ unitNorm U B a x) :
      AnalyticAt ℂ (fun t : ℂ ↦ movedForm (S.spacing 0) (P + t • E) (-P) i.2 y) w := by
    refine analyticAt_movedForm (S.spacing_pos 0) (A := fun t : ℂ ↦ P + t • E)
      (𝔄 := fun _ ↦ -P) (μ := i.2) (x := y)
      (analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)) analyticAt_const ?_
    have hb (B : Form1 N S.size) :=
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (hy B)
    exact (add_le_add ((hb _).trans hw) ((hb _).trans (unitNorm_neg.trans_le hp))).trans_lt
      (by linarith only [Real.log_two_gt_d9])
  have h₁ := hv x fun _ ↦ mul_norm_le_unitNorm ((S.spacing_pos 0).le.trans ha) _
  have h₂ := hv (x + unit _ i.1) fun _ ↦ mul_norm_add_unit_le hU ha _ _
  unfold gradU Dfw Ad
  exact (((analyticAt_const.fun_mul h₂).fun_mul analyticAt_const).fun_sub h₁).fun_const_smul

private theorem increment_product (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hγ : IsShortest x z γ) (hq : 0 < q) (hd : S.spacing 0 * d1 x z / a ≤ q)
    (hA : ∀ p, d1 x p ≤ d1 x z → unitNorm U A a p ≤ 1 / 128)
    (hP : ∀ p, d1 x p ≤ d1 x z → unitNorm U P a p ≤ 1 / 256)
    (hi : a ^ 2 * gradIncrement U A x z γ ≤ 2 * q)
    (hj : a ^ 2 * gradIncrement U P x z γ ≤ q) (i : Fin 4 × Fin 4) :
    ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U (movedForm (S.spacing 0) A (-P)) i z) -
      gradU (S.spacing 0 : ℂ) U (movedForm (S.spacing 0) A (-P)) i x‖ ≤
      16384 * q / a ^ 2 * (1 / 128) := by
  have h := sq_mul_gradIncrement_movedForm_le (A := A) (A' := -P) hU ha
    (m := 1 / 128) le_rfl hγ hA fun p hp ↦ unitNorm_neg.trans_le
      ((hP p hp).trans (by norm_num))
  rw [gradIncrement_neg] at h
  rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos ((S.spacing_pos 0).trans_le ha))]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun j ↦
    Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U (movedForm (S.spacing 0) A (-P)) j z) -
    gradU (S.spacing 0 : ℂ) U (movedForm (S.spacing 0) A (-P)) j x) i) (sq_nonneg a)) ?_
  change a ^ 2 * gradIncrement U (movedForm (S.spacing 0) A (-P)) x z γ ≤ _
  linarith only [h, hi, hj, hd, hq]

/-- The product logarithm preserves a small Hölder modulus of the difference,
Core `lem:chain-far`. Here `q` is the Hölder weight and `m` bounds both the unit
norm on the patch and the weighted increment of the difference. -/
theorem sq_mul_gradIncrement_relative_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hγ : IsShortest x z γ) (hq : 0 < q) (hd : S.spacing 0 * d1 x z / a ≤ q)
    (hK : ∀ p, d1 x p ≤ d1 x z → unitNorm U K a p ≤ 1 / 256)
    (hP : ∀ p, d1 x p ≤ d1 x z → unitNorm U P a p ≤ 1 / 256)
    (hE : ∀ p, d1 x p ≤ d1 x z → unitNorm U (K - P) a p ≤ m)
    (hi : a ^ 2 * gradIncrement U K x z γ ≤ q)
    (hj : a ^ 2 * gradIncrement U P x z γ ≤ q)
    (he : a ^ 2 * gradIncrement U (K - P) x z γ ≤ m * q) :
    a ^ 2 * gradIncrement U (movedForm (S.spacing 0) K (-P)) x z γ ≤ 131072 * m * q := by
  have ha' := (S.spacing_pos 0).trans_le ha
  have hx : d1 x x ≤ d1 x z := by simp [d1_self]
  have hm := (unitNorm_nonneg ha'.le).trans (hE x hx)
  rw [← le_div_iff₀' (sq_pos_of_pos ha')]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  let F (w : ℂ) := movedForm (S.spacing 0) (P + w • (K - P)) (-P)
  let f (w : ℂ) := Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U (F w) i z) -
    gradU (S.spacing 0 : ℂ) U (F w) i x
  have h₀ : f 0 = 0 := by
    have h : F 0 = 0 := by
      simp only [F, zero_smul, add_zero]
      funext μ p
      rw [movedForm_apply, Pi.neg_apply, Pi.neg_apply, smul_neg,
        NearCancellationR.psi_neg_self, smul_zero]
      rfl
    simp [f, h, gradU, Dfw, Ad]
  have h₁ : F 1 = movedForm (S.spacing 0) K (-P) := by simp [F]
  change ‖Ad _ (gradU _ _ (movedForm _ K (-P)) i z) - gradU _ _ _ i x‖ ≤ _
  rw [← h₁]
  change ‖f 1‖ ≤ _
  rw [← sub_zero (f 1), ← h₀, show 131072 * m * q / a ^ 2 = 8 * (16384 * q / a ^ 2) * m by ring]
  refine DomainSeq.norm_sub_le_on_gauge_line (ρ := 1 / 128) hm (by positivity)
    (by norm_num) (by rw [h₀, norm_zero]; positivity) ?_ ?_
  · unfold f
    rw [h₁]
    exact increment_product hU ha hγ hq hd
      (fun p hp ↦ (hK p hp).trans (by norm_num)) hP (by linarith only [hi, hq]) hj i
  intro w hw
  have hb (p) (hp : d1 x p ≤ d1 x z) : unitNorm U (P + w • (K - P)) a p ≤ 1 / 128 :=
    (unit_line ha'.le w).trans ((add_le_add (hP p hp)
      ((mul_le_mul_of_nonneg_left (hE p hp) (norm_nonneg w)).trans hw)).trans (by norm_num))
  have hg (p) (hp : d1 x p ≤ d1 x z) :=
    analytic_grad_line hU ha (hb p hp) ((hP p hp).trans (by norm_num)) i
  constructor
  · exact ((analyticAt_const.fun_mul (hg z le_rfl)).fun_mul analyticAt_const).fun_sub (hg x hx)
  refine increment_product hU ha hγ hq hd hb hP ?_ hj i
  refine (mul_le_mul_of_nonneg_left (increment_line w) (sq_nonneg a)).trans ?_
  rw [mul_add, mul_left_comm (a ^ 2) ‖w‖]
  have ht := (mul_le_mul_of_nonneg_left he (norm_nonneg w)).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hw hq.le))
  linarith only [ht, hj, hq]

end CoreLean.WilsonLoop.ChainFar
