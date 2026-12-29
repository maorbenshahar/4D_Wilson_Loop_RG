module

public import CoreLean.FT1
public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.ComplexGaugeTransformField
public import CoreLean.WilsonLoop.Core.GaugedDifference
public import CoreLean.WilsonLoop.Core.LogMoveField
public import CoreLean.WilsonLoop.Core.MembershipThroughLinks
public import CoreLean.WilsonLoop.Core.TwistField

/-!
# Two factors in the product of links

## Main statements

* `unitNorm_movedForm_sub_sub_le_mul` bounds the error at just one site.
* `hasTwoFactorBoundAt` proves the two-factor step of Core `lem:link-product`.

## Implementation notes

For the Hölder estimate, apply the disc estimate twice to the transported gradient
increment of the error, varying the amplitudes of the two forms independently.
This recovers both small factors from the absolute estimate of `ProductForm`.
The argument works for all matrix forms, in particular for complex Lie algebra values.

## References

Core `lem:link-product`, `eq:link-product`, `eq:q-derivatives`, `eq:base`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticeKappa

variable {N : ℕ} {S : Scales} {G : GaugeGroup N} {U : Config N S.size}
  {a b β p q : ℝ} {A B : Form1 N S.size} {x z : Site S.size}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The one-site error in Core `lem:link-product`, with the two sizes kept separate. -/
theorem unitNorm_movedForm_sub_sub_le_mul [NeZero N] (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hp : p ≤ 1 / 32) (hq : q ≤ 1 / 32)
    (hA : unitNorm U A a x ≤ p) (hB : unitNorm U B a x ≤ q) :
    unitNorm U (movedForm (S.spacing 0) B A - A - B) a x ≤ 576 * p * q := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.le.trans ha
  have hp₀ := (unitNorm_nonneg ha').trans hA
  have hq₀ := (unitNorm_nonneg ha').trans hB
  have left {F : Form1 N S.size} {r} (h : unitNorm U F a x ≤ r) (ν : Fin 4) :
      S.spacing 0 * ‖F ν x‖ ≤ r :=
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans ((mul_norm_le_unitNorm ha' ν).trans h)
  have right {F : Form1 N S.size} {r} (h : unitNorm U F a x ≤ r) (μ ν : Fin 4) :
      S.spacing 0 * ‖F ν (x + unit _ μ)‖ ≤ r :=
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans ((mul_norm_add_unit_le hU ha μ ν).trans h)
  refine (unitNorm_le_add ha' (p := 64 * p * q) (q := 512 * p * q) (by positivity)
    (by positivity) (fun ν ↦ ?_) fun ⟨μ, ν⟩ ↦ ?_).trans_eq (by ring)
  · simp only [Pi.sub_apply]
    refine (mul_le_mul_of_nonneg_left (norm_movedForm_sub_sub_le h₀ B A
      ((left hB ν).trans (by linarith)) ((left hA ν).trans (by linarith))) ha').trans ?_
    calc
      _ = 64 * (a * ‖A ν x‖) * (S.spacing 0 * ‖B ν x‖) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
        ((mul_norm_le_unitNorm ha' ν).trans hA) (by norm_num)) (left hB ν)
          (by positivity) (by positivity)
  · rw [gradU_sub, gradU_sub]
    have h := norm_Dfw_movedForm_sub_sub_le h₀ (hU μ x) ((left hB ν).trans hq)
      ((right hB μ ν).trans hq) ((left hA ν).trans hp) ((right hA μ ν).trans hp)
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg a)).trans ?_
    calc
      _ = 256 * ((S.spacing 0 * ‖A ν (x + unit _ μ)‖) *
          (a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U B (μ, ν) x‖) + (S.spacing 0 * ‖B ν x‖) *
          (a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U A (μ, ν) x‖)) := by simp only [gradU]; ring
      _ ≤ 256 * (p * q + q * p) := by
        have := right hA μ ν
        have := left hB ν
        have := (sq_mul_norm_gradU_le_unitNorm ha' (μ, ν)).trans hB
        have := (sq_mul_norm_gradU_le_unitNorm ha' (μ, ν)).trans hA
        gcongr
      _ = _ := by ring

/-- Homogeneity of the two bounds of Core `eq:link-product`. -/
theorem IsLinkFactorAt.smul (h : IsLinkFactorAt S U A a b β x p) (w : ℂ) :
    IsLinkFactorAt S U (w • A) a b β x (‖w‖ * p) := by
  have hn (y) : unitNorm U (w • A) a y = ‖w‖ * unitNorm U A a y := by
    have e : (fun i ↦ gradU (S.spacing 0 : ℂ) U (w • A) i y) =
        w • (fun i ↦ gradU (S.spacing 0 : ℂ) U A i y) :=
      funext fun i ↦ RetainedSmallField.gradU_smul _ _ _ w i y
    rw [unitNorm, unitNorm, e, show (fun μ ↦ (w • A) μ y) = w • fun μ ↦ A μ y from rfl,
      norm_smul, norm_smul]
    ring
  refine ⟨⟨(hn x).trans_le (by gcongr; exact h.unitNorm_le), fun y γ hγ hy ↦ ?_⟩,
    fun y hy ↦ (hn y).trans_le (mul_le_mul_of_nonneg_left (h.near y hy) (norm_nonneg _))⟩
  have e : gradIncrement U (w • A) x y γ = ‖w‖ * gradIncrement U A x y γ := by
    unfold gradIncrement
    simp only [RetainedSmallField.gradU_smul, Ad_smul, ← smul_sub]
    exact norm_smul w (fun i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A i y) -
      gradU (S.spacing 0 : ℂ) U A i x)
  rw [e, mul_left_comm, mul_assoc ‖w‖]
  exact mul_le_mul_of_nonneg_left (h.gradIncrement_le y γ hγ hy) (norm_nonneg _)

private theorem disc_bound {f : ℂ → Mat} {M : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 128)
    (hf : f 0 = 0) (h : ∀ w : ℂ, ‖w‖ * p ≤ 1 / 128 → AnalyticAt ℂ f w ∧ ‖f w‖ ≤ M) :
    ‖f 1‖ ≤ 512 * M * p := by
  have h₁ := (h 1 (by simpa using hp')).2
  rcases ((norm_nonneg _).trans h₁).eq_or_lt with rfl | hM
  · simpa using h₁
  have H := DomainSeq.norm_sub_le_on_gauge_line (f := f) (ρ := 1 / 64)
    (C := 64 * M) hp (by positivity) (by norm_num)
    (by rw [hf, norm_zero]; positivity) (by linarith) fun w hw ↦
      ⟨(h w (by linarith)).1, (h w (by linarith)).2.trans_eq (by ring)⟩
  rw [hf, sub_zero] at H
  exact H.trans_eq (by ring)

private def linkError (S : Scales) (A B : Form1 N S.size) :=
  movedForm (S.spacing 0) B A - A - B

private def linkIncrement (U : Config N S.size) (x z : Site S.size) (γ : List (Bond S.size))
    (i : Fin 4 × Fin 4) (A B : Form1 N S.size) :=
  Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U (linkError S A B) i z) -
    gradU (S.spacing 0 : ℂ) U (linkError S A B) i x

variable {γ : List (Bond S.size)}

private theorem analyticAt_linkError (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    {f g : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) (hg : AnalyticAt ℂ g w)
    (hA : unitNorm U (f w • A) a x ≤ 1 / 128) (hB : unitNorm U (g w • B) a x ≤ 1 / 128)
    (i : Fin 4 × Fin 4) :
    AnalyticAt ℂ (fun t ↦ gradU (S.spacing 0 : ℂ) U
      (linkError S (f t • A) (g t • B)) i x) w := by
  have hv (y : Site S.size) (hy : ∀ F : Form1 N S.size, a * ‖F i.2 y‖ ≤ unitNorm U F a x) :
      AnalyticAt ℂ (fun t ↦ linkError S (f t • A) (g t • B) i.2 y) w := by
    have hs (F : Form1 N S.size) :=
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (hy F)
    have h₁ : AnalyticAt ℂ (fun t ↦ (f t • A) i.2 y) w := hf.fun_smul analyticAt_const
    have h₂ : AnalyticAt ℂ (fun t ↦ (g t • B) i.2 y) w := hg.fun_smul analyticAt_const
    exact ((analyticAt_movedForm (S.spacing_pos 0) (A := fun t ↦ g t • B)
      (𝔄 := fun t ↦ f t • A) (μ := i.2) (x := y) h₂ h₁
      ((add_le_add ((hs _).trans hB) ((hs _).trans hA)).trans_lt
        (by linarith only [Real.log_two_gt_d9]))).fun_sub h₁).fun_sub h₂
  have h₁ := hv x fun _ ↦ mul_norm_le_unitNorm ((S.spacing_pos 0).le.trans ha) _
  have h₂ := hv (x + unit _ i.1) fun _ ↦ mul_norm_add_unit_le hU ha _ _
  unfold gradU Dfw Ad
  exact (((analyticAt_const.fun_mul h₂).fun_mul analyticAt_const).fun_sub h₁).fun_const_smul

private theorem linkIncrement_zero [NeZero N] (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hp : p ≤ 1 / 128) (hq : q ≤ 1 / 128) (h : p * q = 0)
    (hA : IsLinkFactorAt S U A a b β x p) (hB : IsLinkFactorAt S U B a b β x q)
    (hd : S.spacing 0 * d1 x z ≤ b) (i : Fin 4 × Fin 4) :
    linkIncrement U x z γ i A B = 0 := by
  have ha' := (S.spacing_pos 0).trans_le ha
  have zero {y} (h₁ : unitNorm U A a y ≤ p) (h₂ : unitNorm U B a y ≤ q) :
      gradU (S.spacing 0 : ℂ) U (linkError S A B) i y = 0 := by
    have e := (sq_mul_norm_gradU_le_unitNorm ha'.le i).trans
      (unitNorm_movedForm_sub_sub_le_mul hU ha (by linarith) (by linarith) h₁ h₂)
    rw [mul_assoc, h, mul_zero] at e
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right e (sq_pos_of_pos ha'))
  rw [linkIncrement, zero (hA.near z hd) (hB.near z hd), zero hA.unitNorm_le hB.unitNorm_le]
  simp [Ad]

/-- Absolute bound on the bidisc before applying Schwarz in Core `lem:link-product`. -/
private theorem gradIncrement_error_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hb : 0 < b) (hba : b ≤ a) (hβ : β ≤ 1) (hγ : IsShortest x z γ)
    (hd : S.spacing 0 * d1 x z ≤ b) (hp : p ≤ 1 / 128) (hq : q ≤ 1 / 128)
    (hA : IsLinkFactorAt S U A a b β x p) (hB : IsLinkFactorAt S U B a b β x q) :
    a * b * gradIncrement U (linkError S A B) x z γ ≤ (S.spacing 0 * d1 x z / b) ^ β := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  set d := S.spacing 0 * d1 x z
  have hd₀ : 0 ≤ d := by positivity
  set r := (d / b) ^ β
  have hr : 0 ≤ r := by positivity
  have hrd : d / a ≤ r := (div_le_div_of_nonneg_left hd₀ hb hba).trans
    (Real.self_le_rpow_of_le_one (by positivity) ((div_le_one hb).2 hd) hβ)
  have hdist (y) (hy : d1 x y ≤ d1 x z) : S.spacing 0 * d1 x y ≤ b :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hy) h₀.le).trans hd
  have h := sq_mul_gradIncrement_movedForm_le hU ha (m := 1 / 128) le_rfl hγ
    (fun y hy ↦ (hB.near _ (hdist y hy)).trans hq)
    (fun y hy ↦ (hA.near _ (hdist y hy)).trans hp)
  have h₁ := (hA.gradIncrement_le z γ hγ hd).trans (mul_le_mul_of_nonneg_right hp hr)
  have h₂ := (hB.gradIncrement_le z γ hγ hd).trans (mul_le_mul_of_nonneg_right hq hr)
  have h₃ := mul_le_mul_of_nonneg_left h (div_pos hb ha').le
  rw [mul_add, mul_left_comm _ 20, mul_add, ← mul_assoc (b / a) (a ^ 2),
    ← mul_assoc (b / a) (a ^ 2), ← mul_assoc (b / a) (a ^ 2),
    show b / a * a ^ 2 = a * b by field_simp] at h₃
  have h₄ := (mul_le_of_le_one_left (by positivity : 0 ≤ 7680 * (1 / 128 : ℝ) ^ 2 * (d / a))
    ((div_le_one ha').2 hba))
  unfold linkError
  refine (mul_le_mul_of_nonneg_left (gradIncrement_sub_le.trans
    (add_le_add_left gradIncrement_sub_le _)) (mul_pos ha' hb).le).trans ?_
  linarith only [h₁, h₂, h₃, h₄, hrd, hr]

private theorem bidisc_bound {F : ℂ → ℂ → Mat} {M : ℝ} (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q)
    (hp : p ≤ 1 / 128) (hq : q ≤ 1 / 128)
    (hol : ∀ {f g : ℂ → ℂ} {w}, AnalyticAt ℂ f w → AnalyticAt ℂ g w →
      ‖f w‖ * p ≤ 1 / 128 → ‖g w‖ * q ≤ 1 / 128 → AnalyticAt ℂ (fun t ↦ F (f t) (g t)) w)
    (hzero : ∀ u v : ℂ, ‖u‖ * p ≤ 1 / 128 → ‖v‖ * q ≤ 1 / 128 →
      ‖u‖ * p * (‖v‖ * q) = 0 → F u v = 0)
    (h : ∀ u v : ℂ, ‖u‖ * p ≤ 1 / 128 → ‖v‖ * q ≤ 1 / 128 → ‖F u v‖ ≤ M) :
    ‖F 1 1‖ ≤ 262144 * p * q * M := by
  have h₁ : ‖(1 : ℂ)‖ * q ≤ 1 / 128 := by simpa using hq
  refine (disc_bound (f := fun t ↦ F t 1) (M := 512 * M * q) hp₀ hp
    (hzero 0 1 (by simp) h₁ (by simp)) ?_).trans_eq (by ring)
  intro u hu
  refine ⟨hol (f := id) (g := fun _ ↦ 1) analyticAt_id analyticAt_const hu h₁, ?_⟩
  exact disc_bound (f := F u) hq₀ hq (hzero u 0 hu (by simp) (by simp)) fun v hv ↦
    ⟨hol (f := fun _ ↦ u) (g := id) analyticAt_const analyticAt_id hu hv, h u v hu hv⟩

private theorem gradIncrement_error_mixed_le [NeZero N] (hU : IsGField G U)
    (ha : S.spacing 0 ≤ a) (hb : 0 < b) (hba : b ≤ a) (hβ : β ≤ 1)
    (hγ : IsShortest x z γ) (hd : S.spacing 0 * d1 x z ≤ b)
    (hp : p ≤ 1 / 128) (hq : q ≤ 1 / 128)
    (hA : IsLinkFactorAt S U A a b β x p) (hB : IsLinkFactorAt S U B a b β x q) :
    a * b * gradIncrement U (linkError S A B) x z γ ≤
      262144 * p * q * (S.spacing 0 * d1 x z / b) ^ β := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have hp₀ := (unitNorm_nonneg ha'.le).trans hA.unitNorm_le
  have hq₀ := (unitNorm_nonneg ha'.le).trans hB.unitNorm_le
  set M := (S.spacing 0 * d1 x z / b) ^ β / (a * b)
  have hM : 0 ≤ M := by positivity
  rw [← le_div_iff₀' (by positivity), mul_div_assoc]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  let F (u v : ℂ) := linkIncrement U x z γ i (u • A) (v • B)
  have hol {f g : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) (hg : AnalyticAt ℂ g w)
      (hu : ‖f w‖ * p ≤ 1 / 128) (hv : ‖g w‖ * q ≤ 1 / 128) :
      AnalyticAt ℂ (fun t ↦ F (f t) (g t)) w := by
    have h₁ := hA.smul (f w)
    have h₂ := hB.smul (g w)
    have h₃ := analyticAt_linkError hU ha hf hg
      ((h₁.near _ hd).trans hu) ((h₂.near _ hd).trans hv) i
    have h₄ := analyticAt_linkError hU ha hf hg
      (h₁.unitNorm_le.trans hu) (h₂.unitNorm_le.trans hv) i
    exact ((analyticAt_const.fun_mul h₃).fun_mul analyticAt_const).fun_sub h₄
  have hF : ‖F 1 1‖ ≤ 262144 * p * q * M := by
    refine bidisc_bound (F := F) hp₀ hq₀ hp hq hol (fun u v hu hv huv ↦ ?_) fun u v hu hv ↦ ?_
    · exact linkIncrement_zero (γ := γ) hU ha hu hv huv (hA.smul u) (hB.smul v) hd i
    have h := gradIncrement_error_le hU ha hb hba hβ hγ hd hu hv (hA.smul u) (hB.smul v)
    rw [← le_div_iff₀' (by positivity)] at h
    exact (norm_le_pi_norm (fun j ↦ linkIncrement U x z γ j (u • A) (v • B)) i).trans h
  simpa only [F, one_smul, linkIncrement, M] using hF

/-- **Two factors of Core `lem:link-product`**. The same constant works in all ranks,
including for the singleton ball used to impose just the first condition. -/
theorem hasTwoFactorBoundAt [NeZero N] (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hb : 0 < b) (hba : b ≤ a) (hβ : β ≤ 1) (x : Site S.size) :
    HasTwoFactorBoundAt S U a b β x 262144 := by
  intro A B p q hs hA hB
  have ha' := (S.spacing_pos 0).le.trans ha
  have hp₀ := (unitNorm_nonneg ha').trans hA.unitNorm_le
  have hq₀ := (unitNorm_nonneg ha').trans hB.unitNorm_le
  have hp := (le_add_of_nonneg_right hq₀).trans hs
  have hq := (le_add_of_nonneg_left hp₀).trans hs
  have e : movedForm (S.spacing 0) B A = linkError S A B - -B - -A := by
    simp [linkError]
  have near (y) (hy : S.spacing 0 * d1 x y ≤ b) :
      unitNorm U (movedForm (S.spacing 0) B A) a y ≤ p * (1 + 262144 * q) + q := by
    have hyA := hA.near y hy
    have hyB := hB.near y hy
    have h : unitNorm U (linkError S A B) a y ≤ 576 * p * q :=
      unitNorm_movedForm_sub_sub_le_mul hU ha (by linarith) (by linarith) hyA hyB
    rw [e]
    refine (unitNorm_sub_le ha').trans ?_
    refine (add_le_add_left (unitNorm_sub_le ha') _).trans ?_
    rw [unitNorm_neg, unitNorm_neg]
    linarith only [h, hyA, hyB, mul_nonneg hp₀ hq₀]
  refine ⟨⟨near x (by simpa [d1_self] using hb.le), fun z γ hγ hd ↦ ?_⟩, near⟩
  have h := gradIncrement_error_mixed_le hU ha hb hba hβ hγ hd hp hq hA hB
  rw [e]
  refine (mul_le_mul_of_nonneg_left (gradIncrement_sub_le.trans
    (add_le_add_left gradIncrement_sub_le _)) (mul_nonneg ha' hb.le)).trans ?_
  rw [gradIncrement_neg, gradIncrement_neg]
  linarith only [h, hA.gradIncrement_le z γ hγ hd, hB.gradIncrement_le z γ hγ hd]

end CoreLean.WilsonLoop
