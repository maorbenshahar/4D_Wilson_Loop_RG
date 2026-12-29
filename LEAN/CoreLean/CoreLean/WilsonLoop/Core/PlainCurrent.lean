module

public import CoreLean.RetainedHaarDensity
public import CoreLean.WilsonLoop.Core.ChainFarFrame
public import CoreLean.WilsonLoop.Core.ComplexGaugeTransformField
public import CoreLean.WilsonLoop.Core.CurrentLinearPart
public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Core.ThirdPairInside
public import CoreLean.WilsonLoop.Core.TwistField
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic
public import CoreLean.WilsonLoop.Lattice.DifferenceBound

/-!
# Interpolation of the current in the plain frame

## Main statements

* `dStarD_product_error_le` bounds the second difference of the logarithmic product
  error on an interior star.
* `plain_current_interpolation` is Core `eq:plain-current-interpolation`.

## Implementation notes

Apply the product estimate first to the identity Ψ(F,P) = K to control D*D F
and then to Ψ(zF,P). Apply Cauchy to the whole current difference on this disc.
The line estimate includes directions of zero seminorm.

## References

Core `lem:chain-far`, `lem:product`, `eq:current-expansion`, `eq:current-remainder`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ChainFar

open Transports LatticeKappa Finset RetainedSmallField.SignedPerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales}
  {U W : Config N S.size} {K P A : Form1 N S.size}
  {x : Site S.size} {μ : Fin 4} {X : Finset (Site S.size)} {a r m ε : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "η" => S.spacing 0

private theorem grad_product_error (hU : IsGField G U) (ha : η ≤ a)
    (hA : unitNorm U A a x ≤ m) (hm : m ≤ 1 / 32) (hP : unitNorm U P a x ≤ 1 / 512)
    (i : Fin 4 × Fin 4) :
    a ^ 3 * ‖gradU (η : ℂ) U (movedForm η A P - P - A) i x‖ ≤ η * m := by
  have hp := S.spacing_pos 0
  have ha' := hp.le.trans ha
  have hm' := (unitNorm_nonneg ha').trans hA
  have small {B : Form1 N S.size} (hB : unitNorm U B a x ≤ 1 / 32) :
      η * ‖B i.2 x‖ ≤ 1 / 32 ∧ η * ‖B i.2 (x + unit _ i.1)‖ ≤ 1 / 32 :=
    ⟨(mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm ha' _).trans hB),
     (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
      ((mul_norm_add_unit_le hU ha _ _).trans hB)⟩
  obtain ⟨h₁, h₂⟩ := small (hA.trans hm)
  obtain ⟨h₃, h₄⟩ := small (hP.trans (by norm_num))
  rw [gradU_sub, gradU_sub]
  refine (mul_le_mul_of_nonneg_left
    (norm_Dfw_movedForm_sub_sub_le hp (hU i.1 x) h₁ h₂ h₃ h₄)
    (pow_nonneg ha' 3)).trans ?_
  have h := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul ((mul_norm_add_unit_le hU ha i.1 i.2).trans hP)
      ((sq_mul_norm_gradU_le_unitNorm ha' i).trans hA) (by positivity) (by norm_num))
    (mul_le_mul ((mul_norm_le_unitNorm ha' i.2).trans hA)
      ((sq_mul_norm_gradU_le_unitNorm ha' i).trans hP) (by positivity) hm'))
    (show 0 ≤ 256 * η by positivity)
  unfold gradU at h
  exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))

/-- **The factor of the fine spacing in the product error pays for the outer
difference**, Core `eq:plain-current-interpolation`. Only the origins of the
plaquettes of the star are tested. -/
theorem dStarD_product_error_le (hU : IsGField G U) (ha : η ≤ a) (hm : m ≤ 1 / 32)
    (h : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)),
      unitNorm U A a y ≤ m ∧ unitNorm U P a y ≤ 1 / 512) :
    a ^ 3 * ‖dStarD (η : ℂ) U (movedForm η A P - P - A) μ x‖ ≤ 16 * m := by
  have hp := S.spacing_pos 0
  have ha' := hp.le.trans ha
  obtain ⟨ν, hν⟩ := exists_ne μ
  have hm' := (unitNorm_nonneg ha').trans (h ν hν x (by simp)).1
  let B := movedForm η A P - P - A
  have hd (ν) (hv : ν ≠ μ) (y) (hy : y ∈ ({x, x - unit _ ν} : Finset (Site S.size))) :
      a ^ 3 * ‖D1 (η : ℂ) U B ν μ y‖ ≤ 2 * (η * m) := by
    obtain ⟨hA, hP⟩ := h ν hv y hy
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg ha' 3)).trans ?_
    rw [mul_add, two_mul]
    exact add_le_add (grad_product_error hU ha hA hm hP (ν, μ))
      (grad_product_error hU ha hA hm hP (μ, ν))
  have ht := hU.norm_mul_norm_Ds2_le (Complex.ofReal_ne_zero.2 hp.ne')
    (D1 (η : ℂ) U B) μ x
  rw [Complex.norm_real, Real.norm_of_nonneg hp.le] at ht
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left ht (pow_nonneg ha' 3)).trans ?_
  rw [mul_sum]
  refine le_trans (b := ∑ _ : Fin 4, 4 * (η * m)) (sum_le_sum fun i _ ↦ ?_)
    (le_of_eq (by simp; ring))
  split_ifs with hi
  · rw [mul_add]
    linarith only [hd i hi x (by simp), hd i hi _ (by simp : x - unit _ i ∈
      ({x, x - unit _ i} : Finset (Site S.size)))]
  · rw [mul_zero]
    positivity

private theorem start_mem (hb : (μ, x) ∈ innerBondsIn X) {ν : Fin 4}
    (hv : ν ≠ μ) {y} (hy : y ∈ ({x, x - unit _ ν} : Finset (Site S.size))) :
    y ∈ X :=
  (plaqCorners_subset_iff.mp (plaqCorners_subset_of_mem_innerBondsIn hb hv hy)).1

omit [NeZero N] in
private theorem fine_le (ha : η ≤ a) (h : unitNorm U A a x ≤ r) (i : Fin 4) :
    η * ‖A i x‖ ≤ r :=
  (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
    ((mul_norm_le_unitNorm ((S.spacing_pos 0).le.trans ha) i).trans h)

omit [NeZero N] in
private theorem cancel_product (ha : η ≤ a) (hK : unitNorm U K a x ≤ 1 / 256)
    (hP : unitNorm U P a x ≤ 1 / 256) (i : Fin 4) :
    movedForm η (movedForm η K (-P)) P i x = K i x := by
  have hp := S.spacing_pos 0
  have hn : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
  have h : ‖(η : ℂ) • K i x‖ + ‖-((η : ℂ) • P i x)‖ < Real.log 2 := by
    rw [norm_neg, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hp.le]
    linarith only [fine_le ha hK i, fine_le ha hP i, Real.log_two_gt_d9]
  have e := RetainedUnit.psi_psi_neg h
  rw [neg_neg] at e
  rw [movedForm_apply, movedForm_apply, Pi.neg_apply, Pi.neg_apply, smul_neg,
    smul_inv_smul₀ hn, e, inv_smul_smul₀ hn]

/-- **The relative logarithm has the same second difference bound up to a
constant**, Core `eq:background-derivative` and `eq:plain-current-interpolation`.
Use the product with P to recover K on all bonds read by the curl. -/
theorem dStarD_relative_le (hU : IsGField G U) (ha : η ≤ a) (hb : (μ, x) ∈ innerBondsIn X)
    (hK : ∀ y ∈ X, unitNorm U K a y ≤ 1 / 1024)
    (hP : ∀ y ∈ X, unitNorm U P a y ≤ 1 / 1024)
    (hE : ∀ y ∈ X, unitNorm U (K - P) a y ≤ ε)
    (hd : a ^ 3 * ‖dStarD (η : ℂ) U (K - P) μ x‖ ≤ ε) :
    a ^ 3 * ‖dStarD (η : ℂ) U (movedForm η K (-P)) μ x‖ ≤ 193 * ε := by
  let F := movedForm η K (-P)
  let L := dStarD (η : ℂ) U
  have hX : EqOnBondsIn X (movedForm η F P) K := fun b h ↦
    cancel_product ha ((hK _ (mem_bondsIn.mp h).1).trans (by norm_num))
      ((hP _ (mem_bondsIn.mp h).1).trans (by norm_num)) _
  have he : L (movedForm η F P) μ x = L K μ x :=
    SecondEntryForms.Ds2_congr_K _ _ (K' := D1 (η : ℂ) U (movedForm η F P))
      (K := D1 (η : ℂ) U K) (fun _ _ _ h ↦
        D1_congr_of_eqOnBondsIn _ (fun _ _ ↦ rfl) hX h) hb
  have hu := (S.spacing_pos 0).le.trans ha
  have h := dStarD_product_error_le (A := F) (P := P) (μ := μ) (x := x)
    (m := 12 * min ε (2 / 1024)) hU ha
    (by linarith only [min_le_right ε (2 / 1024)]) fun ν hv y hy ↦ by
      have hy' := start_mem hb hv hy
      have hp := hP y hy'
      have hk := hK y hy'
      refine ⟨(unitNorm_movedForm_neg_le hU ha (hk.trans (by norm_num))
        (hp.trans (by norm_num))).trans ?_, hp.trans (by norm_num)⟩
      exact mul_le_mul_of_nonneg_left (le_min (hE y hy')
        ((unitNorm_sub_le hu).trans (by linarith only [hp, hk]))) (by norm_num)
  change a ^ 3 * ‖L _ μ x‖ ≤ _ at h
  rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, he] at h
  change a ^ 3 * ‖L (K - P) μ x‖ ≤ _ at hd
  rw [map_sub, Pi.sub_apply, Pi.sub_apply] at hd
  refine (mul_le_mul_of_nonneg_left (norm_le_insert' (L F μ x) (L K μ x - L P μ x))
    (pow_nonneg hu 3)).trans ?_
  rw [mul_add, norm_sub_rev (L F μ x)]
  linarith only [hd, h, min_le_left ε (2 / 1024)]

omit [NeZero N] in
private theorem product_mem (hG : G.LieInput) (ha : η ≤ a)
    (hA : unitNorm U A a x ≤ 1 / 256) (hP : unitNorm U P a x ≤ 1 / 256)
    (hAc : A μ x ∈ G.lieC) (hPc : P μ x ∈ G.lieC) :
    movedForm η A P μ x ∈ G.lieC := by
  have hs {B : Form1 N S.size} (h : unitNorm U B a x ≤ 1 / 256) :
      ‖(η : ℂ) • B μ x‖ < 1 / 4 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
    exact (fine_le ha h μ).trans_lt (by norm_num)
  let V := G.lieCSubmodule hG
  exact V.smul_mem _ (psi_mem_lieC hG (V.smul_mem _ hAc) (V.smul_mem _ hPc) (hs hA) (hs hP))

private theorem current_disc (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    (hU : IsGField G U) (ha : η ≤ a) (hb : (μ, x) ∈ innerBondsIn X)
    (hr : r ≤ 1 / 512) (hr' : 4 * r ≤ 1 / (48 * √N))
    (hp : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)),
      hs ((plaq U ν μ y : Mat) - 1) ≤ 1 / (512 * √N) * (η / a) ^ 2)
    (hA : ∀ y ∈ X, unitNorm U A a y ≤ r)
    (hP : ∀ y ∈ X, unitNorm U P a y ≤ r)
    (hc : ∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC ∧ P b.1 b.2 ∈ G.lieC)
    (hd : a ^ 3 * ‖dStarD (η : ℂ) U A μ x‖ ≤ 193 * r) :
    a ^ 3 * ‖current (η : ℂ) hG (expMul (η : ℂ) A (expMul (η : ℂ) P U)) μ x -
      current (η : ℂ) hG (expMul (η : ℂ) P U) μ x‖ ≤ (209 + 2560 * N) * r := by
  let B := movedForm η A P
  have hu := (S.spacing_pos 0).le.trans ha
  have hr₀ := (unitNorm_nonneg hu).trans (hA x
    (mem_bondsIn.mp (innerBondsIn_subset_bondsIn X hb)).1)
  have e : EqOnBondsIn X (expMul (η : ℂ) A (expMul (η : ℂ) P U))
      (expMul (η : ℂ) B U) := by
    intro b h
    have hy := (mem_bondsIn.mp h).1
    have ht := hr.trans_lt (by norm_num : (1 : ℝ) / 512 < 1 / 4)
    rw [expMul, expMul, expMul, expU_movedForm ((fine_le ha (hA _ hy) b.1).trans_lt ht)
      ((fine_le ha (hP _ hy) b.1).trans_lt ht), mul_assoc]
  have hB : ∀ b ∈ bondsIn X, B b.1 b.2 ∈ G.lieC := by
    intro b h
    have hy := (mem_bondsIn.mp h).1
    have ht := hr.trans (by norm_num : (1 : ℝ) / 512 ≤ 1 / 256)
    exact product_mem hG ha ((hA _ hy).trans ht) ((hP _ hy).trans ht)
      (hc b h).1 (hc b h).2
  have h₁ := pow_mul_norm_currentRemainder_le hG hGc hU ha hB hb
    (m := 4 * r) (fun ν hv y hy ↦ by
      have ha' := hA _ (start_mem hb hv hy)
      have hp' := hP _ (start_mem hb hv hy)
      exact (unitNorm_movedForm_le hU ha (ha'.trans hr) (hp'.trans hr)).trans
        (by linarith only [ha', hp'])) hp le_rfl hr'
  have h₂ := pow_mul_norm_currentRemainder_le hG hGc hU ha
    (c := P) (fun b h ↦ (hc b h).2) hb
    (fun ν hv _ hy ↦ hP _ (start_mem hb hv hy)) hp le_rfl (by linarith)
  have h₃ := dStarD_product_error_le hU ha (hr.trans (by norm_num)) (μ := μ) (x := x)
    (fun _ hv _ hy ↦ ⟨hA _ (start_mem hb hv hy), (hP _ (start_mem hb hv hy)).trans hr⟩)
  let L := dStarD (η : ℂ) U
  let R := currentRemainder (η : ℂ) hG U
  have he : current (η : ℂ) hG (expMul (η : ℂ) B U) μ x -
      current (η : ℂ) hG (expMul (η : ℂ) P U) μ x =
      L (B - P - A) μ x + L A μ x + (R B μ x - R P μ x) := by
    rw [← sub_sub_sub_cancel_right _ _ (current (η : ℂ) hG U μ x),
      ← dStarD_add_currentRemainder, ← dStarD_add_currentRemainder, map_sub, map_sub]
    simp only [Pi.sub_apply, L, R, dStarD_apply]
    abel
  rw [current_congr_of_eqOnBondsIn _ hG e hb, he]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) (norm_sub_le _ _))) (pow_nonneg hu 3)).trans ?_
  simp only [mul_add]
  linarith only [hd, h₁, h₂, h₃]

omit [NeZero N] in
private theorem unit_smul (w : ℂ) :
    unitNorm U (w • A) a x = ‖w‖ * unitNorm U A a x := by
  have e : (fun i ↦ gradU (η : ℂ) U (w • A) i x) =
      w • (fun i ↦ gradU (η : ℂ) U A i x) :=
    funext fun i ↦ RetainedSmallField.gradU_smul _ _ _ w i x
  rw [unitNorm, unitNorm, e, show (fun μ ↦ (w • A) μ x) = w • fun μ ↦ A μ x from rfl,
    norm_smul, norm_smul]
  ring

private theorem current_line (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    (hU : IsGField G U) (ha : η ≤ a) (hb : (μ, x) ∈ innerBondsIn X)
    (hr₀ : 0 < r) (hr : r ≤ 1 / 1024) (hr' : 4 * r ≤ 1 / (48 * √N))
    (hp : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)),
      hs ((plaq U ν μ y : Mat) - 1) ≤ 1 / (512 * √N) * (η / a) ^ 2)
    (hK : ∀ y ∈ X, unitNorm U K a y ≤ 1 / 1024)
    (hP : ∀ y ∈ X, unitNorm U P a y ≤ r)
    (hc : ∀ b ∈ bondsIn X, K b.1 b.2 ∈ G.lieC ∧ P b.1 b.2 ∈ G.lieC)
    (hE : ∀ y ∈ X, unitNorm U (K - P) a y ≤ ε)
    (hd : a ^ 3 * ‖dStarD (η : ℂ) U (K - P) μ x‖ ≤ ε)
    {z : ℂ} (hz : 12 * (‖z‖ * ε) ≤ r) :
    a ^ 3 * ‖current (η : ℂ) hG
      (expMul (η : ℂ) (z • movedForm η K (-P)) (expMul (η : ℂ) P U)) μ x -
      current (η : ℂ) hG (expMul (η : ℂ) P U) μ x‖ ≤
      96 * (209 + 2560 * N) * (‖z‖ * ε) := by
  have ha' := (S.spacing_pos 0).trans_le ha
  have hε : 0 ≤ ε := le_trans (by positivity) hd
  let F := movedForm η K (-P)
  let V := expMul (η : ℂ) P U
  let f := fun t : ℂ ↦ current (η : ℂ) hG (expMul (η : ℂ) ((t * z) • F) V) μ x -
    current (η : ℂ) hG V μ x
  have hf : f 0 = 0 := by simp [f]
  have hf' (t : ℂ) : AnalyticAt ℂ f t := by
    refine AnalyticAt.fun_sub ?_ analyticAt_const
    refine analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (analyticAt_current (η : ℂ) hG
      (U := fun w : ℂ ↦ expMul (η : ℂ) ((w * z) • F) V) ?_) μ) x
    intro i y
    exact analyticAt_expMul (A := fun w : ℂ ↦ (w * z) • F) (U := fun _ ↦ V)
      (ν := i) (x := y) ((analyticAt_id.fun_mul analyticAt_const).fun_smul analyticAt_const)
      analyticAt_const
  have hF := dStarD_relative_le hU ha hb hK (fun y hy ↦ (hP y hy).trans hr) hE hd
  have hbound (t : ℂ) (ht : ‖t‖ * (12 * (‖z‖ * ε)) ≤ r) :
      ‖f t‖ ≤ ((209 + 2560 * N) / a ^ 3) * r := by
    have ht' : ‖t * z‖ * (12 * ε) ≤ r := by rw [norm_mul]; linarith only [ht]
    have ht₀ : ‖t * z‖ * ε ≤ r := by linarith only [ht', hr₀]
    rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    apply current_disc (A := (t * z) • F) hG hGc hU ha hb
      (hr.trans (by norm_num)) hr' hp _ hP
    · intro b h
      have hy := (mem_bondsIn.mp h).1
      exact ⟨(G.lieCSubmodule hG).smul_mem _ (product_mem (P := -P) hG ha
        ((hK _ hy).trans (by norm_num)) (unitNorm_neg.trans_le
          ((hP _ hy).trans (hr.trans (by norm_num)))) (hc b h).1
        ((G.lieCSubmodule hG).neg_mem (hc b h).2)), (hc b h).2⟩
    · rw [map_smul, Pi.smul_apply, Pi.smul_apply, norm_smul, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left hF (norm_nonneg _)).trans ?_
      linarith only [ht₀]
    · intro y hy
      rw [unit_smul]
      exact (mul_le_mul_of_nonneg_left ((unitNorm_movedForm_neg_le hU ha
        ((hK y hy).trans (by norm_num)) ((hP y hy).trans (hr.trans (by norm_num)))).trans
        (mul_le_mul_of_nonneg_left (hE y hy) (by norm_num))) (norm_nonneg _)).trans ht'
  have h := DomainSeq.norm_sub_le_on_gauge_line (f := f) (ρ := r) (d := 12 * (‖z‖ * ε))
    (by positivity) (by positivity) hr₀ (hbound 0 (by simp [hr₀.le]))
    (hbound 1 (by simpa using hz)) (fun t ht ↦ ⟨hf' t, hbound t (ht.trans (half_le_self hr₀.le))⟩)
  rw [hf, sub_zero] at h
  simp only [f, one_mul] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a ^ 3)).trans_eq (by field_simp; ring)

/-- **Core `eq:plain-current-interpolation`**, at an interior bond of X. Take
X to be the sites of its star, W the plain frame and u = π⁻¹. The bounds on
K, P and their difference are in the common unit at x. The last derivative
input is needed only at the observed bond. The radius and the estimate are
uniform in the fine spacing, including when `‖z‖ * ε = 0`. -/
theorem plain_current_interpolation (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    (hU : IsGField G U) (ha : η ≤ a) (hb : (μ, x) ∈ innerBondsIn X)
    (hr₀ : 0 < r) (hr : r ≤ 1 / 1024) (hr' : 4 * r ≤ 1 / (48 * √N))
    (hp : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)),
      hs ((plaq U ν μ y : Mat) - 1) ≤ 1 / (512 * √N) * (η / a) ^ 2)
    (hK : ∀ y ∈ X, unitNorm U K a y ≤ 1 / 1024)
    (hP : ∀ y ∈ X, unitNorm U P a y ≤ r)
    (hc : ∀ b ∈ bondsIn X, K b.1 b.2 ∈ G.lieC ∧ P b.1 b.2 ∈ G.lieC)
    (hE : ∀ y ∈ X, unitNorm U (K - P) a y ≤ ε)
    (hd : a ^ 3 * ‖dStarD (η : ℂ) U (K - P) μ x‖ ≤ ε)
    {u : Site S.size → GLN} (hu : ∀ y ∈ X, u y ∈ G.lieCStabilizer)
    (hu' : ∀ M : Mat, ‖Ad (u x) M‖ ≤ 32 * ‖M‖)
    (hW : EqOnBondsIn X W ((expMul (η : ℂ) P U).gauge u))
    {z : ℂ} (hz : 12 * (‖z‖ * ε) ≤ r) :
    a ^ 3 * ‖current (η : ℂ) hG (expMul (η : ℂ) (z • AdF1 u (movedForm η K (-P))) W) μ x -
      current (η : ℂ) hG W μ x‖ ≤ 3072 * (209 + 2560 * N) * (‖z‖ * ε) := by
  let V := expMul (η : ℂ) P U
  let F := movedForm η K (-P)
  obtain ⟨v, hv, he⟩ := exists_forall_mem_lieCStabilizer_eqOn hu
  have hw : EqOnBondsIn X W (V.gauge v) :=
    hW.trans (EqOnBondsIn.gauge (fun _ _ ↦ rfl) fun y hy ↦ (he y hy).symm)
  have h : EqOnBondsIn X (expMul (η : ℂ) (z • AdF1 u F) W)
      ((expMul (η : ℂ) (z • F) V).gauge v) := by
    rw [expMul_eq_moveC _ _ V, ← DomainSeq.moveC_gauge_smul_adF1, ← expMul_eq_moveC]
    intro b h
    rw [expMul, expMul, hw b h, AdF1, he _ (mem_bondsIn.mp h).1, Pi.smul_apply,
      Pi.smul_apply, AdF1, Pi.smul_apply, Pi.smul_apply, Ad_smul]
  rw [current_congr_of_eqOnBondsIn _ hG h hb, current_congr_of_eqOnBondsIn _ hG hw hb,
    current_gauge_of_mem_lieCStabilizer _ hG _ hv, current_gauge_of_mem_lieCStabilizer _ hG _ hv,
    AdF1, AdF1, he _ (mem_bondsIn.mp (innerBondsIn_subset_bondsIn X hb)).1, ← Ad_sub]
  refine (mul_le_mul_of_nonneg_left (hu' _)
    (pow_nonneg ((S.spacing_pos 0).le.trans ha) 3)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left
    (current_line hG hGc hU ha hb hr₀ hr hr' hp hK hP hc hE hd hz)
    (by norm_num : (0 : ℝ) ≤ 32)).trans_eq (by ring)

end CoreLean.WilsonLoop.ChainFar
