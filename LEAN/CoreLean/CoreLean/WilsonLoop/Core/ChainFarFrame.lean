module

public import CoreLean.WilsonLoop.Core.ChainFarConfiguration
public import CoreLean.WilsonLoop.Core.ChainFarProduct
public import CoreLean.WilsonLoop.Core.ChainSourceFrame

/-!
# Comparison in the frame of the plain chain — Core `lem:chain-far`

## Main statements

* `frame` transports the configuration identity by the plain frame.
* `frame_bound` transfers the decay of the link and the Hölder estimate of the
  gradient difference to the relative field in this frame.

## Implementation notes

The identity uses just the bonds of the frame. For the estimates we specify
the agreement needed on the patch, including the bonds of its shortest paths.
The changes of background are made before and after the change of gauge.

## References

Core `eq:chain-far`, `eq:chain-far-bound`, `eq:unit-norms`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ChainFar

open Blocks Transports LatticePaths LatticeKappa RetainedSmallField.SignedPerm

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e R e' R' : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'}
  {U V : Config N S.size} {A B K P : Form1 N S.size} {x z : Site S.size}
  {a m q β : ℝ} {γ : List (Bond S.size)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {k w u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **Core `eq:chain-far`** on all bonds of the frame. In the absence of components
one can apply `configuration` with `Y = Y₁` and then this identity. -/
theorem frame {Y : Finset (Site S.size)} {c cp W₀ W : Config N S.size}
    (hc : EqOnBondsIn Y c ((expMul (S.spacing 0 : ℂ) B cp).gauge w))
    (hk : IsFrame G (S.spacing 0 : ℂ) Y W₀ cp W k) :
    EqOnBondsIn Y c ((expMul (S.spacing 0 : ℂ) (AdF1 k⁻¹ B) W).gauge (w * k)) := by
  have h : AdF1 k (AdF1 k⁻¹ B) = B := by
    funext μ p
    rw [AdF1, AdF1, Pi.inv_apply, ← Ad_mul, mul_inv_cancel, Ad_one]
  apply hc.trans
  rw [← Config.gauge_gauge, expMul_eq_moveC, expMul_eq_moveC,
    ← DomainSeq.moveC_gauge_smul_adF1 W k, h]
  intro b hb
  simp only [Config.gauge, AverageHolo.moveC, hk.eq_gauge b hb]

private theorem unit_gauge (ha : 0 ≤ a) (hu : ∀ M : Mat, ‖Ad (u x) M‖ ≤ 32 * ‖M‖) :
    unitNorm (U.gauge u) (AdF1 u B) a x ≤ 32 * unitNorm U B a x := by
  have hn {ι : Type} [Fintype ι] (f : ι → Mat) : ‖fun i ↦ Ad (u x) (f i)‖ ≤ 32 * ‖f‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
      (hu _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm f i) (by norm_num))
  simp only [unitNorm, gradU_gauge, AdF1, mul_add, mul_left_comm 32 a, mul_left_comm 32 (a ^ 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hn _) ha)
    (mul_le_mul_of_nonneg_left (hn _) (sq_nonneg _))

private theorem increment_gauge (hu : ∀ M : Mat, ‖Ad (u x) M‖ ≤ 32 * ‖M‖)
    (hγ : IsShortest x z γ) :
    gradIncrement (U.gauge u) (AdF1 u B) x z γ ≤ 32 * gradIncrement U B x z γ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) gradIncrement_nonneg)).2 fun i ↦ ?_
  rw [gradU_gauge, gradU_gauge, Ad_hol_gauge_sub hγ.isPathFromTo]
  exact (hu _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun j ↦
    Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U B j z) - gradU (S.spacing 0 : ℂ) U B j x) i)
    (by norm_num))

variable [NeZero N]

private theorem bound_rotation {v : Site S.size → GLN} (hk : AdBound (k x) 16)
    (hv : ‖(v x : Mat) - 1‖ ≤ 1 / 4) (M : Mat) :
    ‖Ad ((k⁻¹ * v) x) M‖ ≤ 32 * ‖M‖ := by
  rw [Pi.mul_apply, Pi.inv_apply, Ad_mul]
  have h := (WalkFamilies.norm_Ad_le' (v x) M).trans (mul_le_mul_of_nonneg_right
    (Units.norm_mul_norm_inv_le_two norm_one.le _ hv) (norm_nonneg M))
  exact (hk _).2.trans ((mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 16)).trans_eq
    (by ring))

private theorem unit_transfer (hU : IsGField G U) (hV : IsGField G V) (ha : S.spacing 0 ≤ a)
    (h : unitNorm (expMul (S.spacing 0 : ℂ) A V) (AdF1 u B) a x =
      unitNorm ((expMul (S.spacing 0 : ℂ) P U).gauge u) (AdF1 u B) a x)
    (hu : ∀ M : Mat, ‖Ad (u x) M‖ ≤ 32 * ‖M‖)
    (hp : unitNorm U P a x ≤ 1 / 256) (hv : unitNorm V A a x ≤ 1 / 32)
    (hb : unitNorm U B a x ≤ 12 * m) :
    unitNorm V (AdF1 u B) a x ≤ 720 * m := by
  have ha' := (S.spacing_pos 0).le.trans ha
  have hv' := unitNorm_le_expMul (c := AdF1 u B) hV ha le_rfl
    fun μ ↦ (mul_norm_le_unitNorm ha' μ).trans hv
  rw [h] at hv'
  have hu' := unit_gauge (B := B) (U := expMul (S.spacing 0 : ℂ) P U) ha' hu
  have hp' := unitNorm_expMul_le (c := B) hU ha le_rfl fun μ ↦
    (mul_norm_le_unitNorm ha' μ).trans (hp.trans (by norm_num))
  linarith only [hv', hu', hp', hb]

private theorem increment_transfer (hU : IsGField G U) (hV : IsGField G V)
    (ha : S.spacing 0 ≤ a) (hγ : IsShortest x z γ) (hd : S.spacing 0 * d1 x z ≤ a)
    (hq : S.spacing 0 * d1 x z / a ≤ q)
    (h : gradIncrement (expMul (S.spacing 0 : ℂ) A V) (AdF1 u B) x z γ =
      gradIncrement ((expMul (S.spacing 0 : ℂ) P U).gauge u) (AdF1 u B) x z γ)
    (hu : ∀ M : Mat, ‖Ad (u x) M‖ ≤ 32 * ‖M‖)
    (hp : ∀ p, d1 x p ≤ d1 x z → unitNorm U P a p ≤ 1 / 256)
    (hv : ∀ p, d1 x p ≤ d1 x z → unitNorm V A a p ≤ 1 / 32)
    (hb : ∀ p, d1 x p ≤ d1 x z → unitNorm U B a p ≤ 12 * m)
    (hf : ∀ p, d1 x p ≤ d1 x z → unitNorm V (AdF1 u B) a p ≤ 720 * m)
    (hi : a ^ 2 * gradIncrement U B x z γ ≤ 131072 * m * q) :
    a ^ 2 * gradIncrement V (AdF1 u B) x z γ ≤ 4200000 * m * q := by
  have hm : 0 ≤ m := by
    have hn := (unitNorm_nonneg ((S.spacing_pos 0).le.trans ha)).trans
      (hb x (by simp [d1_self]))
    linarith only [hn]
  have hv' := sq_mul_abs_gradIncrement_expMul_sub_le hV ha le_rfl hγ hd hv hf
  have hp' := sq_mul_abs_gradIncrement_expMul_sub_le hU ha (by norm_num) hγ hd hp hb
  rw [h] at hv'
  have hg := mul_le_mul_of_nonneg_left
    (increment_gauge (B := B) (U := expMul (S.spacing 0 : ℂ) P U) hu hγ) (sq_nonneg a)
  rw [← abs_of_nonneg (sq_nonneg a), ← abs_mul] at hv' hp'
  have hmq := mul_le_mul_of_nonneg_left hq hm
  have hq' := (div_nonneg (mul_nonneg (S.spacing_pos 0).le (Nat.cast_nonneg _))
    ((S.spacing_pos 0).le.trans ha)).trans hq
  linarith only [(abs_le.1 hv').1, (abs_le.1 hp').2, hg, hi, hmq, mul_nonneg hm hq']

private theorem patch_estimate (hU : IsGField G U) (hV : IsGField G V)
    (hx : x ∈ 𝔖.Y) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (h : EqOnBondsIn (𝔖.D.unitCube x) (expMul (S.spacing 0 : ℂ) A V)
      ((expMul (S.spacing 0 : ℂ) P U).gauge u))
    (hu : ∀ p, d1 x p ≤ S.L ^ 𝔖.D.toDomSeq.sc x → ∀ M : Mat, ‖Ad (u p) M‖ ≤ 32 * ‖M‖)
    (hA : unitNorm V A (𝔖.D.spacingAt x) x ≤ 1 / 160) (hA' : 𝔖.unitHolder β V A x ≤ 1 / 160)
    (hk : unitNorm U K (𝔖.D.spacingAt x) x ≤ 1 / 1280) (hk' : 𝔖.unitHolder β U K x ≤ 1 / 1280)
    (hp : unitNorm U P (𝔖.D.spacingAt x) x ≤ 1 / 1280) (hp' : 𝔖.unitHolder β U P x ≤ 1 / 1280)
    (he : unitNorm U (K - P) (𝔖.D.spacingAt x) x ≤ m) (he' : 𝔖.unitHolder β U (K - P) x ≤ m) :
    unitNorm V (AdF1 u (movedForm (S.spacing 0) K (-P))) (𝔖.D.spacingAt x) x ≤ 3600 * m ∧
      𝔖.unitHolder β V (AdF1 u (movedForm (S.spacing 0) K (-P))) x ≤ 21000000 * m := by
  set a := 𝔖.D.spacingAt x
  have ha : S.spacing 0 ≤ a := S.spacing_monotone (Nat.zero_le _)
  have hm := (unitNorm_nonneg ((S.spacing_pos 0).le.trans ha)).trans he
  let B := movedForm (S.spacing 0) K (-P)
  have hv (p) (ht : d1 x p ≤ S.L ^ 𝔖.D.toDomSeq.sc x) : unitNorm V A a p ≤ 1 / 32 :=
    (𝔖.unitNorm_le_of_unitHolder_le hV hβ hx hA hA' ht).trans (by norm_num)
  have hK (p) (ht : d1 x p ≤ S.L ^ 𝔖.D.toDomSeq.sc x) : unitNorm U K a p ≤ 1 / 256 :=
    (𝔖.unitNorm_le_of_unitHolder_le hU hβ hx hk hk' ht).trans (by norm_num)
  have hP (p) (ht : d1 x p ≤ S.L ^ 𝔖.D.toDomSeq.sc x) : unitNorm U P a p ≤ 1 / 256 :=
    (𝔖.unitNorm_le_of_unitHolder_le hU hβ hx hp hp' ht).trans (by norm_num)
  have hb (p) (ht : d1 x p ≤ S.L ^ 𝔖.D.toDomSeq.sc x) : unitNorm U B a p ≤ 12 * (5 * m) :=
    (unitNorm_movedForm_neg_le hU ha (hK p ht) (hP p ht)).trans
      (mul_le_mul_of_nonneg_left (𝔖.unitNorm_le_of_unitHolder_le hU hβ hx he he' ht) (by norm_num))
  have hf (p) (ht : d1 x p ≤ S.L ^ 𝔖.D.toDomSeq.sc x) :
      unitNorm V (AdF1 u B) a p ≤ 720 * (5 * m) := by
    have hd := (dinf_comm p x).trans_le ((dinf_le_d1 x p).trans ht)
    refine unit_transfer hU hV ha (unitNorm_congr h ?_ ?_) (hu p ht) (hP p ht) (hv p ht) (hb p ht)
    · exact DomainSeq.mem_unitCube_of_dinf_le_succ (by omega)
    · exact fun μ ↦ DomainSeq.mem_unitCube_of_dinf_le_succ ((dinf_triangle _ p x).trans
        (by have := dinf_add_unit p μ; omega))
  refine ⟨(hf x (by simp [d1_self])).trans_eq (by ring),
    (LocalisedSetting.unitHolder_le_iff (by positivity)).2 ?_⟩
  intro z hz γ hne ht hγ
  let d := (d1 x z : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x
  have hd : 0 < d := by
    have h₁ := (dinf_pos.2 hne).trans_le (dinf_le_d1 x z)
    have h₂ := S.L_pos
    unfold d
    positivity
  have hd' : d ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ht) (by positivity)
  have hq : S.spacing 0 * d1 x z / a ≤ d ^ β := by
    rw [show a = _ from (rfl : a = 𝔖.D.spacingAt x), spacing_mul_div_spacingAt]
    exact Real.self_le_rpow_of_le_one hd.le hd' hβ'
  have hl : S.spacing 0 * d1 x z ≤ a := by
    rw [← div_le_one ((S.spacing_pos 0).trans_le ha), spacing_mul_div_spacingAt]
    exact hd'
  have hi {F : Form1 N S.size} {r : ℝ} (hh : 𝔖.unitHolder β U F x ≤ r) :
      a ^ 2 * gradIncrement U F x z γ ≤ r * d ^ β :=
    (LocalisedSetting.gradIncrement_le_unitHolder hz hne ht hγ).trans
      (mul_le_mul_of_nonneg_right hh (by positivity))
  have hj := sq_mul_gradIncrement_relative_le hU ha hγ (by positivity) hq
    (fun p t ↦ hK p (t.trans ht)) (fun p t ↦ hP p (t.trans ht))
    (fun _ t ↦ 𝔖.unitNorm_le_of_unitHolder_le hU hβ hx he he' (t.trans ht))
    (by simpa using hi (hk'.trans (by norm_num : (1 : ℝ) / 1280 ≤ 1)))
    (by simpa using hi (hp'.trans (by norm_num : (1 : ℝ) / 1280 ≤ 1)))
    (hi (he'.trans (by linarith only [hm])))
  refine (increment_transfer hU hV ha hγ hl hq (gradIncrement_congr h (Finset.Subset.refl _)
    hγ ht) (hu x (by simp [d1_self])) (fun p t ↦ hP p (t.trans ht))
    (fun p t ↦ hv p (t.trans ht)) (fun p t ↦ hb p (t.trans ht))
    (fun p t ↦ hf p (t.trans ht)) hj).trans_eq ?_
  unfold d
  ring

/-- **Core `eq:chain-far-bound`**. At any site of the setting, in its own unit,
the link estimate and the Hölder estimate for the difference imply the joint
estimate in the plain frame. The plain frame must agree with the plain move on
the cube used for parallel transport. Here `U` is the link base and `V` is the
gauge field of the frame. The constant is increased for the Hölder part. -/
theorem frame_bound [NeZero R] {s : Source S} {δ M H : ℝ}
    (hU : IsGField G U) (hV : IsGField G V) (hx : x ∈ 𝔖.Y) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (h : EqOnBondsIn (𝔖.D.unitCube x) ((expMul (S.spacing 0 : ℂ) A V).gauge k)
      (𝔖.D.gaugedMove P U))
    (hr : ∀ p, d1 x p ≤ S.L ^ 𝔖.D.toDomSeq.sc x → AdBound (k p) 16)
    (hv : ∀ p, d1 x p ≤ S.L ^ 𝔖.D.toDomSeq.sc x → ‖(𝔖.D.moveGauge P U p : Mat) - 1‖ ≤ 1 / 4)
    (hw : ‖(𝔖.D.moveGauge K U x : Mat) - 1‖ ≤ 1 / 4)
    (hA : unitNorm V A (𝔖.D.spacingAt x) x ≤ 1 / 160) (hA' : 𝔖.unitHolder β V A x ≤ 1 / 160)
    (hk : unitNorm U K (𝔖.D.spacingAt x) x ≤ 1 / 1280) (hk' : 𝔖.unitHolder β U K x ≤ 1 / 1280)
    (hp : unitNorm U P (𝔖.D.spacingAt x) x ≤ 1 / 1280) (hp' : 𝔖.unitHolder β U P x ≤ 1 / 1280)
    (hd : Decays s δ M (𝔖.D.linkError U K P))
    {t : ℝ} (ht : 0 ≤ t) (hz : s.Far x t)
    (he : 𝔖.unitHolder β U (K - P) x ≤ H * Real.exp (-δ * t)) :
    unitNorm V (AdF1 k⁻¹ (𝔖.D.linkDifferenceForm U K P)) (𝔖.D.spacingAt x) x +
      𝔖.unitHolder β V (AdF1 k⁻¹ (𝔖.D.linkDifferenceForm U K P)) x +
      gaugeError (𝔖.D.linkGauge U K P x) ≤ 21004000 * (M + H) * Real.exp (-δ * t) := by
  let u := k⁻¹ * 𝔖.D.moveGauge P U
  have hh : EqOnBondsIn (𝔖.D.unitCube x) (expMul (S.spacing 0 : ℂ) A V)
      ((expMul (S.spacing 0 : ℂ) P U).gauge u) := by
    have hg := h.gauge (u := k⁻¹) (v := k⁻¹) fun _ _ ↦ rfl
    rw [Config.gauge_gauge_inv, DomainSeq.gaugedMove_eq_gauge, ← expMul_eq_moveC,
      Config.gauge_gauge] at hg
    exact hg
  have h₀ := hd x t ht hz
  have h₁ := 𝔖.D.unitNorm_linkDifferenceForm_add_le hU (S.spacing_monotone (Nat.zero_le _))
    (hk.trans (by norm_num)) (hp.trans (by norm_num)) hw (hv x (by simp [d1_self])) h₀
  have hg : gaugeError (𝔖.D.linkGauge U K P x) ≤ 32 * (M * Real.exp (-δ * t)) :=
    (le_add_of_nonneg_left (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le)).trans h₁
  have hn : unitNorm U (K - P) (𝔖.D.spacingAt x) x ≤ M * Real.exp (-δ * t) :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans h₀
  have hM := (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le).trans hn
  have hH := LocalisedSetting.unitHolder_nonneg.trans he
  obtain ⟨h₂, h₃⟩ := patch_estimate hU hV hx hβ hβ' hh
    (fun p ht ↦ bound_rotation (hr p ht) (hv p ht)) hA hA' hk hk' hp hp'
    (hn.trans (le_add_of_nonneg_right hH)) (he.trans (le_add_of_nonneg_left hM))
  have eq : AdF1 k⁻¹ (𝔖.D.linkDifferenceForm U K P) =
      AdF1 u (movedForm (S.spacing 0) K (-P)) := by
    funext μ y
    rw [DomainSeq.linkDifferenceForm, AdF1, AdF1, AdF1, ← Ad_mul]
    rfl
  rw [eq]
  linarith only [h₂, h₃, hg, hM, hH]

end CoreLean.WilsonLoop.ChainFar
