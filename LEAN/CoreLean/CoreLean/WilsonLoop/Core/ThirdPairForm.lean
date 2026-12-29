module

public import CoreLean.WilsonLoop.Core.BasePlaquettes
public import CoreLean.WilsonLoop.Core.ThirdPair
public import CoreLean.WilsonLoop.Core.ZoneField

/-!
# The forms of the third pair next to the hole

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:third-pair`(iii), near one
site.  Next to the hole the configuration `R` is `e^{ia₀T''}` and the gauge field `U_R` is
`e^{ia₀A_R}`.  Here are the bounds of `A_R`, of the field `T°` of the frame, of `T''` between the
two gauges, of `A''`, and of the plaquettes, in the unit `a_h` and at the trivial gauge field, from
the bounds of the fields of which they are made.

## Main definitions

* `ThirdPairData.fieldForm`: `(1/(ia₀)) log R`.
* `ThirdPairData.nearForm`: the field `T''`.

## Main statements

* `IsBoxFrame.of_le_unit`: the gauge of a box in a smaller unit.
* `IsBoxFrame.isUnitBoundAt_frameForm_one`: the bounds of `T°` (`eq:third-frame-field`).
* `ThirdPairData.isUnitBoundAt_gaugeForm`: the bounds of `A_R`.
* `ThirdPairData.norm_transition_sub_one_le`: the size of `ϖ` along a path.
* `ThirdPairData.exists_isUnitBoundAt_fieldForm`: the bounds of `T''` between the two gauges
  (`eq:third-zone-field`).
* `ThirdPairData.form_eq_movedForm`, `ThirdPairData.isUnitBoundAt_form`: `A''` is the form of
  `e^{ia₀T''}e^{-ia₀A_R}`, and its bounds.
* `hs_plaq_sub_one_le_of_eq_expU`: the plaquettes of an exponential.

## References

* Core, `prop:third-pair`(iii), `eq:third-frame-field`, `eq:third-gauge-relation`,
  `eq:third-zone-field`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} {S : Scales} {h n r : ℕ} {β β' t q : ℝ} {x : Site S.size}

/-! ### The gauge of a box in a smaller unit -/

namespace IsBoxFrame

variable {Λ : Finset (Site S.size)} {U : Config N S.size}
  {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A Y B : Form1 N S.size}

/-- **The gauge of a box in the smaller unit `a_h`** (Core, the proof of `prop:third-pair`(iii): "a
number which carries at least one power of the unit is smaller by the factor `a_h/a_n` in the unit
`a_h`, and so is the modulus of the first differences"). -/
theorem of_le_unit (hF : IsBoxFrame S G n β' t Λ U v A) (hhn : h ≤ n) (hβ₀ : 0 ≤ β) (hβ : β ≤ β')
    (ht : 0 ≤ t) : IsBoxFrame S G h β (S.spacing h / S.spacing n * t) Λ U v A := by
  have hn := S.spacing_pos n
  have hh := S.spacing_pos h
  have hhn' := S.spacing_monotone hhn
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hq₀ : 0 ≤ S.spacing h / S.spacing n := by positivity
  have hq₁ : S.spacing h / S.spacing n ≤ 1 := (div_le_one hn).2 hhn'
  refine ⟨hF.gauge_mem, hF.form_mem, hF.gauge_eq, fun b hb ↦ ?_, fun p hp ↦ ?_,
    fun p z γ hp hz hγ hd ↦ ?_⟩
  · have := mul_le_mul_of_nonneg_left (hF.norm_le b hb) hq₀
    rwa [← mul_assoc, div_mul_cancel₀ _ hn.ne'] at this
  · exact (unitNorm_le_div_mul hh.le hn hhn').trans
      (mul_le_mul_of_nonneg_left (hF.unitNorm_le p hp) hq₀)
  · have h₁ := (hF.gradIncrement_le p z γ hp hz hγ (hd.trans
      (Nat.pow_le_pow_right S.L_pos hhn))).trans
        (mul_le_mul_of_nonneg_left (Scales.div_L_pow_rpow_le hhn hβ₀ hβ hd) ht)
    set s := ((d1 p z : ℝ) / S.L ^ h) ^ β
    have hs : 0 ≤ s := by positivity
    have e : S.spacing h ^ 2 * gradIncrement 1 A p z γ =
        (S.spacing h / S.spacing n) ^ 2 * (S.spacing n ^ 2 * gradIncrement 1 A p z γ) := by
      field_simp
    rw [e]
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
    rw [sq, mul_assoc (S.spacing h / S.spacing n) t s]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hq₀ hq₁) (by positivity)

/-- The form of a box, at the trivial gauge field. -/
theorem isUnitBoundAt_form_one (hF : IsBoxFrame S G h β t Λ U v A)
    (hx : ∀ p, d1 x p ≤ S.L ^ h → IsInnerSite Λ p) :
    IsUnitBoundAt S 1 A h (S.L ^ h) β x t t where
  unitNorm_le p hp := hF.unitNorm_le p (hx p hp)
  gradIncrement_le z γ hγ hz := hF.gradIncrement_le x z γ (hx x (by simp [d1_self])) (hx z hz) hγ hz

/-- **The bounds of the field `T°` of the frame** (Core, `eq:third-frame-field`),
`e^{ia₀T°} = e^{ia₀Ad_vY}e^{ia₀Ad_vB}e^{ia₀A}`, at the trivial gauge field, from those of `Y = 𝔶₁`
and `B = 𝐒₀` at `U` and of the gauge of the box. -/
theorem isUnitBoundAt_frameForm_one [NeZero N] (hF : IsBoxFrame S G h β t Λ U v A)
    (hU : IsGField G U) (hv : ∀ x, v x ∈ G.carrier) (hβ₁ : β ≤ 1)
    (hx : ∀ p, d1 x p ≤ S.L ^ h → IsInnerSite Λ p) (hY : IsUnitBoundAt S U Y h (S.L ^ h) β x q q)
    (hB : IsUnitBoundAt S U B h (S.L ^ h) β x q q) (hq : q + t ≤ 1 / 2048) :
    IsUnitBoundAt S 1 (frameForm S v Y B A) h (S.L ^ h) β x (1216 * (q + t)) (1216 * (q + t)) := by
  have hq₀ := hY.nonneg
  have ht₀ : 0 ≤ t := (hF.isUnitBoundAt_form_one hx).nonneg
  have hA := hF.isUnitBoundAt_form hU hv le_rfl hβ₁ hx (by linarith)
  have key := (hF.isUnitBoundAt_frameForm hU hv le_rfl hβ₁ hx hY hB hq).expMul
    (A := -A) (τ := 2 * t) (Config.gauge_mem hU hv) le_rfl hβ₁ (by linarith)
    fun p hp ↦ unitNorm_neg.trans_le (hA.unitNorm_le p hp)
  refine (key.congr_config (U' := 1) hx fun b hb ↦ ?_).mono (by linarith) (by linarith)
  rw [expMul, hF.gauge_eq b hb, Pi.neg_apply, Pi.neg_apply, smul_neg, RetainedSmallField.expU_neg,
    inv_mul_cancel, Pi.one_apply, Pi.one_apply]

end IsBoxFrame

/-! ### The plaquettes of an exponential -/

/-- The trivial configuration is a gauge field, of the trivial group. -/
private theorem exists_isGField_one (N : ℕ) (S : Scales) :
    ∃ G : GaugeGroup N, IsGField G (1 : Config N S.size) :=
  ⟨⟨⊥, fun U hU ↦ by rw [Subgroup.mem_bot.1 hU]; exact one_mem _⟩, fun _ _ ↦ one_mem _⟩

/-- **The plaquettes of a configuration `e^{ia₀T}`** (Core, `prop:third-pair`(iii)): a plaquette is
within `10ρ (a₀/a_h)²` of the identity if `N(T; x) ≤ ρ` at its first corner, in the unit `a_h`. -/
theorem hs_plaq_sub_one_le_of_eq_expU [NeZero N] {W : Config N S.size} {T : Form1 N S.size}
    {ρ : ℝ} (hρ : ρ ≤ 1 / 512) {μ ν : Fin 4} (hT : unitNorm 1 T (S.spacing h) x ≤ ρ)
    (hW : ∀ b ∈ bondsIn (plaqCorners x μ ν),
      W b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • T b.1 b.2)) :
    hs (((plaq W μ ν x : GLN) : Mat) - 1) ≤ 10 * ρ * (S.spacing 0 / S.spacing h) ^ 2 := by
  obtain ⟨G, hG⟩ := exists_isGField_one N S
  have h₁ := hs_plaq_expMul_sub_one_le hG (A := T) (α := 0) (S.spacing_monotone h.zero_le) le_rfl
    (by simp) hρ (μ := μ) (ν := ν) (by simp [plaq_eq, hs, hs2, ntr]) hT
  rw [zero_add] at h₁
  rwa [plaq_congr_of_bondsIn (X := plaqCorners x μ ν) (fun b hb ↦ ?_) Subset.rfl]
  rw [hW b hb, expMul, Pi.one_apply, Pi.one_apply, mul_one]

namespace ThirdPairData

variable (D : ThirdPairData N S)

/-- **The field `(1/(ia₀)) log R`** (Core, `prop:third-pair`(iii)), which is `T''` on the bonds next
to the hole. -/
def fieldForm : Form1 N S.size := fun μ x ↦
  (S.spacing 0 : ℂ)⁻¹ • (-Complex.I) • LogM (D.config μ x : Mat)

/-- **The field `T''`** (Core, `prop:third-pair`(iii)), for the field `T₁` of
`prop:third-configuration`(iv): it is `T₁` on the bonds each of whose ends lies in `𝒲₂` or within
`ρ` of it, `ρ = 5M_c a_h` in the Core, and `(1/(ia₀)) log R` on the others. -/
def nearForm (T₁ : Form1 N S.size) (ρ : ℕ) : Form1 N S.size := fun μ x ↦
  if x ∈ siteNbhd D.hole ρ ∧ x + unit _ μ ∈ siteNbhd D.hole ρ then T₁ μ x else D.fieldForm μ x

variable {D} {T T₀ T₁ : Form1 N S.size} {e : ℝ}

/-- `R = e^{ia₀T''}` where `R` is near `1`. -/
theorem config_eq_expU_fieldForm {μ : Fin 4} (hR : ‖(D.config μ x : Mat) - 1‖ < 1) :
    D.config μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • D.fieldForm μ x) := by
  refine Units.ext ?_
  rw [expU_val, fieldForm, mul_smul, smul_inv_smul₀
    (Complex.ofReal_ne_zero.2 (S.spacing_pos 0).ne'), smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
      one_smul, exp_LogM hR]

/-- The field `T''` is determined by `R = e^{ia₀T}` for a small field `T`. -/
theorem fieldForm_eq_of_config_eq {μ : Fin 4} {B : Mat} (hB : S.spacing 0 * ‖B‖ < Real.log 2)
    (hR : D.config μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • B)) : D.fieldForm μ x = B := by
  have h₀ := S.spacing_pos 0
  rw [fieldForm, hR, mul_smul, neg_I_smul_LogM_expU,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.2 h₀.ne')]
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]

/-- **The bounds of `A_R = (1 - θ_∂)A + θ_∂ℋ'''`** (Core, the proof of `prop:third-pair`(iii)). -/
theorem isUnitBoundAt_gaugeForm (hθ : IsUnitCutoff S h 1 D.cutoff) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hA : IsUnitBoundAt S 1 D.boxForm h (S.L ^ h) β x e e)
    (hB : IsUnitBoundAt S 1 D.surfaceForm h (S.L ^ h) β x e e) :
    IsUnitBoundAt S 1 D.gaugeForm h (S.L ^ h) β x (8 * e) (8 * e) := by
  obtain ⟨G, hG⟩ := exists_isGField_one N S
  have he := hA.nonneg
  have hs : S.spacing h / S.spacing h = 1 := div_self (S.spacing_pos h).ne'
  have h₁ := hA.scaleForm hG hθ.one_sub le_rfl le_rfl hβ₀ le_rfl hβ₁ he
  have h₂ := hB.scaleForm hG hθ le_rfl le_rfl hβ₀ le_rfl hβ₁ he
  rw [hs] at h₁ h₂
  exact (h₁.add h₂).mono (by linarith) (by linarith)

/-! ### The transformation between the two gauges -/

/-- `‖e^{-A}We^{B} - 1‖ + 1 ≤ e^{2δ}(‖W - 1‖ + 1)`, for `‖A‖, ‖B‖ ≤ δ`. -/
private theorem norm_exp_mul_mul_exp_sub_one_le {A B W : Mat} {δ : ℝ} (hA : ‖A‖ ≤ δ)
    (hB : ‖B‖ ≤ δ) : ‖NormedSpace.exp A * W * NormedSpace.exp B - 1‖ + 1 ≤
      Real.exp (2 * δ) * (‖W - 1‖ + 1) := by
  have a₁ := (RegularAverages.norm_exp_le' A).trans (Real.exp_le_exp.2 hA)
  have b₁ := (RegularAverages.norm_exp_le' B).trans (Real.exp_le_exp.2 hB)
  have a₂ : ‖NormedSpace.exp A - 1‖ ≤ Real.exp δ - 1 :=
    (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ A).trans
      (sub_le_sub_right (Real.exp_le_exp.2 hA) 1)
  have b₂ : ‖NormedSpace.exp B - 1‖ ≤ Real.exp δ - 1 :=
    (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ B).trans
      (sub_le_sub_right (Real.exp_le_exp.2 hB) 1)
  have hE := Real.exp_pos δ
  have e₂ : Real.exp (2 * δ) = Real.exp δ * Real.exp δ := by rw [← Real.exp_add, two_mul]
  have key : NormedSpace.exp A * W * NormedSpace.exp B - 1 =
      NormedSpace.exp A * (W - 1) * NormedSpace.exp B +
        ((NormedSpace.exp A - 1) * NormedSpace.exp B + (NormedSpace.exp B - 1)) := by
    noncomm_ring
  have h₁ : ‖NormedSpace.exp A * (W - 1) * NormedSpace.exp B‖ ≤
      Real.exp δ * ‖W - 1‖ * Real.exp δ :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right a₁ (norm_nonneg _))) b₁ (norm_nonneg _) (by positivity))
  have h₂ : ‖(NormedSpace.exp A - 1) * NormedSpace.exp B‖ ≤ (Real.exp δ - 1) * Real.exp δ :=
    (norm_mul_le _ _).trans (mul_le_mul a₂ b₁ (norm_nonneg _) ((norm_nonneg _).trans a₂))
  have h₃ := (norm_add_le (NormedSpace.exp A * (W - 1) * NormedSpace.exp B)
    ((NormedSpace.exp A - 1) * NormedSpace.exp B + (NormedSpace.exp B - 1))).trans
      (add_le_add_right (norm_add_le _ _) _)
  rw [key, e₂]
  linarith

/-- **`ϖ` along a path** (Core, the proof of `prop:third-pair`(iii), "The transformation between the
two gauges"): `ϖ(b_+) = e^{-ia₀T°(b)}ϖ(b_-)e^{ia₀T₁(b)}` at the bonds which leave the sites on
the shortest paths from `y` to `x` (`eq:third-gauge-relation`), with `a₀‖T°‖, a₀‖T₁‖ ≤ δ` there,
gives `‖ϖ(x) - 1‖ + 1 ≤ e^{2δ|x - y|₁}(‖ϖ(y) - 1‖ + 1)`. -/
theorem norm_transition_sub_one_le {y : Site S.size} {δ : ℝ}
    (hrel : ∀ p, d1 y p + d1 p x = d1 y x → ∀ μ,
      expU ((Complex.I * (S.spacing 0 : ℂ)) • T₀ μ p) * D.transition (p + unit _ μ) =
        D.transition p * expU ((Complex.I * (S.spacing 0 : ℂ)) • T₁ μ p))
    (hT₀ : ∀ p, d1 y p + d1 p x = d1 y x → ∀ μ, S.spacing 0 * ‖T₀ μ p‖ ≤ δ)
    (hT₁ : ∀ p, d1 y p + d1 p x = d1 y x → ∀ μ, S.spacing 0 * ‖T₁ μ p‖ ≤ δ) :
    ‖(D.transition x : Mat) - 1‖ + 1 ≤
      Real.exp (d1 y x * (2 * δ)) * (‖(D.transition y : Mat) - 1‖ + 1) := by
  set f : Site S.size → ℝ := fun p ↦ ‖(D.transition p : Mat) - 1‖ + 1 with hf
  have hf₀ (p) : 0 < f p := by positivity
  have nrm (E : Mat) : ‖(Complex.I * (S.spacing 0 : ℂ)) • E‖ = S.spacing 0 * ‖E‖ := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (S.spacing_pos 0).le]
  have hstep (p) (hp : d1 y p + d1 p x = d1 y x) (μ : Fin 4) :
      ‖Real.log (f (p + unit _ μ)) - Real.log (f p)‖ ≤ 2 * δ := by
    have r₁ : D.transition (p + unit _ μ) = expU (-((Complex.I * (S.spacing 0 : ℂ)) • T₀ μ p)) *
        D.transition p * expU ((Complex.I * (S.spacing 0 : ℂ)) • T₁ μ p) := by
      rw [mul_assoc, ← hrel p hp μ, RetainedSmallField.expU_neg, inv_mul_cancel_left]
    have r₂ : D.transition p = expU ((Complex.I * (S.spacing 0 : ℂ)) • T₀ μ p) *
        D.transition (p + unit _ μ) * expU (-((Complex.I * (S.spacing 0 : ℂ)) • T₁ μ p)) := by
      rw [hrel p hp μ, RetainedSmallField.expU_neg, mul_inv_cancel_right]
    have h₁ : f (p + unit _ μ) ≤ Real.exp (2 * δ) * f p := by
      have := norm_exp_mul_mul_exp_sub_one_le (W := (D.transition p : Mat))
        ((norm_neg _).trans_le ((nrm _).trans_le (hT₀ p hp μ))) ((nrm _).trans_le (hT₁ p hp μ))
      rwa [← expU_val, ← expU_val, ← Units.val_mul, ← Units.val_mul, ← r₁] at this
    have h₂ : f p ≤ Real.exp (2 * δ) * f (p + unit _ μ) := by
      have := norm_exp_mul_mul_exp_sub_one_le (W := (D.transition (p + unit _ μ) : Mat))
        ((nrm _).trans_le (hT₀ p hp μ)) ((norm_neg _).trans_le ((nrm _).trans_le (hT₁ p hp μ)))
      rwa [← expU_val, ← expU_val, ← Units.val_mul, ← Units.val_mul, ← r₂] at this
    have k₁ := Real.log_le_log (hf₀ _) h₁
    have k₂ := Real.log_le_log (hf₀ _) h₂
    rw [Real.log_mul (Real.exp_pos _).ne' (hf₀ _).ne', Real.log_exp] at k₁ k₂
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have key := (le_abs_self _).trans (norm_sub_le_of_forall_between
    (f := fun p ↦ Real.log (f p)) hstep)
  change f x ≤ Real.exp (d1 y x * (2 * δ)) * f y
  rw [← Real.exp_log (hf₀ y), ← Real.exp_add, ← Real.log_le_iff_le_exp (hf₀ x)]
  linarith

/-! ### The field between the two gauges -/

variable (N) in
/-- **The bounds of `T''` between the two gauges** (Core, `eq:third-zone-field`, the proof of
`prop:third-pair`(iii)), near a site `x` whose neighbours within `a_h` lie outside the hole, if
`c₁^{ṽk₁⁻¹} = e^{ia₀T°}` (`eq:third-frame-field`) and `c₁ = (e^{ia₀T₁})^{κ₁}` there, if the two
fields are bounded with their first differences and the modulus of these by `e`, and if `ϖ` is
within `e` of the identity. -/
theorem exists_isUnitBoundAt_fieldForm : ∃ K > 0, ∃ ρ > 0, ∀ {S : Scales} {h r₀ r₁ : ℕ} {β e : ℝ}
    {x : Site S.size} {D : ThirdPairData N S} {T₀ T₁ : Form1 N S.size}, β ≤ 1 → e ≤ ρ →
    IsSmoothCutoff S h r₀ r₁ D.hole D.smooth → (∀ p, d1 x p ≤ S.L ^ h + 2 → p ∉ D.hole) →
    IsUnitBoundAt S 1 T₀ h (S.L ^ h) β x e e → IsUnitBoundAt S 1 T₁ h (S.L ^ h) β x e e →
    (∀ p, d1 x p ≤ S.L ^ h + 2 → ‖(D.transition p : Mat) - 1‖ ≤ e) →
    (∀ p, d1 x p ≤ S.L ^ h + 1 → ∀ μ, D.third μ p =
      (expMul (S.spacing 0 : ℂ) T₁ 1).gauge D.nearGauge μ p) →
    (∀ p, d1 x p ≤ S.L ^ h + 1 → ∀ μ,
      D.third.gauge (fun z ↦ D.boxGauge z * (D.frameGauge z)⁻¹) μ p =
        expU ((Complex.I * (S.spacing 0 : ℂ)) • T₀ μ p)) →
    (∀ p, d1 x p ≤ S.L ^ h → ∀ μ, ‖(D.config μ p : Mat) - 1‖ < 1) ∧
      IsUnitBoundAt S 1 D.fieldForm h (S.L ^ h) β x (K * e) (K * e) := by
  obtain ⟨K, hK, ρ, hρ, key⟩ := exists_isUnitFunctionAt_zoneField N
  refine ⟨4 * K, by positivity, min (ρ / 2) (1 / 2), by positivity,
    fun {S h r₀ r₁ β e x D T₀ T₁} hβ₁ he hχ hout hT₀ hT₁ hϖ hc₁ hc₀ ↦ ?_⟩
  have he₀ := hT₀.nonneg
  have he₁ : e ≤ ρ / 2 := he.trans (min_le_left _ _)
  have he₂ : e ≤ 1 / 2 := he.trans (min_le_right _ _)
  have hL₀ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hs : (0 : ℝ) < (S.L : ℝ) ^ h := by positivity
  have hh := S.spacing_pos h
  have h₀ := S.spacing_pos 0
  set q : ℝ := ((S.L : ℝ) ^ h)⁻¹ with hq
  have hqa : q * S.spacing h = S.spacing 0 := by
    have := S.spacing_zero_mul_div_spacing 1 h
    rw [mul_one, one_div] at this
    rw [hq, ← this, div_mul_cancel₀ _ hh.ne']
  have hexp (T : Form1 N S.size) (μ p) : (Complex.I * (S.spacing 0 : ℂ)) • T μ p =
      Complex.I • (q : ℂ) • (S.spacing h : ℂ) • T μ p := by
    rw [mul_smul, smul_smul (q : ℂ), ← Complex.ofReal_mul, hqa]
  have hlam (p) (hp : d1 x p ≤ S.L ^ h + 2) : ‖D.logTransition p‖ ≤ 2 * e := by
    rw [logTransition, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (RegularAverages.norm_LogM_le ((hϖ p hp).trans he₂)).trans
      (mul_le_mul_of_nonneg_left (hϖ p hp) zero_le_two)
  have hexpϖ (p) (hp : d1 x p ≤ S.L ^ h + 2) :
      expU (Complex.I • D.logTransition p) = D.transition p :=
    expU_logTransition ((hϖ p hp).trans_lt (by linarith))
  have step (p : Site S.size) (ν : Fin 4) : d1 x (p + unit _ ν) ≤ d1 x p + 1 :=
    (d1_triangle x p _).trans (Nat.add_le_add_left (d1_plus ⟨p, ν, true⟩) _)
  -- the relation of the two fields
  have hrel (p) (hp : d1 x p ≤ S.L ^ h + 1) (μ : Fin 4) :
      expU ((Complex.I * (S.spacing 0 : ℂ)) • T₀ μ p) * D.transition (p + unit _ μ) =
        D.transition p * expU ((Complex.I * (S.spacing 0 : ℂ)) • T₁ μ p) := by
    rw [← hc₀ p hp μ, Config.gauge, hc₁ p hp μ, Config.gauge, expMul, Pi.one_apply, Pi.one_apply,
      transition, transition]
    group
  have hχr : ((S.L ^ h : ℕ) : ℝ) = (S.L : ℝ) ^ h := by push_cast; rfl
  have main := key (q := q) (β := β) (m := 2 * e) (r := S.L ^ h) (x := x)
    (X := fun μ p ↦ (S.spacing h : ℂ) • T₀ μ p) (X₁ := fun μ p ↦ (S.spacing h : ℂ) • T₁ μ p)
    (lam := D.logTransition) (χ := D.smooth) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hL₀)) (by rw [hχr, hq, inv_mul_cancel₀ hs.ne']) hβ₁
    (by linarith)
    (fun μ ↦ by rw [two_mul]; exact hT₀.isUnitFunctionAt he₀ μ)
    (fun μ ↦ by rw [two_mul]; exact hT₁.isUnitFunctionAt he₀ μ) hlam
    (fun p hp μ ↦ by
      have := congrArg (Units.val (α := Mat)) (hrel p hp μ)
      rw [← hexpϖ p (by omega), ← hexpϖ _ (by have := step p μ; omega), hexp, hexp] at this
      simpa only [Units.val_mul, expU_val] using this)
    (hχ.isUnitFunctionAt le_rfl hβ₁) (hχ.isUnitFunctionAt_add_unit le_rfl hβ₁)
    (hχ.isUnitFunctionAt_diff le_rfl hβ₁)
  -- `R` is the transform of `e^{ia₀T°}` by `e^{-iχλ}`
  have hR (p) (hp : d1 x p ≤ S.L ^ h + 1) (μ : Fin 4) : (D.config μ p : Mat) =
      NormedSpace.exp (-(Complex.I • (D.smooth p : ℂ) • D.logTransition p)) *
        NormedSpace.exp (Complex.I • (q : ℂ) • (S.spacing h : ℂ) • T₀ μ p) *
          NormedSpace.exp (Complex.I • (D.smooth (p + unit _ μ) : ℂ) •
            D.logTransition (p + unit _ μ)) := by
    have e₁ : D.config μ p = expU (Complex.I • D.twist p) *
        expU ((Complex.I * (S.spacing 0 : ℂ)) • T₀ μ p) *
          (expU (Complex.I • D.twist (p + unit _ μ)))⁻¹ := by
      rw [← hc₀ p hp μ, config, Config.gauge, Config.gauge,
        gauge_of_notMem (hout p (by omega)) fun _ ↦ (hϖ p (by omega)).trans_lt (by linarith),
        gauge_of_notMem (hout _ (by have := step p μ; omega)) fun _ ↦
          (hϖ _ (by have := step p μ; omega)).trans_lt (by linarith)]
      group
    rw [e₁, hexp, ← RetainedSmallField.expU_neg, twist, twist, smul_neg, smul_neg, neg_neg]
    simp only [Units.val_mul, expU_val]
  have he₄ : K * (2 * e) ≤ 4 * K * e := by nlinarith [mul_nonneg hK.le he₀]
  refine ⟨fun p hp μ ↦ by rw [hR p (by omega) μ]; exact (main μ).1 p hp, ?_⟩
  have hform (μ : Fin 4) : IsUnitFunctionAt q β (S.L ^ h) x
      (fun p ↦ (S.spacing h : ℂ) • D.fieldForm μ p) (K * (2 * e)) := by
    have hval (p) (hp : d1 x p ≤ S.L ^ h + 1) : (S.spacing h : ℂ) • D.fieldForm μ p =
        (q : ℂ)⁻¹ • (-Complex.I) • LogM (D.config μ p : Mat) := by
      rw [fieldForm, smul_smul, ← hqa, Complex.ofReal_mul, mul_inv, mul_left_comm,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hh.ne'), mul_one]
    refine (main μ).2.congr fun p hp ↦ ⟨?_, fun ν ↦ ?_⟩
    · rw [hval p (by omega), hR p (by omega) μ]
    · have := step p ν
      rw [hval _ (by omega), hR _ (by omega) μ]
  exact (isUnitBoundAt_one_of_isUnitFunctionAt hform).mono (by linarith) he₄

/-! ### The form `A''` -/

/-- **`A''` is the form of `e^{ia₀T''}e^{-ia₀A_R}`** (Core, `prop:third-pair`(iii)), at a bond where
`R = e^{ia₀T}` and `U_R = e^{ia₀A_R}` with small fields. -/
theorem form_eq_movedForm {μ : Fin 4} (hT : S.spacing 0 * ‖T μ x‖ ≤ 1 / 256)
    (hA : S.spacing 0 * ‖D.gaugeForm μ x‖ ≤ 1 / 256)
    (hR : D.config μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • T μ x))
    (hU : D.gaugeField μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • D.gaugeForm μ x)) :
    D.form μ x = movedForm (S.spacing 0) T (-D.gaugeForm) μ x := by
  have hA' : S.spacing 0 * ‖(-D.gaugeForm) μ x‖ ≤ 1 / 256 := by
    rwa [Pi.neg_apply, Pi.neg_apply, norm_neg]
  refine form_eq_of_config_eq ((mul_norm_movedForm_le le_rfl hT hA' le_rfl le_rfl).trans_lt
    (by linarith [Real.log_two_gt_d9])) ?_
  rw [expU_movedForm (by linarith) (by linarith), hR, hU, Pi.neg_apply, Pi.neg_apply, smul_neg,
    RetainedSmallField.expU_neg, inv_mul_cancel_right]

/-- **The bounds of `A''`** (Core, `prop:third-pair`(iii)), near a site `x` such that the relations
of `form_eq_movedForm` hold at the bonds which leave the sites within `a_h + 1` of `x`. -/
theorem isUnitBoundAt_form (hβ₁ : β ≤ 1) (hT : IsUnitBoundAt S 1 T h (S.L ^ h) β x e e)
    (hA : IsUnitBoundAt S 1 D.gaugeForm h (S.L ^ h) β x e e) (he : e ≤ 1 / 1024)
    (hR : ∀ p, d1 x p ≤ S.L ^ h + 1 → ∀ μ,
      D.config μ p = expU ((Complex.I * (S.spacing 0 : ℂ)) • T μ p))
    (hU : ∀ p, d1 x p ≤ S.L ^ h + 1 → ∀ μ,
      D.gaugeField μ p = expU ((Complex.I * (S.spacing 0 : ℂ)) • D.gaugeForm μ p)) :
    IsUnitBoundAt S 1 D.form h (S.L ^ h) β x (70 * e) (70 * e) := by
  obtain ⟨G, hG⟩ := exists_isGField_one N S
  have he₀ := hT.nonneg
  have ha := S.spacing_monotone h.zero_le
  have small {c : Form1 N S.size} (hc : IsUnitBoundAt S 1 c h (S.L ^ h) β x e e) {p : Site S.size}
      (hp : d1 x p ≤ S.L ^ h) (μ : Fin 4) : S.spacing 0 * ‖c μ p‖ ≤ 1 / 256 ∧
        ∀ ν, S.spacing 0 * ‖c μ (p + unit _ ν)‖ ≤ 1 / 256 := by
    obtain ⟨h₁, h₂⟩ := hc.mul_norm_le hG hp μ
    exact ⟨((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans h₁).trans (by linarith),
      fun ν ↦ ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (h₂ ν)).trans (by linarith)⟩
  refine ((hT.movedForm hG le_rfl hβ₁ hA.neg (by linarith)).congr_form fun p hp μ ↦
    ⟨?_, fun ν ↦ ?_⟩).mono (by linarith) (by linarith)
  · exact (form_eq_movedForm (small hT hp μ).1 (small hA hp μ).1 (hR p (by omega) μ)
      (hU p (by omega) μ)).symm
  · have hν : d1 x (p + unit _ ν) ≤ S.L ^ h + 1 :=
      (d1_triangle x p _).trans (add_le_add hp (d1_plus ⟨p, ν, true⟩))
    exact (form_eq_movedForm ((small hT hp μ).2 ν) ((small hA hp μ).2 ν) (hR _ hν μ)
      (hU _ hν μ)).symm

end ThirdPairData

end CoreLean.WilsonLoop

end
