module

public import CoreLean.WilsonLoop.Core.ChainEntries
public import CoreLean.WilsonLoop.Core.SecondPairFrame
public import CoreLean.WilsonLoop.Core.SmoothSiteCutoff

/-!
# The third configuration as one pair

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:third-pair`.  Outside the hole `𝒲₂` of the
treated components the third configuration `c₁` of the chain has the frame `c₁ = W₁^{k₁}` over the
base of the argument; next to `𝒲₂` and inside it, it is compared with the configuration `U_{h,1/2}`
of the fields of the term.  The two have no common gauge.  The configuration `R = c₁^t` joins them:
`t = ṽk₁⁻¹` far from `𝒲₂`, `t = (w'w''w̃)⁻¹` on `𝒲₂`, and between them `t = e^{-iχ_♯λ}ṽk₁⁻¹` with
the logarithm `λ` of `ϖ = ṽk₁⁻¹κ₁`, so that `t = κ₁⁻¹` next to `𝒲₂` on both sides.

The definitions read their data from the structure `ThirdPairData`, whose fields are functions on
the whole torus, for all the treated components at once.  A statement asks the properties of the
data on the bonds of the sets where the Core has them.

## Main definitions

* `ThirdPairData`: the data, with
  `ThirdPairData.nearGauge`: `κ₁ = w'w''w'''`;
  `ThirdPairData.transition`, `ThirdPairData.logTransition`: `ϖ` and `λ` (`eq:third-pair-gauge`);
  `ThirdPairData.gauge`, `ThirdPairData.config`: `t` and `R = c₁^t` (`eq:third-pair`);
  `ThirdPairData.gaugeForm`, `ThirdPairData.gaugeField`: `A_R` and `U_R`;
  `ThirdPairData.form`: `A''`;
  `ThirdPairData.pair`: `(R, 𝕁_R)` with `𝕁_R = J(R)` (`eq:third-pair-entry`).

## Main statements

* `ThirdPairData.config_gauge_inv`, `ThirdPairData.current_config`: `c₁ = R^{t⁻¹}` and
  `𝕁_R = Ad_t 𝕁₁` (`def:chain-entries`, the last statement).
* `ThirdPairData.gauge_eq_nearGauge_inv`: `t = κ₁⁻¹` next to `𝒲₂`.
* `ThirdPairData.eqOnBondsIn_config_frame`, `ThirdPairData.current_config_eq`,
  `ThirdPairData.gaugeField_eq_gauge`, `ThirdPairData.form_eq_AdF1`: `prop:third-pair`(i).
* `ThirdPairData.config_eq_expU`, `ThirdPairData.gaugeField_eq_expU`: `prop:third-pair`(ii).
* `ThirdPairData.expU_form_mul_gaugeField`: `R = e^{ia₀A''}U_R` where the two are close.

## Implementation notes

* **`κ₁`** is an object of `prop:third-configuration`(iv); in the proof of that proposition it is
  `w'w''w'''`, and this is its definition here.  So `t = κ₁⁻¹` on `𝒲₂ ∖ 𝒲₁` holds by definition.
* **`w̃`** is `w'''` on `Y_a ∩ 𝒲₂`, the part of `𝒲₂` outside `𝒲₁`, and `1` on `𝒲₁`.
* **The logarithm `λ`** is the power series `LogM`, which is the logarithm where `‖ϖ - 1‖ < 1`.  The
  Core defines `ϖ` and `λ` at the sites within `6M_c a_h` of `𝒲₂` only; elsewhere `χ_♯ = 0` and
  the factor `e^{-iχ_♯λ}` is `1` whatever `λ` is.  Where `χ_♯ = 1` the transformation `t` is defined
  to be `κ₁⁻¹`: the Core proves that `ϖ` is near `1` at the distances between `5M_c a_h` and
  `6M_c a_h` from `𝒲₂`, not next to the surface, and says that `t = κ₁⁻¹` within `5M_c a_h`.
* **The bonds of (ii) for `U_R`.**  The Core states `U_R = e^{ia₀ℋ'''}` on the bonds with an end
  within `6M_c a_h` of `∂𝒲₂`.  The cut-off at a bond is `θ_∂(b_-)`, and `θ_∂ = 1` is known within
  `6M_c a_h` only.  So the statement here asks this distance of the first end of a bond.

## References

* Core, `prop:third-pair`, `eq:third-pair-gauge`, `eq:third-pair`, `eq:third-pair-entry`,
  `def:chain-entries`, `prop:third-configuration`(iv), `prop:third-inside`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- An inner bond of `Y` with both ends farther than `ρ + 1` from `W` is an inner bond of the set of
the sites of `Y` farther than `ρ` from `W`. -/
theorem mem_innerBondsIn_sdiff_siteNbhd {m : ℕ} [NeZero m] {Y W : Finset (Site m)} {ρ : ℕ}
    {b : Fin 4 × Site m} (hb : b ∈ innerBondsIn Y) (h₁ : b.2 ∉ siteNbhd W (ρ + 1))
    (h₂ : b.2 + unit _ b.1 ∉ siteNbhd W (ρ + 1)) : b ∈ innerBondsIn (Y \ siteNbhd W ρ) := by
  have far {x z : Site m} (hx : x ∉ siteNbhd W (ρ + 1)) (hz : dinf x z ≤ 1) :
      z ∉ siteNbhd W ρ := fun h ↦ hx <| by
    obtain ⟨y, hy, hzy⟩ := mem_siteNbhd.1 h
    exact mem_siteNbhd.2 ⟨y, hy, (dinf_triangle x z y).trans (by omega)⟩
  have add (x : Site m) (ν : Fin 4) : dinf x (x + unit _ ν) ≤ 1 := dinf_self_add_unit _ _
  have sub (x : Site m) (ν : Fin 4) : dinf x (x - unit _ ν) ≤ 1 := by
    have e := dinf_add_unit (x - unit _ ν) ν
    rwa [sub_add_cancel] at e
  refine mem_innerBondsIn.2 fun ν hν ↦ ?_
  obtain ⟨p, q⟩ := mem_innerBondsIn.1 hb ν hν
  obtain ⟨p₁, p₂, p₃, p₄⟩ := plaqCorners_subset_iff.1 p
  obtain ⟨q₁, q₂, q₃, q₄⟩ := plaqCorners_subset_iff.1 q
  have f₁ := far h₁ (z := b.2) (by simp)
  have f₂ := far h₂ (z := b.2 + unit _ b.1) (by simp)
  rw [sub_add_cancel] at q₂ q₄
  refine ⟨plaqCorners_subset_iff.2 ⟨mem_sdiff.2 ⟨p₁, f₁⟩, mem_sdiff.2 ⟨p₂, far h₁ (add _ _)⟩,
    mem_sdiff.2 ⟨p₃, f₂⟩, mem_sdiff.2 ⟨p₄, ?_⟩⟩, plaqCorners_subset_iff.2
      ⟨mem_sdiff.2 ⟨q₁, far h₁ (sub _ _)⟩, ?_, mem_sdiff.2 ⟨q₃, ?_⟩, ?_⟩⟩
  · rw [add_right_comm]
    exact far h₂ (add _ _)
  · rw [sub_add_cancel]
    exact mem_sdiff.2 ⟨q₂, f₁⟩
  · rw [sub_add_eq_add_sub]
    exact far h₂ (sub _ _)
  · rw [sub_add_cancel]
    exact mem_sdiff.2 ⟨q₄, f₂⟩

/-! ### The data and the definitions -/

/-- **The data of the third configuration as one pair** (Core, `prop:third-pair`), as functions on
the whole torus: the objects of `prop:second-configuration`(iv), `prop:third-inside` and
`prop:third-configuration`(iv) for all the treated components at once. -/
structure ThirdPairData (N : ℕ) (S : Scales) where
  /-- The set `𝒲₂`. -/
  hole : Finset (Site S.size)
  /-- The set `𝒲₁`, where `w̃ = 1`. -/
  core : Finset (Site S.size)
  /-- The distance from `𝒲₂` up to which `U_R` is formed with the forms `A` and `ℋ'''`, in the Core
  `8M_c a_h`. -/
  radius : ℕ
  /-- The third configuration `c₁`. -/
  third : Config N S.size
  /-- The gauge field `U` of the base. -/
  base : Config N S.size
  /-- The configuration `U_{h,1/2}` of the fields of the term. -/
  half : Config N S.size
  /-- The transformation `k₁` of the frame of `c₁`. -/
  frameGauge : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  /-- The transformation `ṽ`: `v` in the boxes and `1` elsewhere. -/
  boxGauge : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  /-- The form `A` of the boxes, `U^v = e^{ia₀A}`. -/
  boxForm : Form1 N S.size
  /-- The complex transformation `w'` of `eq:third-inside`. -/
  innerGauge : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  /-- The transformation `w''` of `eq:third-inside`. -/
  realGauge : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  /-- The transformation `w'''` of `eq:third-inside`. -/
  surfaceGauge : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  /-- The form `ℋ'''` of `eq:third-inside`, `U_{h,1/2} = (e^{ia₀ℋ'''})^{w'''}`. -/
  surfaceForm : Form1 N S.size
  /-- The function `θ_∂`. -/
  cutoff : Site S.size → ℝ
  /-- The function `χ_♯`. -/
  smooth : Site S.size → ℝ

namespace ThirdPairData

variable {S : Scales} (D : ThirdPairData N S)

/-- **The transformation `κ₁ = w'w''w'''`** (Core, the proof of `prop:third-configuration`(iv)). -/
def nearGauge (x : Site S.size) : GLN := D.innerGauge x * D.realGauge x * D.surfaceGauge x

/-- **The transformation `w̃`** (Core, `prop:third-pair`): `1` on `𝒲₁` and `w'''` on the rest of
`𝒲₂`. -/
def coreGauge (x : Site S.size) : GLN := if x ∈ D.core then 1 else D.surfaceGauge x

/-- **The transformation `ϖ = ṽk₁⁻¹κ₁` between the two gauges** (Core, `eq:third-pair-gauge`). -/
def transition (x : Site S.size) : GLN :=
  D.boxGauge x * (D.frameGauge x)⁻¹ * D.nearGauge x

/-- **The logarithm `λ = (1/i) log ϖ`** (Core, `eq:third-pair-gauge`). -/
def logTransition : Form0 N S.size := fun x ↦ (-Complex.I) • LogM (D.transition x : Mat)

/-- The `0`-form `-χ_♯λ` of the first factor of `t` (Core, `eq:third-pair`). -/
def twist : Form0 N S.size := fun x ↦ -((D.smooth x : ℂ) • D.logTransition x)

/-- **The transformation `t`** (Core, `eq:third-pair`): `(w'w''w̃)⁻¹` on `𝒲₂`, and
`e^{-iχ_♯λ}ṽk₁⁻¹` at the other sites.  Where `χ_♯ = 1` this is `ϖ⁻¹ṽk₁⁻¹ = κ₁⁻¹`, which is taken as
the definition there, so that `ϖ` needs a logarithm only where `χ_♯` is between zero and one
(`gauge_of_notMem`). -/
def gauge (x : Site S.size) : GLN :=
  if x ∈ D.hole then (D.innerGauge x * D.realGauge x * D.coreGauge x)⁻¹
  else if D.smooth x = 1 then (D.nearGauge x)⁻¹
  else expU (Complex.I • D.twist x) * D.boxGauge x * (D.frameGauge x)⁻¹

/-- **The configuration `R = c₁^t`** (Core, `eq:third-pair`). -/
def config : Config N S.size := D.third.gauge D.gauge

/-- **The form `A_R = (1 - θ_∂)A + θ_∂ℋ'''`** (Core, `prop:third-pair`(iii)), with the cut-off at
the first end of a bond. -/
def gaugeForm : Form1 N S.size :=
  scaleForm (fun y ↦ ((1 - D.cutoff y : ℝ) : ℂ)) D.boxForm +
    scaleForm (fun y ↦ (D.cutoff y : ℂ)) D.surfaceForm

/-- **The gauge field `U_R`** (Core, `prop:third-pair`): `U_{h,1/2}^{w̃⁻¹}` on the bonds of `𝒲₂`,
`e^{ia₀A_R}` on the other bonds with an end within `8M_c a_h` of `𝒲₂`, and `U^ṽ` on the remaining
bonds. -/
def gaugeField : Config N S.size := fun μ x ↦
  if x ∈ D.hole ∧ x + unit _ μ ∈ D.hole then D.half.gauge (fun z ↦ (D.coreGauge z)⁻¹) μ x
  else if x ∈ siteNbhd D.hole D.radius ∨ x + unit _ μ ∈ siteNbhd D.hole D.radius then
    expU ((Complex.I * (S.spacing 0 : ℂ)) • D.gaugeForm μ x)
  else D.base.gauge D.boxGauge μ x

/-- **The form `A''` with `R = e^{ia₀A''}U_R`** (Core, `prop:third-pair`), by the logarithm. -/
def form : Form1 N S.size := fun μ x ↦
  (S.spacing 0 : ℂ)⁻¹ • (-Complex.I) • LogM ((D.config μ x * (D.gaugeField μ x)⁻¹ : GLN) : Mat)

/-- **The pair `(R, 𝕁_R)`** on a domain `Y₁`, with `𝕁_R = J(R)` (Core, `eq:third-pair-entry`). -/
def pair {G : GaugeGroup N} (hG : G.LieInput) (Y : Finset (Site S.size)) : PairOn N Y :=
  .ofCurrent (S.spacing 0 : ℂ) hG Y D.config

variable {D}

/-! ### The third configuration and `R` -/

/-- `c₁ = R^{t⁻¹}` (Core, `def:chain-entries`). -/
theorem config_gauge_inv : D.config.gauge (fun x ↦ (D.gauge x)⁻¹) = D.third := by
  funext μ x
  simp only [config, Config.gauge]
  group

/-- **`𝕁_R = Ad_t 𝕁₁`** (Core, `def:chain-entries`, the last statement), if `t` has its values in
`G^c`. -/
theorem current_config {G : GaugeGroup N} (hG : G.LieInput)
    (ht : ∀ x, D.gauge x ∈ G.complexified) (a : ℂ) :
    current a hG D.config = AdF1 D.gauge (current a hG D.third) :=
  current_gauge a hG D.third ht

/-- The pair `(R, 𝕁_R)` is the transform by `t` of the pair `(c₁, 𝕁₁)`. -/
theorem pair_eq_gauge {G : GaugeGroup N} (hG : G.LieInput)
    (ht : ∀ x, D.gauge x ∈ G.complexified) (Y : Finset (Site S.size)) :
    D.pair hG Y = (PairOn.ofCurrent (S.spacing 0 : ℂ) hG Y D.third).gauge D.gauge :=
  PairOn.ofCurrent_gauge _ hG D.third ht

/-! ### The transformation `t` -/

/-- Where `χ_♯` vanishes, outside `𝒲₂`, `t = ṽk₁⁻¹`. -/
theorem gauge_of_smooth_eq_zero {x : Site S.size} (hx : x ∉ D.hole) (hχ : D.smooth x = 0) :
    D.gauge x = D.boxGauge x * (D.frameGauge x)⁻¹ := by
  rw [gauge, ite_eq_right hx, ite_eq_right (by rw [hχ]; exact zero_ne_one), twist, hχ]
  simp

/-- `e^{iλ} = ϖ` where `ϖ` is near `1`. -/
theorem expU_logTransition {x : Site S.size} (h : ‖(D.transition x : Mat) - 1‖ < 1) :
    expU (Complex.I • D.logTransition x) = D.transition x := by
  refine Units.ext ?_
  rw [expU_val, logTransition, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, exp_LogM h]

/-- **`t = e^{-iχ_♯λ}ṽk₁⁻¹` outside `𝒲₂`** (Core, `eq:third-pair`), if `ϖ` is near `1` where
`χ_♯ = 1`. -/
theorem gauge_of_notMem {x : Site S.size} (hx : x ∉ D.hole)
    (h : D.smooth x = 1 → ‖(D.transition x : Mat) - 1‖ < 1) :
    D.gauge x = expU (Complex.I • D.twist x) * D.boxGauge x * (D.frameGauge x)⁻¹ := by
  rw [gauge, ite_eq_right hx]
  split_ifs with hχ
  · rw [twist, hχ, Complex.ofReal_one, one_smul, smul_neg, RetainedSmallField.expU_neg,
      expU_logTransition (h hχ), transition]
    group
  · rfl

/-- `t = κ₁⁻¹` in `𝒲₂` outside `𝒲₁`. -/
theorem gauge_eq_nearGauge_inv_of_mem {x : Site S.size} (hx : x ∈ D.hole) (hx' : x ∉ D.core) :
    D.gauge x = (D.nearGauge x)⁻¹ := by
  rw [gauge, ite_eq_left hx, coreGauge, ite_eq_right hx', nearGauge]

/-- **`t = κ₁⁻¹` within the distance `5M_c a_h` of `𝒲₂`, on both sides of the surface** (Core,
`prop:third-pair`), at the sites outside `𝒲₁`. -/
theorem gauge_eq_nearGauge_inv {h r₀ r₁ : ℕ}
    (hχ : IsSmoothCutoff S h r₀ r₁ D.hole D.smooth) {x : Site S.size}
    (hx : x ∈ siteNbhd D.hole r₀) (hx' : x ∉ D.core) : D.gauge x = (D.nearGauge x)⁻¹ := by
  by_cases hW : x ∈ D.hole
  · exact gauge_eq_nearGauge_inv_of_mem hW hx'
  · rw [gauge, ite_eq_right hW, ite_eq_left (hχ.eq_one x hx)]

/-! ### `prop:third-pair`(i) -/

section Far

variable {G : GaugeGroup N} {h r₀ r₁ : ℕ} {Y : Finset (Site S.size)} {W₁ : Config N S.size}

/-- **`R = W₁^ṽ` away from `𝒲₂`** (Core, `prop:third-pair`(i)): on the bonds of `Y₁` with both ends
farther than the outer radius of `χ_♯` from `𝒲₂`. -/
theorem eqOnBondsIn_config_frame (hχ : IsSmoothCutoff S h r₀ r₁ D.hole D.smooth)
    (hc : EqOnBondsIn (Y \ D.hole) D.third (W₁.gauge D.frameGauge)) :
    EqOnBondsIn (Y \ siteNbhd D.hole r₁) D.config (W₁.gauge D.boxGauge) := by
  intro b hb
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  have out {x : Site S.size} (hx : x ∈ Y \ siteNbhd D.hole r₁) : x ∉ D.hole := fun h ↦
    (mem_sdiff.1 hx).2 (subset_siteNbhd _ _ h)
  have e := hc b (mem_bondsIn.2 ⟨mem_sdiff.2 ⟨(mem_sdiff.1 h₁).1, out h₁⟩,
    mem_sdiff.2 ⟨(mem_sdiff.1 h₂).1, out h₂⟩⟩)
  rw [config, Config.gauge, e, Config.gauge, Config.gauge,
    gauge_of_smooth_eq_zero (out h₁) (hχ.eq_zero _ (mem_sdiff.1 h₁).2),
    gauge_of_smooth_eq_zero (out h₂) (hχ.eq_zero _ (mem_sdiff.1 h₂).2)]
  group

/-- **The second entry away from `𝒲₂`** (Core, `prop:third-pair`(i)): `𝕁_R = Ad_ṽ 𝕁_{W₁}` at the
interior bonds of `Y₁` both ends of which are farther than `r₁ + 1` from `𝒲₂`, for the outer radius
`r₁` of `χ_♯`, which is `(6M_c - 2)a_h` in the Core. -/
theorem current_config_eq (hG : G.LieInput) (hχ : IsSmoothCutoff S h r₀ r₁ D.hole D.smooth)
    (hc : EqOnBondsIn (Y \ D.hole) D.third (W₁.gauge D.frameGauge))
    (hv : ∀ x, D.boxGauge x ∈ G.carrier) (a : ℂ) {b : Fin 4 × Site S.size}
    (hb : b ∈ innerBondsIn Y) (h₁ : b.2 ∉ siteNbhd D.hole (r₁ + 1))
    (h₂ : b.2 + unit _ b.1 ∉ siteNbhd D.hole (r₁ + 1)) :
    current a hG D.config b.1 b.2 = Ad (D.boxGauge b.2) (current a hG W₁ b.1 b.2) := by
  rw [current_congr_of_eqOnBondsIn a hG (eqOnBondsIn_config_frame hχ hc)
    (mem_innerBondsIn_sdiff_siteNbhd hb h₁ h₂), current_gauge_of_mem_carrier a hG W₁ hv, AdF1]

/-- **`U_R = U^ṽ`** on the bonds with both ends farther than `8M_c a_h` from `𝒲₂` (Core,
`prop:third-pair`(i)). -/
theorem gaugeField_eq_gauge {μ : Fin 4} {x : Site S.size} (h₁ : x ∉ siteNbhd D.hole D.radius)
    (h₂ : x + unit _ μ ∉ siteNbhd D.hole D.radius) :
    D.gaugeField μ x = D.base.gauge D.boxGauge μ x := by
  rw [gaugeField, ite_eq_right fun h ↦ h₁ (subset_siteNbhd _ _ h.1),
    ite_eq_right (not_or.2 ⟨h₁, h₂⟩)]

/-- **`R = e^{ia₀A''}U_R`** at a bond where the two are close (Core, `prop:third-pair`, the
definition of `A''`). -/
theorem expU_form_mul_gaugeField {μ : Fin 4} {x : Site S.size}
    (h : ‖((D.config μ x * (D.gaugeField μ x)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    expU ((Complex.I * (S.spacing 0 : ℂ)) • D.form μ x) * D.gaugeField μ x = D.config μ x := by
  have h₀ : (S.spacing 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (S.spacing_pos 0).ne'
  have e : expU ((Complex.I * (S.spacing 0 : ℂ)) • D.form μ x) =
      D.config μ x * (D.gaugeField μ x)⁻¹ := by
    refine Units.ext ?_
    rw [expU_val, form, mul_smul, smul_inv_smul₀ h₀, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
      one_smul, exp_LogM h]
  rw [e, inv_mul_cancel_right]

/-- **The form `A''` is determined by `R = e^{ia₀B}U_R`** for a field `B` which is small. -/
theorem form_eq_of_config_eq {μ : Fin 4} {x : Site S.size} {B : Mat}
    (hB : S.spacing 0 * ‖B‖ < Real.log 2)
    (h : D.config μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • B) * D.gaugeField μ x) :
    D.form μ x = B := by
  have h₀ := S.spacing_pos 0
  rw [form, h, mul_inv_cancel_right, mul_smul, neg_I_smul_LogM_expU,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.2 h₀.ne')]
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]

/-- **`A'' = Ad_ṽ A'₁` away from `𝒲₂`** (Core, `prop:third-pair`(i)), for the form `A'₁` with
`W₁ = e^{ia₀A'₁}U`, on the bonds of `Y₁` with both ends farther than `8M_c a_h` from `𝒲₂`. -/
theorem form_eq_AdF1 [NeZero N] (hχ : IsSmoothCutoff S h r₀ r₁ D.hole D.smooth)
    (hr : r₁ ≤ D.radius) (hc : EqOnBondsIn (Y \ D.hole) D.third (W₁.gauge D.frameGauge))
    (hv : ∀ x, D.boxGauge x ∈ G.carrier) {A₁ : Form1 N S.size}
    (hW : EqOnBondsIn (Y \ D.hole) W₁ (expMul (S.spacing 0 : ℂ) A₁ D.base))
    (hA : ∀ b ∈ bondsIn (Y \ D.hole), S.spacing 0 * ‖A₁ b.1 b.2‖ < Real.log 2) :
    EqOnBondsIn (Y \ siteNbhd D.hole D.radius) D.form (AdF1 D.boxGauge A₁) := by
  intro b hb
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  have hb' : b ∈ bondsIn (Y \ D.hole) :=
    bondsIn_mono (sdiff_subset_sdiff Subset.rfl (subset_siteNbhd _ _)) hb
  refine form_eq_of_config_eq ?_ ?_
  · rw [AdF1, G.opNorm_Ad (hv _)]
    exact hA b hb'
  · rw [eqOnBondsIn_config_frame hχ hc b (bondsIn_mono (sdiff_subset_sdiff Subset.rfl
      (siteNbhd_mono Subset.rfl hr)) hb),
      gaugeField_eq_gauge (mem_sdiff.1 h₁).2 (mem_sdiff.1 h₂).2, Config.gauge, hW b hb', expMul,
      Config.gauge, AdF1, ← Ad_smul, ← expU_conj]
    group

end Far

/-! ### `prop:third-pair`(ii) -/

section Near

variable {h r₀ r₁ : ℕ} {K : Finset (Site S.size)}

/-- **`R = e^{ia₀T₁}` next to `𝒲₂`** (Core, `prop:third-pair`(ii)): on the bonds of the set `K = K₂`
each of whose ends lies in `𝒲₂` or within the inner radius `5M_c a_h` of `χ_♯`, among them those
which cross the surface, if `c₁ = (e^{ia₀T₁})^{κ₁}` on the bonds of `K`
(`prop:third-configuration`(iv)). -/
theorem config_eq_expU (hχ : IsSmoothCutoff S h r₀ r₁ D.hole D.smooth) (hK : Disjoint K D.core)
    {T₁ : Form1 N S.size}
    (hc : EqOnBondsIn K D.third ((expMul (S.spacing 0 : ℂ) T₁ 1).gauge D.nearGauge))
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn K) (h₁ : b.2 ∈ siteNbhd D.hole r₀)
    (h₂ : b.2 + unit _ b.1 ∈ siteNbhd D.hole r₀) :
    D.config b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • T₁ b.1 b.2) := by
  obtain ⟨m₁, m₂⟩ := mem_bondsIn.1 hb
  rw [config, Config.gauge, hc b hb, Config.gauge, expMul,
    gauge_eq_nearGauge_inv hχ h₁ (disjoint_left.1 hK m₁),
    gauge_eq_nearGauge_inv hχ h₂ (disjoint_left.1 hK m₂), Pi.one_apply, Pi.one_apply]
  group

/-- **`U_R = e^{ia₀A_R}` near `𝒲₂`** (Core, the proof of `prop:third-pair`(iii)): on the bonds of
`K = K₂`, if `U_{h,1/2} = (e^{ia₀ℋ'''})^{w'''}` on the bonds of `𝒲₂` there and `U^ṽ = e^{ia₀A}` on
the bonds there farther than `8M_c a_h` from `𝒲₂`. -/
theorem gaugeField_eq_expU_gaugeForm (hK : Disjoint K D.core)
    (hθ : ∀ x ∈ D.hole, D.cutoff x = 1)
    (hθ₀ : ∀ x ∉ siteNbhd D.hole D.radius, D.cutoff x = 0)
    (hU : EqOnBondsIn (K ∩ D.hole) D.half
      ((expMul (S.spacing 0 : ℂ) D.surfaceForm 1).gauge D.surfaceGauge))
    (hA : ∀ b ∈ bondsIn (K \ siteNbhd D.hole D.radius), D.base.gauge D.boxGauge b.1 b.2 =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • D.boxForm b.1 b.2))
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn K) :
    D.gaugeField b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • D.gaugeForm b.1 b.2) := by
  obtain ⟨m₁, m₂⟩ := mem_bondsIn.1 hb
  unfold gaugeField
  split_ifs with h₁ h₂
  · rw [Config.gauge, hU b (mem_bondsIn.2 ⟨mem_inter.2 ⟨m₁, h₁.1⟩, mem_inter.2 ⟨m₂, h₁.2⟩⟩),
      Config.gauge, expMul, coreGauge, coreGauge, ite_eq_right (disjoint_left.1 hK m₁),
      ite_eq_right (disjoint_left.1 hK m₂), Pi.one_apply, Pi.one_apply]
    simp only [gaugeForm, Pi.add_apply, scaleForm_apply, hθ _ h₁.1, sub_self, Complex.ofReal_zero,
      zero_smul, zero_add, Complex.ofReal_one, one_smul]
    group
  · rfl
  · obtain ⟨n₁, n₂⟩ := not_or.1 h₂
    rw [hA b (mem_bondsIn.2 ⟨mem_sdiff.2 ⟨m₁, n₁⟩, mem_sdiff.2 ⟨m₂, n₂⟩⟩)]
    simp [gaugeForm, hθ₀ _ n₁]

/-- **`U_R = e^{ia₀ℋ'''}` next to the surface** (Core, `prop:third-pair`(ii)), at the bonds of
`K = K₂` at whose first end `θ_∂ = 1`: these are the bonds which cross the surface and those which
begin within `6M_c a_h` of `∂𝒲₂`. -/
theorem gaugeField_eq_expU (hK : Disjoint K D.core)
    (hU : EqOnBondsIn (K ∩ D.hole) D.half
      ((expMul (S.spacing 0 : ℂ) D.surfaceForm 1).gauge D.surfaceGauge))
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn K) (h₁ : D.cutoff b.2 = 1)
    (h₂ : b.2 ∈ siteNbhd D.hole D.radius) :
    D.gaugeField b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • D.surfaceForm b.1 b.2) := by
  have e : D.gaugeForm b.1 b.2 = D.surfaceForm b.1 b.2 := by simp [gaugeForm, h₁]
  rw [← e]
  obtain ⟨m₁, m₂⟩ := mem_bondsIn.1 hb
  by_cases h : b.2 ∈ D.hole ∧ b.2 + unit _ b.1 ∈ D.hole
  · rw [e, gaugeField, ite_eq_left h, Config.gauge,
      hU b (mem_bondsIn.2 ⟨mem_inter.2 ⟨m₁, h.1⟩, mem_inter.2 ⟨m₂, h.2⟩⟩), Config.gauge, expMul,
      coreGauge, coreGauge, ite_eq_right (disjoint_left.1 hK m₁),
      ite_eq_right (disjoint_left.1 hK m₂), Pi.one_apply, Pi.one_apply]
    group
  · rw [gaugeField, ite_eq_right h, ite_eq_left (.inl h₂)]

end Near

/-- **`U_R` is a gauge field** (Core, the proof of `prop:third-pair`(ii)). -/
theorem isGField_gaugeField {G : GaugeGroup N} (hG : IsClosed G.mats)
    (hU : IsGField G D.base) (hH : IsGField G D.half) (hv : ∀ x, D.boxGauge x ∈ G.carrier)
    (hw : ∀ x, D.surfaceGauge x ∈ G.carrier)
    (hA : ∀ μ x, D.boxForm μ x ∈ G.lie) (hB : ∀ μ x, D.surfaceForm μ x ∈ G.lie) :
    IsGField G D.gaugeField := fun μ x ↦ by
  have hw' (z : Site S.size) : (D.coreGauge z)⁻¹ ∈ G.carrier := by
    unfold coreGauge
    split_ifs
    exacts [inv_mem (one_mem _), inv_mem (hw z)]
  unfold gaugeField
  split_ifs
  · exact Config.gauge_mem hH hw' μ x
  · have e : (Complex.I * (S.spacing 0 : ℂ)) • D.gaugeForm μ x = Complex.I • (S.spacing 0 : ℂ) •
        (((1 - D.cutoff x : ℝ) : ℂ) • D.boxForm μ x + (D.cutoff x : ℂ) • D.surfaceForm μ x) :=
      mul_smul _ _ _
    rw [e]
    exact GaugeGroup.expU_I_smul_mem (G.smul_mem_lie (G.add_mem_lie hG (G.smul_mem_lie (hA μ x) _)
      (G.smul_mem_lie (hB μ x) _)) _)
  · exact Config.gauge_mem hU hv μ x

end ThirdPairData

end CoreLean.WilsonLoop

end
