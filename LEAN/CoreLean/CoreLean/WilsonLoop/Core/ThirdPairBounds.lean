module

public import CoreLean.WilsonLoop.Core.ThirdPairInput

/-!
# The bounds of the third pair next to the surface

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:third-pair`(iii).  On the bonds of `K₂`,
`R = e^{ia₀T''}` with a field `T''` which is `T₁` on the bonds of (ii), and `U_R = e^{ia₀A_R}`.
If the fields of which these are made are bounded by a small number `e` in the unit `a_h`, with
their first differences and the modulus of these, then so are `A_R`, `T''` and `A''`, by `K e`; the
plaquettes of `U_R` and of `R` are within `K e (a₀/a_h)²` of the identity; and `ϖ` is within `K e`
of the identity at the distances between `(4M_c + 5)a_h` and `8M_c a_h` from `𝒲₂`.  In the Core
`e = K 𝔢_h`.

## Main definitions

* `Label.IsThirdPairBounded`: the conclusions of `prop:third-pair`(iii).

## Main statements

* `Label.IsThirdPairInput.exists_isThirdPairBounded`: `prop:third-pair`(iii).
* `Label.IsThirdPairInput.exists_nearForm_mem_lieC`: `T''` has its values in `𝔤^c`.

## References

* Core, `prop:third-pair`(iii), `eq:third-frame-field`, `eq:third-gauge-relation`,
  `eq:third-zone-field`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}
  {G : GaugeGroup N}

namespace Label

variable (ℓ P 𝒳 Y) in
/-- **The conclusions of `prop:third-pair`(iii)** (Core), with one number `M`, which is `C₃₂ 𝔢_h` in
the Core, for the fields in the unit `a_h`.  The set `K'₂` consists of the sites of `K₂` which lie
in `𝒲₂` or within `9M_c a_h` of it.  The bound of `A''` at a site of `𝒲₂` asks that its neighbours
within `a_h + 2` lie in `K₂`, since the relations of the inputs are known on the bonds of `K₂`. -/
structure IsThirdPairBounded (eMc : ℕ) (β M : ℝ) (T₁ : Form1 N C.size)
    (D : ThirdPairData N C.toScales) : Prop where
  config_eq : ∀ b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y), D.config b.1 b.2 =
    expU ((Complex.I * (C.spacing 0 : ℂ)) •
      D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n) b.1 b.2)
  gaugeField_eq : ∀ b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y), D.gaugeField b.1 b.2 =
    expU ((Complex.I * (C.spacing 0 : ℂ)) • D.gaugeForm b.1 b.2)
  gaugeForm_le : ∀ x ∈ ℓ.thirdSurface P 𝒳 Y,
    IsUnitBoundAt C.toScales 1 D.gaugeForm (P.oldOrder n) (C.L ^ P.oldOrder n) β x M M
  nearForm_le : ∀ x ∈ ℓ.thirdSurface P 𝒳 Y,
    x ∈ siteNbhd D.hole (9 * C.L ^ eMc * C.L ^ P.oldOrder n) →
      IsUnitBoundAt C.toScales 1 (D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n))
        (P.oldOrder n) (C.L ^ P.oldOrder n) β x M M
  form_le : ∀ x ∈ ℓ.thirdSurface P 𝒳 Y,
    x ∈ siteNbhd D.hole (9 * C.L ^ eMc * C.L ^ P.oldOrder n) →
    (x ∈ D.hole → ∀ z, dinf x z ≤ C.L ^ P.oldOrder n + 2 → z ∈ ℓ.thirdSurface P 𝒳 Y) →
      IsUnitBoundAt C.toScales 1 D.form (P.oldOrder n) (C.L ^ P.oldOrder n) β x M M
  plaq_gaugeField_le : ∀ x ∈ ℓ.thirdSurface P 𝒳 Y, ∀ μ ν,
    plaqCorners x μ ν ⊆ ℓ.thirdSurface P 𝒳 Y →
      hs (((plaq D.gaugeField μ ν x : GLN) : Mat) - 1) ≤
        M * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2
  plaq_config_le : ∀ x ∈ ℓ.thirdSurface P 𝒳 Y,
    x ∈ siteNbhd D.hole (9 * C.L ^ eMc * C.L ^ P.oldOrder n) → ∀ μ ν,
    plaqCorners x μ ν ⊆ ℓ.thirdSurface P 𝒳 Y →
      hs (((plaq D.config μ ν x : GLN) : Mat) - 1) ≤
        M * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2
  transition_le : ∀ x ∈ ℓ.thirdSurface P 𝒳 Y,
    x ∉ siteNbhd D.hole ((4 * C.L ^ eMc + 5) * C.L ^ P.oldOrder n) →
    x ∈ siteNbhd D.hole (8 * C.L ^ eMc * C.L ^ P.oldOrder n) →
      ‖(D.transition x : Mat) - 1‖ ≤ M

namespace IsThirdPairInput

variable {β β' t e : ℝ} {W₁ : Config N C.size} {y₁ S₀ T₁ A : Form1 N C.size}
  {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {D : ThirdPairData N C.toScales}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}

/-- The field `T°` of the frame (Core, `eq:third-frame-field`). -/
local notation "T°" => frameForm C.toScales D.boxGauge y₁ S₀ D.boxForm

/-! ### The field `T''` -/

section Bounds

variable [NeZero N] (hI : ℓ.IsThirdPairInput P 𝒳 Y G eMc β e W₁ y₁ S₀ T₁ D)
  (hU : IsGField G D.base) (hG : G.LieInput) (hL : 4 ≤ C.L) (h1 : 14 ≤ C.L ^ eMc)
  (heMc : eMc + 2 ≤ C.eM) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hD : ℓ.IsThirdPairData P 𝒳 Y eMc v A D)
  (hT : ℓ.IsThirdPairNear P 𝒳 Y T₁ D) (hv : ℓ.IsSecondBoxes P 𝒳 Y β' t D.base h₀ v A)
  (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (hβ₁ : β ≤ 1) (ht₀ : 0 ≤ t)
  (ht : C.spacing (P.oldOrder n) / C.spacing n * t ≤ e)
include hI hU hG hL h1 heMc h𝒳 hY hD hT hv hβ₀ hβ hβ₁ ht₀ ht

omit hU hL h1 heMc hT hβ₀ hβ hβ₁ in
/-- **`R = e^{ia₀T°}` where `χ_♯` vanishes** (Core, `prop:third-pair`(iii)). -/
theorem config_eq_expU_frameForm (he : e ≤ 1 / 1024) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y))
    (h₁ : b.2 ∉ siteNbhd D.hole ((6 * C.L ^ eMc - 2) * C.L ^ P.oldOrder n))
    (h₂ : b.2 + unit _ b.1 ∉ siteNbhd D.hole ((6 * C.L ^ eMc - 2) * C.L ^ P.oldOrder n)) :
    D.config b.1 b.2 = expU ((Complex.I * (C.spacing 0 : ℂ)) • T° b.1 b.2) ∧
      T° b.1 b.2 ∈ G.lieC ∧ C.spacing 0 * ‖T° b.1 b.2‖ < Real.log 2 := by
  obtain ⟨m₁, m₂⟩ := mem_bondsIn.1 hb
  have n₁ : b.2 ∉ D.hole := fun h ↦ h₁ (subset_siteNbhd _ _ h)
  have n₂ : b.2 + unit _ b.1 ∉ D.hole := fun h ↦ h₂ (subset_siteNbhd _ _ h)
  obtain ⟨k₁, k₂, k₃⟩ := hI.gauge_eq_expU hG h𝒳 hY hD hv ht₀ (ht.trans he)
    (mem_bondsIn.2 ⟨mem_sdiff.2 ⟨m₁, n₁⟩, mem_sdiff.2 ⟨m₂, n₂⟩⟩)
  refine ⟨?_, k₂, by linarith [Real.log_two_gt_d9]⟩
  rw [← k₁, ThirdPairData.config, Config.gauge, Config.gauge,
    ThirdPairData.gauge_of_smooth_eq_zero n₁ (hD.isSmoothCutoff.eq_zero _ h₁),
    ThirdPairData.gauge_of_smooth_eq_zero n₂ (hD.isSmoothCutoff.eq_zero _ h₂)]

omit [NeZero N] hU hG hL h1 heMc hY hv hβ₀ hβ hβ₁ ht₀ ht in
/-- `T'' = (1/(ia₀)) log R` on the bonds of `K₂`. -/
theorem nearForm_eq_fieldForm (he : e ≤ 1 / 2) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y)) :
    D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n) b.1 b.2 = D.fieldForm b.1 b.2 := by
  rw [ThirdPairData.nearForm]
  split_ifs with h
  · refine (ThirdPairData.fieldForm_eq_of_config_eq ?_ (hT.config_eq_expU hD h𝒳 hb h.1 h.2)).symm
    have := (mul_norm_le_unitNorm (U := 1) (C.spacing_pos _).le b.1).trans
      ((hI.near_le b.2 (mem_bondsIn.1 hb).1).unitNorm_le b.2 (by simp [d1_self]))
    linarith [Real.log_two_gt_d9, mul_le_mul_of_nonneg_right
      (C.spacing_monotone (P.oldOrder n).zero_le) (norm_nonneg (T₁ b.1 b.2))]
  · rfl

/-- **What `ThirdPairData.exists_isUnitBoundAt_fieldForm` asks**, at the sites of `K₂` at distances
between `(5M_c - 4)a_h` and `7M_c a_h` from `𝒲₂`: the bounds of `T°`, of `T₁` and of `ϖ`, and the
two relations of `c₁`. -/
private theorem zone_input (he : e ≤ 1 / 20000) {x : Site C.size}
    (hx : x ∈ ℓ.thirdSurface P 𝒳 Y)
    (hx₁ : x ∉ siteNbhd D.hole ((5 * C.L ^ eMc - 4) * C.L ^ P.oldOrder n))
    (hx₂ : x ∈ siteNbhd D.hole (7 * C.L ^ eMc * C.L ^ P.oldOrder n)) :
    ((∀ p, d1 x p ≤ C.L ^ P.oldOrder n + 2 → p ∉ D.hole) ∧
      IsUnitBoundAt C.toScales 1 T° (P.oldOrder n) (C.L ^ P.oldOrder n) β x (30000 * e)
        (30000 * e) ∧
      IsUnitBoundAt C.toScales 1 T₁ (P.oldOrder n) (C.L ^ P.oldOrder n) β x (30000 * e)
        (30000 * e)) ∧
      (∀ p, d1 x p ≤ C.L ^ P.oldOrder n + 2 → ‖(D.transition p : Mat) - 1‖ ≤ 30000 * e) ∧
      (∀ p, d1 x p ≤ C.L ^ P.oldOrder n + 1 → ∀ μ, D.third μ p =
        (expMul (C.spacing 0 : ℂ) T₁ 1).gauge D.nearGauge μ p) ∧
      ∀ p, d1 x p ≤ C.L ^ P.oldOrder n + 1 → ∀ μ,
        D.third.gauge (fun z ↦ D.boxGauge z * (D.frameGauge z)⁻¹) μ p =
          expU ((Complex.I * (C.spacing 0 : ℂ)) • T° μ p) := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h1 heMc
  have he₀ := (hI.near_le x hx).nonneg
  have hK₂ (p) (hp : d1 x p ≤ C.L ^ P.oldOrder n + 2) : p ∈ ℓ.thirdSurface P 𝒳 Y :=
    hD.mem_thirdSurface_of_dinf_le hL h1 heMc h𝒳 hY hx (fun h ↦ hx₁ (subset_siteNbhd _ _ h))
      (siteNbhd_mono Subset.rfl (by simp only [mul_assoc]; omega) hx₂)
        ((dinf_le_d1 x p).trans (by omega))
  have hball (p) (hp : d1 x p ≤ C.L ^ P.oldOrder n + 2) : dinf x p ≤ 3 * C.L ^ P.oldOrder n :=
    (dinf_le_d1 x p).trans (by omega)
  have hhole (p) (hp : d1 x p ≤ C.L ^ P.oldOrder n + 2) : p ∉ D.hole := fun h ↦
    notMem_siteNbhd_of_dinf_le (l := 0) hx₁ (hball p hp)
      (by simp only [tsub_mul, mul_assoc]; omega) (subset_siteNbhd _ _ h)
  have hb (p) (hp : d1 x p ≤ C.L ^ P.oldOrder n + 1) (μ : Fin 4) :
      d1 x (p + unit _ μ) ≤ C.L ^ P.oldOrder n + 2 :=
    (d1_add_unit_le_add_one x p μ).trans (by omega)
  refine ⟨⟨hhole, ?_, (hI.near_le x hx).mono (by linarith) (by linarith)⟩, fun p hp ↦ ?_,
    fun p hp μ ↦ ?_, fun p hp μ ↦ ?_⟩
  · exact (hI.isUnitBoundAt_frameForm hU hL h1 heMc h𝒳 hY hD hv hβ₀ hβ hβ₁ ht₀ ht (by linarith) hx
      (fun h ↦ hx₁ (siteNbhd_mono Subset.rfl
        (by simp only [tsub_mul, add_mul, mul_assoc]; omega) h))
      (siteNbhd_mono Subset.rfl (by simp only [mul_assoc]; omega) hx₂)).mono
        (by linarith) (by linarith)
  · exact hI.norm_transition_sub_one_le hU hG hL h1 heMc h𝒳 hY hD hT hv hβ₀ hβ hβ₁ ht₀ ht
      he (hK₂ p hp) (notMem_siteNbhd_of_dinf_le hx₁ (hball p hp)
        (by simp only [tsub_mul, add_mul, mul_assoc]; omega))
      (mem_siteNbhd_of_dinf_le hx₂ (hball p hp) (by simp only [mul_assoc]; omega))
  · exact hT.third_eq (μ, p) (mem_bondsIn.2 ⟨hK₂ p (by omega), hK₂ _ (hb p hp μ)⟩)
  · exact (hI.gauge_eq_expU hG h𝒳 hY hD hv ht₀ (ht.trans (by linarith)) (b := (μ, p))
      (mem_bondsIn.2 ⟨mem_sdiff.2 ⟨hK₂ p (by omega), hhole p (by omega)⟩,
        mem_sdiff.2 ⟨hK₂ _ (hb p hp μ), hhole _ (hb p hp μ)⟩⟩)).1

omit hU hβ₀ hβ hβ₁ in
/-- `R = e^{ia₀T''}` on the bonds of `K₂`, if `R` is near `1` between the two gauges. -/
private theorem config_eq_expU_nearForm (he : e ≤ 1 / 1024)
    (hR : ∀ x ∈ ℓ.thirdSurface P 𝒳 Y,
      x ∉ siteNbhd D.hole ((5 * C.L ^ eMc - 4) * C.L ^ P.oldOrder n) →
      x ∈ siteNbhd D.hole (7 * C.L ^ eMc * C.L ^ P.oldOrder n) →
        ∀ μ, ‖(D.config μ x : Mat) - 1‖ < 1)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y)) :
    D.config b.1 b.2 = expU ((Complex.I * (C.spacing 0 : ℂ)) •
      D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n) b.1 b.2) := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h1 heMc
  obtain ⟨m₁, m₂⟩ := mem_bondsIn.1 hb
  have step := dinf_self_add_unit b.2 b.1
  by_cases h₁ : b.2 ∈ siteNbhd D.hole ((5 * C.L ^ eMc - 4) * C.L ^ P.oldOrder n)
  · have a₁ : b.2 ∈ siteNbhd D.hole (5 * C.L ^ eMc * C.L ^ P.oldOrder n) :=
      siteNbhd_mono Subset.rfl (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) h₁
    have a₂ : b.2 + unit _ b.1 ∈ siteNbhd D.hole (5 * C.L ^ eMc * C.L ^ P.oldOrder n) :=
      mem_siteNbhd_of_dinf_le h₁ step (by simp only [tsub_mul, mul_assoc]; omega)
    rw [ThirdPairData.nearForm, ite_eq_left ⟨a₁, a₂⟩]
    exact hT.config_eq_expU hD h𝒳 hb a₁ a₂
  rw [hI.nearForm_eq_fieldForm h𝒳 hD hT (by linarith) hb]
  refine ThirdPairData.config_eq_expU_fieldForm ?_
  by_cases h₂ : b.2 ∈ siteNbhd D.hole (7 * C.L ^ eMc * C.L ^ P.oldOrder n)
  · exact hR b.2 m₁ h₁ h₂ b.1
  · obtain ⟨c₁, -, c₂⟩ := hI.config_eq_expU_frameForm hG h𝒳 hY hD hv ht₀ ht he hb
      (fun h ↦ h₂ (siteNbhd_mono Subset.rfl (by simp only [tsub_mul, mul_assoc]; omega) h))
      (notMem_siteNbhd_of_dinf_le h₂ step (by simp only [tsub_mul, mul_assoc]; omega))
    rw [c₁, expU_val]
    refine norm_exp_sub_one_lt_one ?_
    rwa [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (C.spacing_pos 0).le]

/-- The bounds of `T''` at the sites of `K'₂`, if they hold between the two gauges. -/
private theorem isUnitBoundAt_nearForm (he : e ≤ 1 / 4096) {M : ℝ} (hM : 2432 * e ≤ M)
    (hR : ∀ x ∈ ℓ.thirdSurface P 𝒳 Y,
      x ∉ siteNbhd D.hole ((5 * C.L ^ eMc - 4) * C.L ^ P.oldOrder n) →
      x ∈ siteNbhd D.hole (7 * C.L ^ eMc * C.L ^ P.oldOrder n) →
        IsUnitBoundAt C.toScales 1 D.fieldForm (P.oldOrder n) (C.L ^ P.oldOrder n) β x M M)
    {x : Site C.size} (hx : x ∈ ℓ.thirdSurface P 𝒳 Y)
    (hx₂ : x ∈ siteNbhd D.hole (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) :
    IsUnitBoundAt C.toScales 1 (D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n))
      (P.oldOrder n) (C.L ^ P.oldOrder n) β x M M := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h1 heMc
  have he₀ := (hI.near_le x hx).nonneg
  have hball (p) (hp : d1 x p ≤ C.L ^ P.oldOrder n) (ν μ) :
      dinf x (p + unit _ ν) ≤ 2 * C.L ^ P.oldOrder n ∧
        dinf x (p + unit _ ν + unit _ μ) ≤ 3 * C.L ^ P.oldOrder n := by
    have h₁ := dinf_triangle x p (p + unit _ ν)
    have h₂ := dinf_triangle x (p + unit _ ν) (p + unit _ ν + unit _ μ)
    have := dinf_self_add_unit p ν
    have := dinf_self_add_unit (p + unit _ ν) μ
    have := dinf_le_d1 x p
    omega
  by_cases h₁ : x ∈ siteNbhd D.hole ((5 * C.L ^ eMc - 4) * C.L ^ P.oldOrder n)
  · have hin (p) (hp : dinf x p ≤ 3 * C.L ^ P.oldOrder n) :
        p ∈ siteNbhd D.hole (5 * C.L ^ eMc * C.L ^ P.oldOrder n) :=
      mem_siteNbhd_of_dinf_le h₁ hp (by simp only [tsub_mul, mul_assoc]; omega)
    refine ((hI.near_le x hx).congr_form fun p hp ν ↦ ⟨?_, fun μ ↦ ?_⟩).mono
      (by linarith) (by linarith)
    · rw [ThirdPairData.nearForm, ite_eq_left ⟨hin p ((dinf_le_d1 x p).trans (by omega)),
        hin _ ((hball p hp ν ν).1.trans (by omega))⟩]
    · rw [ThirdPairData.nearForm, ite_eq_left
        ⟨hin _ ((hball p hp μ ν).1.trans (by omega)), hin _ (hball p hp μ ν).2⟩]
  have hK₂ (p) (hp : dinf x p ≤ 3 * C.L ^ P.oldOrder n) : p ∈ ℓ.thirdSurface P 𝒳 Y :=
    hD.mem_thirdSurface_of_dinf_le hL h1 heMc h𝒳 hY hx (fun h ↦ h₁ (subset_siteNbhd _ _ h)) hx₂ hp
  have hbd (p) (hp : d1 x p ≤ C.L ^ P.oldOrder n) (ν) :
      (ν, p) ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y) ∧
        ∀ μ, (ν, p + unit _ μ) ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y) :=
    ⟨mem_bondsIn.2 ⟨hK₂ p ((dinf_le_d1 x p).trans (by omega)),
      hK₂ _ ((hball p hp ν ν).1.trans (by omega))⟩, fun μ ↦ mem_bondsIn.2
        ⟨hK₂ _ ((hball p hp μ ν).1.trans (by omega)), hK₂ _ (hball p hp μ ν).2⟩⟩
  have hform (b) (hb : b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y)) :=
    hI.nearForm_eq_fieldForm h𝒳 hD hT (by linarith) hb
  by_cases h₂ : x ∈ siteNbhd D.hole (7 * C.L ^ eMc * C.L ^ P.oldOrder n)
  · exact (hR x hx h₁ h₂).congr_form fun p hp ν ↦ ⟨(hform _ (hbd p hp ν).1).symm,
      fun μ ↦ (hform _ ((hbd p hp ν).2 μ)).symm⟩
  · have hT₀ (b) (hb : b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y))
        (h₁ : dinf x b.2 ≤ 3 * C.L ^ P.oldOrder n)
        (h₃ : dinf x (b.2 + unit _ b.1) ≤ 3 * C.L ^ P.oldOrder n) :
        T° b.1 b.2 = D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n) b.1 b.2 := by
      have hout (p) (hp : dinf x p ≤ 3 * C.L ^ P.oldOrder n) :
          p ∉ siteNbhd D.hole ((6 * C.L ^ eMc - 2) * C.L ^ P.oldOrder n) :=
        notMem_siteNbhd_of_dinf_le h₂ hp (by simp only [tsub_mul, mul_assoc]; omega)
      obtain ⟨c₁, -, c₂⟩ := hI.config_eq_expU_frameForm hG h𝒳 hY hD hv ht₀ ht (by linarith) hb
        (hout _ h₁) (hout _ h₃)
      rw [hform b hb, ThirdPairData.fieldForm_eq_of_config_eq c₂ c₁]
    refine ((hI.isUnitBoundAt_frameForm hU hL h1 heMc h𝒳 hY hD hv hβ₀ hβ hβ₁ ht₀ ht he hx
      (fun h ↦ h₂ (siteNbhd_mono Subset.rfl (by simp only [add_mul, mul_assoc]; omega) h))
        hx₂).congr_form fun p hp ν ↦ ⟨?_, fun μ ↦ ?_⟩).mono hM hM
    · exact hT₀ (ν, p) (hbd p hp ν).1 ((dinf_le_d1 x p).trans (by omega))
        ((hball p hp ν ν).1.trans (by omega))
    · exact hT₀ (ν, p + unit _ μ) ((hbd p hp ν).2 μ) ((hball p hp μ ν).1.trans (by omega))
        (hball p hp μ ν).2

/-- The conclusions of `prop:third-pair`(iii), from the bounds of `(1/(ia₀)) log R` between the two
gauges. -/
private theorem isThirdPairBounded_of_zone (he : e ≤ 1 / 20000) {M : ℝ}
    (hM : 2432 * e ≤ M) (hM' : M ≤ 1 / 1024) (hM₀ : 30000 * e ≤ 70 * M)
    (hR : ∀ x ∈ ℓ.thirdSurface P 𝒳 Y,
      x ∉ siteNbhd D.hole ((5 * C.L ^ eMc - 4) * C.L ^ P.oldOrder n) →
      x ∈ siteNbhd D.hole (7 * C.L ^ eMc * C.L ^ P.oldOrder n) →
        (∀ μ, ‖(D.config μ x : Mat) - 1‖ < 1) ∧
          IsUnitBoundAt C.toScales 1 D.fieldForm (P.oldOrder n) (C.L ^ P.oldOrder n) β x M M) :
    ℓ.IsThirdPairBounded P 𝒳 Y eMc β (70 * M) T₁ D := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h1 heMc
  have hconf (b) (hb : b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y)) :=
    hI.config_eq_expU_nearForm hG hL h1 heMc h𝒳 hY hD hT hv ht₀ ht (by linarith)
      (fun x hx h₁ h₂ ↦ (hR x hx h₁ h₂).1) hb
  have hnear (x) (hx : x ∈ ℓ.thirdSurface P 𝒳 Y) (hx₂) :=
    hI.isUnitBoundAt_nearForm hU hG hL h1 heMc h𝒳 hY hD hT hv hβ₀ hβ hβ₁ ht₀ ht (by linarith) hM
      (fun x hx h₁ h₂ ↦ (hR x hx h₁ h₂).2) hx hx₂
  have hgauge (x) (hx : x ∈ ℓ.thirdSurface P 𝒳 Y) :
      IsUnitBoundAt C.toScales 1 D.gaugeForm (P.oldOrder n) (C.L ^ P.oldOrder n) β x M M := by
    have he₀ := (hI.near_le x hx).nonneg
    exact (ThirdPairData.isUnitBoundAt_gaugeForm hD.isHoleCutoff.isUnitCutoff hβ₀ hβ₁
      (isUnitBoundAt_boxForm hL h1 heMc h𝒳 hY hD hv hβ₀ hβ ht₀ ht hx) (hI.surface_le x hx)).mono
        (by linarith) (by linarith)
  have hgf (b) (hb : b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y)) :=
    hT.gaugeField_eq_expU_gaugeForm hD h𝒳 hY hv hb
  have hM₁ (x) (hx : x ∈ ℓ.thirdSurface P 𝒳 Y) : M ≤ 70 * M ∧ 10 * M ≤ 70 * M := by
    have := (hgauge x hx).nonneg
    constructor <;> linarith
  have hsq := sq_nonneg (C.spacing 0 / C.spacing (P.oldOrder n))
  refine ⟨hconf, hgf, fun x hx ↦ (hgauge x hx).mono (hM₁ x hx).1 (hM₁ x hx).1, fun x hx hx₂ ↦
    (hnear x hx hx₂).mono (hM₁ x hx).1 (hM₁ x hx).1, fun x hx hx₂ hball ↦ ?_,
    fun x hx μ ν hp ↦ ?_, fun x hx hx₂ μ ν hp ↦ ?_, fun x hx hx₁ hx₂ ↦ ?_⟩
  · have hK₂ (z) (hz : d1 x z ≤ C.L ^ P.oldOrder n + 2) : z ∈ ℓ.thirdSurface P 𝒳 Y := by
      by_cases h : x ∈ D.hole
      · exact hball h z ((dinf_le_d1 x z).trans hz)
      · exact hD.mem_thirdSurface_of_dinf_le hL h1 heMc h𝒳 hY hx h hx₂
          ((dinf_le_d1 x z).trans (by omega))
    have hb (p) (hp : d1 x p ≤ C.L ^ P.oldOrder n + 1) (μ : Fin 4) :
        (μ, p) ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y) := mem_bondsIn.2 ⟨hK₂ p (by omega),
      hK₂ _ ((d1_add_unit_le_add_one x p μ).trans (by omega))⟩
    have hc (p) (hp : d1 x p ≤ C.L ^ P.oldOrder n + 1) (μ : Fin 4) := hconf (μ, p) (hb p hp μ)
    have hg (p) (hp : d1 x p ≤ C.L ^ P.oldOrder n + 1) (μ : Fin 4) := hgf (μ, p) (hb p hp μ)
    exact ThirdPairData.isUnitBoundAt_form (S := C.toScales) hβ₁ (hnear x hx hx₂) (hgauge x hx)
      hM' hc hg
  · exact (hs_plaq_sub_one_le_of_eq_expU (S := C.toScales) (by linarith)
      ((hgauge x hx).unitNorm_le x (by simp [d1_self]))
      fun b hb ↦ hgf b (bondsIn_mono hp hb)).trans
        (mul_le_mul_of_nonneg_right (hM₁ x hx).2 hsq)
  · exact (hs_plaq_sub_one_le_of_eq_expU (S := C.toScales) (by linarith)
      ((hnear x hx hx₂).unitNorm_le x (by simp [d1_self]))
      fun b hb ↦ hconf b (bondsIn_mono hp hb)).trans
        (mul_le_mul_of_nonneg_right (hM₁ x hx).2 hsq)
  · exact (hI.norm_transition_sub_one_le hU hG hL h1 heMc h𝒳 hY hD hT hv hβ₀ hβ hβ₁ ht₀ ht he hx
      hx₁ (siteNbhd_mono Subset.rfl (by simp only [mul_assoc]; omega) hx₂)).trans hM₀

end Bounds

variable (N) in
/-- **`prop:third-pair`(iii)** (Core): there are numbers `K` and `ρ`, which depend on `N` only, such
that inputs with the bound `e ≤ ρ` in the unit `a_h` give `R = e^{ia₀T''}` and `U_R = e^{ia₀A_R}` on
the bonds of `K₂`, the bounds of `A_R`, `T''` and `A''` with their first differences and the modulus
of these by `K e` in this unit, the plaquettes of `U_R` and `R` within `K e (a₀/a_h)²` of the
identity, and `ϖ` within `K e` of the identity between the two gauges. -/
theorem exists_isThirdPairBounded [NeZero N] : ∃ K > 0, ∃ ρ > 0, ∀ {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ} {G : GaugeGroup N} {β β' t e : ℝ}
    {W₁ : Config N C.size} {y₁ S₀ T₁ A : Form1 N C.size}
    {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {D : ThirdPairData N C.toScales}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
    ℓ.IsThirdPairInput P 𝒳 Y G eMc β e W₁ y₁ S₀ T₁ D → IsGField G D.base → G.LieInput →
    4 ≤ C.L → 14 ≤ C.L ^ eMc → eMc + 2 ≤ C.eM → ℓ.AreSmallOld P.toOperationParams 𝒳 →
    Cubes.IsUnionOfComponents 𝒳 Y → ℓ.IsThirdPairData P 𝒳 Y eMc v A D →
    ℓ.IsThirdPairNear P 𝒳 Y T₁ D → ℓ.IsSecondBoxes P 𝒳 Y β' t D.base h₀ v A →
    0 ≤ β → β ≤ β' → β ≤ 1 → 0 ≤ t → C.spacing (P.oldOrder n) / C.spacing n * t ≤ e → e ≤ ρ →
    ℓ.IsThirdPairBounded P 𝒳 Y eMc β (K * e) T₁ D := by
  obtain ⟨K, hK, ρ, hρ, key⟩ := ThirdPairData.exists_isUnitBoundAt_fieldForm N
  set M := 30000 * K + 2432 with hM
  have hM₀ : 2432 ≤ M := by rw [hM]; linarith
  refine ⟨70 * M, by positivity, min (ρ / 30000) (1 / (20000 * M)), by positivity,
    fun {C n ℓ P 𝒳 Y eMc G β β' t e W₁ y₁ S₀ T₁ A v D h₀} hI hU hG hL h1 heMc h𝒳 hY hD hT hv hβ₀
      hβ hβ₁ ht₀ ht he ↦ ?_⟩
  have he₀ : 0 ≤ e :=
    (mul_nonneg (div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le) ht₀).trans ht
  have heρ : 30000 * e ≤ ρ := by linarith [he.trans (min_le_left _ _)]
  have heM : M * e ≤ 1 / 20000 := by
    have h := mul_le_mul_of_nonneg_left (he.trans (min_le_right _ _)) (by linarith : 0 ≤ M)
    rwa [show M * (1 / (20000 * M)) = 1 / 20000 by field_simp] at h
  have he₁ : e ≤ 1 / 20000 := by nlinarith
  have heM₂ : 2432 * e ≤ M * e := mul_le_mul_of_nonneg_right hM₀ he₀
  rw [mul_assoc]
  refine hI.isThirdPairBounded_of_zone hU hG hL h1 heMc h𝒳 hY hD hT hv hβ₀ hβ hβ₁ ht₀ ht he₁ heM₂
    (by linarith) (by linarith) fun x hx hx₁ hx₂ ↦ ?_
  obtain ⟨⟨z₁, z₂, z₃⟩, z₄, z₅, z₆⟩ := hI.zone_input hU hG hL h1 heMc h𝒳 hY hD hT hv hβ₀ hβ hβ₁ ht₀
    ht he₁ hx hx₁ hx₂
  obtain ⟨r₁, r₂⟩ := key hβ₁ heρ hD.isSmoothCutoff z₁ z₂ z₃ z₄ z₅ z₆
  have : K * (30000 * e) ≤ M * e := by rw [hM]; linarith
  exact ⟨r₁ x (by simp [d1_self]), r₂.mono this this⟩

/-- **`T''` has its values in `𝔤^c`** (Core, `prop:third-pair`(iii)): there is a number `ρ`, which
depends on `G` only, such that this holds on the bonds of `K₂` if the bounds of (iii) hold with
`M ≤ ρ`, if `T₁` has its values in `𝔤^c`, and if `c₁`, `k₁` and `κ₁` have theirs in the group
generated by `G^c` and `G`. -/
theorem exists_nearForm_mem_lieC [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier] :
    ∃ ρ > 0, ∀ {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ} {β β' t e M : ℝ}
    {W₁ : Config N C.size} {y₁ S₀ T₁ A : Form1 N C.size}
    {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {D : ThirdPairData N C.toScales}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
    ℓ.IsThirdPairInput P 𝒳 Y G eMc β e W₁ y₁ S₀ T₁ D → 4 ≤ C.L → 14 ≤ C.L ^ eMc → eMc + 2 ≤ C.eM →
    ℓ.AreSmallOld P.toOperationParams 𝒳 → Cubes.IsUnionOfComponents 𝒳 Y →
    ℓ.IsThirdPairData P 𝒳 Y eMc v A D → ℓ.IsThirdPairNear P 𝒳 Y T₁ D →
    ℓ.IsSecondBoxes P 𝒳 Y β' t D.base h₀ v A → 0 ≤ t →
    C.spacing (P.oldOrder n) / C.spacing n * t ≤ e → e ≤ 1 / 1024 →
    ℓ.IsThirdPairBounded P 𝒳 Y eMc β M T₁ D → M ≤ ρ →
    (∀ b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y), T₁ b.1 b.2 ∈ G.lieC ∧
      D.third b.1 b.2 ∈ G.complexified ⊔ G.carrier) →
    (∀ x ∈ ℓ.thirdSurface P 𝒳 Y, D.frameGauge x ∈ G.complexified ⊔ G.carrier ∧
      D.nearGauge x ∈ G.complexified ⊔ G.carrier) →
    ∀ b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y),
      D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n) b.1 b.2 ∈ G.lieC := by
  have hG := G.lieInput_of_compactSpace
  obtain ⟨δ, hδ, hlog⟩ := Metric.eventually_nhds_iff.1 (G.eventually_logM_mem_lieC_of_mem_sup)
  replace hlog {V : GLN} (hV : V ∈ G.complexified ⊔ G.carrier) (h : ‖(V : Mat) - 1‖ < δ) :
      LogM (V : Mat) ∈ G.lieC := hlog (by rwa [dist_eq_norm]) V hV rfl
  have smul {X : Mat} (c : ℂ) (hX : X ∈ G.lieC) : c • X ∈ G.lieC :=
    (GaugeGroup.lieCSubmodule hG).smul_mem c hX
  refine ⟨min (δ / 4) (1 / 4), by positivity,
    fun {C n ℓ P 𝒳 Y eMc β β' t e M W₁ y₁ S₀ T₁ A v D h₀} hI hL h1 heMc h𝒳 hY hD hT hv ht₀ ht he hB
      hM hc hk b hb ↦ ?_⟩
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h1 heMc
  obtain ⟨m₁, m₂⟩ := mem_bondsIn.1 hb
  have step := dinf_self_add_unit b.2 b.1
  by_cases h : b.2 ∈ siteNbhd D.hole (5 * C.L ^ eMc * C.L ^ P.oldOrder n) ∧
      b.2 + unit _ b.1 ∈ siteNbhd D.hole (5 * C.L ^ eMc * C.L ^ P.oldOrder n)
  · rw [ThirdPairData.nearForm, ite_eq_left h]
    exact (hc b hb).1
  have h₁ : b.2 ∉ siteNbhd D.hole ((5 * C.L ^ eMc - 4) * C.L ^ P.oldOrder n) := fun h₁ ↦
    h ⟨siteNbhd_mono Subset.rfl (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) h₁,
      mem_siteNbhd_of_dinf_le h₁ step (by simp only [tsub_mul, mul_assoc]; omega)⟩
  rw [hI.nearForm_eq_fieldForm h𝒳 hD hT (by linarith) hb]
  by_cases h₂ : b.2 ∈ siteNbhd D.hole (7 * C.L ^ eMc * C.L ^ P.oldOrder n)
  · have hM₁ : M ≤ δ / 4 := hM.trans (min_le_left _ _)
    have hM₂ : M ≤ 1 / 4 := hM.trans (min_le_right _ _)
    -- the values of `t`
    have hgauge (x) (hx : x ∈ ℓ.thirdSurface P 𝒳 Y) (hx' : dinf b.2 x ≤ 1) :
        D.gauge x ∈ G.complexified ⊔ G.carrier := by
      have hx₁ := notMem_siteNbhd_of_dinf_le (l := (4 * C.L ^ eMc + 5) * C.L ^ P.oldOrder n) h₁ hx'
        (by simp only [tsub_mul, add_mul, mul_assoc]; omega)
      have hϖ := hB.transition_le x hx hx₁
        (mem_siteNbhd_of_dinf_le h₂ hx' (by simp only [mul_assoc]; omega))
      have hbox : D.boxGauge x ∈ G.complexified ⊔ G.carrier :=
        Subgroup.mem_sup_right (hD.boxGauge_mem hv.gauge_mem x)
      have hf := inv_mem (hk x hx).1
      have hϖG : D.transition x ∈ G.complexified ⊔ G.carrier :=
        mul_mem (mul_mem hbox hf) (hk x hx).2
      rw [ThirdPairData.gauge_of_notMem (fun h ↦ hx₁ (subset_siteNbhd _ _ h))
        fun _ ↦ hϖ.trans_lt (by linarith)]
      refine mul_mem (mul_mem (Subgroup.mem_sup_left
        (Subgroup.subset_closure ⟨_, ?_, rfl⟩)) hbox) hf
      rw [ThirdPairData.twist, ThirdPairData.logTransition, ← neg_smul]
      exact smul _ (smul _ (hlog hϖG (by linarith)))
    rw [ThirdPairData.fieldForm]
    refine smul _ (smul _ (hlog (mul_mem (mul_mem (hgauge _ m₁ (by simp)) (hc b hb).2)
      (inv_mem (hgauge _ m₂ step))) ?_))
    have hN := (mul_norm_le_unitNorm (U := 1) (C.spacing_pos _).le b.1).trans
      ((hB.nearForm_le b.2 m₁ (siteNbhd_mono Subset.rfl (by simp only [mul_assoc]; omega)
        h₂)).unitNorm_le b.2 (by simp [d1_self]))
    have hN' := (mul_le_mul_of_nonneg_right (C.spacing_monotone (P.oldOrder n).zero_le)
      (norm_nonneg _)).trans hN
    rw [hB.config_eq b hb, expU_val]
    have hZ : ‖(Complex.I * (C.spacing 0 : ℂ)) •
        D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n) b.1 b.2‖ ≤ M := by
      rwa [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (C.spacing_pos 0).le]
    have hE := (abs_le.1 (Real.abs_exp_sub_one_le ((abs_of_nonneg (norm_nonneg _)).trans_le
      (hZ.trans (by linarith))))).2
    rw [abs_of_nonneg (norm_nonneg _)] at hE
    linarith [BakerCampbellHausdorff.norm_exp_sub_one_le ℂ ((Complex.I * (C.spacing 0 : ℂ)) •
      D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n) b.1 b.2)]
  · obtain ⟨c₁, c₃, c₂⟩ := hI.config_eq_expU_frameForm hG h𝒳 hY hD hv ht₀ ht he hb
      (fun h ↦ h₂ (siteNbhd_mono Subset.rfl (by simp only [tsub_mul, mul_assoc]; omega) h))
      (notMem_siteNbhd_of_dinf_le h₂ step (by simp only [tsub_mul, mul_assoc]; omega))
    rwa [ThirdPairData.fieldForm_eq_of_config_eq c₂ c₁]

end IsThirdPairInput

end Label

end CoreLean.WilsonLoop

end
