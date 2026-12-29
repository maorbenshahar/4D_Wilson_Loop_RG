module

public import CoreLean.WilsonLoop.Core.BoxShellWeight
public import CoreLean.WilsonLoop.Core.ThirdPairContinuation

/-!
# The third pair on the set `𝒲₂`

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:third-pair`(v), and the difference of the
currents in (vi): at the sites of `𝒲₂` in the layer `j ≤ h` of the sequence of the label, and at
those of the domain within `M_c a_h` of `𝒲₂`, the form `A''` with `R = e^{ia₀A''}U_R` is
`Ad_{w̃}^{-1}𝔗` with `e^{ia₀𝔗} = e^{ia₀Ad_{w''}^{-1}ℋ'}e^{ia₀ℋ''}`, and it is small with the rate
`λ_j` of the conclusions of `prop:third-inside` (`Label.IsThirdPairInside`).

## Main definitions

* `Label.thirdNear`: the sites of the domain in `𝒲₂` or within `5M_c a_h` of it.

## Main statements

* `Label.IsThirdPairInside.eqOnBondsIn`: `U_R = U_{h,1/2}^{w̃⁻¹}`, `R = e^{ia₀A''}U_R` and
  `A'' = Ad_{w̃}^{-1}𝔗` on the bonds of this set.
* `Label.IsThirdPairInside.isUnitBoundAt_form`: the bounds of `A''` with the rate `λ_j`.
* `Label.IsThirdPairInside.hs_plaq_config_sub_le`: the plaquettes of `R` and of `U_R`.
* `Label.IsThirdPairInside.current_config_eq`: `𝕁_R = J(U_R) + D^*DA'' + 𝐅(U_R, A'')` with the bound
  of the remainder.
* `Label.IsThirdPairInside.pow_mul_norm_current_config_sub_le`,
  `Label.IsThirdPairInside.norm_current_config_sub_le_of_mem`: the currents of `R` and of `U_R`.
* `Label.IsThirdPairInside.isThirdPairNear`: the relations next to the surface.

## Implementation notes

* **The larger set of sites.**  The first differences at a site of `𝒲₂`, and the plaquettes there,
  read bonds which cross the surface.  There `U_R = e^{ia₀ℋ'''}`, which is `U_{h,1/2}^{w̃⁻¹}` by the
  third relation of `eq:third-inside`; so the relations of (v) hold on both sides of the surface.
* **Constants.**  The Core has one number `C₃₂`, which depends on `L` and `G`.  Here the constants
  are explicit in `L` and `N`.  The layers of the corners of a plaquette differ by one at most,
  which costs a factor `L^16`.

## References

* Core, `prop:third-pair`(v), (vi), `prop:third-inside`, `eq:third-inside-bounds`.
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
  {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N C.size}
  {D : ThirdPairData N C.toScales} {G : GaugeGroup N} {β e α : ℝ} {cr : Config N C.size}
  {H₁ H₂ : Form1 N C.size}

namespace Label

variable (ℓ P 𝒳 Y) in
/-- The sites of the domain `Y₁` in `𝒲₂` or within `5M_c a_h` of it, where `t = (w'w''w̃)⁻¹`. -/
def thirdNear (eMc : ℕ) : Finset (Site C.size) :=
  (C.pi n ℓ.ord_le).unionSites Y ∩
    siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (5 * C.L ^ eMc * C.L ^ P.oldOrder n)

/-- The sites within `3a_h` of a site within `M_c a_h` of `𝒲₂` lie in the set of the relations. -/
theorem mem_thirdNear_of_dinf_le (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hL : 4 ≤ C.L) (h14 : 14 ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) {x z : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y)
    (hx' : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (C.L ^ eMc * C.L ^ P.oldOrder n))
    (hz : dinf x z ≤ 3 * C.L ^ P.oldOrder n) : z ∈ ℓ.thirdNear P 𝒳 Y eMc := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  refine mem_inter.2 ⟨(mem_inter.1 (h𝒳.mem_thirdBox_of_dinf_le hY hx hx' (by omega))).1, ?_⟩
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx'
  refine mem_siteNbhd.2 ⟨w, hw, (dinf_triangle z x w).trans ?_⟩
  rw [dinf_comm z x, mul_assoc]
  omega

/-- A site of the relations and its nearest neighbours lie in the geometric box. -/
theorem mem_thirdBoxRegion_of_near (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hL : 4 ≤ C.L) (h14 : 14 ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) {x z : Site C.size} (hx : x ∈ ℓ.thirdNear P 𝒳 Y eMc)
    (hz : dinf x z ≤ 1) : z ∈ ℓ.thirdBoxRegion P 𝒳 Y := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  exact h𝒳.mem_thirdBox_of_dinf_le hY (mem_inter.1 hx).1 (mem_inter.1 hx).2
    (by rw [mul_assoc]; omega)

/-- The geometric box contains the set of the relations. -/
theorem thirdNear_subset_thirdBoxRegion (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hL : 4 ≤ C.L) (h14 : 14 ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) : ℓ.thirdNear P 𝒳 Y eMc ⊆ ℓ.thirdBoxRegion P 𝒳 Y :=
  fun _ hx ↦ mem_thirdBoxRegion_of_near h𝒳 hY hL h14 heMc hx (by simp)

/-- The Core names all of `Y_h^-` in `prop:third-pair`. By the convention after
`def:successive-sequences` we read the interior bounds inside `W⁺` (MathePhysics#87). -/
theorem thirdNear_subset_thirdBoxInner (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hL : 4 ≤ C.L) (h14 : 14 ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) : ℓ.thirdNear P 𝒳 Y eMc ∩ ℓ.supportPlus ⊆
      ℓ.thirdBoxInner P 𝒳 Y := fun x hx ↦ by
  obtain ⟨hx, hs⟩ := mem_inter.1 hx
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  obtain ⟨h₁, h₂⟩ := mem_inter.1 hx
  refine h𝒳.mem_thirdBoxInner hY h₁ h₂ (fun _ ↦ hs) ?_
  rw [mul_assoc]
  omega

theorem thirdBoxInner_subset_thirdBox : ℓ.thirdBoxInner P 𝒳 Y ⊆ ℓ.thirdBox P 𝒳 Y :=
  filter_subset _ _

/-- The set `K₂` lies in `Y_h^-`. -/
theorem thirdSurface_subset_thirdBoxInner (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) :
    ℓ.thirdSurface P 𝒳 Y ⊆ ℓ.thirdBoxInner P 𝒳 Y := fun x hx ↦ by
  obtain ⟨h₁, h₂⟩ := mem_inter.1 hx
  obtain ⟨⟨w, hw, hxw⟩, -⟩ := mem_chainStrip.1 h₂
  exact h𝒳.mem_thirdBoxInner hY h₁ (mem_siteNbhd.2 ⟨w, hw, hxw⟩)
    (fun h ↦ (disjoint_left.1 h𝒳.disjoint_thirdSurface_chainNbhd_one hx h).elim) (by omega)

/-- The third relation of `eq:third-inside` on the bonds of `K₂`. -/
theorem IsThirdPairInside.half_eq_of_thirdSurface
    (hI : ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) : EqOnBondsIn (ℓ.thirdSurface P 𝒳 Y) D.half
      ((expMul (C.spacing 0 : ℂ) D.surfaceForm 1).gauge D.surfaceGauge) :=
  hI.half_eq.mono fun _ hx ↦ mem_sdiff.2 ⟨thirdBoxInner_subset_thirdBox
    (thirdSurface_subset_thirdBoxInner h𝒳 hY hx),
      disjoint_left.1 h𝒳.disjoint_thirdSurface_chainNbhd_one hx⟩

/-- **The relations next to the surface of `𝒲₂`** which `prop:third-pair`(ii), (iii) read: the one
of `c₁` from `prop:third-configuration`(iv), and the one of `U_{h,1/2}` from `eq:third-inside`. -/
theorem IsThirdPairInside.isThirdPairNear (hI : ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D)
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    {T₁ : Form1 N C.size} (hT : EqOnBondsIn (ℓ.thirdSurface P 𝒳 Y) D.third
      ((expMul (C.spacing 0 : ℂ) T₁ 1).gauge D.nearGauge)) : ℓ.IsThirdPairNear P 𝒳 Y T₁ D :=
  ⟨hT, (hI.half_eq_of_thirdSurface h𝒳 hY).mono inter_subset_left⟩

namespace IsThirdPairInside

section

variable (hI : ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D) (hD : ℓ.IsThirdPairData P 𝒳 Y eMc v A D)
  (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
  (hL : 4 ≤ C.L) (h14 : 14 ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM)
include hI hD h𝒳 hY hL h14 heMc

omit hD in
/-- The fields on the bonds of the relations are small in the lattice unit. -/
private theorem spacing_mul_norm_le (he₀ : 0 ≤ e) {x : Site C.size}
    (hx : x ∈ ℓ.thirdNear P 𝒳 Y eMc) (μ : Fin 4) :
    C.spacing 0 * ‖H₁ μ x‖ ≤ e ∧ C.spacing 0 * ‖H₂ μ x‖ ≤ e := by
  by_cases hs : x ∈ ℓ.supportPlus
  swap
  · have key {z} (hz : dinf x z ≤ 1) := mem_thirdBoxRegion_of_near h𝒳 hY hL h14 heMc hx hz
    have hz := notMem_Ω_one_of_notMem_bondsIn_supportPlus (ℓ := ℓ) (b := (μ, x))
      (fun h ↦ hs (mem_bondsIn.1 h).1)
    obtain ⟨h₁, h₂⟩ := hI.forms_zero (μ, x) (mem_bondsIn.2
      ⟨mem_sdiff.2 ⟨key (by simp), hz.1⟩, mem_sdiff.2 ⟨key (dinf_self_add_unit x μ), hz.2⟩⟩)
    simpa [h₁, h₂] using he₀
  have hx' := thirdNear_subset_thirdBoxInner h𝒳 hY hL h14 heMc (mem_inter.2 ⟨hx, hs⟩)
  have h₁ := (hI.inner_le x hx').unitNorm_le x (by simp [d1_self])
  have h₂ := (hI.real_le x hx').unitNorm_le x (by simp [d1_self])
  have hle : oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e ≤ e :=
    mul_le_of_le_one_left he₀ (oldLayerDecay_le_one C.toScales _ _)
  have h₀ : C.spacing 0 ≤ C.spacing (ℓ.toDomainSeq.toDomSeq.sc x) :=
    C.spacing_monotone (Nat.zero_le _)
  have hj := (C.spacing_pos (ℓ.toDomainSeq.toDomSeq.sc x)).le
  exact ⟨(mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)).trans
      (((mul_norm_le_unitNorm hj μ).trans h₁).trans hle),
    (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)).trans
      (((mul_norm_le_unitNorm hj μ).trans h₂).trans hle)⟩

omit hL h14 heMc hY hI h𝒳 in
/-- **`t = (w'w''w̃)⁻¹`** in `𝒲₂` and within `5M_c a_h` of it (Core, `eq:third-pair`,
`eq:third-pair-gauge`). -/
theorem _root_.CoreLean.WilsonLoop.Label.IsThirdPairData.gauge_eq_coreGauge {x : Site C.size}
    (hx : x ∈ ℓ.thirdNear P 𝒳 Y eMc) :
    D.gauge x = (D.innerGauge x * D.realGauge x * D.coreGauge x)⁻¹ := by
  by_cases h : x ∈ D.hole
  · rw [ThirdPairData.gauge, ite_eq_left h]
  · have hc : x ∉ D.core := fun h' ↦ h <| by
      rw [hD.hole_eq]
      rw [hD.core_eq] at h'
      obtain ⟨X, hX, hxX⟩ := mem_chainNbhd.1 h'
      exact mem_chainNbhd.2 ⟨X, hX, oldNbhd_mono (by norm_num) hxX⟩
    have hx' := (mem_inter.1 hx).2
    rw [← hD.hole_eq] at hx'
    rw [ThirdPairData.gauge_eq_nearGauge_inv hD.isSmoothCutoff hx' hc, ThirdPairData.nearGauge,
      ThirdPairData.coreGauge, ite_eq_right hc]

/-- **`U_R = U_{h,1/2}^{w̃⁻¹}`** on the bonds of the domain in `𝒲₂` or within `5M_c a_h` of it
(Core, `prop:third-pair`, `eq:third-inside`). -/
theorem gaugeField_eq : EqOnBondsIn (ℓ.thirdNear P 𝒳 Y eMc) D.gaugeField
    (D.half.gauge fun z ↦ (D.coreGauge z)⁻¹) := by
  intro b hb
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  have box {x} (hx : x ∈ ℓ.thirdNear P 𝒳 Y eMc)
      (hn : x ∉ ℓ.chainNbhd P.toOperationParams 𝒳 1) : x ∈ ℓ.thirdBox P 𝒳 Y := by
    have hr := thirdNear_subset_thirdBoxRegion h𝒳 hY hL h14 heMc hx
    exact mem_inter.2 ⟨hr, h𝒳.mem_supportPlus_of_mem_thirdBoxRegion hr hn⟩
  by_cases h : b.2 ∈ D.hole ∧ b.2 + unit _ b.1 ∈ D.hole
  · rw [ThirdPairData.gaugeField, ite_eq_left h]
  -- a bond with an end outside `𝒲₂` has no end in `𝒲₁`
  have out {x z : Site C.size} (hx : x ∉ D.hole) (hz : dinf z x ≤ 1) :
      z ∉ ℓ.chainNbhd P.toOperationParams 𝒳 1 := fun h' ↦ by
    rw [hD.hole_eq] at hx
    have := h𝒳.chainWidth_lt_dinf h' hx
    omega
  have h₃ : b.2 ∉ ℓ.chainNbhd P.toOperationParams 𝒳 1 ∧
      b.2 + unit _ b.1 ∉ ℓ.chainNbhd P.toOperationParams 𝒳 1 := by
    rcases not_and_or.1 h with h' | h'
    · exact ⟨out h' (by simp), out h' (by rw [dinf_comm]; exact dinf_self_add_unit _ _)⟩
    · exact ⟨out h' (dinf_self_add_unit _ _), out h' (by simp)⟩
  have hx' := (mem_inter.1 h₁).2
  rw [← hD.hole_eq] at hx'
  have r₅ : 5 * C.L ^ eMc * C.L ^ P.oldOrder n ≤ 6 * C.L ^ eMc * C.L ^ P.oldOrder n :=
    Nat.mul_le_mul_right _ (by omega)
  have r₈ : 5 * C.L ^ eMc * C.L ^ P.oldOrder n ≤ 8 * C.L ^ eMc * C.L ^ P.oldOrder n :=
    Nat.mul_le_mul_right _ (by omega)
  have hθ := hD.isHoleCutoff.eq_one _ (siteNbhd_mono Subset.rfl r₅ hx')
  rw [ThirdPairData.gaugeField, ite_eq_right h, ite_eq_left (Or.inl (siteNbhd_mono Subset.rfl
      (r₈.trans_eq hD.radius_eq.symm) hx')), Config.gauge,
    hI.half_eq b (mem_bondsIn.2 ⟨mem_sdiff.2 ⟨box h₁ h₃.1, h₃.1⟩,
      mem_sdiff.2 ⟨box h₂ h₃.2, h₃.2⟩⟩),
    Config.gauge, expMul, ThirdPairData.coreGauge, ThirdPairData.coreGauge, hD.core_eq,
    ite_eq_right h₃.1, ite_eq_right h₃.2, Pi.one_apply, Pi.one_apply]
  simp only [ThirdPairData.gaugeForm, Pi.add_apply, scaleForm_apply, hθ, sub_self,
    Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul]
  group

/-- `R` over `U_{h,1/2}` on the bonds of the domain in `𝒲₂` or within `5M_c a_h` of it. -/
theorem config_eq_gauge : EqOnBondsIn (ℓ.thirdNear P 𝒳 Y eMc) D.config
    (((expMul (C.spacing 0 : ℂ) H₁ ((expMul (C.spacing 0 : ℂ) H₂ D.half).gauge
      D.realGauge)).gauge fun z ↦ (D.realGauge z)⁻¹).gauge fun z ↦ (D.coreGauge z)⁻¹) := by
  intro b hb
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  have hb' : b ∈ bondsIn (ℓ.thirdBoxRegion P 𝒳 Y) := bondsIn_mono
    (thirdNear_subset_thirdBoxRegion h𝒳 hY hL h14 heMc) hb
  refine D.config_eq_gauge (hD.gauge_eq_coreGauge h₁) (hD.gauge_eq_coreGauge h₂) ?_
  rw [hI.eq_on_region.1 b hb', Config.gauge, Config.gauge, expMul, expMul,
    hI.eq_on_region.2 b hb']

/-- **`R = e^{ia₀B}U_{h,1/2}^{w̃⁻¹}` with `B = Ad_{w̃}^{-1}𝔗`** (Core, `prop:third-pair`(v)). -/
theorem config_eq_expMul (he : e < 1 / 4) (he₀ : 0 ≤ e) :
    EqOnBondsIn (ℓ.thirdNear P 𝒳 Y eMc) D.config
      (expMul (C.spacing 0 : ℂ) (D.insideForm H₁ H₂)
        (D.half.gauge fun z ↦ (D.coreGauge z)⁻¹)) := by
  intro b hb
  obtain ⟨s₁, s₂⟩ := spacing_mul_norm_le hI h𝒳 hY hL h14 heMc he₀ (mem_bondsIn.1 hb).1 b.1
  rw [D.config_eq_expMul_insideForm hI.realGauge_mem
      (config_eq_gauge hI hD h𝒳 hY hL h14 heMc b hb) (gaugeField_eq hI hD h𝒳 hY hL h14 heMc b hb)
      (s₁.trans_lt he) (s₂.trans_lt he), expMul, gaugeField_eq hI hD h𝒳 hY hL h14 heMc b hb]

omit hD in
/-- The field `Ad_{w̃}^{-1}𝔗` is bounded at the sites of the domain within `M_c a_h` of `𝒲₂`. -/
private theorem isUnitBoundAt_insideForm [NeZero N] (hh : IsGField G D.half) (hβ₁ : β ≤ 1)
    (he : e ≤ 1 / 1536) (he₀ : 0 ≤ e) {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y)
    (hx' : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (C.L ^ eMc * C.L ^ P.oldOrder n)) :
    IsUnitBoundAt C.toScales (D.half.gauge fun z ↦ (D.coreGauge z)⁻¹) (D.insideForm H₁ H₂)
      (ℓ.toDomainSeq.toDomSeq.sc x) (C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) β x
      (125 * (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e))
      (125 * (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e)) := by
  have hnear {z} := mem_thirdNear_of_dinf_le (z := z) h𝒳 hY hL h14 heMc hx hx'
  have h₀ : 0 < C.L ^ P.oldOrder n := pow_pos C.L_pos _
  have reg := thirdNear_subset_thirdBoxRegion h𝒳 hY hL h14 heMc
  rcases ℓ.supportPlus_or_layer_zero x with hs | hz
  swap
  · have hsc : ℓ.toDomainSeq.toDomSeq.sc x = 0 :=
      Nat.eq_zero_of_le_zero (DomainSeq.sc_le_of_notMem (hz x (by simp)))
    rw [hsc, pow_zero]
    have hd := oldLayerDecay_nonneg C.L (P.oldOrder n) 0
    have hbox (z) (h : dinf x z ≤ 1 + 2) : z ∈ ℓ.thirdBoxRegion P 𝒳 Y \ ℓ.Ω 1 :=
      mem_sdiff.2 ⟨reg (hnear (by omega)), hz z h⟩
    refine (isUnitBoundAt_zero _ _ _ _ _ _ (by positivity)).congr_form ?_
    intro p hp ν
    have hi := isInnerSite_of_forall_dinf_le hbox ((dinf_le_d1 x p).trans hp)
    exact ⟨(hI.insideForm_zero _ (hi ν).1).symm, fun μ ↦ (hI.insideForm_zero _ ((hi ν).2 μ)).symm⟩
  have hxi := thirdNear_subset_thirdBoxInner h𝒳 hY hL h14 heMc
    (mem_inter.2 ⟨hnear (z := x) (by simp), hs x (by simp)⟩)
  have hj := h𝒳.sc_label_le_oldOrder (thirdBoxInner_subset_thirdBox hxi)
  have hLj : C.L ^ ℓ.toDomainSeq.toDomSeq.sc x ≤ C.L ^ P.oldOrder n :=
    Nat.pow_le_pow_right C.L_pos hj
  have hle : oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e ≤ e :=
    mul_le_of_le_one_left he₀ (oldLayerDecay_le_one C.toScales _ _)
  refine (IsUnitBoundAt.gauge_iff fun z ↦ inv_mem
    (ThirdPairData.coreGauge_mem hI.surfaceGauge_mem z)).2 ?_
  refine isUnitBoundAt_twiceMovedForm hh hI.realGauge_mem hI.real_mem le_rfl hβ₁
    ((hI.inner_le x hxi).congr_config (fun p hp ↦ isInnerSite_of_forall_dinf_le (r := C.L ^
      P.oldOrder n) (fun z hz ↦ ?_) ((dinf_le_d1 x p).trans (hp.trans hLj))) hI.eq_on_region.2)
    (hI.real_le x hxi) (hle.trans he)
  exact reg (hnear (hz.trans (by omega)))

/-- **`A'' = Ad_{w̃}^{-1}𝔗`** on the bonds of the domain in `𝒲₂` or within `5M_c a_h` of it (Core,
`prop:third-pair`(v)). -/
theorem form_eq (he : e ≤ 1 / 1536) (he₀ : 0 ≤ e) :
    EqOnBondsIn (ℓ.thirdNear P 𝒳 Y eMc) D.form (D.insideForm H₁ H₂) := by
  intro b hb
  obtain ⟨s₁, s₂⟩ := spacing_mul_norm_le hI h𝒳 hY hL h14 heMc he₀ (mem_bondsIn.1 hb).1 b.1
  refine ThirdPairData.form_eq_of_config_eq ?_ (D.config_eq_expMul_insideForm hI.realGauge_mem
    (config_eq_gauge hI hD h𝒳 hY hL h14 heMc b hb) (gaugeField_eq hI hD h𝒳 hY hL h14 heMc b hb)
    (s₁.trans_lt (by linarith)) (s₂.trans_lt (by linarith)))
  have h₁ : C.spacing 0 * ‖AdF1 (fun z ↦ (D.realGauge z)⁻¹) H₁ b.1 b.2‖ ≤ e := by
    rwa [AdF1, G.opNorm_Ad (inv_mem (hI.realGauge_mem _))]
  have h := mul_norm_movedForm_le (S := C.toScales) le_rfl h₁ s₂ (he.trans (by norm_num))
    (he.trans (by norm_num))
  rw [ThirdPairData.insideForm, AdF1,
    G.opNorm_Ad (inv_mem (ThirdPairData.coreGauge_mem hI.surfaceGauge_mem _))]
  exact h.trans_lt (by linarith [Real.log_two_gt_d9])

omit hD in
/-- `Ad_{w̃}^{-1}𝔗` has its values in `𝔤^c` on these bonds. -/
theorem insideForm_mem (hG : G.LieInput) (he : e ≤ 1 / 1536) (he₀ : 0 ≤ e) :
    ∀ b ∈ bondsIn (ℓ.thirdNear P 𝒳 Y eMc), D.insideForm H₁ H₂ b.1 b.2 ∈ G.lieC := by
  intro b hb
  obtain ⟨s₁, s₂⟩ := spacing_mul_norm_le hI h𝒳 hY hL h14 heMc he₀ (mem_bondsIn.1 hb).1 b.1
  exact GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (GaugeGroup.carrier_le_lieCStabilizer
    (inv_mem (ThirdPairData.coreGauge_mem hI.surfaceGauge_mem _)))
    (twiceMovedForm_mem_lieC hG hI.realGauge_mem (hI.inner_mem_region b (bondsIn_mono
      (thirdNear_subset_thirdBoxRegion h𝒳 hY hL h14 heMc) hb))
      (GaugeGroup.lie_subset_lieC (hI.real_mem _ _)) (s₁.trans_lt (by linarith))
      (s₂.trans_lt (by linarith)))

/-- **`prop:third-pair`(v), the relations** (Core): on the bonds of the domain in `𝒲₂` or within
`5M_c a_h` of it, `U_R = U_{h,1/2}^{w̃⁻¹}`, `R = e^{ia₀A''}U_R` and `A'' = Ad_{w̃}^{-1}𝔗` with
`e^{ia₀𝔗} = e^{ia₀Ad_{w''}^{-1}ℋ'}e^{ia₀ℋ''}`. -/
theorem eqOnBondsIn (he : e ≤ 1 / 1536) (he₀ : 0 ≤ e) :
    EqOnBondsIn (ℓ.thirdNear P 𝒳 Y eMc) D.gaugeField (D.half.gauge fun z ↦ (D.coreGauge z)⁻¹) ∧
      EqOnBondsIn (ℓ.thirdNear P 𝒳 Y eMc) D.config
        (expMul (C.spacing 0 : ℂ) D.form D.gaugeField) ∧
      EqOnBondsIn (ℓ.thirdNear P 𝒳 Y eMc) D.form (D.insideForm H₁ H₂) := by
  have h₁ := gaugeField_eq hI hD h𝒳 hY hL h14 heMc
  have h₂ := form_eq hI hD h𝒳 hY hL h14 heMc he he₀
  refine ⟨h₁, fun b hb ↦ ?_, h₂⟩
  rw [config_eq_expMul hI hD h𝒳 hY hL h14 heMc (by linarith) he₀ b hb, expMul, expMul, h₁ b hb,
    h₂ b hb]

/-- **`prop:third-pair`(v), the field `A''`** (Core): at the sites of `𝒲₂` in the domain, and at
those within `M_c a_h` of `𝒲₂`, in the layer `j` of the sequence of the label, `A''` is bounded,
with its first differences at `U_R` and their modulus, in the unit `a_j` by `125 λ_j e`. -/
theorem isUnitBoundAt_form [NeZero N] (hh : IsGField G D.half) (hβ₁ : β ≤ 1)
    (he : e ≤ 1 / 1536) (he₀ : 0 ≤ e) {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y)
    (hx' : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (C.L ^ eMc * C.L ^ P.oldOrder n)) :
    IsUnitBoundAt C.toScales D.gaugeField D.form
      (ℓ.toDomainSeq.toDomSeq.sc x) (C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) β x
      (125 * (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e))
      (125 * (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e)) := by
  have hnear {z} := mem_thirdNear_of_dinf_le (z := z) h𝒳 hY hL h14 heMc hx hx'
  have hj := h𝒳.sc_label_le_oldOrder_of_mem_region
    (thirdNear_subset_thirdBoxRegion h𝒳 hY hL h14 heMc (hnear (z := x) (by simp)))
  have h₀ : 0 < C.L ^ P.oldOrder n := pow_pos C.L_pos _
  have inner (p) (hp : d1 x p ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) :
      IsInnerSite (ℓ.thirdNear P 𝒳 Y eMc) p :=
    isInnerSite_of_forall_dinf_le (r := C.L ^ P.oldOrder n) (fun z hz ↦ hnear (hz.trans (by omega)))
      ((dinf_le_d1 x p).trans (hp.trans (Nat.pow_le_pow_right C.L_pos hj)))
  have hf := form_eq hI hD h𝒳 hY hL h14 heMc he he₀
  exact ((isUnitBoundAt_insideForm hI h𝒳 hY hL h14 heMc hh hβ₁ he he₀ hx hx').congr_form
    fun p hp ν ↦ ⟨(hf _ (inner p hp ν).1).symm, fun μ ↦ (hf _ ((inner p hp ν).2 μ)).symm⟩)
    |>.congr_config
      inner fun b hb ↦ (gaugeField_eq hI hD h𝒳 hY hL h14 heMc b hb).symm

/-- **`prop:third-pair`(v), the plaquettes** (Core): the plaquettes of `R` with a corner at a site
`x` of `𝒲₂` in the domain, in the layer `j`, differ from those of `U_R` by at most
`1250 L¹⁶ λ_j e (a₀/a_j)²`. -/
theorem hs_plaq_config_sub_le [NeZero N] (hh : IsGField G D.half) (hβ₁ : β ≤ 1)
    (he : e ≤ 1 / 64000) (he₀ : 0 ≤ e) (hα : 0 ≤ α) (hαN : √N * ((C.L : ℝ) ^ 2 * α) ≤ 1 / 512)
    (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α D.half) {x y : Site C.size} {μ ν : Fin 4} (hμν : μ ≠ ν)
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y ∩ ℓ.chainNbhd P.toOperationParams 𝒳 2)
    (hxy : x ∈ plaqCorners y μ ν) :
    hs (((plaq D.config μ ν y : GLN) : Mat) - ((plaq D.gaugeField μ ν y : GLN) : Mat)) ≤
      1250 * (C.L : ℝ) ^ 16 * (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e) *
        (C.spacing 0 / C.spacing (ℓ.toDomainSeq.toDomSeq.sc x)) ^ 2 := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  obtain ⟨hxY, hxW⟩ := mem_inter.1 hx
  have hy : y ∈ plaqCorners y μ ν := mem_plaqCorners_self _ _ _
  have hdxy : dinf x y ≤ 1 := dinf_le_one_of_mem_plaqCorners hμν hxy hy
  have hyY : y ∈ (C.pi n ℓ.ord_le).unionSites Y := (mem_inter.1
    (mem_thirdNear_of_dinf_le h𝒳 hY hL h14 heMc hxY (subset_siteNbhd _ _ hxW) (by omega))).1
  have hyW : y ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (C.L ^ eMc * C.L ^ P.oldOrder n) :=
    mem_siteNbhd.2 ⟨x, hxW, by rw [dinf_comm]; omega⟩
  have hsub : plaqCorners y μ ν ⊆ ℓ.thirdNear P 𝒳 Y eMc := fun z hz ↦
    mem_thirdNear_of_dinf_le h𝒳 hY hL h14 heMc hyY hyW
      ((dinf_le_one_of_mem_plaqCorners hμν hy hz).trans (by omega))
  have hw' (z) := inv_mem (ThirdPairData.coreGauge_mem hI.surfaceGauge_mem z)
  have hsc₁ := ℓ.sc_le_sc_add_one (hdxy.trans (Nat.one_le_pow _ _ C.L_pos))
  have hsc₂ := ℓ.sc_le_sc_add_one (x := y) (z := x) (by
    rw [dinf_comm]; exact hdxy.trans (Nat.one_le_pow _ _ C.L_pos))
  set i := ℓ.toDomainSeq.toDomSeq.sc y
  set j := ℓ.toDomainSeq.toDomSeq.sc x
  have hle : oldLayerDecay C.L (P.oldOrder n) i * e ≤ e :=
    mul_le_of_le_one_left he₀ (oldLayerDecay_le_one C.toScales _ _)
  have hB := (isUnitBoundAt_insideForm hI h𝒳 hY hL h14 heMc hh hβ₁ (he.trans (by norm_num)) he₀ hyY
    hyW).unitNorm_le y (by simp [d1_self])
  rcases ℓ.supportPlus_or_layer_zero x with hs | hz
  swap
  · have heq : EqOnBondsIn (plaqCorners y μ ν) D.config D.gaugeField := by
      intro b hb
      have hb' := bondsIn_mono hsub hb
      have hz' : plaqCorners y μ ν ⊆ ℓ.thirdBoxRegion P 𝒳 Y \ ℓ.Ω 1 := fun z h ↦
        mem_sdiff.2 ⟨thirdNear_subset_thirdBoxRegion h𝒳 hY hL h14 heMc (hsub h),
          hz z ((dinf_le_one_of_mem_plaqCorners hμν hxy h).trans (by norm_num))⟩
      rw [config_eq_gauge hI hD h𝒳 hY hL h14 heMc b hb',
        gaugeField_eq hI hD h𝒳 hY hL h14 heMc b hb', Config.gauge,
        hI.twice_eq b (bondsIn_mono hz' hb), Config.gauge]
    rw [plaq_congr_of_bondsIn heq (Subset.refl _), sub_self, SupportCont.hs_zero]
    have := oldLayerDecay_nonneg C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x)
    positivity
  have hp := hP.hs_plaq_le hα (fun z h ↦ thirdNear_subset_thirdBoxInner h𝒳 hY hL h14 heMc
    (mem_inter.2 ⟨hsub h, hs z ((dinf_le_one_of_mem_plaqCorners hμν hxy h).trans (by norm_num))⟩))
    fun z hz ↦ dinf_le_one_of_mem_plaqCorners hμν hy hz
  rw [plaq_congr_of_bondsIn (config_eq_expMul hI hD h𝒳 hY hL h14 heMc (by linarith) he₀) hsub,
    plaq_congr_of_bondsIn (gaugeField_eq hI hD h𝒳 hY hL h14 heMc) hsub]
  refine (hs_plaq_expMul_sub_plaq_le (Config.gauge_mem hh hw') (C.spacing_monotone (Nat.zero_le i))
    (by positivity) hαN (by linarith) ((hs_plaq_gauge_sub_one (hw' y) _ _ _).trans_le hp)
    hB).trans ?_
  have key := oldLayerDecay_mul_inv_spacing_pow_le C.toScales (P.oldOrder n) (k := 2) (by norm_num)
    hsc₁ hsc₂
  calc _ = 1250 * e * C.spacing 0 ^ 2 *
        (oldLayerDecay C.L (P.oldOrder n) i * (C.spacing i)⁻¹ ^ 2) := by ring
    _ ≤ 1250 * e * C.spacing 0 ^ 2 * ((C.L : ℝ) ^ 16 *
        (oldLayerDecay C.L (P.oldOrder n) j * (C.spacing j)⁻¹ ^ 2)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

omit hI hD hL h14 heMc h𝒳 hY in
/-- The star of a bond lies in every set which contains the sites near its first end. -/
theorem _root_.CoreLean.WilsonLoop.Label.mem_innerBondsIn_of_forall_dinf_le
    {Λ : Finset (Site C.size)} {x : Site C.size}
    (hx : ∀ z, dinf x z ≤ 3 * C.L ^ P.oldOrder n → z ∈ Λ) (μ : Fin 4) :
    (μ, x) ∈ innerBondsIn Λ := by
  have h₀ : 0 < C.L ^ P.oldOrder n := pow_pos C.L_pos _
  refine innerBondsIn_mono (fun z hz ↦ ?_) (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ)
  obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
  rw [mem_singleton.1 hw, dinf_comm] at hzw
  exact hx z (by omega)

omit hI hD hL h14 heMc h𝒳 hY in
/-- Three lattice steps contain the plaquettes in the star of an outgoing bond. -/
theorem _root_.CoreLean.WilsonLoop.Label.mem_innerBondsIn_of_three
    {Λ : Finset (Site C.size)} {x : Site C.size}
    (hx : ∀ z, dinf x z ≤ 3 → z ∈ Λ) (μ : Fin 4) : (μ, x) ∈ innerBondsIn Λ := by
  refine innerBondsIn_mono (fun z hz ↦ ?_) (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ)
  obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
  rw [mem_singleton.1 hw, dinf_comm] at hzw
  exact hx z (by omega)

omit hI hD hL h14 heMc h𝒳 hY in
/-- **The plaquettes in the star of a bond**, in the unit of its first end. -/
theorem _root_.CoreLean.WilsonLoop.Label.HasThirdPlaquettes.hs_plaq_star_le_of_three
    {U : Config N C.size} (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α U) (hα : 0 ≤ α)
    {x : Site C.size} (hx : ∀ z, dinf x z ≤ 3 → z ∈ ℓ.thirdBoxInner P 𝒳 Y)
    {μ ν : Fin 4} (hν : ν ≠ μ) {y : Site C.size}
    (hy : y ∈ ({x, x - unit _ ν} : Finset (Site C.size))) :
    hs (((plaq U ν μ y : GLN) : Mat) - 1) ≤ (C.L : ℝ) ^ 2 * α *
      (C.spacing 0 / C.spacing (ℓ.toDomainSeq.toDomSeq.sc x)) ^ 2 := by
  obtain ⟨h₁, h₂⟩ := mem_innerBondsIn.1 (mem_innerBondsIn_of_three hx μ) ν hν
  rcases mem_insert.1 hy with rfl | hy
  · exact hP.hs_plaq_le hα h₁ fun z hz ↦
      dinf_le_one_of_mem_plaqCorners hν (mem_plaqCorners_self _ _ _) hz
  · rw [mem_singleton.1 hy]
    exact hP.hs_plaq_le hα h₂ fun z hz ↦
      dinf_le_one_of_mem_plaqCorners hν (by simp [plaqCorners]) hz

omit hI hD hL h14 heMc h𝒳 hY in
/-- **The plaquettes in the star of a bond**, in the unit of its first end. -/
theorem _root_.CoreLean.WilsonLoop.Label.HasThirdPlaquettes.hs_plaq_star_le
    {U : Config N C.size} (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α U) (hα : 0 ≤ α)
    {x : Site C.size} (hx : ∀ z, dinf x z ≤ 3 * C.L ^ P.oldOrder n → z ∈ ℓ.thirdBoxInner P 𝒳 Y)
    {μ ν : Fin 4} (hν : ν ≠ μ) {y : Site C.size}
    (hy : y ∈ ({x, x - unit _ ν} : Finset (Site C.size))) :
    hs (((plaq U ν μ y : GLN) : Mat) - 1) ≤ (C.L : ℝ) ^ 2 * α *
      (C.spacing 0 / C.spacing (ℓ.toDomainSeq.toDomSeq.sc x)) ^ 2 := by
  have h₀ := pow_pos C.L_pos (P.oldOrder n)
  exact hP.hs_plaq_star_le_of_three hα (fun z hz ↦ hx z (by omega)) hν hy

/-- **`prop:third-pair`(v), the current** (Core): at the bonds whose first end `x` lies in `𝒲₂`, or
within `M_c a_h` of it, in the layer `j`, `𝕁_R = J(U_R) + D^*_{U_R}D_{U_R}A'' + 𝐅(U_R, A'')` with
`a_j³‖𝐅(U_R, A'')‖ ≤ 64000 N λ_j e`. -/
theorem current_config_eq [NeZero N] (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    (hh : IsGField G D.half) (hβ₁ : β ≤ 1) (he : e ≤ 1 / (6000 * √N)) (he₀ : 0 ≤ e) (hα : 0 ≤ α)
    (hαN : (C.L : ℝ) ^ 2 * α ≤ 1 / (512 * √N)) (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α D.half)
    {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y)
    (hx' : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (C.L ^ eMc * C.L ^ P.oldOrder n))
    (μ : Fin 4) :
    current (C.spacing 0 : ℂ) hG D.config μ x =
        current (C.spacing 0 : ℂ) hG D.gaugeField μ x +
          Ds2 (C.spacing 0 : ℂ) D.gaugeField (D1 (C.spacing 0 : ℂ) D.gaugeField D.form) μ x +
          currentRemainder (C.spacing 0 : ℂ) hG D.gaugeField D.form μ x ∧
      C.spacing (ℓ.toDomainSeq.toDomSeq.sc x) ^ 3 *
          ‖currentRemainder (C.spacing 0 : ℂ) hG D.gaugeField D.form μ x‖ ≤
        64000 * N * (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e) := by
  have hN : 1 ≤ √(N : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have he' : e ≤ 1 / 1536 := he.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hnear {z} := mem_thirdNear_of_dinf_le (z := z) h𝒳 hY hL h14 heMc hx hx'
  have hb := mem_innerBondsIn_of_forall_dinf_le (P := P) (@hnear) μ
  obtain ⟨h₁, h₂, h₃⟩ := eqOnBondsIn hI hD h𝒳 hY hL h14 heMc he' he₀
  have hw' (z) := inv_mem (ThirdPairData.coreGauge_mem hI.surfaceGauge_mem z)
  refine ⟨?_, ?_⟩
  · rw [current_congr_of_eqOnBondsIn _ hG h₂ hb, current_expMul]
    rfl
  rw [currentRemainder_congr_of_eqOnBondsIn _ hG h₁ h₃ hb]
  have h₀ := pow_pos C.L_pos (P.oldOrder n)
  rcases ℓ.supportPlus_or_layer_zero x with hs | hz
  swap
  · have hb' := mem_innerBondsIn_of_three (x := x) (Λ := ℓ.thirdBoxRegion P 𝒳 Y \ ℓ.Ω 1)
      (fun z h ↦ mem_sdiff.2 ⟨thirdNear_subset_thirdBoxRegion h𝒳 hY hL h14 heMc
        (hnear (by omega)), hz z h⟩) μ
    rw [currentRemainder_congr_of_eqOnBondsIn _ hG (.refl _ _) hI.insideForm_zero hb',
      currentRemainder_zero_right, Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]
    have := oldLayerDecay_nonneg C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x)
    positivity
  have hle : oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e ≤ e :=
    mul_le_of_le_one_left he₀ (oldLayerDecay_le_one C.toScales _ _)
  have hB := isUnitBoundAt_insideForm hI h𝒳 hY hL h14 heMc hh hβ₁ he' he₀ hx hx'
  refine (pow_mul_norm_currentRemainder_le hG hGc (Config.gauge_mem hh hw')
    (C.spacing_monotone (Nat.zero_le _)) (insideForm_mem hI h𝒳 hY hL h14 heMc hG he' he₀) hb
    (fun ν _ y hy ↦ hB.unitNorm_le y ?_) (fun ν hν y hy ↦
      (hs_plaq_gauge_sub_one (hw' y) _ _ _).trans_le
      (hP.hs_plaq_star_le_of_three hα (fun z hz ↦ thirdNear_subset_thirdBoxInner h𝒳 hY hL h14
        heMc (mem_inter.2 ⟨hnear (by omega), hs z hz⟩)) hν hy)) hαN ?_).trans_eq (by ring)
  · have h1 := Nat.one_le_pow (ℓ.toDomainSeq.toDomSeq.sc x) _ C.L_pos
    rcases mem_insert.1 hy with rfl | hy
    · simp [d1_self]
    · rw [mem_singleton.1 hy]
      exact (WalkLocal.d1_sub_unit_le _ _).trans h1
  · calc _ ≤ 125 * (1 / (6000 * √(N : ℝ))) := by linarith
      _ = 1 / (48 * √N) := by field_simp; norm_num

omit hL h14 heMc hY hD in
/-- **The current of the two moves over `U_{h,1/2}`** (Core, the proof of `prop:third-pair`(vi)) at
the bonds whose first end `x` lies with the sites within `3a_h` of it in `Y_h^-`, in the layer `j`:
the currents of `(e^{ia₀ℋ'}(e^{ia₀ℋ''}U_{h,1/2})^{w''})^{w''⁻¹}` and of `U_{h,1/2}` differ by at
most `(2 + 1024N) λ_j e a_j⁻³`. -/
private theorem pow_mul_norm_current_moved_half_sub_le_of_region
    [NeZero N] (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (hh : IsGField G D.half) (he : e ≤ 1 / (10240 * √N))
    (he₀ : 0 ≤ e) (hα : 0 ≤ α) (hαN : (C.L : ℝ) ^ 2 * α ≤ 1 / (1024 * √N))
    (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α D.half) {x : Site C.size}
    (hreg : ∀ z, dinf x z ≤ 3 * C.L ^ P.oldOrder n → z ∈ ℓ.thirdBoxRegion P 𝒳 Y)
    (hx : ∀ z, dinf x z ≤ 3 → z ∈ ℓ.thirdBoxInner P 𝒳 Y) (μ : Fin 4) :
    C.spacing (ℓ.toDomainSeq.toDomSeq.sc x) ^ 3 *
        ‖current (C.spacing 0 : ℂ) hG ((expMul (C.spacing 0 : ℂ) H₁ ((expMul (C.spacing 0 : ℂ) H₂
            D.half).gauge D.realGauge)).gauge fun z ↦ (D.realGauge z)⁻¹) μ x -
          current (C.spacing 0 : ℂ) hG D.half μ x‖ ≤
      (2 + 1024 * N) *
        (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e) := by
  have hbox {z} (hz : dinf x z ≤ 3 * C.L ^ P.oldOrder n) := hreg z hz
  have hb : (μ, x) ∈ innerBondsIn (ℓ.thirdBoxRegion P 𝒳 Y) :=
    mem_innerBondsIn_of_forall_dinf_le (P := P) (fun _ ↦ hbox) μ
  have h₀ : 0 < C.L ^ P.oldOrder n := pow_pos C.L_pos _
  have hxi := hx x (by simp)
  have hle : oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e ≤ e :=
    mul_le_of_le_one_left he₀ (oldLayerDecay_le_one C.toScales _ _)
  have ball {ν : Fin 4} {y : Site C.size} (hy : y ∈ ({x, x - unit _ ν} : Finset (Site C.size))) :
      d1 x y ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc x := by
    rcases mem_insert.1 hy with rfl | hy
    · simp [d1_self]
    · rw [mem_singleton.1 hy]
      exact (WalkLocal.d1_sub_unit_le _ _).trans (Nat.one_le_pow _ _ C.L_pos)
  have hB := (hI.inner_le x hxi).congr_config (fun p hp ↦ isInnerSite_of_forall_dinf_le
    (r := C.L ^ P.oldOrder n) (fun z hz ↦ hbox (hz.trans (by omega)))
    ((dinf_le_d1 x p).trans (hp.trans (Nat.pow_le_pow_right C.L_pos
      (h𝒳.sc_label_le_oldOrder (thirdBoxInner_subset_thirdBox hxi)))))) hI.eq_on_region.2
  have hB₂ := hI.inner_second_le x hxi μ
  rw [Ds2_congr _ hI.eq_on_region.2 _ hb,
    SecondEntryForms.Ds2_congr_K (b := (μ, x)) _ _ (fun z σ τ h ↦
    D1_congr_of_eqOnBondsIn (A' := H₁) _ hI.eq_on_region.2 (fun _ _ ↦ rfl) h) hb] at hB₂
  exact pow_mul_norm_current_twice_moved_sub_le hG hGc hh hI.realGauge_mem hI.real_mem
    (C.spacing_monotone (Nat.zero_le _)) hI.inner_mem_region hb
    (fun ν _ y hy ↦ (hI.real_le x hxi).unitNorm_le y (ball hy))
    (fun ν _ y hy ↦ hB.unitNorm_le y (ball hy))
    (fun ν hν y hy ↦ hP.hs_plaq_star_le_of_three hα hx hν hy)
    (hI.real_second_le x hxi μ) hB₂ (by positivity) hαN (hle.trans he)

omit hL h14 heMc hY hD in
/-- **The current of the two moves over `U_{h,1/2}`** (Core, the proof of `prop:third-pair`(vi)) at
the bonds whose first end `x` lies with the sites within `3a_h` of it in `Y_h^-`, in the layer `j`:
the currents of `(e^{ia₀ℋ'}(e^{ia₀ℋ''}U_{h,1/2})^{w''})^{w''⁻¹}` and of `U_{h,1/2}` differ by at
most `(2 + 1024N) λ_j e a_j⁻³`. -/
theorem pow_mul_norm_current_moved_half_sub_le [NeZero N] (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (hh : IsGField G D.half) (he : e ≤ 1 / (10240 * √N))
    (he₀ : 0 ≤ e) (hα : 0 ≤ α) (hαN : (C.L : ℝ) ^ 2 * α ≤ 1 / (1024 * √N))
    (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α D.half) {x : Site C.size}
    (hx : ∀ z, dinf x z ≤ 3 * C.L ^ P.oldOrder n → z ∈ ℓ.thirdBoxInner P 𝒳 Y) (μ : Fin 4) :
    C.spacing (ℓ.toDomainSeq.toDomSeq.sc x) ^ 3 *
        ‖current (C.spacing 0 : ℂ) hG ((expMul (C.spacing 0 : ℂ) H₁ ((expMul (C.spacing 0 : ℂ) H₂
            D.half).gauge D.realGauge)).gauge fun z ↦ (D.realGauge z)⁻¹) μ x -
          current (C.spacing 0 : ℂ) hG D.half μ x‖ ≤
      (2 + 1024 * N) *
        (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e) := by
  have h₀ := pow_pos C.L_pos (P.oldOrder n)
  exact pow_mul_norm_current_moved_half_sub_le_of_region hI h𝒳 hG hGc hh he he₀ hα hαN hP
    (fun z hz ↦ (mem_inter.1 (thirdBoxInner_subset_thirdBox (hx z hz))).1)
    (fun z hz ↦ hx z (by omega)) μ

/-- **The currents of `R` and of `U_R` over `U_{h,1/2}`** (Core, the proof of
`prop:third-pair`(vi)): at the bonds whose first end lies in `𝒲₂`, or within `M_c a_h` of it, they
are the transforms by `w̃⁻¹`, with values in `G`, of those of the two moves over `U_{h,1/2}` and of
`U_{h,1/2}`. -/
theorem current_eq_Ad_coreGauge (hG : G.LieInput) {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y)
    (hx' : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (C.L ^ eMc * C.L ^ P.oldOrder n))
    (μ : Fin 4) :
    current (C.spacing 0 : ℂ) hG D.config μ x = Ad (D.coreGauge x)⁻¹
        (current (C.spacing 0 : ℂ) hG ((expMul (C.spacing 0 : ℂ) H₁ ((expMul (C.spacing 0 : ℂ) H₂
          D.half).gauge D.realGauge)).gauge fun z ↦ (D.realGauge z)⁻¹) μ x) ∧
      current (C.spacing 0 : ℂ) hG D.gaugeField μ x =
        Ad (D.coreGauge x)⁻¹ (current (C.spacing 0 : ℂ) hG D.half μ x) := by
  have hb := mem_innerBondsIn_of_forall_dinf_le (P := P)
    (fun _ ↦ mem_thirdNear_of_dinf_le h𝒳 hY hL h14 heMc hx hx') μ
  have hw' (z) := inv_mem (ThirdPairData.coreGauge_mem hI.surfaceGauge_mem z)
  rw [current_congr_of_eqOnBondsIn _ hG (config_eq_gauge hI hD h𝒳 hY hL h14 heMc) hb,
    current_congr_of_eqOnBondsIn _ hG (gaugeField_eq hI hD h𝒳 hY hL h14 heMc) hb,
    current_gauge_of_mem_carrier _ hG _ hw', current_gauge_of_mem_carrier _ hG _ hw', AdF1, AdF1]
  exact ⟨rfl, rfl⟩

/-- **`prop:third-pair`(vi), the two currents in `𝒲₂`** (Core), at the bonds whose first end `x`
lies in `𝒲₂`, or within `M_c a_h` of it, in the layer `j`:
`a_j³‖J(R) - J(U_R)‖ ≤ (2 + 1024N) λ_j e`. -/
theorem pow_mul_norm_current_config_sub_le [NeZero N] (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (hh : IsGField G D.half) (he : e ≤ 1 / (10240 * √N))
    (he₀ : 0 ≤ e) (hα : 0 ≤ α) (hαN : (C.L : ℝ) ^ 2 * α ≤ 1 / (1024 * √N))
    (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α D.half) {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y)
    (hx' : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (C.L ^ eMc * C.L ^ P.oldOrder n))
    (μ : Fin 4) :
    C.spacing (ℓ.toDomainSeq.toDomSeq.sc x) ^ 3 *
        ‖current (C.spacing 0 : ℂ) hG D.config μ x -
          current (C.spacing 0 : ℂ) hG D.gaugeField μ x‖ ≤
      (2 + 1024 * N) *
        (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e) := by
  obtain ⟨h₁, h₂⟩ := current_eq_Ad_coreGauge hI hD h𝒳 hY hL h14 heMc hG hx hx' μ
  rw [h₁, h₂, ← Ad_sub,
    G.opNorm_Ad (inv_mem (ThirdPairData.coreGauge_mem hI.surfaceGauge_mem x))]
  have h₀ := pow_pos C.L_pos (P.oldOrder n)
  have hnear {z} := mem_thirdNear_of_dinf_le (z := z) h𝒳 hY hL h14 heMc hx hx'
  have reg {z} (hz : dinf x z ≤ 3 * C.L ^ P.oldOrder n) :=
    thirdNear_subset_thirdBoxRegion h𝒳 hY hL h14 heMc (hnear hz)
  rcases ℓ.supportPlus_or_layer_zero x with hs | hz
  · exact pow_mul_norm_current_moved_half_sub_le_of_region hI h𝒳 hG hGc hh he he₀ hα hαN hP
      (fun _ ↦ reg) (fun z h ↦ thirdNear_subset_thirdBoxInner h𝒳 hY hL h14 heMc
        (mem_inter.2 ⟨hnear (by omega), hs z h⟩)) μ
  · have hb := mem_innerBondsIn_of_three (x := x) (Λ := ℓ.thirdBoxRegion P 𝒳 Y \ ℓ.Ω 1)
      (fun z h ↦ mem_sdiff.2 ⟨reg (by omega), hz z h⟩) μ
    rw [current_congr_of_eqOnBondsIn _ hG hI.twice_eq hb, sub_self, norm_zero, mul_zero]
    have := oldLayerDecay_nonneg C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x)
    positivity

/-- **`prop:third-pair`(vi), the second statement** (Core): at a bond of the domain with an end at a
site `x` of `𝒲₂` in the layer `j`, the current of `R` differs from that of `U_R` by at most
`(2 + 1024N) L¹⁶ λ_j e a_j⁻³`. -/
theorem norm_current_config_sub_le_of_mem [NeZero N] (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (hh : IsGField G D.half) (he : e ≤ 1 / (10240 * √N))
    (he₀ : 0 ≤ e) (hα : 0 ≤ α) (hαN : (C.L : ℝ) ^ 2 * α ≤ 1 / (1024 * √N))
    (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α D.half) {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y ∩ ℓ.chainNbhd P.toOperationParams 𝒳 2)
    {b : Fin 4 × Site C.size} (hb : b.2 = x ∨ b.2 + unit _ b.1 = x) :
    ‖current (C.spacing 0 : ℂ) hG D.config b.1 b.2 -
        current (C.spacing 0 : ℂ) hG D.gaugeField b.1 b.2‖ ≤
      (2 + 1024 * N) * (C.L : ℝ) ^ 16 *
        (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e) *
        (C.spacing (ℓ.toDomainSeq.toDomSeq.sc x))⁻¹ ^ 3 := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  obtain ⟨hxY, hxW⟩ := mem_inter.1 hx
  have hd : dinf x b.2 ≤ 1 := by
    rcases hb with rfl | rfl
    · simp
    · rw [dinf_comm]
      exact dinf_self_add_unit _ _
  have hyY : b.2 ∈ (C.pi n ℓ.ord_le).unionSites Y := (mem_inter.1
    (mem_thirdNear_of_dinf_le h𝒳 hY hL h14 heMc hxY (subset_siteNbhd _ _ hxW) (by omega))).1
  have hyW : b.2 ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (C.L ^ eMc * C.L ^ P.oldOrder n) := mem_siteNbhd.2 ⟨x, hxW, by rw [dinf_comm]; omega⟩
  have h₁ := Nat.one_le_pow (ℓ.toDomainSeq.toDomSeq.sc x) _ C.L_pos
  have h₂ := Nat.one_le_pow (ℓ.toDomainSeq.toDomSeq.sc b.2) _ C.L_pos
  have key := oldLayerDecay_mul_inv_spacing_pow_le C.toScales (P.oldOrder n) (k := 3) (by norm_num)
    (ℓ.sc_le_sc_add_one (hd.trans h₁)) (ℓ.sc_le_sc_add_one (x := b.2) (z := x)
      (by rw [dinf_comm]; exact hd.trans h₂))
  have h := pow_mul_norm_current_config_sub_le hI hD h𝒳 hY hL h14 heMc hG hGc hh he he₀ hα hαN hP
    hyY hyW b.1
  set i := ℓ.toDomainSeq.toDomSeq.sc b.2
  set j := ℓ.toDomainSeq.toDomSeq.sc x
  have hi := C.spacing_pos i
  rw [← le_div_iff₀' (by positivity)] at h
  refine h.trans ?_
  calc _ = (2 + 1024 * N) * e *
        (oldLayerDecay C.L (P.oldOrder n) i * (C.spacing i)⁻¹ ^ 3) := by
        rw [inv_pow, div_eq_mul_inv]; ring
    _ ≤ (2 + 1024 * N) * e * ((C.L : ℝ) ^ 16 *
        (oldLayerDecay C.L (P.oldOrder n) j * (C.spacing j)⁻¹ ^ 3)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

end

end IsThirdPairInside

end Label

end CoreLean.WilsonLoop

end
