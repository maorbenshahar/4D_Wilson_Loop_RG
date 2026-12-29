module

public import CoreLean.WilsonLoop.Core.ChainEntryForms
public import CoreLean.WilsonLoop.Core.ChangeOfBackground
public import CoreLean.WilsonLoop.Core.ThirdPairBounds

/-!
# The second entry of the third pair outside the hole

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:third-pair`(iv): at the interior bonds of
the domain `Y₁` for which the corners of the plaquettes of the star lie in `(Y₁ ∖ 𝒲₂) ∪ K₂`, the
second entry `𝕁_R = J(R)` is `(1 - θ_∂)Ad_ṽ 𝕁_{W₁} + θ_∂(∂^*∂T'' + 𝐅(1, T''))`
(`eq:third-pair-outside`), and it is `D^*_{U_R}K_R + D_{U_R}ψ_R + p_R` with
`K_R = (1 - θ_∂)Ad_ṽ K + θ_∂ ∂T''` and `ψ_R = (1 - θ_∂)Ad_ṽ ψ`, for forms `K`, `ψ`, `p` of
`𝕁_{W₁}` over the gauge field `U` of the base.

## Main definitions

* `Label.thirdOuter`: the set `(Y₁ ∖ 𝒲₂) ∪ K₂`.
* `ThirdPairData.entry`: the forms `K_R`, `ψ_R`, `p_R`.

## Main statements

* `Label.IsThirdPairData.current_config_eq_cutoff`: `eq:third-pair-outside`.
* `Label.IsThirdPairData.isFormOf_entry`: the forms `K_R`, `ψ_R`, `p_R` of `𝕁_R` over `U_R`.
* `Label.IsThirdPairData.entry_p_eq_of_far`: `p_R = Ad_ṽ p` at the bonds outside `𝒲₂` farther than
  `(8M_c + 1)a_h` from it.
* `Label.IsThirdPairData.isOfSizeOn_entry`: the five numbers of these forms at the sites of `K'₂`,
  in the unit `a_h`.

## Implementation notes

* **The forms of `𝕁_{W₁}`.**  The Core has the forms `K + K₁`, `ψ` and `p + p₁`, those of the
  current of the base and those of `eq:chain-entry`.  The statements here are for any forms of the
  current of `W₁`; `IsChainEntry.isFormOf_add` gives those of the Core.
* **The remainder `p_R`** is what `K_R` and `ψ_R` leave of `𝕁_R` at the interior bonds
  (`SecondEntryForms.withConfig`).

## References

* Core, `prop:third-pair`(iv), `eq:third-pair-outside`, `eq:chain-entry`,
  `def:local-divergence-form`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The forms `K_R`, `ψ_R`, `p_R` of the third pair** (Core, `prop:third-pair`(iv)), at the
interior bonds of `X`, for forms `F` of the second entry `𝕁_{W₁}` of the first frame over `U` and
the field `T = T''`: `K_R = (1 - θ_∂)Ad_ṽ K + θ_∂ ∂T`, `ψ_R = (1 - θ_∂)Ad_ṽ ψ`, with the cut-off at
the site of each value, and the remainder `p_R` of `𝕁_R = J(R)` over `U_R`. -/
def ThirdPairData.entry {S : Scales} (D : ThirdPairData N S) {G : GaugeGroup N} (hG : G.LieInput)
    (X : Finset (Site S.size)) (F : SecondEntryForms N S.size) (T : Form1 N S.size) :
    SecondEntryForms N S.size :=
  SecondEntryForms.withConfig
    { K := fun μ ν x ↦ ((1 - D.cutoff x : ℝ) : ℂ) • Ad (D.boxGauge x) (F.K μ ν x) +
        (D.cutoff x : ℂ) • D1 (S.spacing 0 : ℂ) 1 T μ ν x
      ψ := fun x ↦ ((1 - D.cutoff x : ℝ) : ℂ) • Ad (D.boxGauge x) (F.ψ x)
      p := 0 }
    (S.spacing 0 : ℂ) D.gaugeField X fun b ↦ current (S.spacing 0 : ℂ) hG D.config b.1.1 b.1.2

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}
  {G : GaugeGroup N} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N C.size}
  {D : ThirdPairData N C.toScales} {β M : ℝ} {W₁ : Config N C.size} {T₁ : Form1 N C.size}
  {F : SecondEntryForms N C.size}

namespace Label

variable (ℓ P 𝒳 Y) in
/-- **The set `(Y₁ ∖ 𝒲₂) ∪ K₂`** (Core, `prop:third-pair`(iv)). -/
def thirdOuter : Finset (Site C.size) :=
  (C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2 ∪ ℓ.thirdSurface P 𝒳 Y

theorem thirdOuter_subset_unionSites :
    ℓ.thirdOuter P 𝒳 Y ⊆ (C.pi n ℓ.ord_le).unionSites Y :=
  union_subset sdiff_subset inter_subset_left

/-- The set `Y₁ ∖ 𝒲₂`. -/
local notation "𝒴" =>
  (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2)

/-- The radius `5M_c a_h` of the field `T''`. -/
local notation "ρ₅" => (5 * C.L ^ eMc * C.L ^ P.oldOrder n)

namespace IsThirdPairData

variable (hD : ℓ.IsThirdPairData P 𝒳 Y eMc v A D)
include hD

/-- **Where `θ_∂` is not zero, the neighbouring sites lie in `K₂`** (Core, the proof of
`prop:third-pair`(iv)). -/
theorem mem_thirdSurface_of_cutoff_ne_zero (hL : 4 ≤ C.L) (h14 : 14 ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) {x z : Site C.size} (hx : D.cutoff x ≠ 0)
    (hz : z ∈ ℓ.thirdOuter P 𝒳 Y) (hxz : dinf x z ≤ 2) : z ∈ ℓ.thirdSurface P 𝒳 Y := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  rcases mem_union.1 hz with h | h
  · obtain ⟨hzY, hz₂⟩ := mem_sdiff.1 h
    have hx' : x ∈ siteNbhd D.hole (8 * C.L ^ eMc * C.L ^ P.oldOrder n) := by
      by_contra h'
      exact hx (hD.isHoleCutoff.eq_zero x h')
    rw [hD.hole_eq] at hx'
    refine mem_inter.2 ⟨hzY, mem_inter.2 ⟨mem_siteNbhd_of_dinf_le hx' hxz
      (by rw [mul_assoc]; omega), mem_siteNbhd.2 ⟨z, mem_compl.2 hz₂, by simp⟩⟩⟩
  · exact h

/-- **Where `θ_∂` is not one, the neighbouring sites lie outside `𝒲₂`** (Core, the proof of
`prop:third-pair`(iv)). -/
theorem mem_sdiff_of_cutoff_ne_one (h14 : 14 ≤ C.L ^ eMc) {x z : Site C.size}
    (hx : D.cutoff x ≠ 1) (hz : z ∈ ℓ.thirdOuter P 𝒳 Y) (hxz : dinf x z ≤ 2) : z ∈ 𝒴 := by
  refine mem_sdiff.2 ⟨thirdOuter_subset_unionSites hz, fun h ↦ hx (hD.isHoleCutoff.eq_one x ?_)⟩
  rw [hD.hole_eq]
  have h₀ : 0 < C.L ^ P.oldOrder n := pow_pos C.L_pos _
  refine mem_siteNbhd.2 ⟨z, h, hxz.trans ?_⟩
  nlinarith

variable (hL : 4 ≤ C.L) (h14 : 14 ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) (hG : G.LieInput)
  (hv : ∀ x, v x ∈ G.carrier)
  (hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y \ D.hole) D.third (W₁.gauge D.frameGauge))

include h14 hv hc in
/-- `𝕁_R = Ad_ṽ 𝕁_{W₁}` where `θ_∂` is not one. -/
theorem current_config_eq_of_cutoff_ne_one {b : Fin 4 × Site C.size}
    (hb : b ∈ innerBondsIn (ℓ.thirdOuter P 𝒳 Y)) (hθ : D.cutoff b.2 ≠ 1) :
    current (C.spacing 0 : ℂ) hG D.config b.1 b.2 =
      Ad (D.boxGauge b.2) (current (C.spacing 0 : ℂ) hG W₁ b.1 b.2) := by
  have h₀ : 0 < C.L ^ P.oldOrder n := pow_pos C.L_pos _
  have hx : b.2 ∉ siteNbhd D.hole (6 * C.L ^ eMc * C.L ^ P.oldOrder n) := fun h ↦
    hθ (hD.isHoleCutoff.eq_one _ h)
  have hr : (6 * C.L ^ eMc - 2) * C.L ^ P.oldOrder n + 2 * C.L ^ P.oldOrder n =
      6 * C.L ^ eMc * C.L ^ P.oldOrder n := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  exact ThirdPairData.current_config_eq hG hD.isSmoothCutoff hc (hD.boxGauge_mem hv) _
    (innerBondsIn_mono thirdOuter_subset_unionSites hb)
    (notMem_siteNbhd_of_dinf_le (j := 0) hx (by simp) (by omega))
    (notMem_siteNbhd_of_dinf_le hx (dinf_self_add_unit _ _) (by omega))

include hL h14 heMc in
/-- `𝕁_R = J(e^{ia₀T''})` where `θ_∂` is not zero. -/
theorem current_config_eq_of_cutoff_ne_zero (hB : ℓ.IsThirdPairBounded P 𝒳 Y eMc β M T₁ D)
    {b : Fin 4 × Site C.size} (hb : b ∈ innerBondsIn (ℓ.thirdOuter P 𝒳 Y))
    (hθ : D.cutoff b.2 ≠ 0) :
    current (C.spacing 0 : ℂ) hG D.config b.1 b.2 =
      current (C.spacing 0 : ℂ) hG (expMul (C.spacing 0 : ℂ) (D.nearForm T₁ ρ₅) 1) b.1 b.2 := by
  refine current_congr_of_eqOnBondsIn _ hG (fun b hb ↦ ?_) (mem_innerBondsIn_of_forall_mem hb
    fun z hz hd ↦ hD.mem_thirdSurface_of_cutoff_ne_zero hL h14 heMc hθ hz (hd.trans one_le_two))
  rw [hB.config_eq b hb, expMul, Pi.one_apply, Pi.one_apply, mul_one]

include hL h14 heMc hv hc

/-- **`eq:third-pair-outside`** (Core, `prop:third-pair`(iv)): at the interior bonds of `Y₁` for
which the corners of the plaquettes of the star lie in `(Y₁ ∖ 𝒲₂) ∪ K₂`,
`𝕁_R = (1 - θ_∂)Ad_ṽ 𝕁_{W₁} + θ_∂(∂^*∂T'' + 𝐅(1, T''))`, with the cut-off at the first end. -/
theorem current_config_eq_cutoff (hB : ℓ.IsThirdPairBounded P 𝒳 Y eMc β M T₁ D)
    {b : Fin 4 × Site C.size} (hb : b ∈ innerBondsIn (ℓ.thirdOuter P 𝒳 Y)) :
    current (C.spacing 0 : ℂ) hG D.config b.1 b.2 =
      ((1 - D.cutoff b.2 : ℝ) : ℂ) •
          Ad (D.boxGauge b.2) (current (C.spacing 0 : ℂ) hG W₁ b.1 b.2) +
        (D.cutoff b.2 : ℂ) • (Ds2 (C.spacing 0 : ℂ) 1 (D1 (C.spacing 0 : ℂ) 1
            (D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n))) b.1 b.2 +
          currentRemainder (C.spacing 0 : ℂ) hG 1
            (D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n)) b.1 b.2) := by
  rw [dStarD_add_currentRemainder, current_one, Pi.zero_apply, Pi.zero_apply, sub_zero]
  have h₁ := hD.current_config_eq_of_cutoff_ne_one h14 hG hv hc hb
  have h₂ := hD.current_config_eq_of_cutoff_ne_zero hL h14 heMc hG hB hb
  by_cases h : D.cutoff b.2 = 1
  · rw [h₂ (by rw [h]; exact one_ne_zero), h]
    simp
  · by_cases h' : D.cutoff b.2 = 0
    · rw [h₁ h, h']
      simp
    · rw [← h₁ h, ← h₂ h', ← add_smul, ← Complex.ofReal_add, sub_add_cancel,
        Complex.ofReal_one, one_smul]

/-! ### The forms -/

/-- **The forms of `𝕁_R` over `U_R`** (Core, `prop:third-pair`(iv)): if `F = (K, ψ, p)` are forms of
the second entry `𝕁_{W₁}` over `U` on `Y₁ ∖ 𝒲₂`, and if `T''` has its values in `𝔤^c` on the bonds
of `K₂`, then `𝕁_R = D^*_{U_R}K_R + D_{U_R}ψ_R + p_R` at the interior bonds of `(Y₁ ∖ 𝒲₂) ∪ K₂`,
with values in `𝔤^c`. -/
theorem isFormOf_entry [NeZero N] (hGc : G.carrier ≤ G.complexified)
    (hB : ℓ.IsThirdPairBounded P 𝒳 Y eMc β M T₁ D) (hU : IsGField G D.base)
    (hUR : IsGField G D.gaugeField)
    (hF : F.IsFormOf G (C.spacing 0 : ℂ) D.base
      ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2)
      fun b ↦ current (C.spacing 0 : ℂ) hG W₁ b.1.1 b.1.2)
    (hT : ∀ b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y),
      D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n) b.1 b.2 ∈ G.lieC) :
    (D.entry hG (ℓ.thirdOuter P 𝒳 Y) F
        (D.nearForm T₁ (5 * C.L ^ eMc * C.L ^ P.oldOrder n))).IsFormOf G (C.spacing 0 : ℂ)
      D.gaugeField (ℓ.thirdOuter P 𝒳 Y)
        fun b ↦ current (C.spacing 0 : ℂ) hG D.config b.1.1 b.1.2 := by
  set T := D.nearForm T₁ ρ₅
  have hTF := SecondEntryForms.isFormOf_ofMove (C.spacing 0 : ℂ) hG (U := 1) (W := 1) (y := T)
    (X := ℓ.thirdSurface P 𝒳 Y) (fun _ _ ↦ one_mem _) (fun _ _ ↦ one_mem _) hT
  have hzero : (0 : Mat) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  have smul (c : ℂ) {Z : Mat} (hZ : Z ∈ G.lieC) : c • Z ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem c hZ
  have add {Z Z' : Mat} (h : Z ∈ G.lieC) (h' : Z' ∈ G.lieC) : Z + Z' ∈ G.lieC :=
    (G.lieCSubmodule hG).add_mem h h'
  have sub {Z Z' : Mat} (h : Z ∈ G.lieC) (h' : Z' ∈ G.lieC) : Z - Z' ∈ G.lieC :=
    (G.lieCSubmodule hG).sub_mem h h'
  have hAd (x : Site C.size) {Z : Mat} (hZ : Z ∈ G.lieC) : Ad (D.boxGauge x) Z ∈ G.lieC :=
    GaugeGroup.Ad_mem_lieC_of_mem (hD.boxGauge_mem hv x) hZ
  -- the plaquettes of the forms
  have pl {x : Site C.size} {μ ν : Fin 4} (hp : plaqCorners x μ ν ⊆ ℓ.thirdOuter P 𝒳 Y) :
      (D.cutoff x ≠ 1 → plaqCorners x μ ν ⊆ 𝒴) ∧
        (D.cutoff x ≠ 0 → plaqCorners x μ ν ⊆ ℓ.thirdSurface P 𝒳 Y) := by
    have hd {z : Site C.size} (hz : z ∈ plaqCorners x μ ν) : dinf x z ≤ 2 := by
      have s₁ := dinf_self_add_unit x μ
      have s₂ := dinf_self_add_unit x ν
      have s₃ := (dinf_triangle x (x + unit _ μ) (x + unit _ μ + unit _ ν)).trans
        (add_le_add s₁ (dinf_self_add_unit _ ν))
      simp only [plaqCorners, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · simp
      all_goals omega
    exact ⟨fun h z hz ↦ hD.mem_sdiff_of_cutoff_ne_one h14 h (hp hz) (hd hz),
      fun h z hz ↦ hD.mem_thirdSurface_of_cutoff_ne_zero hL h14 heMc h (hp hz) (hd hz)⟩
  have hK (x : Site C.size) (μ ν : Fin 4) (hp : plaqCorners x μ ν ⊆ ℓ.thirdOuter P 𝒳 Y) :
      ((1 - D.cutoff x : ℝ) : ℂ) • Ad (D.boxGauge x) (F.K μ ν x) +
        (D.cutoff x : ℂ) • D1 (C.spacing 0 : ℂ) 1 T μ ν x ∈ G.lieC := by
    refine add ?_ ?_
    · by_cases h : D.cutoff x = 1
      · simpa [h] using hzero
      · exact smul _ (hAd x (hF.K_mem x μ ν ((pl hp).1 h)))
    · by_cases h : D.cutoff x = 0
      · simpa [h] using hzero
      · exact smul _ (hTF.K_mem x μ ν ((pl hp).2 h))
  have hψ (x : Site C.size) (hx : x ∈ ℓ.thirdOuter P 𝒳 Y) :
      ((1 - D.cutoff x : ℝ) : ℂ) • Ad (D.boxGauge x) (F.ψ x) ∈ G.lieC := by
    by_cases h : D.cutoff x = 1
    · simpa [h] using hzero
    · exact smul _ (hAd x (hF.ψ_mem x (hD.mem_sdiff_of_cutoff_ne_one h14 h hx (by simp))))
  -- the values of `𝕁_R`
  have hJ (b : Fin 4 × Site C.size) (hb : b ∈ innerBondsIn (ℓ.thirdOuter P 𝒳 Y)) :
      current (C.spacing 0 : ℂ) hG D.config b.1 b.2 ∈ G.lieC := by
    by_cases h : D.cutoff b.2 = 1
    · have h0 : D.cutoff b.2 ≠ 0 := by rw [h]; exact one_ne_zero
      have hb' : b ∈ innerBondsIn (ℓ.thirdSurface P 𝒳 Y) := mem_innerBondsIn_of_forall_mem hb
        fun z hz hd ↦ hD.mem_thirdSurface_of_cutoff_ne_zero hL h14 heMc h0 hz (hd.trans one_le_two)
      have e₂ := hTF.eq b hb'
      simp only [current_one, Pi.zero_apply, sub_zero] at e₂
      rw [hD.current_config_eq_of_cutoff_ne_zero hL h14 heMc hG hB hb h0, e₂]
      refine add (add (SecondEntryForms.Ds2_mem_of_mem_innerBondsIn hG (fun _ _ ↦ one_mem _)
        hTF.K_mem hb') ?_) (hTF.p_mem b hb')
      simpa [SecondEntryForms.ofMove, D0, Dfw, Ad] using hzero
    · have hb' : b ∈ innerBondsIn 𝒴 := mem_innerBondsIn_of_forall_mem hb
        fun z hz hd ↦ hD.mem_sdiff_of_cutoff_ne_one h14 h hz (hd.trans one_le_two)
      rw [hD.current_config_eq_of_cutoff_ne_one h14 hG hv hc hb h, hF.eq b hb']
      obtain ⟨m₁, m₂⟩ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ hb')
      exact hAd _ (add (add (SecondEntryForms.Ds2_mem_of_mem_innerBondsIn hG
        (fun b _ ↦ hGc (hU b.1 b.2)) hF.K_mem hb') (smul _ (sub (GaugeGroup.Ad_mem_lieC hG
          (hGc (hU b.1 b.2)) (hF.ψ_mem _ m₂)) (hF.ψ_mem _ m₁)))) (hF.p_mem b hb'))
  refine ⟨hK, fun x μ ν hp ↦ ?_, hψ, fun b hb ↦ ?_,
    fun b hb ↦ SecondEntryForms.apply_eq_secondEntry_withConfig
      (J := fun b ↦ current (C.spacing 0 : ℂ) hG D.config b.1.1 b.1.2) hb⟩
  · have e₁ : ((1 - D.cutoff x : ℝ) : ℂ) • Ad (D.boxGauge x) (F.K ν μ x) =
        -(((1 - D.cutoff x : ℝ) : ℂ) • Ad (D.boxGauge x) (F.K μ ν x)) := by
      by_cases h : D.cutoff x = 1
      · simp [h]
      · rw [hF.K_antisymm x μ ν ((pl hp).1 h), Ad_neg, smul_neg]
    have e₂ : D1 (C.spacing 0 : ℂ) 1 T ν μ x = -D1 (C.spacing 0 : ℂ) 1 T μ ν x := by
      simp only [D1]
      abel
    simp only [ThirdPairData.entry, SecondEntryForms.withConfig_K]
    rw [e₁, e₂, smul_neg, neg_add]
  · obtain ⟨m₁, m₂⟩ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ hb)
    rw [ThirdPairData.entry, SecondEntryForms.withConfig_p_of_mem hb]
    exact sub (sub (hJ b hb) (SecondEntryForms.Ds2_mem_of_mem_innerBondsIn hG
      (fun b _ ↦ hGc (hUR b.1 b.2)) hK hb)) (smul _ (sub (GaugeGroup.Ad_mem_lieC hG
        (hGc (hUR b.1 b.2)) (hψ _ m₂)) (hψ _ m₁)))

omit hL heMc in
/-- **`p_R = Ad_ṽ p`** (Core, `prop:third-pair`(iv)) at the interior bonds of `(Y₁ ∖ 𝒲₂) ∪ K₂`
whose first end is farther than `(8M_c + 1)a_h` from `𝒲₂`: there `θ_∂ = 0` and `U_R = U^ṽ` on the
star. -/
theorem entry_p_eq_of_far (T : Form1 N C.size)
    (hF : F.IsFormOf G (C.spacing 0 : ℂ) D.base
      ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2)
      fun b ↦ current (C.spacing 0 : ℂ) hG W₁ b.1.1 b.1.2)
    {b : Fin 4 × Site C.size} (hb : b ∈ innerBondsIn (ℓ.thirdOuter P 𝒳 Y))
    (hx : b.2 ∉ siteNbhd D.hole ((8 * C.L ^ eMc + 1) * C.L ^ P.oldOrder n)) :
    (D.entry hG (ℓ.thirdOuter P 𝒳 Y) F T).p b.1 b.2 = Ad (D.boxGauge b.2) (F.p b.1 b.2) := by
  have h₀ : 0 < C.L ^ P.oldOrder n := pow_pos C.L_pos _
  have far {z : Site C.size} (hz : dinf b.2 z ≤ 1) :
      z ∉ siteNbhd D.hole (8 * C.L ^ eMc * C.L ^ P.oldOrder n) :=
    notMem_siteNbhd_of_dinf_le hx hz (by rw [add_mul]; omega)
  have θ₀ {z : Site C.size} (hz : dinf b.2 z ≤ 1) : D.cutoff z = 0 :=
    hD.isHoleCutoff.eq_zero z (far hz)
  have hself : dinf b.2 b.2 ≤ 1 := by simp
  have hne : D.cutoff b.2 ≠ 1 := by rw [θ₀ hself]; exact zero_ne_one
  have hb' : b ∈ innerBondsIn 𝒴 := mem_innerBondsIn_of_forall_mem hb
    fun z hz hd ↦ hD.mem_sdiff_of_cutoff_ne_one h14 hne hz (hd.trans one_le_two)
  have hUR {μ : Fin 4} {z : Site C.size} (hz : dinf b.2 z ≤ 1)
      (hz' : dinf b.2 (z + unit _ μ) ≤ 1) :
      D.gaugeField μ z = D.base.gauge D.boxGauge μ z := by
    refine ThirdPairData.gaugeField_eq_gauge ?_ ?_ <;> rw [hD.radius_eq]
    exacts [far hz, far hz']
  have hadd (ν : Fin 4) : dinf b.2 (b.2 + unit _ ν) ≤ 1 := dinf_self_add_unit _ _
  have hsub (ν : Fin 4) : dinf b.2 (b.2 - unit _ ν) ≤ 1 := dinf_self_sub_unit _ _
  have eK : Ds2 (C.spacing 0 : ℂ) D.gaugeField (fun μ ν x ↦ ((1 - D.cutoff x : ℝ) : ℂ) •
      Ad (D.boxGauge x) (F.K μ ν x) + (D.cutoff x : ℂ) • D1 (C.spacing 0 : ℂ) 1 T μ ν x) b.1 b.2 =
      Ds2 (C.spacing 0 : ℂ) (D.base.gauge D.boxGauge) (AdF2 D.boxGauge F.K) b.1 b.2 := by
    simp only [Ds2]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    split_ifs with hν
    · simp only [Dbw, Config.val, Bool.false_eq_true, ↓reduceIte, θ₀ hself, θ₀ (hsub ν), AdF2,
        hUR (hsub ν) (by rw [sub_add_cancel]; exact hself), sub_zero, Complex.ofReal_one, one_smul,
        Complex.ofReal_zero, zero_smul, add_zero]
    · rfl
  have eψ : D0 (C.spacing 0 : ℂ) D.gaugeField (fun x ↦ ((1 - D.cutoff x : ℝ) : ℂ) •
      Ad (D.boxGauge x) (F.ψ x)) b.1 b.2 =
      D0 (C.spacing 0 : ℂ) (D.base.gauge D.boxGauge) (AdF0 D.boxGauge F.ψ) b.1 b.2 := by
    simp only [D0, Dfw, hUR hself (hadd b.1), θ₀ hself, θ₀ (hadd b.1), AdF0, sub_zero,
      Complex.ofReal_one, one_smul]
  rw [ThirdPairData.entry, SecondEntryForms.withConfig_p_of_mem hb]
  simp only
  rw [eK, eψ, Ds2_gauge, D0_gauge, hD.current_config_eq_of_cutoff_ne_one h14 hG hv hc hb hne,
    hF.eq b hb', AdF1, AdF1, Ad_add, Ad_add]
  abel

end IsThirdPairData

end Label

end CoreLean.WilsonLoop

end
