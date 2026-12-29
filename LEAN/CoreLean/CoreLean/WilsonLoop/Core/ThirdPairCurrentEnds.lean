module

public import CoreLean.WilsonLoop.Core.ThirdPairCurrent
public import CoreLean.WilsonLoop.GaugeGroup.ComplexifiedLogarithm

/-!
# The currents of the third pair at the bonds with an end in `K'₂`

Core, `prop:third-pair`(vi), the first statement: the currents of `U_R` and `R` at the bonds with an
end in `K'₂`, the set of the sites of `K₂` in `𝒲₂` or within `9M_c a_h` of it.  `ThirdPairCurrent`
has the bonds which begin in `K₂`, with the bound `κ` of the adjoint action of `t` as a hypothesis.
Here are the bonds of which only the second end lies in `K'₂`, the values of `t` in `G^c`, and the
number `κ = 64`.

## Main definitions

* `Label.thirdSurfaceNear`: the set `K'₂`.

## Main statements

* `Label.AreSmallOld.mem_chainNbhd_of_add_unit`,
  `Label.AreSmallOld.mem_thirdBoxInner_sdiff_of_end`: where a bond with an end in `K'₂` begins.
* `Label.IsThirdPairInside.gauge_mem_complexified`: `t` has its values in `G^c`.
* `Label.IsThirdPairInside.norm_Ad_gauge_le_of_end`: the adjoint action of `t` on all of `K'₂`.
* `Label.IsThirdPairInside.pow_mul_norm_current_gaugeField_le_of_end`: the current of `U_R`.
* `Label.IsThirdPairInside.exists_pow_mul_norm_current_config_le_of_end`: the current of `R`.

## Implementation notes

* **The bonds which begin outside `K₂`.**  If a bond ends in `K'₂` and begins outside `K₂`, it ends
  in `𝒲₂` at the distance `σ/4` from the complement of `𝒲₂`, and it begins one step deeper.  The
  star of the bond lies in `Y_h^- ∖ 𝒲₁`, and the bounds of `ℋ'''` and of its first differences at
  the second end, which hold in a ball, reach the star.  The bound of `∂^*∂ℋ'''` is that of one
  bond, and the third line of `eq:third-inside-bounds` has it at the sites of `K₂` only.  So it is a
  hypothesis at the bonds which begin outside `K₂`; the proof of `prop:third-inside` gives it within
  `a_h` of `K₂`.
* **The adjoint action.**  The bound of `ϖ` holds up to the distance `9M_c a_h` from `𝒲₂` and one
  step farther (`Label.IsThirdPairInput.norm_transition_sub_one_le_of_add_unit`), so that no bound
  of the transformation `k₁` of the third link is needed; the Core takes it from the first frame.

## References

* Core, `prop:third-pair`(vi), `eq:third-inside-bounds`.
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

variable {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}

namespace Label

variable (ℓ P 𝒳 Y) in
/-- **The set `K'₂`** (Core, `prop:third-pair`): the sites of `K₂` which lie in `𝒲₂` or within
`9M_c a_h` of it, `M_c = L^{eMc}`. -/
def thirdSurfaceNear (eMc : ℕ) : Finset (Site C.size) :=
  ℓ.thirdSurface P 𝒳 Y ∩
    siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (9 * C.L ^ eMc * C.L ^ P.oldOrder n)

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
  (hL : 4 ≤ C.L) (h14 : 14 ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) {x : Site C.size} {μ : Fin 4}
include h𝒳 hY hL h14 heMc

/-- **A bond which ends in `K'₂` and begins outside `K₂` ends in `𝒲₂`.** -/
theorem mem_chainNbhd_of_add_unit (hx : x ∉ ℓ.thirdSurface P 𝒳 Y)
    (hy : x + unit _ μ ∈ ℓ.thirdSurfaceNear P 𝒳 Y eMc) :
    x + unit _ μ ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2 := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  obtain ⟨h₁, h₂⟩ := mem_inter.1 hy
  by_contra h
  refine hx (mem_thirdSurface_of_dinf_le h𝒳 hY h₁ h h₂ (j := 1) ?_ (by rw [mul_assoc]; omega))
  rw [dinf_comm]
  exact dinf_self_add_unit x μ

/-- The sites within `3a_h` of the first end of a bond with an end in `K'₂` lie in `Y_h^-` and not
in `𝒲₁`. -/
theorem mem_thirdBoxInner_sdiff_of_end
    (hx : x ∈ ℓ.thirdSurface P 𝒳 Y ∨ x + unit _ μ ∈ ℓ.thirdSurfaceNear P 𝒳 Y eMc)
    {z : Site C.size} (hz : dinf x z ≤ 3 * C.L ^ P.oldOrder n) :
    z ∈ ℓ.thirdBoxInner P 𝒳 Y \ ℓ.chainNbhd P.toOperationParams 𝒳 1 := by
  have k₀ : 0 < C.L ^ P.oldOrder n := pow_pos C.L_pos _
  rcases hx with hx | hx
  · exact h𝒳.mem_thirdBoxInner_sdiff hY hL h14 heMc hx (hz.trans (by omega))
  · refine h𝒳.mem_thirdBoxInner_sdiff hY hL h14 heMc (mem_inter.1 hx).1 ?_
    have h₁ := dinf_triangle (x + unit _ μ) x z
    have h₂ := dinf_self_add_unit x μ
    rw [dinf_comm] at h₂
    omega

end AreSmallOld

namespace IsThirdPairInside

variable {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N C.size}
  {D : ThirdPairData N C.toScales} {β β' e e₁ t α : ℝ} {cr W₁ : Config N C.size}
  {H₁ H₂ y₁ S₀ T₁ : Form1 N C.size}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {x : Site C.size} {μ : Fin 4}

section Base

variable [NeZero N] (hI : ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D)
  (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
  (hL : 4 ≤ C.L) (h14 : 14 ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) (hG : G.LieInput)
  (hGc : G.carrier ≤ G.complexified) (he : e ≤ 1 / (10240 * √N))
include hI h𝒳 hY hL h14 heMc hG hGc he

/-- **The current of `U_{h,1/2}` at the bonds with an end in `K'₂`** (Core, the proof of
`prop:third-pair`(vi)): at most `(1 + 512N) e` in the unit `a_h`.  At a bond which begins outside
`K₂` the bound of `∂^*∂ℋ'''` is a hypothesis. -/
theorem pow_mul_norm_current_half_le_of_end
    (hx : x ∈ ℓ.thirdSurface P 𝒳 Y ∨ x + unit _ μ ∈ ℓ.thirdSurfaceNear P 𝒳 Y eMc)
    (h₂ : x ∉ ℓ.thirdSurface P 𝒳 Y → C.spacing (P.oldOrder n) ^ 3 *
      ‖Ds2 (C.spacing 0 : ℂ) 1 (D1 (C.spacing 0 : ℂ) 1 D.surfaceForm) μ x‖ ≤ e) :
    C.spacing (P.oldOrder n) ^ 3 * ‖current (C.spacing 0 : ℂ) hG D.half μ x‖ ≤
      (1 + 512 * N) * e := by
  by_cases hxK : x ∈ ℓ.thirdSurface P 𝒳 Y
  · exact hI.pow_mul_norm_current_half_le h𝒳 hY hL h14 heMc hG hGc he hxK μ
  have hy := hx.resolve_left hxK
  have hyK := (mem_inter.1 hy).1
  refine hI.pow_mul_norm_current_half_le_of_star hG hGc he
    (fun _ ↦ h𝒳.mem_thirdBoxInner_sdiff_of_end hY hL h14 heMc hx) (fun ν y hy' ↦ ?_) (h₂ hxK)
  obtain ⟨X, hX, -, -⟩ := h𝒳.exists_forall_mem_treatedBox hY hyK
  have h2 : 2 ≤ C.L ^ P.oldOrder n := (by omega : 2 ≤ C.L).trans
    (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 (h𝒳 X hX).isActive.1) _)
  have h₁ : d1 (x + unit _ μ) x ≤ 1 := by
    rw [d1_comm]
    exact d1_plus ⟨x, μ, true⟩
  refine (hI.surface_le _ hyK).unitNorm_le y (le_trans ?_ h2)
  rcases mem_insert.1 hy' with rfl | hy'
  · omega
  · rw [mem_singleton.1 hy']
    exact (d1_triangle _ x _).trans (Nat.add_le_add h₁ (WalkLocal.d1_sub_unit_le _ _))

/-- **`prop:third-pair`(vi), the current of `U_R`** (Core): at the bonds with an end in `K'₂`,
`a_h³‖J(U_R)‖ ≤ (38 + 4608N) e`.  At a bond which begins outside `K₂` the bound of `∂^*∂ℋ'''` is a
hypothesis. -/
theorem pow_mul_norm_current_gaugeField_le_of_end (he₀ : 0 ≤ e)
    (hD : ℓ.IsThirdPairData P 𝒳 Y eMc v A D) (hv : ℓ.IsSecondBoxes P 𝒳 Y β' t D.base h₀ v A)
    (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (hβ₁ : β ≤ 1) (ht₀ : 0 ≤ t)
    (ht : C.spacing (P.oldOrder n) / C.spacing n * t ≤ e)
    (hJ : ∀ z ∈ ℓ.thirdSurface P 𝒳 Y, z ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 →
      ∀ ν, C.spacing n ^ 3 * ‖current (C.spacing 0 : ℂ) hG D.base ν z‖ ≤ t)
    (hx : x ∈ ℓ.thirdSurfaceNear P 𝒳 Y eMc ∨ x + unit _ μ ∈ ℓ.thirdSurfaceNear P 𝒳 Y eMc)
    (h₂ : x ∉ ℓ.thirdSurface P 𝒳 Y → C.spacing (P.oldOrder n) ^ 3 *
      ‖Ds2 (C.spacing 0 : ℂ) 1 (D1 (C.spacing 0 : ℂ) 1 D.surfaceForm) μ x‖ ≤ e) :
    C.spacing (P.oldOrder n) ^ 3 * ‖current (C.spacing 0 : ℂ) hG D.gaugeField μ x‖ ≤
      (38 + 4608 * N) * e := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  have step : dinf (x + unit _ μ) x ≤ 1 := by
    rw [dinf_comm]
    exact dinf_self_add_unit x μ
  by_cases hxK : x ∈ ℓ.thirdSurface P 𝒳 Y
  · exact hI.pow_mul_norm_current_gaugeField_le h𝒳 hY hL h14 heMc hG hGc he₀ he hxK μ hD hv hβ₀ hβ
      hβ₁ ht₀ ht hJ (hx.elim (fun h ↦ siteNbhd_mono Subset.rfl (Nat.le_succ _) (mem_inter.1 h).2)
        fun h ↦ mem_siteNbhd_of_dinf_le (mem_inter.1 h).2 step le_rfl)
  have hy := hx.resolve_left fun h ↦ hxK (mem_inter.1 h).1
  have hbox := h𝒳.mem_thirdBoxInner_sdiff_of_end hY hL h14 heMc (Or.inr hy) (z := x) (by simp)
  have hnear : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (C.L ^ eMc * C.L ^ P.oldOrder n) := mem_siteNbhd_of_dinf_le (k := 0)
    (subset_siteNbhd _ _ (h𝒳.mem_chainNbhd_of_add_unit hY hL h14 heMc hxK hy)) step (by omega)
  rw [(current_eq_Ad_coreGauge hI hD h𝒳 hY hL h14 heMc hG
      (mem_inter.1 (mem_inter.1 (thirdBoxInner_subset_thirdBox (mem_sdiff.1 hbox).1)).1).1
      hnear μ).2,
    G.opNorm_Ad (inv_mem (ThirdPairData.coreGauge_mem hI.surfaceGauge_mem x))]
  refine (hI.pow_mul_norm_current_half_le_of_end h𝒳 hY hL h14 heMc hG hGc he (Or.inr hy) h₂).trans
      ?_
  gcongr <;> norm_num

end Base

/-! ### The transformation `t` -/

section Gauge

variable [NeZero N] (hI : ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D)
  (hE : ℓ.IsThirdPairInput P 𝒳 Y G eMc β e₁ W₁ y₁ S₀ T₁ D) (hU : IsGField G D.base)
  (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) (hL : 4 ≤ C.L) (h14 : 14 ≤ C.L ^ eMc)
  (heMc : eMc + 2 ≤ C.eM) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hD : ℓ.IsThirdPairData P 𝒳 Y eMc v A D)
  (hT : ℓ.IsThirdPairNear P 𝒳 Y T₁ D) (hv : ℓ.IsSecondBoxes P 𝒳 Y β' t D.base h₀ v A)
  (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (hβ₁ : β ≤ 1) (ht₀ : 0 ≤ t)
  (ht : C.spacing (P.oldOrder n) / C.spacing n * t ≤ e₁)
include hI hE hU hG hGc hL h14 heMc h𝒳 hY hD hT hv hβ₀ hβ hβ₁ ht₀ ht

/-- **`t` has its values in `G^c`** (Core, `eq:third-pair`) at the sites of `K₂`, and at those of
`Y_h^-` in `𝒲₂` or within `5M_c a_h` of it, if `k₁` has its values in `G^c` and if the elements of
`G^c` within `30000 e₁` of the identity have their logarithms in `𝔤^c`, which is so for small `e₁`
(`GaugeGroup.eventually_logM_mem_lieC_of_mem_sup`). -/
theorem gauge_mem_complexified (he₁ : e₁ ≤ 1 / 60000)
    (hlog : ∀ V ∈ G.complexified, ‖(V : Mat) - 1‖ ≤ 30000 * e₁ → LogM (V : Mat) ∈ G.lieC)
    (hk : ∀ z ∈ ℓ.thirdSurface P 𝒳 Y, z ∉ D.hole → D.frameGauge z ∈ G.complexified)
    {z : Site C.size} (hz : z ∈ ℓ.thirdBoxInner P 𝒳 Y)
    (hz' : z ∈ siteNbhd D.hole (5 * C.L ^ eMc * C.L ^ P.oldOrder n) ∨ z ∈ ℓ.thirdSurface P 𝒳 Y) :
    D.gauge z ∈ G.complexified := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  have hzb := thirdBoxInner_subset_thirdBox hz
  have hinner {g : GLN} (hg : g ∈ G.carrier) : D.innerGauge z * D.realGauge z * g ∈ G.complexified
    := mul_mem (mul_mem (hI.innerGauge_mem z hzb) (hGc (hI.realGauge_mem z))) (hGc hg)
  by_cases h₅ : z ∈ siteNbhd D.hole (5 * C.L ^ eMc * C.L ^ P.oldOrder n)
  · rw [hD.gauge_eq_coreGauge (mem_inter.2
      ⟨(mem_inter.1 (mem_inter.1 hzb).1).1, by rwa [← hD.hole_eq]⟩)]
    exact inv_mem (hinner (ThirdPairData.coreGauge_mem hI.surfaceGauge_mem z))
  have hzK := hz'.resolve_left h₅
  have hz₀ : z ∉ D.hole := fun h ↦ h₅ (subset_siteNbhd _ _ h)
  have hbox := hGc (hD.boxGauge_mem hv.gauge_mem z)
  have hf := inv_mem (hk z hzK hz₀)
  by_cases h₆ : z ∈ siteNbhd D.hole ((6 * C.L ^ eMc - 2) * C.L ^ P.oldOrder n)
  · have hϖ := hE.norm_transition_sub_one_le hU hG hL h14 heMc h𝒳 hY hD hT hv hβ₀ hβ hβ₁ ht₀ ht
      (he₁.trans (by norm_num)) hzK (fun h ↦ h₅ (siteNbhd_mono Subset.rfl (by
        simp only [add_mul, mul_assoc]; omega) h))
      (siteNbhd_mono Subset.rfl (by simp only [tsub_mul, mul_assoc]; omega) h₆)
    have hϖG : D.transition z ∈ G.complexified := mul_mem (mul_mem hbox hf)
      (hinner (hI.surfaceGauge_mem z))
    rw [ThirdPairData.gauge_of_notMem hz₀ fun _ ↦ hϖ.trans_lt (by linarith)]
    refine mul_mem (mul_mem (Subgroup.subset_closure ⟨_, ?_, rfl⟩) hbox) hf
    rw [ThirdPairData.twist, ThirdPairData.logTransition, ← neg_smul]
    exact (GaugeGroup.lieCSubmodule hG).smul_mem _
      ((GaugeGroup.lieCSubmodule hG).smul_mem _ (hlog _ hϖG hϖ))
  · rw [ThirdPairData.gauge_of_smooth_eq_zero hz₀ (hD.isSmoothCutoff.eq_zero z h₆)]
    exact mul_mem hbox hf

omit hGc in
/-- **The adjoint action of `t` at the bonds with an end in `K'₂`** (Core, the proof of
`prop:third-pair`(vi)): its norm at the first end is at most `64`. -/
theorem norm_Ad_gauge_le_of_end (he₀ : 0 ≤ e) (he : e ≤ 1 / 8) (he₁ : e₁ ≤ 1 / 1920000)
    (hx : x ∈ ℓ.thirdSurfaceNear P 𝒳 Y eMc ∨ x + unit _ μ ∈ ℓ.thirdSurfaceNear P 𝒳 Y eMc) (Z : Mat)
        :
    ‖Ad (D.gauge x) Z‖ ≤ 64 * ‖Z‖ := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  have hbox := (mem_sdiff.1 (h𝒳.mem_thirdBoxInner_sdiff_of_end hY hL h14 heMc
    (hx.imp_left fun h ↦ (mem_inter.1 h).1) (z := x) (by simp))).1
  refine hI.norm_Ad_gauge_le hD he₀ he hbox (fun h₅ ↦ ?_) Z
  have hx₁ {a : ℕ} (ha : a ≤ 6) :
      x ∉ siteNbhd D.hole ((4 * C.L ^ eMc + a) * C.L ^ P.oldOrder n) := fun h ↦
    h₅ (siteNbhd_mono Subset.rfl (by
      have := Nat.mul_le_mul_right (C.L ^ P.oldOrder n) ha
      simp only [add_mul, mul_assoc]; omega) h)
  rw [thirdSurfaceNear, ← hD.hole_eq] at hx
  by_cases hxn : x ∈ ℓ.thirdSurface P 𝒳 Y ∩ siteNbhd D.hole (9 * C.L ^ eMc * C.L ^ P.oldOrder n)
  · exact (hE.norm_transition_sub_one_le hU hG hL h14 heMc h𝒳 hY hD hT hv hβ₀ hβ hβ₁ ht₀ ht
      (he₁.trans (by norm_num)) (mem_inter.1 hxn).1 (hx₁ (by omega)) (mem_inter.1 hxn).2).trans
        (by linarith [(hE.near_le x (mem_inter.1 hxn).1).nonneg])
  have hy := hx.resolve_left hxn
  have hxK : x ∈ ℓ.thirdSurface P 𝒳 Y := by
    by_contra h
    have h' := h𝒳.mem_chainNbhd_of_add_unit hY hL h14 heMc h
      (by rwa [thirdSurfaceNear, ← hD.hole_eq])
    rw [← hD.hole_eq] at h'
    refine h₅ (mem_siteNbhd_of_dinf_le (k := 0) (subset_siteNbhd _ _ h') (j := 1) ?_
      (by simp only [mul_assoc]; omega))
    rw [dinf_comm]
    exact dinf_self_add_unit x μ
  exact (hE.norm_transition_sub_one_le_of_add_unit hU hG hL h14 heMc h𝒳 hY hD hT hv hβ₀ hβ hβ₁ ht₀
    ht (he₁.trans (by norm_num)) hxK (hx₁ le_rfl) (mem_inter.1 hy).2).trans (by linarith)

/-- **`prop:third-pair`(vi), the current of `R`** (Core): at the bonds with an end in `K'₂`,
`a_h³‖J(R)‖ ≤ 768 (1 + 512N) L⁶ e`, if the elements of `G^c` within `30000 e₁` of the identity have
their logarithms in `𝔤^c`.  At a bond which begins outside `K₂` the bound of `∂^*∂ℋ'''` is a
hypothesis. -/
theorem pow_mul_norm_current_config_le_of_end (he₀ : 0 ≤ e) (he : e ≤ 1 / (10240 * √N))
    (he₁ : e₁ ≤ 1 / 1920000)
    (hlog : ∀ V ∈ G.complexified, ‖(V : Mat) - 1‖ ≤ 30000 * e₁ → LogM (V : Mat) ∈ G.lieC)
    (hk : ∀ z ∈ ℓ.thirdSurface P 𝒳 Y, z ∉ D.hole → D.frameGauge z ∈ G.complexified)
    (hh : IsGField G D.half) (hα : 0 ≤ α) (hαN : (C.L : ℝ) ^ 2 * α ≤ 1 / (1024 * √N))
    (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α D.half)
    (hx : x ∈ ℓ.thirdSurfaceNear P 𝒳 Y eMc ∨ x + unit _ μ ∈ ℓ.thirdSurfaceNear P 𝒳 Y eMc)
    (h₂ : x ∉ ℓ.thirdSurface P 𝒳 Y → C.spacing (P.oldOrder n) ^ 3 *
      ‖Ds2 (C.spacing 0 : ℂ) 1 (D1 (C.spacing 0 : ℂ) 1 D.surfaceForm) μ x‖ ≤ e) :
    C.spacing (P.oldOrder n) ^ 3 * ‖current (C.spacing 0 : ℂ) hG D.config μ x‖ ≤
      768 * (1 + 512 * N) * (C.L : ℝ) ^ 6 * e := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  have hN : (1 : ℝ) ≤ √N := Real.one_le_sqrt.2 (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  have he8 : e ≤ 1 / 8 := he.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hx' := hx.imp_left fun h ↦ (mem_inter.1 h).1
  have hbox (z) (hz : dinf x z ≤ 3 * C.L ^ P.oldOrder n) :=
    (mem_sdiff.1 (h𝒳.mem_thirdBoxInner_sdiff_of_end hY hL h14 heMc hx' hz)).1
  refine (hI.pow_mul_norm_current_config_le_of_half hG hGc he h𝒳 he₀ hh hα hαN hP hbox
    (hI.pow_mul_norm_current_half_le_of_end h𝒳 hY hL h14 heMc hG hGc he hx' h₂) (fun z hz ↦ ?_)
    (by norm_num : (0 : ℝ) ≤ 64) (hI.norm_Ad_gauge_le_of_end hE hU hG hL h14 heMc h𝒳 hY hD hT hv
      hβ₀ hβ hβ₁ ht₀ ht he₀ he8 he₁ hx)).trans_eq (by ring)
  refine hI.gauge_mem_complexified hE hU hG hGc hL h14 heMc h𝒳 hY hD hT hv hβ₀ hβ hβ₁ ht₀ ht
    (he₁.trans (by norm_num)) hlog hk (hbox z (by omega)) (or_iff_not_imp_left.2 fun h₅ ↦ ?_)
  -- outside `5M_c a_h` the star lies in `K₂`
  rw [hD.hole_eq] at h₅
  have near : ∃ y ∈ ℓ.thirdSurfaceNear P 𝒳 Y eMc, dinf y z ≤ 2 := by
    rcases hx with hx | hx
    · exact ⟨x, hx, by omega⟩
    · refine ⟨_, hx, (dinf_triangle _ x z).trans (Nat.add_le_add ?_ hz)⟩
      rw [dinf_comm]
      exact dinf_self_add_unit x μ
  obtain ⟨y, hy, hyz⟩ := near
  refine mem_thirdSurface_of_dinf_le h𝒳 hY (mem_inter.1 hy).1 (fun h ↦ h₅ ?_) (mem_inter.1 hy).2 hyz
    (by simp only [mul_assoc]; omega)
  exact mem_siteNbhd_of_dinf_le (k := 0) (subset_siteNbhd _ _ h) hyz
    (by simp only [mul_assoc]; omega)

end Gauge

/-- **`prop:third-pair`(vi), the current of `R`** (Core), without a condition on logarithms: there
is a number `ρ`, which depends on `G` only, such that `a_h³‖J(R)‖ ≤ 768 (1 + 512N) L⁶ e` at the
bonds with an end in `K'₂` for inputs with `e₁ ≤ ρ`. -/
theorem exists_pow_mul_norm_current_config_le_of_end [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) :
    ∃ ρ > 0, ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}
    {β β' t e e₁ α : ℝ} {cr W₁ : Config N C.size} {H₁ H₂ y₁ S₀ T₁ A : Form1 N C.size}
    {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {D : ThirdPairData N C.toScales}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {x : Site C.size} {μ : Fin 4},
    ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D →
    ℓ.IsThirdPairInput P 𝒳 Y G eMc β e₁ W₁ y₁ S₀ T₁ D → IsGField G D.base →
    4 ≤ C.L → 14 ≤ C.L ^ eMc → eMc + 2 ≤ C.eM →
    ℓ.AreSmallOld P.toOperationParams 𝒳 → Cubes.IsUnionOfComponents 𝒳 Y →
    ℓ.IsThirdPairData P 𝒳 Y eMc v A D → ℓ.IsThirdPairNear P 𝒳 Y T₁ D →
    ℓ.IsSecondBoxes P 𝒳 Y β' t D.base h₀ v A → 0 ≤ β → β ≤ β' → β ≤ 1 → 0 ≤ t →
    C.spacing (P.oldOrder n) / C.spacing n * t ≤ e₁ →
    0 ≤ e → e ≤ 1 / (10240 * √N) → e₁ ≤ ρ →
    (∀ z ∈ ℓ.thirdSurface P 𝒳 Y, z ∉ D.hole → D.frameGauge z ∈ G.complexified) →
    IsGField G D.half → 0 ≤ α → (C.L : ℝ) ^ 2 * α ≤ 1 / (1024 * √N) →
    ℓ.HasThirdPlaquettes P 𝒳 Y α D.half →
    (x ∈ ℓ.thirdSurfaceNear P 𝒳 Y eMc ∨ x + unit _ μ ∈ ℓ.thirdSurfaceNear P 𝒳 Y eMc) →
    (x ∉ ℓ.thirdSurface P 𝒳 Y → C.spacing (P.oldOrder n) ^ 3 *
      ‖Ds2 (C.spacing 0 : ℂ) 1 (D1 (C.spacing 0 : ℂ) 1 D.surfaceForm) μ x‖ ≤ e) →
    C.spacing (P.oldOrder n) ^ 3 * ‖current (C.spacing 0 : ℂ) hG D.config μ x‖ ≤
      768 * (1 + 512 * N) * (C.L : ℝ) ^ 6 * e := by
  obtain ⟨δ, hδ, hlog⟩ := Metric.eventually_nhds_iff.1 (G.eventually_logM_mem_lieC_of_mem_sup)
  refine ⟨min (δ / 60000) (1 / 1920000), by positivity, ?_⟩
  intro C n ℓ P 𝒳 Y eMc β β' t e e₁ α cr W₁ H₁ H₂ y₁ S₀ T₁ A v D h₀ x μ hI hE hU hL h14 heMc h𝒳 hY
    hD hT hv hβ₀ hβ hβ₁ ht₀ ht he₀ he hρ hk hh hα hαN hP hx h₂
  have h₁ := hρ.trans (min_le_left _ _)
  refine hI.pow_mul_norm_current_config_le_of_end hE hU hG hGc hL h14 heMc h𝒳 hY hD hT hv hβ₀ hβ hβ₁
    ht₀ ht he₀ he (hρ.trans (min_le_right _ _)) (fun V hV h ↦ hlog ?_ V (Subgroup.mem_sup_left hV)
        rfl)
    hk hh hα hαN hP hx h₂
  rw [dist_eq_norm]
  linarith

end IsThirdPairInside

end Label

end CoreLean.WilsonLoop

end
