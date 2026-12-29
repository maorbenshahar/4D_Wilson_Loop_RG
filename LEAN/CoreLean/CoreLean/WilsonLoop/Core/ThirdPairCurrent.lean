module

public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.CurrentScaledForm
public import CoreLean.WilsonLoop.Core.LiftCurlDefect
public import CoreLean.WilsonLoop.Core.ThirdPairMoved

/-!
# The currents of the third pair next to the surface

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:third-pair`(vi), the first statement: at the
bonds which begin at a site of `K₂` in `𝒲₂` or within `9M_c a_h` of it, the currents of `U_R` and of
`R` are at most a multiple of the bounds of the inputs, in the unit `a_h`.

For `U_R` these are the current of `U_{h,1/2} = (e^{ia₀ℋ'''})^{w'''}` in `𝒲₂` and next to it, and
outside `𝒲₂` that of `e^{ia₀A_R}`, `A_R = (1 - θ_∂)A + θ_∂ℋ'''`, whose linear part has the terms
`∂^*∂A`, from the current of the base, `∂^*∂ℋ'''`, and the products with the differences of `θ_∂`.
For `R = c₁^t` it is the transform of the current of `c₁`, which `eq:third-inside` gives.

## Main statements

* `pow_mul_norm_current_expMul_one_sub_le`: the current of `e^{ia₀c}` and its linear part.
* `ThirdPairData.pow_mul_norm_current_gaugeForm_le`: the current of `e^{ia₀A_R}`.
* `current_gauge_of_dinf_le`: `J(U^g) = Ad_g J(U)` at one bond.
* `Label.IsThirdPairInside.pow_mul_norm_current_half_le_of_star`: the current of `U_{h,1/2}`.
* `Label.IsThirdPairInside.pow_mul_norm_current_gaugeField_le`: the current of `U_R`.
* `Label.IsThirdPairInside.pow_mul_norm_current_config_le`: the current of `R`.
* `Label.IsThirdPairInside.norm_Ad_gauge_le`: the adjoint action of `t`, from the bound of `ϖ`.

## Implementation notes

* **The transformation `t`.**  Its values in `G^c` are a hypothesis, as in
  `ThirdPairData.current_config`, and so is the bound of its adjoint action, for which the Core has
  the number `16`.  Where the bound of `ϖ` is known, the adjoint action is bounded by
  `norm_Ad_gauge_le`.  `ThirdPairCurrentEnds` removes both hypotheses.

## References

* Core, `prop:third-pair`(vi), `eq:current-expansion`, `eq:current-remainder`.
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

variable {G : GaugeGroup N}

/-! ### The current of an exponential -/

section Exponential

variable {S : Scales} {a m : ℝ} {x : Site S.size} {μ : Fin 4} {Λ : Finset (Site S.size)}

/-- **The current of `e^{ia₀c}` and its linear part** (Core, `eq:current-expansion` at the trivial
configuration), in a unit `a`: `a³‖J(e^{ia₀c}) - ∂^*∂c‖ ≤ 512N m`, for `N(c; ·) ≤ m` at the sites of
the star. -/
theorem pow_mul_norm_current_expMul_one_sub_le [NeZero N] (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) {c : Form1 N S.size} (ha : S.spacing 0 ≤ a)
    (hc : ∀ b ∈ bondsIn Λ, c b.1 b.2 ∈ G.lieC) (hb : (μ, x) ∈ innerBondsIn Λ)
    (hcm : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm 1 c a y ≤ m)
    (hm : m ≤ 1 / (48 * √N)) :
    a ^ 3 * ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) c 1) μ x -
      Ds2 (S.spacing 0 : ℂ) 1 (D1 (S.spacing 0 : ℂ) 1 c) μ x‖ ≤ 512 * N * m := by
  have h := pow_mul_norm_currentRemainder_le (t := 0) hG hGc (U := 1) (fun _ _ ↦ one_mem _) ha hc hb
    hcm (fun ν _ y _ ↦ by rw [plaq_one]; simp [hs, hs2, ntr]) (by positivity) hm
  have e := dStarD_add_currentRemainder (S.spacing 0 : ℂ) hG 1 c μ x
  rw [current_one, Pi.zero_apply, Pi.zero_apply, sub_zero] at e
  rwa [← e, add_sub_cancel_left]

/-- **The current of `e^{ia₀A_R}`** (Core, the proof of `prop:third-pair`(vi)),
`A_R = (1 - θ_∂)A + θ_∂ℋ'''`, in the unit `a_h`, at an inner bond of `Λ`, if the fields `A` and
`ℋ'''` are bounded there with their first differences by `e`, the current of `e^{ia₀A}` by `s` and
`∂^*∂ℋ'''` by `e`. -/
theorem ThirdPairData.pow_mul_norm_current_gaugeForm_le [NeZero N] {D : ThirdPairData N S} {h : ℕ}
    {β e s : ℝ} (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    (hθ : IsUnitCutoff S h 1 D.cutoff) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hA : ∀ y ∈ Λ, IsUnitBoundAt S 1 D.boxForm h (S.L ^ h) β y e e)
    (hB : ∀ y ∈ Λ, IsUnitBoundAt S 1 D.surfaceForm h (S.L ^ h) β y e e)
    (hAc : ∀ b ∈ bondsIn Λ, D.boxForm b.1 b.2 ∈ G.lieC)
    (hBc : ∀ b ∈ bondsIn Λ, D.surfaceForm b.1 b.2 ∈ G.lieC) (hb : (μ, x) ∈ innerBondsIn Λ)
    (hAJ : S.spacing h ^ 3 *
      ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) D.boxForm 1) μ x‖ ≤ s)
    (hB₂ : S.spacing h ^ 3 *
      ‖Ds2 (S.spacing 0 : ℂ) 1 (D1 (S.spacing 0 : ℂ) 1 D.surfaceForm) μ x‖ ≤ e)
    (he : e ≤ 1 / (384 * √N)) :
    S.spacing h ^ 3 *
        ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) D.gaugeForm 1) μ x‖ ≤
      s + (37 + 4608 * N) * e := by
  have hh := S.spacing_pos h
  have h0h : S.spacing 0 ≤ S.spacing h := S.spacing_monotone h.zero_le
  have hx : x ∈ Λ := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn Λ hb)).1
  have he₀ := (hA x hx).nonneg
  have hs₀ : 0 ≤ s := (by positivity : (0 : ℝ) ≤ _).trans hAJ
  have hN : (0 : ℝ) < √N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have he8 : 8 * e ≤ 1 / (48 * √N) := by
    calc _ ≤ 8 * (1 / (384 * √(N : ℝ))) := by linarith
      _ = _ := by field_simp; norm_num
  have star {ν : Fin 4} (hν : ν ≠ μ) {y : Site S.size}
      (hy : y ∈ ({x, x - unit _ ν} : Finset (Site S.size))) : y ∈ Λ := by
    obtain ⟨-, h₂⟩ := mem_innerBondsIn.1 hb ν hν
    rcases mem_insert.1 hy with rfl | hy
    · exact hx
    · rw [mem_singleton.1 hy]
      exact h₂ (mem_plaqCorners_self _ _ _)
  -- the unit `a_h` in the lattice unit
  have hu : S.spacing h = (S.L : ℝ) ^ h * S.spacing 0 := by
    have := S.spacing_div_spacing h 0
    rw [div_eq_iff (S.spacing_pos 0).ne'] at this
    simpa using this
  -- the products with the differences of a cut-off
  have cut {φ : Site S.size → ℝ} (hφ : IsUnitCutoff S h 1 φ) {B : Form1 N S.size}
      (hB : ∀ y ∈ Λ, IsUnitBoundAt S 1 B h (S.L ^ h) β y e e) :
      S.spacing h ^ 3 * ‖dStarD (S.spacing 0 : ℂ) 1 (scaleForm (fun y ↦ (φ y : ℂ)) B) μ x -
        (φ x : ℂ) • dStarD (S.spacing 0 : ℂ) 1 B μ x‖ ≤ 18 * e := by
    have h₀ : ‖(S.spacing 0 : ℂ)⁻¹‖ = (S.spacing 0)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
    have h₀' := (S.spacing_pos 0).ne'
    refine (norm_dStarD_scaleForm_sub_le (κ₁ := 1) (κ₂ := 1) hh
      (fun b hb ↦ (mul_norm_le_unitNorm hh.le b.1).trans
        ((hB b.2 (mem_bondsIn.1 hb).1).unitNorm_le _ (by simp [d1_self])))
      (fun y ν κ hy ↦ (sq_mul_norm_gradU_le_unitNorm hh.le (ν, κ)).trans
        ((hB y (hy (mem_plaqCorners_self _ _ _))).unitNorm_le _ (by simp [d1_self])))
      (fun y ν ↦ ?_) (fun y ν κ ↦ ?_) hb).trans_eq (by ring)
    · rw [norm_mul, h₀, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hu]
      refine le_of_eq_of_le ?_ (hφ.diff_le y ν)
      field_simp
    · rw [norm_mul, norm_mul, h₀, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, hu]
      refine le_of_eq_of_le ?_ (hφ.second_diff_le y ν κ)
      field_simp
  have c₁ := cut hθ.one_sub hA
  have c₂ := cut hθ hB
  -- the three remainders
  have r₁ := pow_mul_norm_current_expMul_one_sub_le (m := e) hG hGc h0h hAc hb
    (fun ν hν y hy ↦ (hA y (star hν hy)).unitNorm_le y (by simp [d1_self])) (by linarith)
  have hRc : ∀ b ∈ bondsIn Λ, D.gaugeForm b.1 b.2 ∈ G.lieC := fun b hb ↦
    (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).smul_mem _ (hAc b hb))
      ((G.lieCSubmodule hG).smul_mem _ (hBc b hb))
  have r₂ := pow_mul_norm_current_expMul_one_sub_le (m := 8 * e) hG hGc h0h hRc hb
    (fun ν hν y hy ↦ (isUnitBoundAt_gaugeForm hθ hβ₀ hβ₁ (hA y (star hν hy))
      (hB y (star hν hy))).unitNorm_le y (by simp [d1_self])) he8
  rw [← dStarD_apply] at r₁ r₂ hB₂
  set JA := current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) D.boxForm 1) μ x
  set JR := current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) D.gaugeForm 1) μ x
  have el : dStarD (S.spacing 0 : ℂ) 1 D.gaugeForm μ x =
      dStarD (S.spacing 0 : ℂ) 1 (scaleForm (fun y ↦ ((1 - D.cutoff y : ℝ) : ℂ)) D.boxForm) μ x +
        dStarD (S.spacing 0 : ℂ) 1 (scaleForm (fun y ↦ (D.cutoff y : ℂ)) D.surfaceForm) μ x := by
    rw [gaugeForm, map_add]
    rfl
  obtain ⟨t₀, t₁⟩ := hθ.mem_Icc x
  set θ := D.cutoff x
  have e : JR = (JR - dStarD (S.spacing 0 : ℂ) 1 D.gaugeForm μ x) +
      ((dStarD (S.spacing 0 : ℂ) 1 (scaleForm (fun y ↦ ((1 - D.cutoff y : ℝ) : ℂ))
          D.boxForm) μ x - ((1 - θ : ℝ) : ℂ) • dStarD (S.spacing 0 : ℂ) 1 D.boxForm μ x) +
        (dStarD (S.spacing 0 : ℂ) 1 (scaleForm (fun y ↦ (D.cutoff y : ℂ)) D.surfaceForm) μ x -
          (θ : ℂ) • dStarD (S.spacing 0 : ℂ) 1 D.surfaceForm μ x)) +
      (((1 - θ : ℝ) : ℂ) • (JA - (JA - dStarD (S.spacing 0 : ℂ) 1 D.boxForm μ x)) +
        (θ : ℂ) • dStarD (S.spacing 0 : ℂ) 1 D.surfaceForm μ x) := by
    rw [el]
    module
  have n₁ : ‖((1 - θ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have n₂ : ‖(θ : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg t₀]
  have hw : 0 ≤ S.spacing h ^ 3 := by positivity
  rw [e]
  refine (mul_le_mul_of_nonneg_left (norm_add₃_le.trans (add_le_add (add_le_add le_rfl
    (norm_add_le _ _)) ((norm_add_le _ _).trans (add_le_add
      ((norm_smul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) n₁).trans (norm_sub_le _
      _))) ((norm_smul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) n₂)))))) hw).trans ?_
  linarith

end Exponential

/-- **`J(U^g) = Ad_g J(U)` at a bond** (Core, `eq:current-covariance`), if `g` has its values in
`G^c` at the sites next to the first end of the bond. -/
theorem current_gauge_of_dinf_le {n : ℕ} [NeZero n] (a : ℂ) (hG : G.LieInput) (U : Config N n)
    {g : Site n → GLN} {x : Site n} (hg : ∀ z, dinf x z ≤ 1 → g z ∈ G.complexified) (μ : Fin 4) :
    current a hG (U.gauge g) μ x = Ad (g x) (current a hG U μ x) := by
  classical
  set g' : Site n → GLN := fun z ↦ if dinf x z ≤ 1 then g z else 1 with hg'
  have e (z : Site n) (hz : z ∈ siteNbhd {x} 1) : g' z = g z := by
    obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
    rw [mem_singleton.1 hw, dinf_comm] at hzw
    exact ite_eq_left hzw
  have hx : x ∈ siteNbhd {x} 1 := subset_siteNbhd _ _ (mem_singleton_self x)
  rw [current_congr_of_eqOnBondsIn (D := siteNbhd {x} 1) (U := U.gauge g) (U' := U.gauge g') a hG
    (fun b hb ↦ by
      rw [Config.gauge, Config.gauge, e _ (mem_bondsIn.1 hb).1, e _ (mem_bondsIn.1 hb).2])
    (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ),
    current_gauge a hG U (fun z ↦ ?_), AdF1, e x hx]
  rw [hg']
  dsimp only
  split_ifs with hz
  exacts [hg z hz, one_mem _]

/-! ### The currents at a label -/

namespace Label

/-- **The bounds `λ_j a_j⁻³` in the unit `a_h`**, for `j ≤ h`: `a_h³ λ_j ≤ L⁶ a_j³`. -/
theorem spacing_pow_mul_oldLayerDecay_le (S : Scales) {j h : ℕ} (hj : j ≤ h) :
    S.spacing h ^ 3 * oldLayerDecay S.L h j ≤ (S.L : ℝ) ^ 6 * S.spacing j ^ 3 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hs : S.spacing (j + d) = (S.L : ℝ) ^ d * S.spacing j := by
    have := S.spacing_div_spacing (j + d) j
    rw [div_eq_iff (S.spacing_pos j).ne'] at this
    simpa using this
  have hj' := S.spacing_pos j
  have key : (S.L : ℝ) ^ (d * 3) * ((S.L : ℝ) ^ (16 * (j + d - j - 2)))⁻¹ ≤ (S.L : ℝ) ^ 6 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ hL (by omega)
  calc _ = (S.L : ℝ) ^ (d * 3) * ((S.L : ℝ) ^ (16 * (j + d - j - 2)))⁻¹ * S.spacing j ^ 3 := by
        rw [hs, mul_pow, ← pow_mul, oldLayerDecay]; ring
    _ ≤ _ := by gcongr

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}
  {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N C.size}
  {D : ThirdPairData N C.toScales} {β β' e t α : ℝ} {cr : Config N C.size}
  {H₁ H₂ : Form1 N C.size} {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum
  n)} {x : Site C.size}

/-- The sites within `4a_h` of a site of `K₂` lie in `Y_h^-` and not in `𝒲₁`. -/
theorem AreSmallOld.mem_thirdBoxInner_sdiff (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hL : 4 ≤ C.L) (h14 : 14 ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) (hx : x ∈ ℓ.thirdSurface P 𝒳 Y) {z : Site C.size}
    (hz : dinf x z ≤ 4 * C.L ^ P.oldOrder n) :
    z ∈ ℓ.thirdBoxInner P 𝒳 Y \ ℓ.chainNbhd P.toOperationParams 𝒳 1 := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  obtain ⟨hxY, hxW⟩ := mem_inter.1 hx
  obtain ⟨⟨w, hw, hxw⟩, y, hy, hxy⟩ := mem_chainStrip.1 hxW
  have hx' : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (chainWidth C n P.toOperationParams / 4) := mem_siteNbhd.2 ⟨w, hw, hxw⟩
  refine mem_sdiff.2 ⟨h𝒳.mem_thirdBoxInner hY
    (mem_inter.1 (h𝒳.mem_thirdBox_of_dinf_le hY hxY hx' (by omega))).1
    (mem_siteNbhd_of_dinf_le hx' hz le_rfl) (by omega), fun h ↦ ?_⟩
  have h₁ := h𝒳.chainWidth_lt_dinf h hy
  have h₂ := dinf_triangle z x y
  rw [dinf_comm z x] at h₂
  omega

namespace IsThirdPairInside

section Star

variable [NeZero N] (hI : ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D) (hG : G.LieInput)
  (hGc : G.carrier ≤ G.complexified) (he : e ≤ 1 / (10240 * √N))
include hI hG hGc he

/-- **The current of `U_{h,1/2}`** (Core, the proof of `prop:third-pair`(vi)) at a bond near whose
first end `x` the configuration is `(e^{ia₀ℋ'''})^{w'''}`: with the bounds of `ℋ'''`, of its first
differences on the star, and of `∂^*∂ℋ'''` at the bond, in the unit `a_h`,
`J(U_{h,1/2}) = Ad_{w'''}(∂^*∂ℋ''' + 𝐅(1, ℋ'''))` is at most `(1 + 512N) e`. -/
theorem pow_mul_norm_current_half_le_of_star {x : Site C.size}
    (hbox : ∀ z, dinf x z ≤ 3 * C.L ^ P.oldOrder n →
      z ∈ ℓ.thirdBoxInner P 𝒳 Y \ ℓ.chainNbhd P.toOperationParams 𝒳 1) {μ : Fin 4}
    (h₁ : ∀ ν, ∀ y ∈ ({x, x - unit _ ν} : Finset (Site C.size)),
      unitNorm 1 D.surfaceForm (C.spacing (P.oldOrder n)) y ≤ e)
    (h₂ : C.spacing (P.oldOrder n) ^ 3 *
      ‖Ds2 (C.spacing 0 : ℂ) 1 (D1 (C.spacing 0 : ℂ) 1 D.surfaceForm) μ x‖ ≤ e) :
    C.spacing (P.oldOrder n) ^ 3 * ‖current (C.spacing 0 : ℂ) hG D.half μ x‖ ≤
      (1 + 512 * N) * e := by
  have hb : (μ, x) ∈ innerBondsIn (ℓ.thirdBox P 𝒳 Y \ ℓ.chainNbhd P.toOperationParams 𝒳 1) :=
    mem_innerBondsIn_of_forall_dinf_le (P := P) (fun z hz ↦ sdiff_subset_sdiff
      thirdBoxInner_subset_thirdBox Subset.rfl
        (hbox z hz)) μ
  rw [current_congr_of_eqOnBondsIn _ hG hI.half_eq hb,
    current_gauge_of_mem_carrier _ hG _ hI.surfaceGauge_mem, AdF1,
    G.opNorm_Ad (hI.surfaceGauge_mem x)]
  have h48 : 1 / (10240 * √(N : ℝ)) ≤ 1 / (48 * √N) := by
    have : (0 : ℝ) < √N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
    exact one_div_le_one_div_of_le (by positivity) (by gcongr; norm_num)
  have h := pow_mul_norm_current_expMul_one_sub_le (m := e) hG hGc
    (C.spacing_monotone (Nat.zero_le (P.oldOrder n)))
    (fun b _ ↦ GaugeGroup.lie_subset_lieC (hI.surface_mem b.1 b.2)) hb
    (fun ν _ ↦ h₁ ν)
    (he.trans h48)
  have hw : 0 ≤ C.spacing (P.oldOrder n) ^ 3 := pow_nonneg (C.spacing_pos _).le _
  refine (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ (Ds2 (C.spacing 0 : ℂ) 1
    (D1 (C.spacing 0 : ℂ) 1 D.surfaceForm) μ x)) hw).trans ?_
  linarith

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (he₀ : 0 ≤ e) (hh : IsGField G D.half)
  (hα : 0 ≤ α) (hαN : (C.L : ℝ) ^ 2 * α ≤ 1 / (1024 * √N))
  (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α D.half) {x : Site C.size}
  (hbox : ∀ z, dinf x z ≤ 3 * C.L ^ P.oldOrder n → z ∈ ℓ.thirdBoxInner P 𝒳 Y) {μ : Fin 4}
  (h₁ : C.spacing (P.oldOrder n) ^ 3 * ‖current (C.spacing 0 : ℂ) hG D.half μ x‖ ≤
    (1 + 512 * N) * e)
include h𝒳 he₀ hh hα hαN hP hbox h₁

/-- **The current of the two moves over `U_{h,1/2}`** (Core, the proof of `prop:third-pair`(vi)) in
the unit `a_h`, at a bond near whose first end the sites lie in `Y_h^-`, from the bound of the
current of `U_{h,1/2}`. -/
theorem pow_mul_norm_current_moved_half_le_of_half :
    C.spacing (P.oldOrder n) ^ 3 *
        ‖current (C.spacing 0 : ℂ) hG ((expMul (C.spacing 0 : ℂ) H₁ ((expMul (C.spacing 0 : ℂ) H₂
          D.half).gauge D.realGauge)).gauge fun z ↦ (D.realGauge z)⁻¹) μ x‖ ≤
      3 * (1 + 512 * N) * (C.L : ℝ) ^ 6 * e := by
  have h₂ := pow_mul_norm_current_moved_half_sub_le hI h𝒳 hG hGc hh he he₀ hα hαN hP hbox μ
  have hj := h𝒳.sc_label_le_oldOrder (thirdBoxInner_subset_thirdBox (hbox x (by simp)))
  have hdec := spacing_pow_mul_oldLayerDecay_le C.toScales hj
  set j := ℓ.toDomainSeq.toDomSeq.sc x
  set J := current (C.spacing 0 : ℂ) hG D.half μ x
  set J' := current (C.spacing 0 : ℂ) hG ((expMul (C.spacing 0 : ℂ) H₁ ((expMul (C.spacing 0 : ℂ) H₂
    D.half).gauge D.realGauge)).gauge fun z ↦ (D.realGauge z)⁻¹) μ x
  have hs := C.spacing_pos j
  have hw : 0 ≤ C.spacing (P.oldOrder n) ^ 3 := pow_nonneg (C.spacing_pos _).le _
  have hd : C.spacing (P.oldOrder n) ^ 3 * ‖J' - J‖ ≤ (2 + 1024 * N) * (C.L : ℝ) ^ 6 * e := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hs 3)
    calc _ = C.spacing (P.oldOrder n) ^ 3 * (C.spacing j ^ 3 * ‖J' - J‖) := by ring
      _ ≤ C.spacing (P.oldOrder n) ^ 3 *
          ((2 + 1024 * N) * (oldLayerDecay C.L (P.oldOrder n) j * e)) := by gcongr
      _ = (2 + 1024 * N) * e *
          (C.spacing (P.oldOrder n) ^ 3 * oldLayerDecay C.L (P.oldOrder n) j) := by ring
      _ ≤ (2 + 1024 * N) * e * ((C.L : ℝ) ^ 6 * C.spacing j ^ 3) := by gcongr
      _ = _ := by ring
  have hL6 : (1 : ℝ) ≤ (C.L : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have h₃ : (1 + 512 * (N : ℝ)) * e ≤ (1 + 512 * N) * (C.L : ℝ) ^ 6 * e := by
    gcongr
    exact le_mul_of_one_le_right (by positivity) hL6
  refine (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add J' J) hw).trans ?_
  linarith

/-- **The current of `R`** (Core, the proof of `prop:third-pair`(vi)) in the unit `a_h`, at a bond
near whose first end `x` the sites lie in `Y_h^-`, from the bound of the current of `U_{h,1/2}`:
here `t` has its values in `G^c` next to `x`, and its adjoint action at `x` a norm of at most `κ`.
-/
theorem pow_mul_norm_current_config_le_of_half
    (ht : ∀ z, dinf x z ≤ 1 → D.gauge z ∈ G.complexified) {κ : ℝ} (hκ₀ : 0 ≤ κ)
    (hκ : ∀ Z : Mat, ‖Ad (D.gauge x) Z‖ ≤ κ * ‖Z‖) :
    C.spacing (P.oldOrder n) ^ 3 * ‖current (C.spacing 0 : ℂ) hG D.config μ x‖ ≤
      12 * κ * (1 + 512 * N) * (C.L : ℝ) ^ 6 * e := by
  classical
  have hxi := hbox x (by simp)
  have hb : (μ, x) ∈ innerBondsIn (ℓ.thirdBox P 𝒳 Y) := mem_innerBondsIn_of_forall_dinf_le (P := P)
    (fun z hz ↦ thirdBoxInner_subset_thirdBox (hbox z hz)) μ
  have h := pow_mul_norm_current_moved_half_le_of_half hI hG hGc he h𝒳 he₀ hh hα hαN hP hbox h₁
  set c' := (expMul (C.spacing 0 : ℂ) H₁ ((expMul (C.spacing 0 : ℂ) H₂
    D.half).gauge D.realGauge)).gauge fun z ↦ (D.realGauge z)⁻¹ with hc'
  -- `w'` continued by `1`
  set w : Site C.size → GLN := fun z ↦ if z ∈ ℓ.thirdBox P 𝒳 Y then D.innerGauge z else 1 with hw
  have hwc (z) : w z ∈ G.complexified := by
    rw [hw]
    dsimp only
    split_ifs with hz
    exacts [hI.innerGauge_mem z hz, one_mem _]
  have eT : EqOnBondsIn (ℓ.thirdBox P 𝒳 Y) D.third ((c'.gauge D.realGauge).gauge w) := by
    intro b hb
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    have e₁ : w b.2 = D.innerGauge b.2 := ite_eq_left h₁
    have e₂ : w (b.2 + unit _ b.1) = D.innerGauge (b.2 + unit _ b.1) := ite_eq_left h₂
    rw [hI.third_eq b hb, Config.gauge, Config.gauge, e₁, e₂, expMul, hI.real_eq b hb, ← expMul,
      hc']
    simp only [Config.gauge]
    group
  have eJ : current (C.spacing 0 : ℂ) hG D.config μ x = Ad (D.gauge x) (Ad (D.innerGauge x)
      (Ad (D.realGauge x) (current (C.spacing 0 : ℂ) hG c' μ x))) := by
    have e₁ : w x = D.innerGauge x := ite_eq_left (thirdBoxInner_subset_thirdBox hxi)
    rw [ThirdPairData.config, current_gauge_of_dinf_le _ hG _ ht,
      current_congr_of_eqOnBondsIn _ hG eT hb, current_gauge _ hG _ hwc, AdF1,
          current_gauge_of_mem_carrier _ hG _ hI.realGauge_mem, AdF1,
      e₁]
  have hN : (1 : ℝ) ≤ √N := Real.one_le_sqrt.2 (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  have he8 : e ≤ 1 / 8 := he.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hw8 : ‖(D.innerGauge x : Mat) - 1‖ ≤ 1 / 8 := (hI.innerGauge_le x hxi).trans
    ((mul_le_of_le_one_left he₀ (oldLayerDecay_le_one C.toScales _ _)).trans he8)
  have hs : 0 ≤ C.spacing (P.oldOrder n) ^ 3 := pow_nonneg (C.spacing_pos _).le _
  rw [eJ]
  calc _ ≤ C.spacing (P.oldOrder n) ^ 3 *
        (κ * (4 * ‖current (C.spacing 0 : ℂ) hG c' μ x‖)) := by
        refine mul_le_mul_of_nonneg_left ((hκ _).trans (mul_le_mul_of_nonneg_left ?_ hκ₀)) hs
        refine ((MultiscaleAverages.norm_Ad_le_four_mul hw8 _).1).trans_eq ?_
        rw [G.opNorm_Ad (hI.realGauge_mem x)]
    _ = 4 * κ * (C.spacing (P.oldOrder n) ^ 3 * ‖current (C.spacing 0 : ℂ) hG c' μ x‖) := by ring
    _ ≤ 4 * κ * (3 * (1 + 512 * N) * (C.L : ℝ) ^ 6 * e) := by gcongr
    _ = _ := by ring

end Star

section

variable [NeZero N] (hI : ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D)
  (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
  (hL : 4 ≤ C.L) (h14 : 14 ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) (hG : G.LieInput)
  (hGc : G.carrier ≤ G.complexified) (he₀ : 0 ≤ e) (he : e ≤ 1 / (10240 * √N))
  (hx : x ∈ ℓ.thirdSurface P 𝒳 Y) (μ : Fin 4)
include hI h𝒳 hY hL h14 heMc hG hGc he₀ he hx

omit he₀ in
/-- **The current of `U_{h,1/2}` on `K₂`** (Core, the proof of `prop:third-pair`(vi)):
`J(U_{h,1/2}) = Ad_{w'''}(∂^*∂ℋ''' + 𝐅(1, ℋ'''))` is at most `(1 + 512N) e` in the unit `a_h`. -/
theorem pow_mul_norm_current_half_le :
    C.spacing (P.oldOrder n) ^ 3 * ‖current (C.spacing 0 : ℂ) hG D.half μ x‖ ≤
      (1 + 512 * N) * e :=
  hI.pow_mul_norm_current_half_le_of_star hG hGc he
    (fun _ hz ↦ h𝒳.mem_thirdBoxInner_sdiff hY hL h14 heMc hx (hz.trans (by omega)))
    (fun ν y hy ↦ (hI.surface_le x hx).unitNorm_le y (by
      rcases mem_insert.1 hy with rfl | hy
      · simp [d1_self]
      · rw [mem_singleton.1 hy]
        exact (WalkLocal.d1_sub_unit_le _ _).trans (Nat.one_le_pow _ _ C.L_pos)))
    (hI.surface_second_le x hx μ)

/-- **The current of the two moves over `U_{h,1/2}` on `K₂`** (Core, the proof of
`prop:third-pair`(vi)), in the unit `a_h`. -/
theorem pow_mul_norm_current_moved_half_le (hh : IsGField G D.half) (hα : 0 ≤ α)
    (hαN : (C.L : ℝ) ^ 2 * α ≤ 1 / (1024 * √N)) (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α D.half) :
    C.spacing (P.oldOrder n) ^ 3 *
        ‖current (C.spacing 0 : ℂ) hG ((expMul (C.spacing 0 : ℂ) H₁ ((expMul (C.spacing 0 : ℂ) H₂
          D.half).gauge D.realGauge)).gauge fun z ↦ (D.realGauge z)⁻¹) μ x‖ ≤
      3 * (1 + 512 * N) * (C.L : ℝ) ^ 6 * e :=
  hI.pow_mul_norm_current_moved_half_le_of_half hG hGc he h𝒳 he₀ hh hα hαN hP
    (fun _ hz ↦ (mem_sdiff.1 (h𝒳.mem_thirdBoxInner_sdiff hY hL h14 heMc hx
      (hz.trans (by omega)))).1) (hI.pow_mul_norm_current_half_le h𝒳 hY hL h14 heMc hG hGc he hx μ)

/-- **`prop:third-pair`(vi), the current of `U_R`** (Core): at the bonds which begin at a site of
`K₂` in `𝒲₂` or within `9M_c a_h + 1` sites of it, `a_h³‖J(U_R)‖ ≤ (38 + 4608N) e`.  The current of
the base at the sites of `K₂` outside `𝒲₂` is at most `t a_n⁻³`, as `U` is a reference field in the
boxes with the constant `t`, and `e` contains `t a_h/a_n`. -/
theorem pow_mul_norm_current_gaugeField_le (hD : ℓ.IsThirdPairData P 𝒳 Y eMc v A D)
    (hv : ℓ.IsSecondBoxes P 𝒳 Y β' t D.base h₀ v A) (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (hβ₁ : β ≤ 1)
    (ht₀ : 0 ≤ t) (ht : C.spacing (P.oldOrder n) / C.spacing n * t ≤ e)
    (hJ : ∀ z ∈ ℓ.thirdSurface P 𝒳 Y, z ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 →
      ∀ ν, C.spacing n ^ 3 * ‖current (C.spacing 0 : ℂ) hG D.base ν z‖ ≤ t)
    (hx' : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * C.L ^ eMc * C.L ^ P.oldOrder n + 1)) :
    C.spacing (P.oldOrder n) ^ 3 * ‖current (C.spacing 0 : ℂ) hG D.gaugeField μ x‖ ≤
      (38 + 4608 * N) * e := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  by_cases hnear : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (C.L ^ eMc * C.L ^ P.oldOrder n)
  · -- `U_R` is a transform of `U_{h,1/2}`
    rw [(current_eq_Ad_coreGauge hI hD h𝒳 hY hL h14 heMc hG (mem_inter.1 hx).1 hnear μ).2,
      G.opNorm_Ad (inv_mem (ThirdPairData.coreGauge_mem hI.surfaceGauge_mem x))]
    refine (pow_mul_norm_current_half_le hI h𝒳 hY hL h14 heMc hG hGc he hx μ).trans ?_
    gcongr <;> norm_num
  -- `U_R = e^{ia₀A_R}` on the star
  have hx₀ : x ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 := fun h ↦ hnear (subset_siteNbhd _ _ h)
  have hK (z) (hz : dinf x z ≤ 3 * C.L ^ P.oldOrder n) : z ∈ ℓ.thirdSurface P 𝒳 Y :=
    mem_thirdSurface_of_dinf_le h𝒳 hY hx hx₀ hx' hz (by rw [mul_assoc]; omega)
  have hb := mem_innerBondsIn_of_forall_dinf_le (P := P) hK μ
  obtain ⟨X, hX, hXY, hbox⟩ := h𝒳.exists_forall_mem_treatedBox hY hx
  have hF := hv.isBoxFrame_secondFrameGauge hX hXY
  rw [← hD.boxGauge_eq, ← hD.boxForm_eq] at hF
  have hv' := hD.boxGauge_mem hv.gauge_mem
  have hstar : siteNbhd {x} 1 ⊆ ℓ.thirdSurface P 𝒳 Y ∩ ℓ.treatedBox P.toOperationParams X :=
    fun z hz ↦ by
      obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
      rw [mem_singleton.1 hw, dinf_comm] at hzw
      exact mem_inter.2 ⟨hK z (by omega), hbox z (by omega)⟩
  have hs : (μ, x) ∈ innerBondsIn (siteNbhd {x} 1) :=
    mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ
  have eU : EqOnBondsIn (siteNbhd {x} 1) D.gaugeField
      (expMul (C.spacing 0 : ℂ) D.gaugeForm 1) := fun b hb ↦ by
    rw [expMul, Pi.one_apply, Pi.one_apply, mul_one]
    exact hD.gaugeField_eq_expU_gaugeForm h𝒳 hY
      ((hI.half_eq_of_thirdSurface h𝒳 hY).mono inter_subset_left) hv
      (bondsIn_mono (hstar.trans inter_subset_left) hb)
  have eA : EqOnBondsIn (siteNbhd {x} 1) (expMul (C.spacing 0 : ℂ) D.boxForm 1)
      (D.base.gauge D.boxGauge) := fun b hb ↦ by
    rw [expMul, Pi.one_apply, Pi.one_apply, mul_one]
    exact (hF.gauge_eq b (bondsIn_mono (hstar.trans inter_subset_right) hb)).symm
  rw [current_congr_of_eqOnBondsIn _ hG eU hs]
  have hN : (0 : ℝ) < √N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hnh := C.spacing_monotone (P.oldOrder_le n)
  have hh := C.spacing_pos (P.oldOrder n)
  have hn := C.spacing_pos n
  refine (ThirdPairData.pow_mul_norm_current_gaugeForm_le (s := e) hG hGc
    hD.isHoleCutoff.isUnitCutoff hβ₀ hβ₁ (fun y hy ↦ ?_)
    (fun y hy ↦ hI.surface_le y (mem_inter.1 (hstar hy)).1)
    (fun b hb ↦ GaugeGroup.lie_subset_lieC
      (hF.form_mem b (bondsIn_mono (hstar.trans inter_subset_right) hb)))
    (fun b _ ↦ GaugeGroup.lie_subset_lieC (hI.surface_mem b.1 b.2)) hs ?_
    (hI.surface_second_le x hx μ)
    (he.trans (one_div_le_one_div_of_le (by positivity) (by gcongr; norm_num)))).trans_eq (by ring)
  · obtain ⟨X', hX', hXY', hbox'⟩ := h𝒳.exists_forall_mem_treatedBox hY (mem_inter.1 (hstar hy)).1
    have hF' := (hv.isBoxFrame_secondFrameGauge hX' hXY').of_le_unit (P.oldOrder_le n) hβ₀ hβ ht₀
    rw [← hD.boxGauge_eq, ← hD.boxForm_eq] at hF'
    exact (hF'.isUnitBoundAt_form_one fun p hp ↦ isInnerSite_of_forall_dinf_le
      (r := C.L ^ P.oldOrder n) (fun z hz ↦ hbox' z (by omega)) ((dinf_le_d1 y p).trans hp)).mono
        ht ht
  · rw [current_congr_of_eqOnBondsIn _ hG eA hs, current_gauge_of_mem_carrier _ hG _ hv', AdF1,
      G.opNorm_Ad (hv' x)]
    have h := hJ x hx hx₀ μ
    have hq : C.spacing (P.oldOrder n) / C.spacing n ≤ 1 := (div_le_one hn).2 hnh
    calc _ = (C.spacing (P.oldOrder n) / C.spacing n) ^ 3 *
          (C.spacing n ^ 3 * ‖current (C.spacing 0 : ℂ) hG D.base μ x‖) := by
          rw [div_pow]; field_simp
      _ ≤ C.spacing (P.oldOrder n) / C.spacing n * t :=
          mul_le_mul (pow_le_of_le_one (by positivity) hq (by norm_num)) h (by positivity)
            (by positivity)
      _ ≤ e := ht

/-- **`prop:third-pair`(vi), the current of `R`** (Core): at the bonds which begin at a site `x` of
`K₂` where the adjoint action of `t` has a norm of at most `κ`,
`a_h³‖J(R)‖ ≤ 12κ (1 + 512N) L⁶ e`. -/
theorem pow_mul_norm_current_config_le (hh : IsGField G D.half) (hα : 0 ≤ α)
    (hαN : (C.L : ℝ) ^ 2 * α ≤ 1 / (1024 * √N)) (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α D.half)
    (ht : ∀ z, D.gauge z ∈ G.complexified) {κ : ℝ} (hκ₀ : 0 ≤ κ)
    (hκ : ∀ Z : Mat, ‖Ad (D.gauge x) Z‖ ≤ κ * ‖Z‖) :
    C.spacing (P.oldOrder n) ^ 3 * ‖current (C.spacing 0 : ℂ) hG D.config μ x‖ ≤
      12 * κ * (1 + 512 * N) * (C.L : ℝ) ^ 6 * e :=
  hI.pow_mul_norm_current_config_le_of_half hG hGc he h𝒳 he₀ hh hα hαN hP
    (fun _ hz ↦ (mem_sdiff.1 (h𝒳.mem_thirdBoxInner_sdiff hY hL h14 heMc hx
      (hz.trans (by omega)))).1) (hI.pow_mul_norm_current_half_le h𝒳 hY hL h14 heMc hG hGc he hx μ)
    (fun z _ ↦ ht z) hκ₀ hκ

end

/-- **The adjoint action of `t`** (Core, the proof of `prop:third-pair`(vi)): at a site of `Y_h^-`
in `𝒲₂` or within `5M_c a_h` of it, or where the transformation `ϖ` between the two gauges is near
the identity, its norm is at most `64`. -/
theorem norm_Ad_gauge_le [NeZero N] (hI : ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D)
    (hD : ℓ.IsThirdPairData P 𝒳 Y eMc v A D) (he₀ : 0 ≤ e) (he : e ≤ 1 / 8)
    (hx : x ∈ ℓ.thirdBoxInner P 𝒳 Y)
    (hϖ : x ∉ siteNbhd D.hole (5 * C.L ^ eMc * C.L ^ P.oldOrder n) →
      ‖(D.transition x : Mat) - 1‖ ≤ 1 / 32) (Z : Mat) :
    ‖Ad (D.gauge x) Z‖ ≤ 64 * ‖Z‖ := by
  have hw8 : ‖(D.innerGauge x : Mat) - 1‖ ≤ 1 / 8 :=
    (hI.innerGauge_le x hx).trans
      ((mul_le_of_le_one_left he₀ (oldLayerDecay_le_one C.toScales _ _)).trans he)
  have hinner {g : GLN} (hg : g ∈ G.carrier) (Z : Mat) :
      ‖Ad (D.innerGauge x * D.realGauge x * g)⁻¹ Z‖ ≤ 4 * ‖Z‖ := by
    rw [mul_inv_rev, mul_inv_rev, Ad_mul, Ad_mul, G.opNorm_Ad (inv_mem hg),
      G.opNorm_Ad (inv_mem (hI.realGauge_mem x))]
    exact (MultiscaleAverages.norm_Ad_le_four_mul hw8 Z).2
  by_cases hx₅ : x ∈ siteNbhd D.hole (5 * C.L ^ eMc * C.L ^ P.oldOrder n)
  · rw [hD.gauge_eq_coreGauge (mem_inter.2
      ⟨(mem_inter.1 (thirdBoxInner_subset_thirdBox hx)).1, by rwa [← hD.hole_eq]⟩)]
    exact (hinner (ThirdPairData.coreGauge_mem hI.surfaceGauge_mem x) Z).trans
      (by linarith [norm_nonneg Z])
  have hϖ' := hϖ hx₅
  have e₁ : D.gauge x = expU (Complex.I • D.twist x) * D.transition x * (D.nearGauge x)⁻¹ := by
    rw [ThirdPairData.gauge_of_notMem (fun h ↦ hx₅ (subset_siteNbhd _ _ h))
      fun _ ↦ hϖ'.trans_lt (by norm_num), ThirdPairData.transition]
    group
  have hlog : ‖Complex.I • D.twist x‖ ≤ 1 / 16 := by
    have h₁ : ‖(D.smooth x : ℂ)‖ ≤ 1 := by
      obtain ⟨h₀, h₁⟩ := hD.isSmoothCutoff.mem_Icc x
      rwa [Complex.norm_real, Real.norm_of_nonneg h₀]
    have h₂ := RegularAverages.norm_LogM_le (hϖ'.trans (by norm_num))
    rw [norm_smul, Complex.norm_I, one_mul, ThirdPairData.twist, norm_neg, norm_smul,
      ThirdPairData.logTransition, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans (by linarith)
  have hE : ‖((expU (Complex.I • D.twist x) : GLN) : Mat) - 1‖ ≤ 1 / 8 := by
    have h := (abs_le.1 (Real.abs_exp_sub_one_le (x := ‖Complex.I • D.twist x‖)
      (by rw [abs_of_nonneg (norm_nonneg _)]; linarith))).2
    rw [abs_of_nonneg (norm_nonneg _)] at h
    exact (norm_expU_sub_one_le _).1.trans (h.trans (by linarith))
  rw [e₁, Ad_mul, Ad_mul]
  have h₁ := (MultiscaleAverages.norm_Ad_le_four_mul hE
    (Ad (D.transition x) (Ad (D.nearGauge x)⁻¹ Z))).1
  have h₂ := (MultiscaleAverages.norm_Ad_le_four_mul (hϖ'.trans (by norm_num))
    (Ad (D.nearGauge x)⁻¹ Z)).1
  have h₃ := hinner (hI.surfaceGauge_mem x) Z
  rw [← ThirdPairData.nearGauge] at h₃
  linarith

end IsThirdPairInside

end Label

end CoreLean.WilsonLoop

end
