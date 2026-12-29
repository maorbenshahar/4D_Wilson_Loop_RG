module

public import CoreLean.WilsonLoop.Core.ThirdPair
public import CoreLean.WilsonLoop.Core.ChainCutTrivial
public import CoreLean.WilsonLoop.Core.ChainSecondMove

/-!
# The third configuration as one pair, at the treated components of a label

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:third-pair`, (i), (ii), and the first
statement of (iii).  The data of `Core/ThirdPair.lean` are those of the chain of a label `ℓ` with
the treated components `𝒳` and a domain `Y₁`: the hole is `𝒲₂`, the frame is `ṽ` with the form `A`
of the boxes, and the cut-off functions are `θ_∂` and `χ_♯`.

## Main definitions

* `Label.thirdSurface`: the set `K₂` of the sites within `σ/4` of the surface of `𝒲₂`,
  `σ = M R_{h+1} a_{h+1}`, for the components in the domain.
* `Label.IsThirdPairData`: the data are those of the chain.
* `Label.IsThirdPairNear`: the relations of `c₁` and `U_{h,1/2}` on the bonds of `K₂`, the
  conclusions of `prop:third-configuration`(iv) and `eq:third-inside`.

## Main statements

* `Label.exists_isThirdPairData`: the data exist, for any configurations and transformations.
* `Label.AreSmallOld.exists_forall_mem_treatedBox`: next to a site of `K₂` lies one box only.
* `Label.IsThirdPairData.gauge_eq_nearGauge_inv`: `t = κ₁⁻¹` on `K₂` within `5M_c a_h` of `𝒲₂`.
* `Label.IsThirdPairData.eq_frame_of_far`: `prop:third-pair`(i).
* `Label.IsThirdPairNear.config_eq_expU`, `Label.IsThirdPairNear.gaugeField_eq_expU`:
  `prop:third-pair`(ii).
* `Label.IsThirdPairData.base_gauge_eq_expU_boxForm`: `U^ṽ = e^{ia₀A}` on `K₂`.
* `Label.IsThirdPairNear.gaugeField_eq_expU_gaugeForm`: `U_R = e^{ia₀A_R}` on `K₂`,
  `prop:third-pair`(iii); `Label.IsThirdPairData.gaugeField_eq_expU_gaugeForm` is the same from the
  relation of `U_{h,1/2}` alone.

## Implementation notes

The distance `σ/4` is read as the integer part of a quarter of the number of sites of `σ`, and the
distance from the surface as the distance from both `𝒲₂` and its complement.

## References

* Core, `prop:third-pair`, `prop:third-inside`, `prop:third-configuration`(iv).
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

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}

namespace Label

/-- The width of a layer has at least `L` sites. -/
theorem L_le_chainWidth (C : CubeSystem) (n : ℕ) (P : OperationParams) :
    C.L ≤ chainWidth C n P := by
  have hM : 0 < C.M := pow_pos C.L_pos _
  have hR : 0 < C.R (P.oldOrder n + 1) := pow_pos C.L_pos _
  exact (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos hM hR))

variable (ℓ P 𝒳 Y) in
/-- **The set `K₂`** (Core, `prop:third-inside`): the sites of the domain `Y` within `σ/4` of the
surface of `𝒲₂`, `σ = M R_{h+1} a_{h+1}`: those within this distance of `𝒲₂` and of its
complement. -/
def thirdSurface : Finset (Site C.size) :=
  (C.pi n ℓ.ord_le).unionSites Y ∩
    ℓ.chainStrip P.toOperationParams 𝒳 (chainWidth C n P.toOperationParams / 4)

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
include h𝒳

/-- `K₂` does not meet `𝒲₁`. -/
theorem disjoint_thirdSurface_chainNbhd_one :
    Disjoint (ℓ.thirdSurface P 𝒳 Y) (ℓ.chainNbhd P.toOperationParams 𝒳 1) :=
  disjoint_left.2 fun _ hx ↦ (mem_chainCollar.1 (h𝒳.chainStrip_subset_chainCollar
    (Nat.div_le_self _ 4) (mem_inter.1 hx).2)).2

/-- **Next to a site of `K₂` lies one box**: the sites within `σ/2` of it are sites of the box of a
component in the domain. -/
theorem exists_forall_mem_treatedBox (hY : Cubes.IsUnionOfComponents 𝒳 Y) {x : Site C.size}
    (hx : x ∈ ℓ.thirdSurface P 𝒳 Y) :
    ∃ X ∈ 𝒳, X ⊆ Y ∧ ∀ z, dinf x z ≤ chainWidth C n P.toOperationParams / 2 →
      z ∈ ℓ.treatedBox P.toOperationParams X := by
  obtain ⟨hxY, hxW⟩ := mem_inter.1 hx
  obtain ⟨⟨w, hw, hxw⟩, -⟩ := mem_chainStrip.1 hxW
  obtain ⟨X, hX, hwX⟩ := mem_chainNbhd.1 hw
  have h₁ := (h𝒳 X hX).isActive.oldOrder_lt_baseOrder
  have h₂ := (h𝒳 X hX).isActive.baseOrder_add_one_lt
  have h₀ := C.L_pos.trans_le (L_le_chainWidth C n P.toOperationParams)
  have key (z) (hz : dinf x z ≤ chainWidth C n P.toOperationParams / 2) :
      z ∈ ℓ.treatedBox P.toOperationParams X := by
    refine oldNbhd_mono (by norm_num) ((h𝒳 X hX).oldNbhd_subset_oldNbhd le_rfl h₁ (by omega)
      (by norm_num) (?_ : z ∈ ℓ.oldNbhd X (P.oldOrder n) 3))
    by_contra h
    have := distGE_oldNbhd (ℓ := ℓ) (X := X) (h𝒳 X hX).oldOrder_lt 2 1 w hwX z (mem_compl.2 h)
    rw [one_mul] at this
    change chainWidth C n P.toOperationParams ≤ _ at this
    have hwz := dinf_triangle w x z
    rw [dinf_comm w x] at hwz
    omega
  exact ⟨X, hX, hY.subset_of_mem_unionSites hX
    ((h𝒳 X hX).treatedBox_subset_unionSites (key x (by simp))) hxY, key⟩

end AreSmallOld

/-! ### The data at a label -/

variable (ℓ P 𝒳 Y) in
/-- **The data of the third pair are those of the chain** (Core, `prop:third-pair`): the hole
`𝒲₂` and the set `𝒲₁`, the frame `ṽ` and the form `A` of the boxes of the components in the domain
`Y = Y₁`, the function `θ_∂`, and the function `χ_♯` with the radii `5M_c a_h` and
`(6M_c - 2)a_h`. -/
structure IsThirdPairData (eMc : ℕ) (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (A : Form1 N C.size) (D : ThirdPairData N C.toScales) : Prop where
  hole_eq : D.hole = ℓ.chainNbhd P.toOperationParams 𝒳 2
  core_eq : D.core = ℓ.chainNbhd P.toOperationParams 𝒳 1
  radius_eq : D.radius = 8 * C.L ^ eMc * C.L ^ P.oldOrder n
  boxGauge_eq : D.boxGauge = ℓ.secondFrameGauge P 𝒳 Y v
  boxForm_eq : D.boxForm = ℓ.secondBoxForm P 𝒳 Y A
  isHoleCutoff : IsHoleCutoff C.toScales eMc (P.oldOrder n) D.hole D.cutoff
  isSmoothCutoff : IsSmoothCutoff C.toScales (P.oldOrder n) (5 * C.L ^ eMc * C.L ^ P.oldOrder n)
    ((6 * C.L ^ eMc - 2) * C.L ^ P.oldOrder n) D.hole D.smooth

/-- **The data exist** for any configurations, transformations and forms (Core,
`prop:third-pair`): the two cut-off functions do. -/
theorem exists_isThirdPairData (hL : 28 ≤ C.L) (heMc : 1 ≤ eMc) (v : Site C.size → GLN)
    (A : Form1 N C.size) (D₀ : ThirdPairData N C.toScales) :
    ∃ D : ThirdPairData N C.toScales, ℓ.IsThirdPairData P 𝒳 Y eMc v A D ∧
      D.third = D₀.third ∧ D.base = D₀.base ∧ D.half = D₀.half ∧ D.frameGauge = D₀.frameGauge ∧
      D.innerGauge = D₀.innerGauge ∧ D.realGauge = D₀.realGauge ∧
      D.surfaceGauge = D₀.surfaceGauge ∧ D.surfaceForm = D₀.surfaceForm := by
  have hM : 28 ≤ C.L ^ eMc := hL.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 heMc) _)
  obtain ⟨θ, hθ⟩ := exists_isHoleCutoff C.toScales (P.oldOrder n)
    (ℓ.chainNbhd P.toOperationParams 𝒳 2) heMc
  obtain ⟨χ, hχ⟩ := exists_isSmoothCutoff C.toScales (P.oldOrder n)
    (ℓ.chainNbhd P.toOperationParams 𝒳 2) (r₀ := 5 * C.L ^ eMc * C.L ^ P.oldOrder n)
    (r₁ := (6 * C.L ^ eMc - 2) * C.L ^ P.oldOrder n) (by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by omega))
  exact ⟨{ D₀ with
    hole := ℓ.chainNbhd P.toOperationParams 𝒳 2
    core := ℓ.chainNbhd P.toOperationParams 𝒳 1
    radius := 8 * C.L ^ eMc * C.L ^ P.oldOrder n
    boxGauge := ℓ.secondFrameGauge P 𝒳 Y v
    boxForm := ℓ.secondBoxForm P 𝒳 Y A
    cutoff := θ
    smooth := χ }, ⟨rfl, rfl, rfl, rfl, rfl, hθ, hχ⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N C.size}
  {D : ThirdPairData N C.toScales} {G : GaugeGroup N}

namespace IsThirdPairData

variable (hD : ℓ.IsThirdPairData P 𝒳 Y eMc v A D)
include hD

/-- `ṽ` has its values in `G`. -/
theorem boxGauge_mem (hv : ∀ x, v x ∈ G.carrier) (x : Site C.size) : D.boxGauge x ∈ G.carrier := by
  rw [hD.boxGauge_eq]
  exact secondFrameGauge_mem hv x

/-- `K₂` does not meet the set `𝒲₁` of the data. -/
theorem disjoint_core (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) :
    Disjoint (ℓ.thirdSurface P 𝒳 Y) D.core := by
  rw [hD.core_eq]
  exact h𝒳.disjoint_thirdSurface_chainNbhd_one

/-- **`t = κ₁⁻¹` on `K₂` in `𝒲₂` and within `5M_c a_h` of it** (Core, `prop:third-pair`). -/
theorem gauge_eq_nearGauge_inv (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) {x : Site C.size}
    (hx : x ∈ ℓ.thirdSurface P 𝒳 Y)
    (hx' : x ∈ siteNbhd D.hole (5 * C.L ^ eMc * C.L ^ P.oldOrder n)) :
    D.gauge x = (D.nearGauge x)⁻¹ :=
  ThirdPairData.gauge_eq_nearGauge_inv hD.isSmoothCutoff hx'
    (disjoint_left.1 (hD.disjoint_core h𝒳) hx)

omit hD in
/-- The outer radius of `χ_♯` is less than `6M_c a_h`. -/
theorem outer_add_le (heMc : 1 ≤ C.L ^ eMc) :
    (6 * C.L ^ eMc - 2) * C.L ^ P.oldOrder n + 1 ≤ 6 * C.L ^ eMc * C.L ^ P.oldOrder n := by
  have h₀ := pow_pos C.L_pos (P.oldOrder n)
  have h := Nat.sub_mul (6 * C.L ^ eMc) 2 (C.L ^ P.oldOrder n)
  have : 2 * C.L ^ P.oldOrder n ≤ 6 * C.L ^ eMc * C.L ^ P.oldOrder n :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **`prop:third-pair`(i)**: `R = W₁^ṽ` on the bonds of `Y₁` farther than `6M_c a_h` from `𝒲₂`; and
on the bonds farther than `8M_c a_h`, `𝕁_R = Ad_ṽ 𝕁_{W₁}` at the interior bonds of `Y₁`,
`U_R = U^ṽ`, and `A'' = Ad_ṽ A'₁` for the form `A'₁` with `W₁ = e^{ia₀A'₁}U`. -/
theorem eq_frame_of_far [NeZero N] (hG : G.LieInput) (hv : ∀ x, v x ∈ G.carrier)
    {W₁ : Config N C.size} {A₁ : Form1 N C.size}
    (hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y \ D.hole) D.third (W₁.gauge D.frameGauge))
    (hW : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y \ D.hole) W₁
      (expMul (C.spacing 0 : ℂ) A₁ D.base))
    (hA : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y \ D.hole),
      C.spacing 0 * ‖A₁ b.1 b.2‖ < Real.log 2) :
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y \
        siteNbhd D.hole (6 * C.L ^ eMc * C.L ^ P.oldOrder n)) D.config (W₁.gauge D.boxGauge) ∧
      (∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites Y),
        b.2 ∉ siteNbhd D.hole (8 * C.L ^ eMc * C.L ^ P.oldOrder n) →
        b.2 + unit _ b.1 ∉ siteNbhd D.hole (8 * C.L ^ eMc * C.L ^ P.oldOrder n) →
        current (C.spacing 0 : ℂ) hG D.config b.1 b.2 =
          Ad (D.boxGauge b.2) (current (C.spacing 0 : ℂ) hG W₁ b.1 b.2)) ∧
      EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y \
        siteNbhd D.hole (8 * C.L ^ eMc * C.L ^ P.oldOrder n)) D.gaugeField
          (D.base.gauge D.boxGauge) ∧
      EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y \
        siteNbhd D.hole (8 * C.L ^ eMc * C.L ^ P.oldOrder n)) D.form (AdF1 D.boxGauge A₁) := by
  have h₆ := outer_add_le (P := P) (n := n) (Nat.one_le_pow eMc _ C.L_pos)
  have h₈ : 6 * C.L ^ eMc * C.L ^ P.oldOrder n ≤ 8 * C.L ^ eMc * C.L ^ P.oldOrder n :=
    Nat.mul_le_mul_right _ (by omega)
  have hv' := hD.boxGauge_mem hv
  have mono {r r' : ℕ} (h : r ≤ r') {x : Site C.size} (hx : x ∉ siteNbhd D.hole r') :
      x ∉ siteNbhd D.hole r := fun h' ↦ hx (siteNbhd_mono Subset.rfl h h')
  refine ⟨(ThirdPairData.eqOnBondsIn_config_frame hD.isSmoothCutoff hc).mono
      (sdiff_subset_sdiff Subset.rfl (siteNbhd_mono Subset.rfl (by omega))),
    fun b hb h₁ h₂ ↦ ThirdPairData.current_config_eq hG hD.isSmoothCutoff hc hv' _ hb
      (mono (by omega) h₁) (mono (by omega) h₂), fun b hb ↦ ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    rw [← hD.radius_eq] at h₁ h₂
    exact ThirdPairData.gaugeField_eq_gauge (mem_sdiff.1 h₁).2 (mem_sdiff.1 h₂).2
  · have := ThirdPairData.form_eq_AdF1 hD.isSmoothCutoff
      (by rw [hD.radius_eq]; omega) hc hv' hW hA
    rwa [hD.radius_eq] at this

/-- **`U^ṽ = e^{ia₀A}` on the bonds of `K₂`** (Core, `prop:second-configuration`(b)): each of them
lies in the box of one component. -/
theorem base_gauge_eq_expU_boxForm (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) {β t : ℝ}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hv : ℓ.IsSecondBoxes P 𝒳 Y β t D.base h₀ v A)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y)) :
    D.base.gauge D.boxGauge b.1 b.2 =
      expU ((Complex.I * (C.spacing 0 : ℂ)) • D.boxForm b.1 b.2) := by
  obtain ⟨X, hX, hXY, hbox⟩ := h𝒳.exists_forall_mem_treatedBox hY (mem_bondsIn.1 hb).1
  rw [hD.boxGauge_eq, hD.boxForm_eq]
  exact (hv.isBoxFrame_secondFrameGauge hX hXY).gauge_eq b (mem_bondsIn.2 ⟨hbox _ (by simp),
    hbox _ ((dinf_self_add_unit _ _).trans (by
      have := L_le_chainWidth C n P.toOperationParams
      have := C.one_lt_L
      omega))⟩)

/-- **`U_R = e^{ia₀A_R}` on the bonds of `K₂`** (Core, `prop:third-pair`(iii)), if
`U_{h,1/2} = (e^{ia₀ℋ'''})^{w'''}` on the bonds of `K₂ ∩ 𝒲₂` (`eq:third-inside`). -/
theorem gaugeField_eq_expU_gaugeForm (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) {β t : ℝ}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hU : EqOnBondsIn (ℓ.thirdSurface P 𝒳 Y ∩ D.hole) D.half
      ((expMul (C.spacing 0 : ℂ) D.surfaceForm 1).gauge D.surfaceGauge))
    (hv : ℓ.IsSecondBoxes P 𝒳 Y β t D.base h₀ v A)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y)) :
    D.gaugeField b.1 b.2 = expU ((Complex.I * (C.spacing 0 : ℂ)) • D.gaugeForm b.1 b.2) := by
  refine ThirdPairData.gaugeField_eq_expU_gaugeForm (hD.disjoint_core h𝒳)
    (fun x hx ↦ hD.isHoleCutoff.eq_one x (subset_siteNbhd _ _ hx))
    (fun x hx ↦ hD.isHoleCutoff.eq_zero x (by rwa [← hD.radius_eq])) hU
    (fun b hb ↦ hD.base_gauge_eq_expU_boxForm h𝒳 hY hv (bondsIn_mono sdiff_subset hb)) hb

end IsThirdPairData

/-! ### The relations next to the surface -/

variable (ℓ P 𝒳 Y) in
/-- **The relations of the third configuration next to the surface of `𝒲₂`** (Core), which
`prop:third-pair` reads: `c₁ = (e^{ia₀T₁})^{κ₁}` on the bonds of `K₂`
(`prop:third-configuration`(iv)), and `U_{h,1/2} = (e^{ia₀ℋ'''})^{w'''}` on the bonds of
`K₂ ∩ 𝒲₂` (`eq:third-inside`). -/
structure IsThirdPairNear (T₁ : Form1 N C.size) (D : ThirdPairData N C.toScales) : Prop where
  third_eq : EqOnBondsIn (ℓ.thirdSurface P 𝒳 Y) D.third
    ((expMul (C.spacing 0 : ℂ) T₁ 1).gauge D.nearGauge)
  half_eq : EqOnBondsIn (ℓ.thirdSurface P 𝒳 Y ∩ D.hole) D.half
    ((expMul (C.spacing 0 : ℂ) D.surfaceForm 1).gauge D.surfaceGauge)

namespace IsThirdPairNear

variable {T₁ : Form1 N C.size} (hT : ℓ.IsThirdPairNear P 𝒳 Y T₁ D)
  (hD : ℓ.IsThirdPairData P 𝒳 Y eMc v A D) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
include hT hD h𝒳

/-- **`prop:third-pair`(ii), the configuration**: `R = e^{ia₀T₁}` on the bonds of `K₂` each of whose
ends lies in `𝒲₂` or within `5M_c a_h` of it. -/
theorem config_eq_expU {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y))
    (h₁ : b.2 ∈ siteNbhd D.hole (5 * C.L ^ eMc * C.L ^ P.oldOrder n))
    (h₂ : b.2 + unit _ b.1 ∈ siteNbhd D.hole (5 * C.L ^ eMc * C.L ^ P.oldOrder n)) :
    D.config b.1 b.2 = expU ((Complex.I * (C.spacing 0 : ℂ)) • T₁ b.1 b.2) :=
  ThirdPairData.config_eq_expU hD.isSmoothCutoff (hD.disjoint_core h𝒳) hT.third_eq hb h₁ h₂

/-- **`prop:third-pair`(ii), the gauge field**: `U_R = e^{ia₀ℋ'''}` on the bonds of `K₂` whose first
end lies in `𝒲₂` or within `6M_c a_h` of it, among them those which cross the surface from `𝒲₂`. -/
theorem gaugeField_eq_expU {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y))
    (h₁ : b.2 ∈ siteNbhd D.hole (6 * C.L ^ eMc * C.L ^ P.oldOrder n)) :
    D.gaugeField b.1 b.2 = expU ((Complex.I * (C.spacing 0 : ℂ)) • D.surfaceForm b.1 b.2) := by
  refine ThirdPairData.gaugeField_eq_expU (hD.disjoint_core h𝒳) hT.half_eq hb
    (hD.isHoleCutoff.eq_one _ h₁) (siteNbhd_mono Subset.rfl ?_ h₁)
  rw [hD.radius_eq]
  exact Nat.mul_le_mul_right _ (by omega)

/-- **`U_R = e^{ia₀A_R}` on the bonds of `K₂`** (Core, `prop:third-pair`(iii)). -/
theorem gaugeField_eq_expU_gaugeForm {β t : ℝ}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hv : ℓ.IsSecondBoxes P 𝒳 Y β t D.base h₀ v A)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y)) :
    D.gaugeField b.1 b.2 = expU ((Complex.I * (C.spacing 0 : ℂ)) • D.gaugeForm b.1 b.2) :=
  hD.gaugeField_eq_expU_gaugeForm h𝒳 hY hT.half_eq hv hb

end IsThirdPairNear

end Label

end CoreLean.WilsonLoop

end
