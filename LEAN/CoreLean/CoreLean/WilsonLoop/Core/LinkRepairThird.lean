module

public import CoreLean.WilsonLoop.Core.ChainSourceFar
public import CoreLean.WilsonLoop.Core.LinkRepairCollar
public import CoreLean.WilsonLoop.Core.ThirdConfigFinalSupport

/-!
# The forms of the third link are small on `Y₁^∼` — Core, `prop:third-configuration`

`lem:chain-link` needs that the three moves of a link are small at all bonds of `Y₁^∼`, also in the
hole `𝒲₂` (`LocalisedSetting.IsSmallLinkArgument`).  For the glued form `𝒜°₁` this follows from the
estimates of the proposition: in the hole it is the field of `prop:third-inside`, since there
`𝔶₂ = 𝒜₂` and `θ_∂ = 1`, and it vanishes off `Y₁`.

## Main statements

* `Label.AreSmallOld.IsSecondOutput.isSmallForm_field`: the field `𝔶₂`, the move `𝔄` of the third
  link, is small, also in the hole.
* `Label.AreSmallOld.IsSecondOutput.isSmallLinkArgument_thirdLinkArgument`: the data without `𝒜°₁`
  are small.
* `Label.AreSmallOld.IsSecondOutput.isSmallForm_thirdInner`: `𝒜°₁` is small.
* `Label.AreSmallOld.isSmallLinkArgument_thirdData`: the data of the third link are small if those
  without `𝒜°₁` are.

## References

* Core `prop:third-configuration` (i), `eq:third-objects`, `prop:third-inside`, `lem:chain-link`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

namespace Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {Cfl Cl cg e C₂₈ ϑcol ϑf ϑ t τ₀ ς sh β : ℝ} {Cβ : ℝ → ℝ}
  {Zr : MinimiserCentre G C.toScales} {Wp : Finset (Site C.size)}
  {B : FlowBase N C.toScales} {A : ℓ.ChainArguments N}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {θ χ₂ : Site C.size → ℝ} {𝔄 A₀ y₃ 𝒜 y₂ H₁ H₂ : Form1 N C.size}
  {u₀ v k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {D : ThirdPairData N C.toScales} {cr : Config N C.size} {ε : ℝ}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
variable {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

local notation "J₂" => secondPairArgument ℓ P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A y₃ k₃
local notation "output₂" => IsSecondOutput h𝒳 hL 𝔫 ν Y₃ Y₂ Zr Z Wp Cfl Cl e C₂₈ ϑcol ϑf
  ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J₂ h 𝒜 E υ y₂ g₂ k₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 (ChainArguments.form₃ A) J₂
local notation "V₂" => GField.toConfig (SupportField.extend 1 U₂)
local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)

local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "d₂" => movedForm (C.spacing 0) y₂ (-𝒜)
local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ (FlowBase.form B) A₀
local notation "F₁" => ThirdPairData.surfaceFields D H₁ H₂ a₂ θ v
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F₁ K₂ d₂ χ aX

local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃

/-- **The field `𝔶₂` of the second link is small on the bonds of `Y₂`** (Core,
`prop:second-configuration`), also in the hole `𝒲₂`, where `eq:second-configuration` does not bound
it.  There `𝔶₂` is the logarithm of `e^{ia₀𝒜°}e^{ia₀𝔶₃}`, since the cut-off of the second link
vanishes, and both factors are small by (iv). -/
theorem IsSecondOutput.isSmallForm_field (H : output₂) (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hY : Y₂ ⊆ Y₃) (hχ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hς₀ : 0 ≤ C₂₈ * ς) {c : ℝ} (hς : 6 * (C₂₈ * ς) ≤ c) (hc : c ≤ 1 / 256)
    (hy : ∀ x ∈ (𝔖₂).Y, unitNorm V₂ y₂ ((𝔖₂).D.spacingAt x) x ≤ c) :
    C.toScales.IsSmallForm (bondsIn D₂) c y₂ := by
  rintro ⟨μ, x⟩ hb
  change C.spacing 0 * ‖y₂ μ x‖ ≤ c
  have hx := (mem_bondsIn.1 hb).1
  have ha₀ (i : ℕ) : C.spacing 0 ≤ C.spacing i := C.spacing_monotone (Nat.zero_le _)
  by_cases hw : x ∈ hole
  swap
  · have hxY : x ∈ (𝔖₂).Y := mem_sdiff.2 ⟨hx, hw⟩
    exact (mul_le_mul_of_nonneg_right (ha₀ _) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm ((𝔖₂).D.spacingAt_pos x).le μ).trans
        (hy x hxY))
  have hbX : (μ, x) ∈ bondsIn (𝔖₂).X :=
    bondsIn_mono ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _) hb
  rw [H.collarFlow.form_eq (μ, x) hbX fun h ↦ absurd hw (mem_sdiff.1 (mem_bondsIn.1 h).1).2]
  change C.spacing 0 * ‖𝒜 μ x‖ ≤ c
  rw [H.chainLink.move_eq (μ, x) hbX]
  have hzero : χ₂ x = 0 := by
    refine hχ.eq_zero x (mem_bondsIn.1 hbX).1 fun hx' ↦ ?_
    refine notMem_siteNbhd_chainNbhd_of_mem_boundarySites (h𝒳 := h𝒳) (hL := hL)
      (𝔟 := 𝔫.toBoundaryParams) hY₂ (z := x) ?_ (mem_siteNbhd.2 ⟨x, hw, by simp⟩)
    exact mem_inter.2 ⟨mem_inter.2 ⟨(mem_bondsIn.1 hbX).1, mem_siteNbhd.2 ⟨x, hx, by simp⟩⟩, hx'⟩
  have h₁ : C.spacing 0 * ‖scaleForm (fun z ↦ (χ₂ z : ℂ)) (J₂).outer μ x‖ ≤ 0 := by
    simp [scaleForm_apply, hzero]
  have h₂ : C.spacing 0 * ‖(J₂).inner μ x‖ ≤ C₂₈ * ς :=
    (mul_le_mul_of_nonneg_right (ha₀ n) (norm_nonneg _)).trans
      (H.frame.mul_norm_innerForm_le hς₀ (fun _ hx μ ↦ secondForm_eq_zero hx μ) μ x)
  have h₃ : C.spacing 0 * ‖y₃ μ x‖ ≤ C₂₈ * ς :=
    (mul_le_mul_of_nonneg_right (ha₀ _) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm ((𝔖₃).D.spacingAt_pos x).le μ).trans
        (H.firstFrame.isFormBoundAt x (CubeGrid.unionSites_mono hY hx)).1)
  have h₁₂ := mul_norm_movedForm_le le_rfl h₁ h₂ (by norm_num) (by linarith)
  exact (mul_norm_movedForm_le le_rfl h₁₂ h₃ (by linarith) (by linarith)).trans (by linarith)

/-- **The data of the third link without the glued form are small** (Core,
`prop:third-configuration`, `lem:chain-link`), if `𝔶₂` is small off the hole, `𝐒₀` on the bonds of
`Y₂` and the boundary field `𝐇'₁` on the collar of `Y₁`. -/
theorem IsSecondOutput.isSmallLinkArgument_thirdLinkArgument (H : output₂)
    (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂) (hY : Y₂ ⊆ Y₃)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (hχ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hς₀ : 0 ≤ C₂₈ * ς) (hς : 6 * (C₂₈ * ς) ≤ 1 / 2048)
    (hy : ∀ x ∈ (𝔖₂).Y, unitNorm V₂ y₂ ((𝔖₂).D.spacingAt x) x ≤ 1 / 2048)
    (hB : C.toScales.IsSmallForm (bondsIn D₂) (1 / 2048) B.form)
    (hH : C.toScales.IsSmallForm ((𝔖₁).collarBonds n D₁) (1 / 2048)
      (AdF1 (fun x ↦ (k₂ x)⁻¹) A.form₁)) {g₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} :
    (𝔖₁).IsSmallLinkArgument n D₁
      (thirdLinkArgument ⟨B.config, B.form, g₁⟩ y₂ k₂ A.form₁) where
  form_le := hB.mono (bondsIn_mono h₁₂) le_rfl
  fluctuation_le :=
    (H.isSmallForm_field hY₂ hY hχ hς₀ hς (by norm_num) hy).mono (bondsIn_mono h₁₂) le_rfl
  inner_le := .zero (by norm_num)
  outer_le := hH

/-- **The glued form `𝒜°₁` is small on the bonds of `Y₁^∼`** (Core, `prop:third-configuration` (i)),
if it is at the sites of `Y₁ ∖ 𝒲₂`.  At a site of `𝒲₂` the excess of the second link and the factor
`1 - θ_∂` vanish, and the form is `Ad_v⁻¹T₁` with the field `T₁` of `prop:third-inside`; at a site
off `Y₁` it is zero. -/
theorem IsSecondOutput.isSmallForm_thirdInner (H : output₂) {tΛ β' : ℝ}
    (hY₁ : Cubes.IsUnionOfComponents 𝒳 Y₁) (hsub : Y₁ ⊆ Y₂)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (hθ : IsHoleCutoff C.toScales mc hₛ hole θ)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ β' tΛ Z.base.toConfig h₀ v A₀)
    (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (hβ₁ : β ≤ 1)
    (ht : 0 ≤ tΛ) (ht' : tΛ ≤ 1 / 32) (he : ε ≤ 1 / 4194304)
    (hχ : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁)
    (hin : ∀ x ∈ (𝔖₁).Y, unitNorm V₁ inner₁ ((𝔖₁).D.spacingAt x) x ≤ 1 / 2048) :
    C.toScales.IsSmallForm (bondsIn (𝔖₁).X) (1 / 2048) inner₁ := by
  rintro ⟨μ, x⟩ hb
  change C.spacing 0 * ‖inner₁ μ x‖ ≤ 1 / 2048
  have ha₀ (i : ℕ) : C.spacing 0 ≤ C.spacing i := C.spacing_monotone (Nat.zero_le _)
  have hzero (h : inner₁ μ x = 0) : C.spacing 0 * ‖inner₁ μ x‖ ≤ 1 / 2048 := by simp [h]
  by_cases hw : x ∈ hole
  · by_cases hK : (μ, x) ∈ bondsIn K₂
    swap
    · refine hzero ?_
      rw [thirdInner, ite_eq_right hK, ite_eq_right]
      exact fun h ↦ h.1 (mem_siteNbhd.2 ⟨x, hw, by simp⟩)
    have hxK := (mem_bondsIn.1 hK).1
    have hMc : 28 ≤ C.L ^ mc :=
      hL.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
    obtain ⟨hu, hm, hσ⟩ := thirdPair_numbers (C := C) n P (by omega)
      ((show 14 ≤ 28 by norm_num).trans hMc) 𝔫.toBoundaryParams.eMc_add_two_le
    obtain ⟨X, hX, hXY, hbox⟩ := h𝒳.exists_forall_mem_treatedBox hY₁ (x := x) hxK
    have hT := (isUnitBoundAt_field_gauge (θ := θ) (a := a₂) h𝒳 hY₁ hI
      (hF.isBoxFrame X hX (hXY.trans hsub))
        (fun p hp ↦ isInnerSite_of_forall_dinf_le (fun z hz ↦ hbox z (by omega))
          ((dinf_le_d1 x p).trans hp)) (by omega) hβ₀ hβ hβ₁ hxK (by linarith) ht ht').unitNorm_le x
        (by rw [d1_self]; exact Nat.zero_le _)
    have hT' := (mul_norm_le_unitNorm (C.spacing_pos hₛ).le μ).trans hT
    -- the excess of the second link vanishes
    have hd : d₂ μ x = 0 := by
      rw [movedForm_apply, H.collarFlow.form_eq (μ, x)
        (bondsIn_mono (h₁₂.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)) hb)
          fun h ↦ absurd hw (mem_sdiff.1 (mem_bondsIn.1 h).1).2, Pi.neg_apply,
        Pi.neg_apply, smul_neg, NearCancellationR.psi_neg_self, smul_zero]
    have hs : (F₁).secondField d₂ μ x = 0 := by
      have hcut : (F₁).θ x = 1 := hθ.eq_one x (mem_siteNbhd.2 ⟨x, hw, by simp⟩)
      have h₁ : C.spacing 0 * ‖AdF1 (F₁).v d₂ μ x‖ ≤ 0 := by simp [AdF1, hd, Ad]
      have h₂ : C.spacing 0 * ‖scaleForm (fun x ↦ (1 - (F₁).θ x : ℂ)) (F₁).a μ x‖ ≤ 0 := by
        simp [scaleForm_apply, hcut]
      have h := mul_norm_movedForm_le (S := C.toScales) le_rfl h₁ h₂ (by norm_num) (by norm_num)
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right (h.trans (by norm_num))
        (C.spacing_pos _))
    have hs' : C.spacing hₛ * ‖(-(F₁).secondField d₂) μ x‖ ≤ 0 := by simp [hs]
    have hp := mul_norm_movedForm_le (ha₀ hₛ) hT' hs' (by linarith) (by norm_num)
    rw [thirdInner, ite_eq_left hK, ThirdSurfaceFields.cutField, Pi.neg_apply, Pi.neg_apply,
      norm_neg, innerForm, norm_neg, norm_smul, Complex.norm_real, show (F₁).θ x = θ x from rfl,
      show (F₁).v x = v x from rfl,
      Real.norm_of_nonneg (hθ.mem_Icc x).1, G.opNorm_Ad (inv_mem (hF.gauge_mem x))]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hθ.mem_Icc x).2)
      (C.spacing_pos 0).le).trans ((mul_le_mul_of_nonneg_right (ha₀ hₛ) (norm_nonneg _)).trans
        (hp.trans (by linarith)))
  by_cases hD : x ∈ D₁
  · exact ((mul_le_mul_of_nonneg_right (ha₀ _) (norm_nonneg _)).trans
      (mul_norm_le_unitNorm ((𝔖₁).D.spacingAt_pos x).le μ)).trans (hin x (mem_sdiff.2 ⟨hD, hw⟩))
  refine hzero ?_
  have hK : (μ, x) ∉ bondsIn K₂ := fun h ↦ hD (mem_inter.1 (mem_inter.1
    (thirdBoxInner_subset_thirdBox
      (thirdSurface_subset_thirdBoxInner h𝒳 hY₁ (mem_bondsIn.1 h).1))).1).1
  rw [thirdInner, ite_eq_right hK]
  split_ifs with _ h
  · obtain ⟨X, hX, hne, hX'⟩ := h
    exact absurd (unionSites_mono (hχ X hX x hne) (mem_bondsIn.1 hX').1) hD
  · rfl
  · rfl

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The data of the third link are small** (Core, `prop:third-configuration`, `lem:chain-link`),
if the data without the glued form `𝒜°₁` are, and this form is. -/
theorem isSmallLinkArgument_thirdData {F : ThirdSurfaceFields N C} {K : Finset (Site C.size)}
    {d : Form1 N C.size} {u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {V : ComplexData N C.toScales}
    (h : (𝔖₁).IsSmallLinkArgument n D₁ (thirdLinkArgument B y₂ k₂ A.form₁))
    (hi : C.toScales.IsSmallForm (bondsIn (𝔖₁).X) (1 / 2048)
      (thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F K d χ aX)) :
    (𝔖₁).IsSmallLinkArgument n D₁
      (h𝒳.thirdData hL 𝔫 F K d χ aX u V B y₂ A.form₁ k₂) where
  form_le := h.form_le
  fluctuation_le := h.fluctuation_le
  inner_le := hi
  outer_le := h.outer_le

end Label.AreSmallOld

end CoreLean.WilsonLoop
