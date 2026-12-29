module

public import CoreLean.WilsonLoop.Core.ThirdConfigFinalStrip
public import CoreLean.WilsonLoop.Core.ThirdConfigFinalRows
public import CoreLean.WilsonLoop.Core.ChainFieldDecay

/-!
# The support of the third argument

## Main statements

* `IsSecondOutput.unitNorm_inside` bounds the second field on the part of the
  one-step enlargement in the hole.
* `IsSecondOutput.thirdInner_plus` bounds the third cut-off on the whole
  enlargement, using `stage_stencil` and `stageFieldBound_le`.
* `IsSecondOutput.weightedUnitNorm_third` transports this bound to the refinement.

## Implementation notes

In the hole one needs the norm of the move on the whole stencil. The equality
with the flow on this stencil uses `M₁ ≥ 2`. We apply the weighted estimate of
the second link at an exterior neighbour. The two distances are at most `4L`
each, so it suffices to choose the flow constant at least `exp(8L δ)`.

## References

Core `prop:third-configuration` (i), `eq:third-configuration` and `eq:link-bounds`.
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

namespace IsSecondOutput

/-- The weighted norm of the move at a site of the second domain, in terms
of the actual right hand side of `eq:second-configuration`. -/
theorem move_le (H : output₂) (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    {x : Site C.size} (hx : x ∈ (𝔖₂).Y) :
    Cfl * (𝔖₂).weightedUnitNorm ν.rate V₂ 𝒜 x ≤ 𝔪₂ x := by
  have h := H.firstConfig.weightedUnitNorm_le h₂₃ hδ hCfl hCl he x
  have hJ : (𝔖₂).weightedUnitNorm ν.rate V₂ (J₂).fluctuation x ≤ _ := h
  unfold secondBound
  rw [mul_comm 2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((H.chainLink.weightedUnitNorm_le x hx).trans ?_) hCfl
  have h₁ := mul_nonneg hCl (LocalisedSetting.unitNormOn_nonneg
    (𝔖 := 𝔖₂) (T := (𝔖₂).boundarySites n D₂) (δ := ν.rate) (U := V₂) (c := (J₂).outer) (x := x))
  have h₂ := LocalisedSetting.dataNorm_nonneg (𝔖 := 𝔖₂) (δ := ν.rate) (E := (J₂).exponent) (x := x)
  linarith only [h₁, h₂, hJ]

/-- On the hole side of the one-step enlargement the entire stencil still
reads the move of the second link. -/
theorem eq_move_on_stencil (H : output₂)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hc : Cubes.IsConn Y₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    {x : Site C.size} (hx : x ∈ (𝔖₂).plusSites) (hw : x ∈ hole) :
    ∀ μ z, dinf x z ≤ 1 → y₂ μ z = 𝒜 μ z := by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  have key {z} (hz : dinf z x ≤ 2) :
      z ∈ (𝔖₂).X ∧ z ∈ siteNbhd hole 𝔫.toBoundaryParams.M₁ := by
    refine ⟨(C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _
      (mem_siteNbhd.2 ⟨y, (mem_sdiff.1 hy).1, ?_⟩),
      mem_siteNbhd.2 ⟨x, hw, hz.trans hM⟩⟩
    have h₁ := 𝔫.toBoundaryParams.twelve_mul_le_pi_side hL ℓ.ord_le
    have h₂ := pow_pos C.L_pos n
    have h₃ := Nat.le_mul_of_pos_right (12 * C.L ^ mc) h₂
    have h₄ := pow_pos C.L_pos mc
    have := dinf_triangle z x y
    omega
  intro μ z hz
  rw [dinf_comm] at hz
  have hz₁ := key (hz.trans one_le_two)
  have hz₂ := key ((dinf_triangle (z + unit _ μ) z x).trans (Nat.add_le_add (dinf_add_unit z μ) hz))
  exact collarFlow_form_eq_of_mem_siteNbhd h1 hn hc hY H.linkArgument H.chainLink H.collarFlow
    (b := (μ, z)) (mem_bondsIn.2 ⟨hz₁.1, hz₂.1⟩) hz₁.2 hz₂.2

/-- The estimate of `eq:second-configuration` in the labelled unit even at
a site of the one-step enlargement inside the hole. -/
theorem unitNorm_inside (H : output₂)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hc : Cubes.IsConn Y₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hC : Real.exp (8 * C.L * ν.rate) ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    {x : Site C.size} (hx : x ∈ (𝔖₁).plusSites) (hw : x ∈ hole) :
    unitNorm V₁ y₂ ((𝔖₁).D.spacingAt x) x ≤ 𝔪₂ x := by
  have hCfl := (Real.exp_pos _).le.trans hC
  have hsub : D₁ ⊆ D₂ := ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans h₁₂
  have hX : (𝔖₁).X ⊆ (𝔖₂).X := h₁₂.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  have hy₂ : y ∈ (𝔖₂).Y := mem_sdiff.2 ⟨hsub (mem_sdiff.1 hy).1, (mem_sdiff.1 hy).2⟩
  have hx₂ : x ∈ (𝔖₂).plusSites := mem_inter.2
    ⟨hX (mem_inter.1 hx).1, mem_siteNbhd.2 ⟨y, hy₂, hxy⟩⟩
  refine (LocalisedSetting.unitNorm_restrict_le (𝔖 := 𝔖₂) (𝔖' := 𝔖₁) hX
    (fun i ↦ h𝒳.Ω_subset_chainOldΩ i) Z.base y₂ (mem_inter.1 hx).1
    (add_unit_mem_outerSetting_X hx)).trans ?_
  rw [unitNorm_congr_form (H.eq_move_on_stencil h1 hn hM hc hY hx₂ hw)]
  have hd {a b} (hab : dinf a b ≤ 1) (D : DomainSeq C.toScales mc 𝔫.toBoundaryParams.heMc 27) :
      D.siteDist a b ≤ 4 * C.L := by
    have hm : C.L ≤ C.L ^ mc := Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) C.L
    have hl := D.siteDist_le_of_dinf_le (c := 1) (by omega)
      (hab.trans (by rw [one_mul]; exact pow_pos C.L_pos _))
    simpa using hl
  have hd₁ := mul_le_mul_of_nonneg_left (hd hxy (𝔖₁).D') hδ
  have hd₂ := mul_le_mul_of_nonneg_left (hd ((dinf_comm y x).trans_le hxy) (𝔖₂).D') hδ
  have hwgt : 1 ≤ Real.exp (-ν.rate * (𝔖₁).D'.siteDist x y) *
      (Cfl * Real.exp (-ν.rate * (𝔖₂).D'.siteDist y x)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) (Real.exp_pos _).le)
    rw [← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
    linarith only [hd₁, hd₂]
  have hmove := (mul_le_mul_of_nonneg_left
    (LocalisedSetting.le_weightedUnitNorm (c := 𝒜) hx₂) hCfl).trans
      (H.move_le h₂₃ hδ hCfl hCl he hy₂)
  have h := (mul_le_mul_of_nonneg_left hmove
    (Real.exp_pos _).le).trans (exp_mul_secondBound_le hsub
      (((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans h₂₃) hδ hCfl hCl he x y)
  rw [← mul_assoc Cfl, ← mul_assoc] at h
  exact (le_mul_of_one_le_left (unitNorm_nonneg ((𝔖₂).D.spacingAt_pos _).le) hwgt).trans h

/-- The sitewise estimate in the units used for admissibility, including
the part of `plusSites` inside the hole. -/
theorem unitNorm_plus (H : output₂)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hc : Cubes.IsConn Y₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hC : Real.exp (8 * C.L * ν.rate) ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    {x : Site C.size} (hx : x ∈ (𝔖₁).plusSites) :
    unitNorm V₁ y₂ ((𝔖₁).D.spacingAt x) x ≤ 𝔪₂ x := by
  by_cases hw : x ∈ hole
  · exact H.unitNorm_inside h1 hn hM hc hY h₁₂ h₂₃ hδ hC hCl he hx hw
  have hX : (𝔖₁).X ⊆ (𝔖₂).X := h₁₂.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
  exact (LocalisedSetting.unitNorm_restrict_le (𝔖 := 𝔖₂) (𝔖' := 𝔖₁) hX
    (fun i ↦ h𝒳.Ω_subset_chainOldΩ i) Z.base y₂ (mem_inter.1 hx).1
    (add_unit_mem_outerSetting_X hx)).trans
      (H.secondConfig.unitNorm_le x (mem_sdiff.2 ⟨h₁₂ (mem_inter.1 hx).1, hw⟩))

/-- The second field in the chain estimate in `eq:third-configuration`,
with no continuation hypothesis inside the hole. -/
theorem weightedUnitNorm_third (H : output₂)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hc : Cubes.IsConn Y₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hC : Real.exp (8 * C.L * ν.rate) ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    {x : Site C.size} (hx : x ∈ (𝔖₁).Y) :
    (𝔖₁).weightedUnitNorm ν.rate V₁ y₂ x ≤ 𝔪₂ x :=
  H.secondConfig.weightedUnitNorm_third_le h₁₂
    (((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans h₂₃) hδ
    ((Real.exp_pos _).le.trans hC) hCl he
    (fun _ hz ↦ H.unitNorm_inside h1 hn hM hc hY h₁₂ h₂₃ hδ hC hCl he hz) hx

local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "d₂" => movedForm (C.spacing 0) y₂ (-𝒜)
local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ (FlowBase.form B) A₀
local notation "F₁" => ThirdPairData.surfaceFields D H₁ H₂ a₂ θ v
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F₁ K₂ d₂ χ aX

/-- On the inside stencil both contributions to the field of the second
configuration in the box gauge vanish. -/
theorem secondField_zero (H : output₂)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hc : Cubes.IsConn Y₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hθ : IsHoleCutoff C.toScales mc hₛ hole θ)
    {x : Site C.size} (hx : x ∈ (𝔖₂).plusSites) (hw : x ∈ hole)
    (μ : Fin 4) (z : Site C.size) (hz : dinf x z ≤ 1) :
    (F₁).secondField d₂ μ z = 0 := by
  have hcut : (F₁).θ z = 1 := hθ.eq_one z
    (mem_siteNbhd.2 ⟨x, hw, ((dinf_comm z x).trans_le hz).trans
      (by exact Nat.succ_le_of_lt (by have := C.L_pos; positivity))⟩)
  have hd : d₂ μ z = 0 := by
    rw [movedForm_apply, H.eq_move_on_stencil h1 hn hM hc hY hx hw μ z hz, Pi.neg_apply,
      Pi.neg_apply, smul_neg, NearCancellationR.psi_neg_self, smul_zero]
  have hzero : C.spacing 0 * ‖AdF1 (F₁).v d₂ μ z‖ ≤ 0 := by simp [AdF1, hd, Ad]
  have hzero' : C.spacing 0 * ‖scaleForm (fun x ↦ (1 - (F₁).θ x : ℂ)) (F₁).a μ z‖ ≤ 0 := by
    simp [scaleForm_apply, hcut]
  have h := mul_norm_movedForm_le (S := C.toScales) le_rfl hzero hzero' (by norm_num) (by norm_num)
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right (h.trans (by norm_num)) (C.spacing_pos _))

/-- For admissibility in `prop:third-configuration` (i) a site of the enlargement
inside the hole only needs the field of `prop:third-inside`. No estimate on
the excess in the hole is used. -/
theorem thirdInner_inside (H : output₂) {tΛ β' : ℝ}
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hc : Cubes.IsConn Y₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hY₁ : Cubes.IsUnionOfComponents 𝒳 Y₁) (hsub : Y₁ ⊆ Y₂)
    (hθ : IsHoleCutoff C.toScales mc hₛ hole θ)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ β' tΛ Z.base.toConfig h₀ v A₀)
    (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (hβ₁ : β ≤ 1)
    (ht : 0 ≤ tΛ) (ht' : tΛ ≤ 1 / 32) (he : ε ≤ 1 / 131072)
    {x : Site C.size} (hx : x ∈ (𝔖₁).plusSites) (hw : x ∈ hole) :
    unitNorm Z.base.toConfig inner₁ ((𝔖₁).D.spacingAt x) x ≤ 4096 * ε := by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  have hy₂ : y ∈ (𝔖₂).Y := mem_sdiff.2
    ⟨unionSites_mono hsub (mem_sdiff.1 hy).1, (mem_sdiff.1 hy).2⟩
  have hx₂ : x ∈ (𝔖₂).plusSites := mem_inter.2
    ⟨(C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _
      (mem_siteNbhd.2 ⟨y, (mem_sdiff.1 hy₂).1, hxy.trans (by
        have := 𝔫.toBoundaryParams.two_mul_le_pi_side hL ℓ.ord_le
        have := pow_pos C.L_pos n
        omega)⟩), mem_siteNbhd.2 ⟨y, hy₂, hxy⟩⟩
  have hMc : 28 ≤ C.L ^ mc := hL.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  obtain ⟨hu, hm, hσ⟩ := thirdPair_numbers (C := C) n P (by omega)
    ((show 14 ≤ 28 by norm_num).trans hMc) 𝔫.toBoundaryParams.eMc_add_two_le
  have hyW : y ∈ siteNbhd hole (9 * C.L ^ mc * C.L ^ hₛ) :=
    mem_siteNbhd.2 ⟨x, hw, ((dinf_comm y x).trans_le hxy).trans (by rw [mul_assoc]; omega)⟩
  obtain ⟨-, hk⟩ := thirdSurface_stencil hY₁ hy hyW
  have hk' (μ z) (hz : dinf x z ≤ 1) : (μ, z) ∈ bondsIn K₂ :=
    hk μ z ((dinf_triangle _ x _).trans (by rw [dinf_comm y x]; omega))
  have hxK : x ∈ K₂ := (mem_bondsIn.1 (hk' 0 x (by simp))).1
  obtain ⟨X, hX, hXY, hbox⟩ := h𝒳.exists_forall_mem_treatedBox hY₁ hxK
  have hin (p) (hp : d1 x p ≤ C.L ^ hₛ) : IsInnerSite (ℓ.treatedBox P.toOperationParams X) p :=
    isInnerSite_of_forall_dinf_le (fun z hz ↦ hbox z (by omega)) ((dinf_le_d1 x p).trans hp)
  have hT := (isUnitBoundAt_field_gauge (θ := θ) (a := a₂) h𝒳 hY₁ hI
    (hF.isBoxFrame X hX (hXY.trans hsub)) hin (by omega) hβ₀ hβ hβ₁ hxK he ht ht').unitNorm_le x
      (by rw [d1_self]; exact Nat.zero_le _)
  have ha : unitNorm (Z.base.toConfig.gauge v) (-(F₁).secondField d₂) (C.spacing hₛ) x = 0 := by
    rw [unitNorm_neg, unitNorm_congr_form (c' := 0) (H.secondField_zero h1 hn hM hc hY hθ hx₂ hw),
      unitNorm_zero]
  have hp := unitNorm_movedForm_le_one_add_mul
    (Config.gauge_mem Z.base.isGField_toConfig hF.gauge_mem) (C.spacing_monotone (Nat.zero_le hₛ))
    (s := 1 / 128) (by norm_num) (hT.trans (by linarith)) (ha.trans_le (by norm_num))
  have hr := unitNorm_innerForm_le hθ.isUnitCutoff le_rfl (hF.gauge_mem x) hp
  have heq (μ z) (hz : dinf x z ≤ 1) : inner₁ μ z = (F₁).cutField d₂ μ z :=
    ite_eq_left (hk' μ z hz)
  rw [unitNorm_congr_form heq, ThirdSurfaceFields.cutField, unitNorm_neg,
    DomainSeq.spacingAt, show (𝔖₁).D.toDomSeq.sc x = hₛ from h𝒳.sc_label_eq_oldOrder hY₁ hxK]
  rw [div_self (C.spacing_pos _).ne', ha] at hr
  exact hr.trans (by linarith only [hT, (hI.surface_le x hxK).nonneg])

end IsSecondOutput

local notation "σ" => chainWidth C n (ROperationParams.toOperationParams P)
local notation "old" => chainOldSeq h𝒳 hL
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))

variable {X : Finset (C.pi n ℓ.ord_le).Idx}

include h𝒳 hL in
/-- A site in the support of the stage cut-off, with its entire two-step
stencil, is in the range of the field estimate of `lem:stage-frame` (ii).
The two lower bounds on the distance to a stage are used together, one in
the units of the stage and the other in units of the collar width. -/
theorem stage_stencil (hX : X ∈ 𝒳) {y z x : Site C.size}
    (hz : z ∈ ℓ.stageCells P.toOperationParams X)
    (hy : dinf y z ≤ 2 * C.L ^ sc z) (hx : dinf x y ≤ 3) :
    x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) ∧
    (∀ w ∈ hole, σ ≤ 2 * dinf x w) ∧ x ∈ (C.pi n ℓ.ord_le).unionSites X := by
  classical
  obtain ⟨j, hj, b, hb, hbz⟩ := (mem_filter.1 hz).2
  have hsc : sc z ≤ j := by
    rw [← sc_bc]
    apply DomainSeq.sc_le_of_notMem
    intro h
    apply (mem_stageFineBonds.1 hb).2
    rcases hbz with h₁ | h₂
    · exact Scales.mem_bondsMeeting.2 (.inl (h₁ ▸ h))
    · exact Scales.mem_bondsMeeting.2 (.inr (h₂ ▸ h))
  have hd : dinf ((C.cells j (hj.trans_le ℓ.ord_le).le).centre b.2)
      ((C.cells j (hj.trans_le ℓ.ord_le).le).centre (b.2 + unit _ b.1)) ≤ C.L ^ j :=
    (C.cells j (hj.trans_le ℓ.ord_le).le).dinf_centre_add_unit_le b.2 b.1
  obtain ⟨p, hp, hzp⟩ : ∃ p ∈ ℓ.stageDomain P.toOperationParams X j,
      dinf (bc ℓ.toDomainSeq.toDomSeq z) p ≤ C.L ^ j := by
    have hd' := hd
    rw [dinf_comm] at hd'
    rcases Scales.mem_bondsMeeting.1 (mem_sdiff.1 hb).1 with h | h <;> refine ⟨_, h, ?_⟩ <;>
      rcases hbz with e | e <;> rw [e]
    exacts [by simp, hd', hd, by simp]
  have hh : hₛ ≤ j := by
    by_contra! h
    rw [stageDomain_eq_empty_of_lt h] at hp
    exact notMem_empty p hp
  have hp' : p ∈ (old).Ω (j + 1) :=
    h𝒳.mem_chainOldΩ_succ_iff.2 (.inr ⟨X, hX, hp⟩)
  have hpow : C.L ^ sc z ≤ C.L ^ j := Nat.pow_le_pow_right C.L_pos hsc
  have hn : 28 * C.L ^ j ≤ C.L ^ n := (Nat.mul_le_mul_right _ hL).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right C.L_pos hj)
  have hpos := pow_pos C.L_pos j
  have hxz := dinf_triangle x y z
  have hxp : dinf x p ≤ 7 * C.L ^ j := by
    have hbc : dinf z (bc ℓ.toDomainSeq.toDomSeq z) < C.L ^ sc z := dinf_bc_lt _ z
    have := dinf_triangle z (bc ℓ.toDomainSeq.toDomSeq z) p
    have := dinf_triangle x z p
    omega
  refine ⟨mem_siteNbhd.2 ⟨p, (h𝒳 X hX).unionSites_sdiff_Ω_subset_componentInterior_two hj
    (mem_sdiff.2 ⟨(mem_inter.1 hp).1, (mem_sdiff.1 (mem_inter.1 hp).2).2⟩), by omega⟩, ?_,
    (h𝒳 X hX).mem_unionSites_of_dinf_stageCells_le_four_mul hz (by omega)⟩
  intro w hw
  have hwide : σ ≤ dinf w p := (h𝒳.distGE_chainNbhd_chainOldΩ w hw p
    ((old).Ω_anti (Nat.succ_le_succ hh) hp')).trans (Nat.sub_le _ _)
  have hdeep : C.M * C.L ^ j ≤ dinf w p :=
    (h𝒳.distGE_chainNbhd_chainOldΩ_of_lt hL (Nat.lt_succ_of_le hh) w hw p hp').trans
      (Nat.sub_le _ _)
  have hM : 28 ≤ C.M := hL.trans
    (Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _)
  have := Nat.mul_le_mul_right (C.L ^ j) hM
  have := dinf_triangle w x p
  rw [dinf_comm x w]
  omega

variable {KE δ ϑbox δn δmax qE κ : ℝ} {δ' : ℕ → ℝ}
  {ω : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {DX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {dj : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}
  {eX kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "cost" X:arg x:arg => stageFieldBound C n KE δ ϑbox δn δ' (sc x)
  (DomainSeq.spacingAt (old) x) (DX X x) (dj X x) (ω X)
local notation "stage" X:arg => IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE δ ϑbox δn δmax
  δ' ω DX dj (GField.toConfig (ChainCentre.base Z)) X

/-- The field cost of `lem:stage-frame` (ii) is bounded by `K_E ς + q_E`.
Summing the ratios of the spacings also covers sites in layers below `h`. -/
theorem stageFieldBound_le {x : Site C.size}
    (hn : hₛ < n) (hKE : 0 ≤ KE) (hδ : 0 ≤ δ) (hD : 0 ≤ DX X x)
    (hd : ∀ j < n, 0 ≤ dj X x j) (hϑ : 0 ≤ ϑbox) (hς : ϑbox ≤ ς)
    (hn' : 0 ≤ δn) (hm : 0 ≤ δmax) (hδ' : ∀ j < n, δ' j ≤ δmax)
    (hq : KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE) :
    cost X x ≤ KE * ς + qE := by
  have ha := div_le_one ((old).spacingAt_pos x) |>.2
    (DomainSeq.spacingAt_le_of_Ω_subset (D := old) (D' := ℓ.toDomainSeq)
      (fun i ↦ h𝒳.Ω_subset_chainOldΩ i) x)
  have hb := (div_le_one (C.spacing_pos n)).2 (C.spacing_monotone (sc_toDomainSeq_le (ℓ := ℓ) x))
  have hd' : Real.exp (-(1 / 2) * δ * DX X x) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hδ) hD)
  have h₁ := mul_le_of_le_one_left hn' ha
  have h₂ := (mul_le_of_le_one_left hϑ
    ((mul_le_of_le_one_left (Real.exp_pos _).le hb).trans hd')).trans hς
  have h₃ : (∑ j ∈ Ico (sc x) n, C.spacing (sc x) / C.spacing j *
      Real.exp (-δ * dj X x j) * δ' j) ≤ 2 * δmax := by
    rw [sum_Ico_eq_sum_range]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_geometric_two_le (n - sc x)) hm)
    rw [sum_mul]
    refine sum_le_sum fun j hj ↦ ?_
    have hjn : sc x + j < n := by have := mem_range.1 hj; omega
    have hL' : (2 : ℝ) ≤ C.L := by exact_mod_cast (by omega : 2 ≤ C.L)
    have hdiv : C.spacing (sc x) / C.spacing (sc x + j) ≤ (1 / 2 : ℝ) ^ j := by
      rw [C.spacing_div_spacing_eq_inv_pow (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, ← inv_pow, one_div]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hL') _
    have hpos := div_nonneg (C.spacing_pos (sc x)).le (C.spacing_pos (sc x + j)).le
    exact (mul_le_mul_of_nonneg_left (hδ' _ hjn) (mul_nonneg hpos (Real.exp_pos _).le)).trans
      (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hpos (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ) (hd _ hjn)))).trans hdiv) hm)
  have hN : (1 : ℝ) ≤ P.depth := by
    exact_mod_cast (show 1 ≤ P.depth by unfold OperationParams.oldOrder at hn; omega)
  unfold stageFieldBound
  refine le_trans ?_ (add_le_add_right hq _)
  have h₄ : C.spacing (sc x) / (old).spacingAt x * δn +
      C.spacing (sc x) / C.spacing n * Real.exp (-(1 / 2) * δ * DX X x) * ϑbox +
      (∑ j ∈ Ico (sc x) n, C.spacing (sc x) / C.spacing j *
        Real.exp (-δ * dj X x j) * δ' j) ≤ ς + (P.depth + 1) * (δn + δmax) := by
    change C.spacing (sc x) / (old).spacingAt x * δn ≤ δn at h₁
    linarith only [h₁, h₂, h₃, hn', mul_le_mul_of_nonneg_right hN (add_nonneg hn' hm)]
  linarith only [mul_le_mul_of_nonneg_left h₄ hKE]

local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "d₂" => movedForm (C.spacing 0) y₂ (-𝒜)
local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ (FlowBase.form B) A₀
local notation "F₁" => ThirdPairData.surfaceFields D H₁ H₂ a₂ θ v
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F₁ K₂ d₂ χ aX
local notation "near₉" => siteNbhd hole (9 * C.L ^ mc * C.L ^ hₛ)

omit [NeZero N] [CompactSpace G.carrier] in
/-- The stage part of (i), on the one-step enlargement of the support
of `χ_X`. This keeps the local rate from `lem:stage-frame` before taking
any supremum. -/
theorem IsStageFrameBounds.thirdInner_stage (H : stage X) (hX : X ∈ 𝒳)
    {x y z : Site C.size} (hz : z ∈ ℓ.stageCells P.toOperationParams X)
    (hy : dinf y z ≤ 2 * C.L ^ sc z) (hx : dinf x y ≤ 1)
    (hχ : ∀ w, |χ X w| ≤ 1)
    (hκ : ∀ μ, ℓ.toDomainSeq.spacingAt x *
      |(C.spacing 0)⁻¹ * (χ X (x + unit _ μ) - χ X x)| ≤ κ) :
    unitNorm Z.base.toConfig inner₁ ((𝔖₁).D.spacingAt x) x ≤ (1 + κ) * cost X x := by
  have h := stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hz hy (hx.trans (by decide))
  refine H.unitNorm_thirdInner_le hX h.1 h.2.1 ?_ hχ hκ
  intro μ p hp
  have hpy := (dinf_triangle p x y).trans (Nat.add_le_add ((dinf_comm p x).trans_le hp) hx)
  have h₁ := stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hz hy (hpy.trans (by decide))
  have h₂ := stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hz hy
    ((dinf_triangle (p + unit _ μ) p y).trans (Nat.add_le_add (dinf_add_unit p μ) hpy))
  have h₃ := IsStageFrameBounds.outside_surface (Y := Y₁) (𝔫 := 𝔫) h₁.2.1 hL
  exact ⟨fun h ↦ h₃.2 (mem_bondsIn.1 h).1, mem_bondsIn.2 ⟨h₁.2.2, h₂.2.2⟩, h₃.1,
    (IsStageFrameBounds.outside_surface (Y := Y₁) (𝔫 := 𝔫) h₂.2.1 hL).1⟩

/-- The support estimate for admissibility in `thirdData_of_comparisons`.
The exterior input is the surface estimate with modulus of
`IsFirstFrame.thirdInner_surface`. The portion of the enlargement in the
hole and the stage supports are treated here. -/
theorem IsSecondOutput.thirdInner_plus (H : output₂) {tΛ β' K K₀ r : ℝ}
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hc : Cubes.IsConn Y₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hY₁ : Cubes.IsUnionOfComponents 𝒳 Y₁) (hsub : Y₁ ⊆ Y₂)
    (hθ : IsHoleCutoff C.toScales mc hₛ hole θ)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ β' tΛ Z.base.toConfig h₀ v A₀)
    (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (hβ₁ : β ≤ 1)
    (ht : 0 ≤ tΛ) (ht' : tΛ ≤ 1 / 32) (he : ε ≤ 1 / 131072)
    (he' : ε ≤ K₀ * r)
    (hsurf : ∀ x ∈ (𝔖₁).Y, x ∈ near₉ →
      unitNorm Z.base.toConfig inner₁ ((𝔖₁).D.spacingAt x) x +
        (𝔖₁).unitHolder β Z.base.toConfig inner₁ x ≤ 451800 * K₀ * r)
    (hstage : ∀ X ∈ 𝒳, X ⊆ Y₁ → stage X)
    (hsupp : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (hχ : ∀ X ∈ 𝒳, ∀ y, |χ X y| ≤ 1)
    (hdiff : ∀ X ∈ 𝒳, ∀ x μ, ℓ.toDomainSeq.spacingAt x *
      |(C.spacing 0)⁻¹ * (χ X (x + unit _ μ) - χ X x)| ≤ κ)
    (hKE : 0 ≤ KE) (hδ : 0 ≤ δ) (hD : ∀ X ∈ 𝒳, ∀ x, 0 ≤ DX X x)
    (hd : ∀ X ∈ 𝒳, ∀ x, ∀ j < n, 0 ≤ dj X x j) (hϑ : 0 ≤ ϑbox) (hς : ϑbox ≤ ς)
    (hn' : 0 ≤ δn) (hm : 0 ≤ δmax) (hδ' : ∀ j < n, δ' j ≤ δmax)
    (hq : ∀ X ∈ 𝒳, X ⊆ Y₁ → KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE)
    (hK₀ : 0 ≤ K₀) (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hq₀ : 0 ≤ qE)
    (hK : 451800 * K₀ ≤ 68 * K) (hK' : (1 + κ) * (KE + 1) ≤ 68 * K)
    {x : Site C.size} (hx : x ∈ (𝔖₁).plusSites) :
    unitNorm V₁ inner₁ ((𝔖₁).D.spacingAt x) x ≤ 68 * K * (ς + r + qE) := by
  have hς₀ := hϑ.trans hς
  have hk : 0 ≤ 68 * K := le_trans (by positivity) hK
  rw [unitNorm_congr (SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₁).X Z.base 1)
    (mem_inter.1 hx).1 (add_unit_mem_outerSetting_X hx)]
  have hr' : 451800 * K₀ * r ≤ 68 * K * (ς + r + qE) :=
    mul_le_mul hK (by linarith) hr hk
  by_cases hw : x ∈ hole
  · exact (H.thirdInner_inside h1 hn hM hc hY hY₁ hsub hθ hI hF hβ₀ hβ hβ₁ ht ht' he hx hw).trans
      (le_trans (by linarith only [he', mul_nonneg hK₀ hr]) hr')
  refine thirdInner_unitNorm_le_of_support (F := F₁) hθ (by positivity) ?_
  rintro ⟨y, hxy, hy | ⟨X, hX, hy⟩⟩
  · obtain ⟨w, hw', hyw⟩ := mem_siteNbhd.1 hy
    have hn₉ : x ∈ near₉ := by
      refine mem_siteNbhd.2 ⟨w, hw', (dinf_triangle x y w).trans ?_⟩
      have := Nat.mul_pos (pow_pos C.L_pos mc) (pow_pos C.L_pos hₛ)
      rw [mul_assoc] at hyw ⊢
      omega
    obtain ⟨u, hu, hxu⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
    have hxu' : dinf u x ≤ 1 := (dinf_comm u x).trans_le hxu
    have huW : u ∈ siteNbhd hole (9 * C.L ^ mc * C.L ^ hₛ) := by
      refine mem_siteNbhd.2 ⟨w, hw', (dinf_triangle u y w).trans ?_⟩
      have := dinf_triangle u x y
      have hm : 28 ≤ C.L ^ mc := hL.trans
        (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
      have := Nat.le_mul_of_pos_right (C.L ^ mc) (pow_pos C.L_pos hₛ)
      rw [mul_assoc] at hyw ⊢
      omega
    have hxD := (mem_inter.1 (mem_bondsIn.1 ((thirdSurface_stencil hY₁ hu huW).2 0 x
      (hxu'.trans (by omega)))).1).1
    exact (le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans
      ((hsurf x (mem_sdiff.2 ⟨hxD, hw⟩) hn₉).trans hr')
  · obtain ⟨hXY, z, hz, hyz⟩ := hsupp X hX y hy
    refine ((hstage X hX hXY).thirdInner_stage hX hz hyz hxy (hχ X hX) (hdiff X hX x)).trans ?_
    have ht := stageFieldBound_le (h𝒳 := h𝒳) (hL := hL) hn hKE hδ (hD X hX x)
      (hd X hX x) hϑ hς hn' hm hδ' (hq X hX hXY)
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1 + κ)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hK' (by positivity : 0 ≤ ς + r + qE))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hKE hr, mul_nonneg hKE hq₀])
      (by positivity)

end Label.AreSmallOld

end CoreLean.WilsonLoop
