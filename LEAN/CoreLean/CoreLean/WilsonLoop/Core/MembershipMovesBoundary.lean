module

public import CoreLean.WilsonLoop.Core.MembershipMoves

/-!
# Boundary fields in the membership test for moves

In Core `prop:membership-moves`, the three fields in `eq:boundary-field-condition`
enter `eq:chain-sources` both directly and with a cut-off. We take `c_∂ = 1 / 1368`.
Multiplication by the cut-off costs 18 and the supremum costs 3, so the six terms
cost at most `3 (18 + 1) 3 / 1368 = 1/8` times the profile with coefficient `ν₁`.

`HasMoveSources.chainSource_le` separates the move and these six terms from the boxes
and stages. It is used both for the uniform bound and for the local excess.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa

variable {N : ℕ}

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {χ₁ χ₂ χ₃ : Site C.size → ℝ} {J₁ J₂ J₃ : LinkArgument N C.toScales}
  {r : ℕ → ℝ} {ν₁ : ℝ}

local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "Dₙ" => chainNewSeq h𝒳 hL
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "𝔑" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃

local notation "πₙ" => CubeSystem.pi C n (Label.ord_le ℓ)

/-- **The condition on one boundary field**, Core `eq:boundary-field-condition` with `c_∂ = 1/1368`,
at the sites of the enlarged domain within seven collar units of the domain and of its complement.
These are the sites at which `prop:boundary-fields` gives it (`lem:boundary-field-first`,
`lem:boundary-field-second`): farther in `Y^∼ ∖ Y` a field need not be small, since there may be
boxes of other components.  The cut-off vanishes there, and the moves do not read the field. -/
def BoundaryProfile (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (ν : FlowNumbers) (r : ℕ → ℝ) (ν₁ : ℝ)
    (Y : Finset (C.pi n ℓ.ord_le).Idx)
    (𝔖 : LocalisedSetting C.eM_le_mT 27 𝔫.toBoundaryParams.heMc 27)
    (U : Config N C.size) (χ : Site C.size → ℝ) (H : Form1 N C.size) : Prop :=
  IsLayerCutoff C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ n
    ((C.pi n ℓ.ord_le).unionSites Y) χ ∧
  ∀ y ∈ 𝔖.X, y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)
      (7 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n) →
    y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ
      (7 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n) →
    unitNorm U H (𝔖.D.spacingAt y) y + 𝔖.unitHolder ν.βd U H y ≤
      ν₁ / 1368 * (h𝒳.chainNewSeq hL).layerProfile n r y

/-- The condition on one boundary field at the sites of the set `S_∂` of Core `eq:boundary-norm`. -/
theorem BoundaryProfile.le_of_mem_boundarySites
    {𝔖 : LocalisedSetting C.eM_le_mT 27 𝔫.toBoundaryParams.heMc 27}
    {Y : Finset (C.pi n ℓ.ord_le).Idx} {χ : Site C.size → ℝ} {H : Form1 N C.size}
    {U : Config N C.size} (h : h𝒳.BoundaryProfile hL 𝔫 ν r ν₁ Y 𝔖 U χ H) {y : Site C.size}
    (hy : y ∈ 𝔖.boundarySites n ((πₙ).unionSites Y)) :
    unitNorm U H (𝔖.D.spacingAt y) y + 𝔖.unitHolder ν.βd U H y ≤
      ν₁ / 1368 * (Dₙ).layerProfile n r y := by
  obtain ⟨h₁, h₂⟩ := mem_inter.1 hy
  obtain ⟨hX, h₁⟩ := mem_inter.1 h₁
  exact h.2 y hX (siteNbhd_mono subset_rfl (Nat.mul_pos (Nat.mul_pos (by norm_num)
    (Nat.pow_pos C.L_pos)) (Nat.pow_pos C.L_pos)) h₁)
      (siteNbhd_mono subset_rfl (by gcongr; norm_num) h₂)

/-- The uncut and cut terms of one link in Core `eq:chain-sources`. -/
theorem BoundaryProfile.bounds {𝔖 : LocalisedSetting C.eM_le_mT 27 𝔫.toBoundaryParams.heMc 27}
    {Y : Finset (C.pi n ℓ.ord_le).Idx} {χ : Site C.size → ℝ} {H : Form1 N C.size}
    {U : Config N C.size}
    (h : h𝒳.BoundaryProfile hL 𝔫 ν r ν₁ Y 𝔖 U χ H) (hU : IsGField G U)
    (hX : 𝔖.X = (πₙ).enlargeSites 1 ((πₙ).unionSites Y)) (hY : 𝔖.Y ⊆ (πₙ).unionSites Y)
    (hD : ∀ i, 𝔖.D.Ω i ⊆ (Dₙ).Ω i) (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1)
    (hp : HasMoveProfile C n ν.rate r) (hv : 0 ≤ ν₁) :
    (∀ y, 𝔖.boundarySource n ((πₙ).unionSites Y) U H y ≤ ν₁ / 1368 * (Dₙ).layerProfile n r y) ∧
    ∀ x, 𝔖.fieldSource (𝔖₃).D' ν.rate ν.βd U (scaleForm (fun y ↦ (χ y : ℂ)) H) x ≤
      3 * (18 * (ν₁ / 1368)) * (Dₙ).layerProfile n r x := by
  have pos (x) : 0 ≤ (Dₙ).layerProfile n r x :=
    mul_nonneg (by positivity) (hp.nonneg _)
  constructor
  · intro y
    unfold LocalisedSetting.boundarySource
    split_ifs with hy
    · exact (le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans
        (h.le_of_mem_boundarySites hy)
    · exact mul_nonneg (by positivity) (pos _)
  intro x
  refine decaySup_le_layerProfile (ν := ν) (𝔫 := 𝔫) (Y₃ := Y₃) hp (by positivity) ?_ x
  intro y hy
  have hn := h𝒳.sc_le_of_Ω_subset hL hD y
  have hs := Nat.pow_le_pow_right C.L_pos hn
  have hMc : 16 ≤ C.L ^ 𝔫.toBoundaryParams.eMc :=
    le_trans (by omega) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) C.L)
  have hsize := Nat.mul_le_mul_right (C.L ^ n) hMc
  have hpow := pow_pos C.L_pos n
  change _ ≤ 18 * (ν₁ / 1368) * (Dₙ).layerProfile n r y
  by_cases hb : y ∈ siteNbhd ((πₙ).unionSites Y)ᶜ (7 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)
  · have hcube : 𝔖.D.unitCube y ⊆ 𝔖.X := by
      obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 (mem_inter.1 hy).2
      rw [hX]
      intro w hw
      refine (πₙ).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨z, hY hz, ?_⟩)
      have := 𝔖.D.mem_unitCube.1 hw
      have := dinf_triangle w y z
      rw [mul_one]
      have h' := 𝔫.toBoundaryParams.twelve_mul_le_pi_side hL ℓ.ord_le
      rw [mul_assoc] at h'
      omega
    rw [mul_assoc]
    refine (𝔖.unit_scaleForm_le hU (h.1.isUnitCutoff hMc) hn hβ.1 hβ.2 hcube).trans ?_
    rw [show (2 : ℝ) + 16 * 1 = 18 by norm_num]
    exact mul_le_mul_of_nonneg_left (h.2 y (𝔖.plusSites_subset_X hy)
      (siteNbhd_mono hY (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos C.L_pos)) hpow)
        (mem_inter.1 hy).2) hb) (by norm_num)
  · have he (w) (hw : dinf y w ≤ C.L ^ 𝔖.D.toDomSeq.sc y + 1) : χ w = 0 := by
      apply h.1.eq_zero_of_notMem_siteNbhd (by omega) 𝔫.toBoundaryParams.M₁_le
        (by have := 𝔫.toBoundaryParams.heMc; have := ℓ.ord_le; omega)
      intro hw'
      obtain ⟨z, hz, hwz⟩ := mem_siteNbhd.1 hw'
      apply hb
      refine mem_siteNbhd.2 ⟨z, hz, (dinf_triangle y w z).trans ?_⟩
      rw [mul_assoc] at hwz ⊢
      omega
    rw [𝔖.unitNorm_add_unitHolder_eq_zero fun μ w hw ↦ by simp [he w hw]]
    exact mul_nonneg (by positivity) (pos y)

variable (h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃) in
/-- The sources in `eq:chain-sources` other than the boxes and stages. The move
inequality is supplied by `moveSource_le_of_factors` in Core `prop:membership-moves`. -/
structure HasMoveSources (r : ℕ → ℝ) (ν₁ : ℝ) : Prop where
  profile : HasMoveProfile C n ν.rate r
  holder : ν.βd ∈ Set.Icc (0 : ℝ) 1
  room : 0 ≤ ν₁
  move : ∀ x, h𝒳.moveSource hL 𝔫 ν Y₃ Z J₃.fluctuation x ≤
    ν₁ / 24 * (Dₙ).layerProfile n r x
  first : h𝒳.BoundaryProfile hL 𝔫 ν r ν₁ Y₃ (𝔖₃) ((U₃).extend 1).toConfig χ₃ J₃.outer
  second : h𝒳.BoundaryProfile hL 𝔫 ν r ν₁ Y₂ (𝔖₂) ((U₂).extend 1).toConfig χ₂ J₂.outer
  third : h𝒳.BoundaryProfile hL 𝔫 ν r ν₁ Y₁ (𝔖₁) ((U₁).extend 1).toConfig χ₁ J₁.outer

variable (h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z J₁ J₂ J₃) in
/-- The two inner fields and the joint supremum of the three exponents, the terms
from boxes and stages in Core `eq:chain-sources`. -/
def chainInnerSource (x : Site C.size) : ℝ :=
  (𝔖₂).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₂).extend 1).toConfig J₂.inner x +
    (𝔖₁).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₁).extend 1).toConfig J₁.inner x +
    (𝔖₃).D'.decaySup (ν.rate / 2) (fun _ ↦ True)
      (fun c : (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i)) ↦
        (C.cells c.1 (Fin.is_le c.1)).centre c.2.2)
      (fun c ↦ (𝔖₃).exponentSource J₃.exponent c + (𝔖₂).exponentSource J₂.exponent c +
        (𝔖₁).exponentSource J₁.exponent c) x

/-- The move and all boundary terms together cost at most one sixth of the profile
(Core `prop:membership-moves`, proof of (iii)). -/
theorem HasMoveSources.chainSource_le
    (h : h𝒳.HasMoveSources hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ r ν₁) (x : Site C.size) :
    𝔑 x ≤ ν₁ / 6 * (Dₙ).layerProfile n r x +
      h𝒳.chainInnerSource hL 𝔫 ν Y₁ Y₂ Y₃ Z J₁ J₂ J₃ x := by
  obtain ⟨b₃, f₃⟩ := h.first.bounds (Y₃ := Y₃) (fun μ y ↦ Subtype.prop _) rfl subset_rfl
    (fun _ ↦ subset_rfl) h.holder h.profile h.room
  obtain ⟨b₂, f₂⟩ := h.second.bounds (Y₃ := Y₃) (fun μ y ↦ Subtype.prop _) rfl sdiff_subset
    chainOldΩ_subset_chainNewΩ h.holder h.profile h.room
  obtain ⟨b₁, f₁⟩ := h.third.bounds (Y₃ := Y₃) (fun μ y ↦ Subtype.prop _) rfl sdiff_subset
    (fun i ↦ (h𝒳.Ω_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ i))
    h.holder h.profile h.room
  have hb : (𝔖₃).D'.decaySup (ν.rate / 2) (fun _ ↦ True) id
      (fun y ↦ (𝔖₃).boundarySource n ((πₙ).unionSites Y₃) ((U₃).extend 1).toConfig J₃.outer y +
        (𝔖₂).boundarySource n ((πₙ).unionSites Y₂) ((U₂).extend 1).toConfig J₂.outer y +
        (𝔖₁).boundarySource n ((πₙ).unionSites Y₁) ((U₁).extend 1).toConfig J₁.outer y) x ≤
      3 * (3 * (ν₁ / 1368)) * (Dₙ).layerProfile n r x := by
    have := h.room
    refine decaySup_le_layerProfile (ν := ν) (𝔫 := 𝔫) (Y₃ := Y₃) h.profile (by positivity)
      (fun y _ ↦ ?_) x
    simp only [id]
    linarith only [b₁ y, b₂ y, b₃ y]
  have hm := h.move x
  unfold moveSource at hm
  unfold chainSource chainInnerSource
  linarith only [hm, f₁ x, f₂ x, f₃ x, hb]

end Label.AreSmallOld

end CoreLean.WilsonLoop
