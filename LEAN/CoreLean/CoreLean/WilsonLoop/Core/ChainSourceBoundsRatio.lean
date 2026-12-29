module

public import CoreLean.WilsonLoop.Core.ChainSourceBoundsDistance
public import CoreLean.WilsonLoop.Core.ChainExcessRefined
public import CoreLean.WilsonLoop.Core.SpacingsWeightedDistance

/-!
# Transport of the unit ratio in the chain

For Core `prop:chain-excess` we first spend a quarter of the rate on the two
unit comparisons of `lem:collar-geometry`(i). The sharper comparison retains
the entire half-rate when passing from the third distance to the first.
The distinction matters because `eq:flow-holder-sources` already uses half
the rate. Only the centre of the latter estimate must belong to the domain.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid RetainedSmallField

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {Λ₁ Λ₂ Λ₃ : LinkObjects N C.toScales G} {T : ChainStageData ℓ} {p : MoveExcessParams}

local notation "πₙ" => CubeSystem.pi C n (Label.ord_le ℓ)
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₃)
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₁)
local notation "Dₙ" => chainNewSeq h𝒳 hL
local notation "qₗ" => chainUnitRatio h𝒳 hL

variable {δ : ℝ}

/-- Moving the ratio across the third refinement costs at most a quarter
of the rate (Core `prop:chain-excess`, `eq:layer-condition`). -/
theorem exp_mul_chainUnitRatio_le (hδ : 0 ≤ δ)
    (hlog : 8 * Real.log C.L ≤ δ * (27 * (C.L : ℝ) ^ C.eM)) (x y : Site C.size) :
    Real.exp (-δ * (𝔖₁).D'.siteDist x y) * qₗ y ≤
      (C.L : ℝ) ^ 2 * Real.exp (-(3 * δ / 4) * (𝔖₁).D'.siteDist x y) * qₗ x := by
  have h₁ := LocalisedSetting.unitAt_le_mul_exp (𝔖 := 𝔖₁) hδ (by simpa using hlog) x y
  have hd := DomainSeq.siteDist_le_of_Ω_subset (D := Dₙ) (D' := (𝔖₁).D')
    (fun i ↦ ((𝔖₁).Ω_subset i).trans
      ((h𝒳.Ω_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ i))) x y
  have h₂ : (Dₙ).spacingAt x ≤
      C.L * Real.exp (δ / 8 * (𝔖₁).D'.siteDist x y) * (Dₙ).spacingAt y := by
    refine (DomainSeq.spacingAt_le_mul_exp (D := Dₙ) (ε := δ / 8)
      (by push_cast; linarith) y x).trans ?_
    rw [DomainSeq.siteDist_comm]
    have := ((Dₙ).spacingAt_pos y).le
    gcongr
  have hx := (Dₙ).spacingAt_pos x
  have hy := (Dₙ).spacingAt_pos y
  have h := mul_le_mul h₁ h₂ hx.le (le_trans ((𝔖₁).D.spacingAt_pos y).le h₁)
  unfold chainUnitRatio
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hy hx]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans ?_
  change _ * (_ * ℓ.toDomainSeq.spacingAt x * _) ≤ _
  rw [show -(3 * δ / 4) * (𝔖₁).D'.siteDist x y = -δ * (𝔖₁).D'.siteDist x y +
    δ / 8 * (𝔖₁).D'.siteDist x y + δ / 8 * (𝔖₁).D'.siteDist x y by ring,
    Real.exp_add, Real.exp_add]
  exact le_of_eq (by ring)

private theorem spacing_exp_le {a b : ℝ} {j m : ℕ} (hδ : 0 ≤ δ)
    (hlog : 4 * Real.log C.L ≤ δ * (27 * (C.L : ℝ) ^ C.eM)) (hj : j < m)
    (hd : a + 1 / 2 * (((27 * C.L ^ C.eM : ℕ) : ℝ) * ((m : ℝ) - j - 1)) ≤ b) :
    Real.exp (-(δ / 2) * b) * C.spacing m ≤
      C.L * Real.exp (-(δ / 2) * a) * C.spacing j := by
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hs : (0 : ℝ) ≤ (m : ℝ) - j - 1 := by
    have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
    linarith
  push_cast at hd
  rw [C.spacing_eq_exp, C.spacing_eq_exp, ← Real.exp_add,
    ← Real.exp_log hL₀, ← Real.exp_add, ← Real.exp_add, Real.log_exp]
  apply Real.exp_le_exp.2
  linarith only [mul_le_mul_of_nonneg_right hlog hs, mul_le_mul_of_nonneg_left hd hδ]

variable {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
  {hD : ∀ i, D.Ω i ⊆ ℓ.chainOldΩ P.toOperationParams 𝒳 i} {Y : Finset (C.pi n ℓ.ord_le).Idx}

local notation "𝔖" =>
  outerSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D hD (CubeGrid.unionSites πₙ Y)

/-- The domains of a link outside `𝒲₂` lie in those of the first link
(Core `prop:chain-excess`, fact (a)), for the label and for the old sequence. -/
theorem outerSetting_Ω_subset (hY : (πₙ).unionSites Y ⊆ (πₙ).unionSites Y₃) (i : ℕ) :
    (𝔖).D'.Ω i ⊆ (𝔖₃).D'.Ω i :=
  DomainSeq.localisedSeq_Ω_mono (hle := by exact le_rfl)
    (hle' := by exact 𝔫.toBoundaryParams.eMc_le_eM) (hR := by exact le_rfl)
    (hR' := by exact le_rfl) (fun j ↦ (cutΩ_subset j).trans
      ((hD j).trans (chainOldΩ_subset_chainNewΩ j))) hY i

/-- The half-rate of `eq:flow-holder-sources` pays for both the unit change
and the half-rate of `eq:chain-sources`. At a centre in a component one can
stop the path when it reaches the layer of the target or exits the component. So
outside the component there is one in the place of the ratio (Core `prop:chain-excess`).
The sequence `D` is that of the label or the old one. -/
theorem exp_half_mul_ratio_le (hδ : 0 ≤ δ)
    (hlog : 4 * Real.log C.L ≤ δ * (27 * (C.L : ℝ) ^ C.eM))
    (hℓ : ∀ i, ℓ.Ω i ⊆ D.Ω i)
    (h₃ : (πₙ).enlargeSites 1 ((πₙ).unionSites Y) ⊆ (πₙ).unionSites Y₃)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ Y)
    {x : Site C.size} (hxX : x ∈ (πₙ).unionSites X) (y : Site C.size) :
    Real.exp (-(δ / 2) * (𝔖).D'.siteDist x y) *
        (if y ∈ (πₙ).unionSites X then D.spacingAt y / (Dₙ).spacingAt y else 1) ≤
      C.L * Real.exp (-(δ / 2) * (𝔖₃).D'.siteDist x y) *
        (D.spacingAt x / (Dₙ).spacingAt x) := by
  have hsub := outerSetting_Ω_subset (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (hD := hD)
    (((πₙ).subset_enlargeSites 1 _).trans h₃)
  let V := (πₙ).unionSites X
  have hn (z) (hz : z ∈ V) : (Dₙ).toDomSeq.sc z = n :=
    le_antisymm (h𝒳.sc_le_of_Ω_subset hL (fun _ ↦ subset_rfl) z)
      (((Dₙ).toDomSeq.mem_iff z n).1 (h𝒳.unionSites_subset_chainNewSeq_Ω hL hX hz))
  let m := if y ∈ V then D.toDomSeq.sc y else n
  have hm : m ≤ n := by
    unfold m
    split
    · exact h𝒳.sc_le_of_Ω_subset hL (fun i ↦ (hD i).trans (chainOldΩ_subset_chainNewΩ i)) y
    · exact le_rfl
  have hy : (if y ∈ V then D.spacingAt y / (Dₙ).spacingAt y else 1) =
      C.spacing m / C.spacing n := by
    unfold m
    split
    · next h => unfold DomainSeq.spacingAt; rw [hn y h]
    · rw [div_self (C.spacing_pos _).ne']
  have he : D.spacingAt x / (Dₙ).spacingAt x = D.spacingAt x / C.spacing n := by
    unfold DomainSeq.spacingAt
    rw [hn x hxX]
  rw [hy, he]
  rcases le_or_gt m (D.toDomSeq.sc x) with hj | hj
  · have hL₀ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
    exact mul_le_mul ((Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left
      (DomainSeq.siteDist_le_of_Ω_subset hsub x y) (by linarith))).trans
        (le_mul_of_one_le_left (Real.exp_nonneg _) hL₀))
          (div_le_div_of_nonneg_right (C.spacing_monotone hj) (C.spacing_pos n).le)
            (div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le) (by positivity)
  let U := V \ D.Ω m
  have hxU : x ∈ U := mem_sdiff.2 ⟨hxX, mt (D.toDomSeq.mem_iff x m).1 hj.not_ge⟩
  have hyU : y ∉ U := by
    intro hyU
    obtain ⟨hyV, hno⟩ := mem_sdiff.1 hyU
    exact hno ((D.toDomSeq.mem_iff y m).2 (by simp [m, hyV]))
  have hU : U ⊆ (𝔖₃).D'.Ω m := by
    intro z hz
    have hzV := (mem_sdiff.1 hz).1
    exact ((𝔖₃).D'.toDomSeq.mem_iff z m).2 (by
      rw [sc_firstSetting_eq h₃ ((πₙ).unionSites_mono hXY hzV), firstSetting_D, hn z hzV]
      exact hm)
  have hout : ∀ a ∈ U, ∀ b ∉ U, dinf a b ≤ 1 → b ∈ D.Ω m := by
    intro a ha b hb hab
    obtain ⟨haX, haΩ⟩ := mem_sdiff.1 ha
    have H := h𝒳 X hX
    have ho := H.oldOrder_lt
    have hs := H.sdiff_Ω (n - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hs
    have ha₈ : a ∈ ℓ.oldNbhd X (n - 1) 8 := by
      rw [← hs]
      exact mem_sdiff.2 ⟨haX, fun h ↦ haΩ (D.Ω_anti hm (hℓ n h))⟩
    have hbV : b ∈ V := H.oldNbhd_subset_unionSites (by omega) (by omega)
      (by decide : 9 ≤ 10) (mem_oldNbhd_succ_of_dinf_le_two_mul (by omega) ha₈
        (hab.trans (by have := pow_pos C.L_pos (n - 1 + 1); omega)))
    exact by_contra fun h ↦ hb (mem_sdiff.2 ⟨hbV, h⟩)
  have hd := DomainSeq.siteDist_add_layers_le (D := D) hsub
    (𝔖).Ω_subset hU sdiff_disjoint hout hxU hyU
    (mt (D.toDomSeq.mem_iff x _).1 (Nat.lt_succ_self _).not_ge) hj (hm.trans ℓ.ord_le)
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (spacing_exp_le hδ hlog hj hd) (C.spacing_pos n).le

/-- `exp_half_mul_ratio_le` for the third link, at every centre in `Y₁ ∖ 𝒲₂`.
This also covers targets outside the first domain (Core `prop:chain-excess`). -/
theorem exp_half_mul_chainUnitRatio_le (hδ : 0 ≤ δ)
    (hlog : 4 * Real.log C.L ≤ δ * (27 * (C.L : ℝ) ^ C.eM))
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (h₁₃ : (πₙ).enlargeSites 1 ((πₙ).unionSites Y₁) ⊆ (πₙ).unionSites Y₃)
    {x : Site C.size} (hx : x ∈ (𝔖₁).Y) (y : Site C.size) :
    Real.exp (-(δ / 2) * (𝔖₁).D'.siteDist x y) * qₗ y ≤
      C.L * Real.exp (-(δ / 2) * (𝔖₃).D'.siteDist x y) * qₗ x := by
  by_cases hxT : x ∈ ℓ.treatedRegion 𝒳
  · obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 hxT
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
      (exp_half_mul_ratio_le (hD := h𝒳.Ω_subset_chainOldΩ) hδ hlog (fun _ ↦ subset_rfl) h₁₃ hX
        (hY.subset_of_mem_unionSites hX hxX (mem_sdiff.1 hx).1) hxX y)
    split
    · exact le_rfl
    · exact (chainUnitRatio_mem y).2
  have hsub := thirdSetting_Ω_subset (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫)
    (((πₙ).subset_enlargeSites 1 _).trans h₁₃)
  have hq : qₗ y ≤ qₗ x := by
    refine (chainUnitRatio_mem y).2.trans ?_
    unfold chainUnitRatio DomainSeq.spacingAt
    rw [DomainSeq.sc_eq_of_mem_Ω_iff (h𝒳.mem_chainNewSeq_Ω_iff_of_notMem_treatedRegion hxT),
      div_self (C.spacing_pos _).ne']
  exact mul_le_mul ((Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left
    (DomainSeq.siteDist_le_of_Ω_subset hsub x y) (by linarith))).trans
      (le_mul_of_one_le_left (Real.exp_nonneg _) (by exact_mod_cast C.L_pos))) hq
        (chainUnitRatio_mem y).1.le (by positivity)

end CoreLean.WilsonLoop.Label.AreSmallOld
