module

public import CoreLean.WilsonLoop.Core.ChainEntries
public import CoreLean.WilsonLoop.Core.LinkChainExists
public import CoreLean.WilsonLoop.Core.ComplexMinimiserAverages
public import CoreLean.WilsonLoop.Core.ChainFrameAway

/-!
# The third link outside the treated components

## Main definitions

* `thirdLinkArgument` uses the second field and transports the boundary field back by the
  second gauge at the initial end of each bond.

## Main statements

* `LocalisedSetting.isLinkArgument_thirdLinkArgument` accounts for the two source bounds.
* `LocalisedSetting.AreLinkMaps.isFrame` reads off a frame at the actual minimiser data.
* `IsSecondConfig.isBasedLinkChain_of_componentsIn_eq_empty` supplies the last argument
  of the chain at a pair.
* `IsSecondConfig.isFrame_thirdConfig_of_componentsIn_eq_empty` identifies the third
  configuration on the whole domain.

## Implementation notes

The gauge in the flow base can change when the setting changes. Its configuration is fixed.
The smallness of the determining gauge enters the frame identity separately from the field
and exponent bounds, as in `LocalisedSetting.IsChainLink.link`.

## References

Core `prop:third-configuration`, `eq:third-smallness`, `lem:chain-link`, `def:chain-entries`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SmallFieldBlocks SequenceIndex

variable {N : ℕ} {S : Scales}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- Data when there is no component in the third domain (Core `prop:third-configuration`).
The two interior sources vanish and the boundary field is `Ad_{k₂}⁻¹ 𝐇₁`. -/
def thirdLinkArgument (B : FlowBase N S) (y₂ : Form1 N S.size) (k₂ : Site S.size → GLN)
    (H₁ : Form1 N S.size) : LinkArgument N S :=
  ⟨B, y₂, 0, AdF1 (fun x ↦ (k₂ x)⁻¹) H₁, fun _ _ _ ↦ 0⟩

namespace LocalisedSetting

variable {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {𝔖 : LocalisedSetting he R he' R'} [NeZero R'] {G : GaugeGroup N} {hG : G.LieInput}
  {ν : FlowNumbers} {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {n : ℕ}
  {Y : Finset (Site S.size)} {τ s : ℝ} {B : FlowBase N S} {y₂ H₁ : Form1 N S.size}
  {k₂ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The third link without components only uses the two nonzero terms of
`eq:link-smallness` (Core `eq:third-smallness`). -/
theorem isLinkArgument_thirdLinkArgument [NeZero N]
    (hB : 𝔖.IsFlowBase hG ν U Z τ B)
    (hy : ∀ b ∈ bondsIn 𝔖.X, y₂ b.1 b.2 ∈ G.lieC)
    (hk : ∀ x ∈ 𝔖.X, k₂ x ∈ G.carrier ⊔ G.complexified)
    (hH : ∀ b ∈ bondsIn 𝔖.X, H₁ b.1 b.2 ∈ G.lieC)
    (hs : ∀ x ∈ 𝔖.Y, 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig y₂ x +
      𝔖.unitNormOn (𝔖.boundarySites n Y) ν.rate (U.extend 1).toConfig
        (AdF1 (fun z ↦ (k₂ z)⁻¹) H₁) x ≤ s)
    (hsm : 𝔖.IsSmallLinkArgument n Y (thirdLinkArgument B y₂ k₂ H₁)) :
    𝔖.IsLinkArgument n Y hG ν U Z τ s (thirdLinkArgument B y₂ k₂ H₁) where
  isFlowBase := hB
  fluctuation_mem := hy
  inner_mem _ _ := (G.lieCSubmodule hG).zero_mem
  outer_mem b hb := by
    have hle : G.carrier ⊔ G.complexified ≤ G.lieCStabilizer :=
      sup_le G.carrier_le_lieCStabilizer (GaugeGroup.complexified_le_lieCStabilizer hG)
    exact G.Ad_mem_lieC_of_mem_lieCStabilizer (inv_mem (hle (hk _ (mem_bondsIn.1 hb).1))) (hH b hb)
  exponent_mem _ _ _ _ _ := (G.lieCSubmodule hG).zero_mem
  inner_eq_zero _ _ _ := rfl
  exponent_eq_zero _ _ _ _ _ _ := rfl
  isSmall := hsm
  exists_le := by
    refine ⟨s, 0, (add_zero _).le, fun x hx ↦ ?_, le_rfl, fun _ _ _ _ _ ↦ (norm_zero).le⟩
    simpa only [thirdLinkArgument, ← unitNormOn_plusSites, unitNormOn_zero, add_zero] using hs x hx

variable (𝔖) in
/-- The weighted layer norm obeys the same triangle inequality as the field norm
(Core `eq:unit-norms`, used at the end of the proof of `prop:third-configuration`). -/
theorem exp_mul_dataNorm_le {δ : ℝ} (hδ : 0 ≤ δ)
    (E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S) (x y : Site S.size) :
    Real.exp (-δ * 𝔖.D'.siteDist x y) * 𝔖.dataNorm δ E y ≤ 𝔖.dataNorm δ E x := by
  have hpos := Real.exp_pos (-δ * 𝔖.D'.siteDist x y)
  rw [mul_comm, ← le_div_iff₀ hpos]
  refine (dataNorm_le_iff (div_nonneg dataNorm_nonneg hpos.le)).2 fun i hi b hb hbY ↦ ?_
  rw [le_div_iff₀ hpos, mul_comm, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (𝔖.exp_mul_exp_siteDist_le hδ x y _) (norm_nonneg _)).trans
    ((dataNorm_le_iff dataNorm_nonneg).1 le_rfl i hi b hb hbY)

variable [NeZero N] [NeZero R] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {ϑcol ϑf ϑ Cl Cfl cg η : ℝ} {Cβ : ℝ → ℝ} {M : LinkMaps N S G} {J : LinkArgument N S}
  {V : ComplexData N S} {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The frame of the axial minimiser for a link with `h₀ = 1` (Core `eq:link`,
`def:chain-entries`). The bound on `h` is needed only at determining points. -/
theorem AreLinkMaps.isFrame
    (h : 𝔖.AreLinkMaps n Y hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U M)
    (hτ : τ ≤ ϑ) (hη : 0 ≤ η) (hs : s + η ≤ ϑ)
    (hJ : 𝔖.IsLinkArgument n Y hG ν U M.centre τ s J)
    (hc : 𝔖.IsLinkCentre hr hG ν ϑf U 1 Z)
    (hk : ∀ x ∈ 𝔖.Y, k (bc 𝔖.D'.toDomSeq x) ∈ G.complexified ∧
      ‖(k (bc 𝔖.D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η)
    (hV : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      V i b.1 b.2 = (𝔖.linkData n Y J).transform k i b.1 b.2) :
    IsFrame G (S.spacing 0 : ℂ) 𝔖.Y J.config (𝔖.D'.minimiserAt hG 𝔖.Y Z V)
      (expMul (S.spacing 0 : ℂ) (M.eval τ s J).field J.config)
      (𝔖.linkGauge M.move M.exponent M.factor M.gauge J k) := by
  obtain ⟨hl, hf⟩ := h.eval hτ ((le_add_of_nonneg_right hη).trans hs) hJ
  have hV' := hl.link 1 k Z V η hc hk hs (by simpa only [Pi.one_apply, mul_one] using hV)
  refine ⟨⟨_, fun b hb ↦ hf.form_mem b (bondsIn_mono 𝔖.Y_subset_X hb), .refl _ _⟩,
    fun x hx ↦ ?_, ?_⟩
  · exact mul_mem (mul_mem (hk x hx).1 (hl.factor_mem x hx)) (inv_mem (hf.gauge_mem x hx))
  · have hlk := hV'.2 _ _ hf.eq_expMul
    simp only [Pi.one_apply, mul_one] at hlk
    exact hlk

end LocalisedSetting

namespace Label.AreSmallOld

open CubeGrid Blocks

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)

/-- A domain containing every component it meets misses the treated region if it contains
none (Core `prop:third-configuration`). -/
theorem notMem_treatedRegion_of_componentsIn_eq_empty (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (h₀ : ℓ.componentsIn 𝒳 D₁ = ∅) {x : Site C.size} (hx : x ∈ D₁) :
    x ∉ ℓ.treatedRegion 𝒳 := by
  intro ht
  obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 ht
  have hm : X ∈ ℓ.componentsIn 𝒳 D₁ := mem_componentsIn.2 ⟨hX, unionSites_mono
    (hY.subset_of_nonempty_inter.subset_of_mem_unionSites hX hxX hx)⟩
  exact notMem_empty _ (h₀ ▸ hm)

/-- Without a component the entire enlarged domain misses the hole, by the separation of
`lem:reduced-regions` (Core `prop:third-configuration`). -/
theorem disjoint_chainNbhd_enlargeSites (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h₀ : ℓ.componentsIn 𝒳 D₁ = ∅) :
    Disjoint (ℓ.chainNbhd P.toOperationParams 𝒳 2) ((C.pi n ℓ.ord_le).enlargeSites 1 D₁) := by
  refine disjoint_enlargeSites_of_distGE
    (h𝒳.distGE_chainNbhd_two_compl_chainReducedRegion.mono le_rfl subset_rfl ?_) ?_
  · intro x hx
    refine mem_compl.2 fun h ↦ ?_
    exact notMem_treatedRegion_of_componentsIn_eq_empty hY h₀ hx
      (h𝒳.treatedBoxRegion_subset_treatedRegion (h𝒳.chainReducedRegion_subset_treatedBoxRegion h))
  · rw [CubeSystem.pi_side]
    omega

/-- Without a hole in the enlarged domain, the sequence of the third link is precisely the
localised label sequence (Core `lem:third-sequence`). -/
theorem thirdSetting_D'_eq_labelSeqOn
    (hd : Disjoint (ℓ.chainNbhd P.toOperationParams 𝒳 2) (𝔖₁).X) :
    (𝔖₁).D' = ℓ.labelSeqOn 𝔫.toBoundaryParams D₁ := by
  apply DomainSeq.ext
  funext i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [DomainSeq.Ω_zero, DomainSeq.Ω_zero]
  unfold thirdSetting outerSetting labelSeqOn
  rw [DomainSeq.holeSetting_D',
    DomainSeq.localisedSeq_Ω, DomainSeq.localisedSeq_Ω, DomainSeq.cutSeq_Ω]
  refine Subset.antisymm (inter_subset_inter (cutΩ_subset i) subset_rfl) ?_
  intro x hx
  obtain ⟨hxΩ, hxM⟩ := mem_inter.1 hx
  refine mem_inter.2 ⟨?_, hxM⟩
  rcases le_or_gt i (P.oldOrder n) with hi' | hi'
  · rw [cutΩ_of_le hi']
    refine mem_inter.2 ⟨hxΩ, mem_union_left _ ?_⟩
    have hin := (P.oldOrder_le n)
    have hk := ℓ.ord_le
    have ht := 𝔫.toBoundaryParams.heMc
    rw [minimalΩ_of_le (hi'.trans hin)] at hxM
    have hxY : x ∈ D₁ := minimalDomain_subset hi hxM
    by_contra hm
    obtain ⟨w, hw, hwx⟩ := exists_dinf_le_four_mul_of_notMem_minimalDomain
      (by omega) 𝔫.toBoundaryParams.M₁_le hi' (by omega) hm
    refine disjoint_left.1 hd (by simpa using hw : w ∈ _) ?_
    apply (C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 D₁
    refine mem_siteNbhd.2 ⟨x, hxY, hwx.trans ?_⟩
    rw [mul_one]
    exact le_trans (by gcongr; norm_num)
      (𝔫.toBoundaryParams.twelve_mul_le_pi_side hL ℓ.ord_le)
  · rwa [cutΩ_of_gt hi']

variable (h𝒳 hL 𝔫 ν Y₂ Y₃ Z) in
/-- `𝔪₂`, the right side of `eq:second-configuration`, in the units of the second link
(Core `prop:third-configuration`). -/
def secondBound (Cfl Cl e : ℝ) (𝔄 H₃ : Form1 N C.size) (J : LinkArgument N C.toScales)
    (x : Site C.size) : ℝ :=
  2 * Cfl * (h𝒳.firstBound hL 𝔫 ν Y₃ Z Cfl Cl e 𝔄 H₃ x +
    (𝔖₂).weightedUnitNorm ν.rate ((U₂).extend 1).toConfig J.inner x +
    Cl * (𝔖₂).unitNormOn ((𝔖₂).boundarySites n D₂) ν.rate ((U₂).extend 1).toConfig J.outer x +
    (𝔖₂).dataNorm ν.rate J.exponent x)

variable {Cfl Cl e : ℝ} {𝔄 H₃ y₂ : Form1 N C.size} {J₂ : LinkArgument N C.toScales}
  {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : ℓ.ChainArguments N}
  {Wp : Finset (Site C.size)}

/-- The third refinement has smaller domains than the second (`eq:third-sequence`). -/
theorem thirdSetting_Ω_subset_secondSetting (hY : D₁ ⊆ D₂) (i : ℕ) :
    (𝔖₁).D'.Ω i ⊆ (𝔖₂).D'.Ω i := by
  unfold thirdSetting secondSetting outerSetting
  rw [DomainSeq.holeSetting_D',
    DomainSeq.holeSetting_D']
  refine DomainSeq.localisedSeq_Ω_mono (fun j ↦ ?_) hY i
  rw [DomainSeq.cutSeq_Ω, DomainSeq.cutSeq_Ω]
  rcases le_or_gt j (P.oldOrder n) with hj | hj
  · rw [cutΩ_of_le hj, cutΩ_of_le hj]
    exact inter_subset_inter (h𝒳.Ω_subset_chainOldΩ j) subset_rfl
  · rw [cutΩ_of_gt hj, cutΩ_of_gt hj]
    exact h𝒳.Ω_subset_chainOldΩ j

/-- The weight of the third refinement transports the bound of the second link without loss
(Core `prop:third-configuration`, last step). -/
theorem exp_mul_secondBound_le (hY : D₁ ⊆ D₂) (hY' : D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e) (x y : Site C.size) :
    Real.exp (-ν.rate * (𝔖₁).D'.siteDist x y) *
      h𝒳.secondBound hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 H₃ J₂ y ≤
        h𝒳.secondBound hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 H₃ J₂ x := by
  have hd := DomainSeq.siteDist_le_of_Ω_subset (D := (𝔖₂).D') (D' := (𝔖₁).D')
    (thirdSetting_Ω_subset_secondSetting hY) x y
  have h₃ := DomainSeq.siteDist_le_of_Ω_subset (D := (𝔖₃).D') (D' := (𝔖₂).D')
    (outerSeqOn_Ω_subset_newSeqOn_Ω hY') x y
  have hw : Real.exp (-ν.rate * (𝔖₁).D'.siteDist x y) ≤
      Real.exp (-ν.rate * (𝔖₂).D'.siteDist x y) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hd (neg_nonpos.2 hδ))
  have hw' := hw.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left h₃ (neg_nonpos.2 hδ)))
  unfold secondBound
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 2 * Cfl)
  rw [mul_add, mul_add, mul_add, mul_left_comm _ Cl]
  refine add_le_add (add_le_add (add_le_add ?_ ?_)
    (mul_le_mul_of_nonneg_left ?_ hCl)) ?_
  · exact (mul_le_mul_of_nonneg_right hw' (firstBound_nonneg hCfl hCl he y)).trans
      (exp_mul_firstBound_le hδ hCfl hCl he x y)
  · exact (mul_le_mul_of_nonneg_right hw LocalisedSetting.weightedUnitNorm_nonneg).trans
      ((𝔖₂).exp_mul_unitNormOn_le hδ (T := (𝔖₂).plusSites) x y)
  · exact (mul_le_mul_of_nonneg_right hw LocalisedSetting.unitNormOn_nonneg).trans
      ((𝔖₂).exp_mul_unitNormOn_le hδ x y)
  · exact (mul_le_mul_of_nonneg_right hw LocalisedSetting.dataNorm_nonneg).trans
      ((𝔖₂).exp_mul_dataNorm_le hδ J₂.exponent x y)

variable [NeZero N] [CompactSpace G.carrier] {B : FlowBase N C.toScales}
  {Zr : MinimiserCentre G C.toScales} {τ s : ℝ}

/-- No component in `Y₁`. The second configuration and the smallness in
`eq:third-smallness` give admissible third data, without a hypothesis on the third argument.
The sum bound is used pointwise, so separate suprema suffice (Core `prop:third-configuration`). -/
theorem IsSecondConfig.isLinkArgument_third
    (h₂ : h𝒳.IsSecondConfig hL 𝔫 ν Y₃ Y₂ Z Wp Cfl Cl e 𝔄 A J₂ y₂ k₂)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h₀ : ℓ.componentsIn 𝒳 D₁ = ∅)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂) (h₂₃ : D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hB : (𝔖₁).IsFlowBase 𝔫.cubeTest.hG ν U₁ Zr τ B)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, A.form₁ b.1 b.2 ∈ G.lieC)
    (hs : ∀ x ∈ (𝔖₁).Y, h𝒳.secondBound hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 A.form₃ J₂ x +
      (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate ((U₁).extend 1).toConfig
        (AdF1 (fun z ↦ (k₂ z)⁻¹) A.form₁) x ≤ s)
    (hsm : (𝔖₁).IsSmallLinkArgument n D₁ (thirdLinkArgument B y₂ k₂ A.form₁)) :
    (𝔖₁).IsLinkArgument n D₁ 𝔫.cubeTest.hG ν U₁ Zr τ s (thirdLinkArgument B y₂ k₂ A.form₁) := by
  have hd := h𝒳.disjoint_chainNbhd_enlargeSites hY h₀
  have hXY : (𝔖₁).X ⊆ (𝔖₂).Y :=
    fun _ hx ↦ mem_sdiff.2 ⟨h₁₂ hx, disjoint_right.1 hd hx⟩
  have hX := hXY.trans (𝔖₂).Y_subset_X
  have hsub : D₁ ⊆ D₂ := ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans h₁₂
  refine LocalisedSetting.isLinkArgument_thirdLinkArgument hB
    (fun b hb ↦ h₂.form_mem b (bondsIn_mono hX hb)) (fun x hx ↦ h₂.gauge_mem x (hXY hx))
    hH (fun x hx ↦ le_trans (add_le_add ?_ le_rfl) (hs x hx)) hsm
  have hnonneg := (unitNorm_nonneg ((𝔖₂).D.spacingAt_pos x).le).trans
    (h₂.unitNorm_le x (hXY ((𝔖₁).Y_subset_X hx)))
  refine (LocalisedSetting.weightedUnitNorm_le_iff hnonneg).2 fun y hy ↦ ?_
  have hu := LocalisedSetting.unitNorm_restrict_le (𝔖 := 𝔖₂) (𝔖' := 𝔖₁) hX
    (fun i ↦ h𝒳.Ω_subset_chainOldΩ i) Z.base y₂ (mem_inter.1 hy).1 (add_unit_mem_outerSetting_X hy)
  exact (mul_le_mul_of_nonneg_left (hu.trans (h₂.unitNorm_le y (hXY (mem_inter.1 hy).1)))
    (Real.exp_nonneg _)).trans (exp_mul_secondBound_le hsub h₂₃ hδ hCfl hCl he x y)

variable {ϑcol ϑf ϑ cg t : ℝ} {Cβ : ℝ → ℝ} {M : LinkMaps N C.toScales G}
  {Λ₂ Λ₃ : LinkObjects N C.toScales G}

/-- Apply the last conclusion of `MinimiserConstants.exists_isBasedLinkChain` at a pair with
no component in the third domain (Core `prop:third-configuration`, `def:chain-entries`). -/
theorem IsSecondConfig.isBasedLinkChain_of_componentsIn_eq_empty
    (h₂ : h𝒳.IsSecondConfig hL 𝔫 ν Y₃ Y₂ Z Wp Cfl Cl e 𝔄 A Λ₂.argument Λ₂.field k₂)
    (hchain : ∀ (τ₁ s₁ : ℝ) (J₁ : LinkArgument N C.toScales), τ₁ ≤ ϑ → s₁ ≤ ϑ →
      J₁.fluctuation = Λ₂.field → EqOnBondsIn (𝔖₁).X J₁.config B.config →
      (𝔖₁).IsLinkArgument n D₁ 𝔫.cubeTest.hG ν U₁ Zr τ₁ s₁ J₁ →
      h𝒳.IsBasedLinkChain hL 𝔫 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
        Y₁ Y₂ Y₃ Z (M.eval τ₁ s₁ J₁) Λ₂ Λ₃ t)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h₀ : ℓ.componentsIn 𝒳 D₁ = ∅)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂) (h₂₃ : D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    {g₀ : Site C.size → GLN} (hτ : τ ≤ ϑ)
    (hB : (𝔖₁).IsFlowBase 𝔫.cubeTest.hG ν U₁ Zr τ ⟨B.config, B.form, g₀⟩)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, A.form₁ b.1 b.2 ∈ G.lieC)
    (hs : ∀ x ∈ (𝔖₁).Y, h𝒳.secondBound hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 A.form₃ Λ₂.argument x +
      (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate ((U₁).extend 1).toConfig
        (AdF1 (fun z ↦ (k₂ z)⁻¹) A.form₁) x ≤ ϑ)
    (hsm : (𝔖₁).IsSmallLinkArgument n D₁
      (thirdLinkArgument ⟨B.config, B.form, g₀⟩ Λ₂.field k₂ A.form₁)) :
    h𝒳.IsBasedLinkChain hL 𝔫 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z
      (M.eval τ ϑ (thirdLinkArgument ⟨B.config, B.form, g₀⟩ Λ₂.field k₂ A.form₁)) Λ₂ Λ₃ t :=
  hchain τ ϑ _ hτ le_rfl rfl (.refl _ _)
    (h₂.isLinkArgument_third hY h₀ h₁₂ h₂₃ hδ hCfl hCl he hB hH hs hsm)

local notation "c₂" => secondConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₂ D₃ Z A
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ B.config
local notation "J₁" => thirdLinkArgument B y₂ k₂ A.form₁
local notation "V₁" => DomainSeq.linkData ℓ.toDomainSeq
  (ChainCentre.pairLabelData P.toOperationParams 𝒳 Z A D₁) A.form₁ c₂

/-- Uniform polydisc constant for recovery of the inner data of `prop:third-configuration`. -/
def thirdAverageRadius {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) : ℝ :=
  (DomainSeq.exists_complexAverages_minimiserAt_eq hr hG L).choose

theorem thirdAverageRadius_pos {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    0 < thirdAverageRadius hr hG L :=
  (DomainSeq.exists_complexAverages_minimiserAt_eq hr hG L).choose_spec.1

/-- On inner bonds away from the components the second minimiser already has the
prescribed averages of the label (Core `prop:third-configuration`). -/
theorem IsSecondConfig.averages_eq_of_componentsIn_eq_empty
    (h₂ : h𝒳.IsSecondConfig hL 𝔫 ν Y₃ Y₂ Z Wp Cfl Cl e 𝔄 A J₂ y₂ k₂)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h₀ : ℓ.componentsIn 𝒳 D₁ = ∅)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (hmT : 2 ≤ C.mT) (hWp₂ : (𝔖₂).Y ⊆ Wp) (hcol : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (ha : 0 ≤ ν.a₀v) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc ν.a₀v (thirdAverageRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L))
    (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i))
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hbY : b ∈ C.bondsWithin i hi D₁)
    (h : b ∈ ℓ.toDomainSeq.layerBonds i hi) :
    C.complexAverages A.config i b.1 b.2 = C.complexAverages c₂ i b.1 b.2 := by
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (outerSetting_Ω_succ _) hb
  obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hbY
  have hout {x} (hx : x ∈ D₁) : x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳 :=
    fun ht ↦ notMem_treatedRegion_of_componentsIn_eq_empty hY h₀ hx
      (h𝒳.treatedBoxRegion_subset_treatedRegion ht)
  have heq {x} (hx : x ∈ D₁) (j : ℕ) :
      x ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω j ↔ x ∈ ℓ.toDomainSeq.Ω j :=
    (h𝒳.mem_chainOuterSeq_Ω_iff hL _ _ (hout hx) j).trans
      (mem_chainNewSeq_Ω_iff_of_notMem_treatedRegion
        (notMem_treatedRegion_of_componentsIn_eq_empty hY h₀ hx) j)
  have ho : b ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds i hi := by
    refine (DomainSeq.mem_layerBonds_congr fun j x _ hx' ↦ heq ?_ j).2 h
    rcases hx' with rfl | rfl
    · exact hx
    · exact hy
  have hloc : b ∈ (𝔖₂).D'.layerBonds i hi := by
    change b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL D₂).layerBonds i hi
    refine (DomainSeq.mem_layerBonds_congr fun j x _ hx' ↦ ?_).2 h
    have hxD : x ∈ D₁ := hx'.elim (fun e ↦ e.symm ▸ hx) (fun e ↦ e.symm ▸ hy)
    rcases le_or_gt j n with hj | hj
    · rw [outerSeqOn, DomainSeq.localisedSeq_Ω_of_le hj, mem_inter, heq hxD]
      exact and_iff_left (CubeSystem.mem_minimalDomain_of_enlargeSites_subset (by omega)
        𝔫.toBoundaryParams.M₁_le 𝔫.toBoundaryParams.eMc_add_two_le h₁₂ hxD (by simp) hj)
    · rw [outerSeqOn, DomainSeq.localisedSeq_Ω_of_lt hj]
      change _ ↔ x ∈ ℓ.Ω j
      rw [ℓ.Ω_of_lt _ hj]
  have hU : (C.cells i hi).IsUnion D₁ :=
    (isUnion_unionSites Y₁).of_dvd (Scales.grid_side_dvd _ _ (by omega))
  have hd := h𝒳.disjoint_chainNbhd_enlargeSites hY h₀
  have hsub : D₁ ⊆ (𝔖₂).Y := fun x hx ↦ by
    have hxe := (C.pi n ℓ.ord_le).subset_enlargeSites 1 _ hx
    exact mem_sdiff.2 ⟨h₁₂ hxe, disjoint_right.1 hd hxe⟩
  have hsupp := inter_chainOuterRegion_inter_eq (ℓ := ℓ) (P := P) (T := D₂) hWp₂
  have hav := (DomainSeq.exists_complexAverages_minimiserAt_eq
    𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L).choose_spec.2 (S := C.toScales)
  have hdef := h₂.isDefined
  rw [hsupp] at hdef
  have hv := hav rfl hmT (𝔖₂).D'
    (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _))
    _ hcol ν.a₀v (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) ha hp.a₀v_le hz hp.radius_le
    hp.bound_mul_radius_le _ hdef i hi b hloc ((C.bondCells_subset hi hU hx hy).trans hsub)
  have hn : b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳) :=
    fun hb ↦ (Scales.mem_bondsMeeting.1 hb).elim (hout hx) (hout hy)
  rw [DomainSeq.linkData_of_mem hi ho, pairCutData,
    ComplexData.piecewise_apply_of_notMem hi (fun hb ↦ hn (mem_chainBoxBonds.1 hb).2),
    ComplexData.piecewise_apply_of_notMem hi (fun hb ↦ hn
      (Scales.bondsMeeting_mono h𝒳.chainReducedRegion_subset_treatedBoxRegion
        (mem_chainCutTrivialBonds.1 hb).2.1))] at hv
  rw [secondConfig, hsupp, DomainSeq.linkMinimiser_eq_minimiserAt]
  exact hv.symm

/-- With no component the third data are ordinary averages on the inner bonds. On the
others use covariance of the gauged move on the two cells (`lem:gauged-covariance`).
This is the data comparison in `prop:third-configuration` before applying `eq:link`. -/
theorem thirdLinkData_eq_transform (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (h₀ : ℓ.componentsIn 𝒳 D₁ = ∅)
    (hW : EqOnBondsIn D₁ c₂ ((W₂).gauge k₂))
    (havg : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi D₁ →
      b ∈ ℓ.toDomainSeq.layerBonds i hi →
      C.complexAverages A.config i b.1 b.2 = C.complexAverages c₂ i b.1 b.2)
    (hcov : ∀ i hi, ∀ b ∈ (𝔖₁).boundaryBonds n D₁ i hi, b ∈ C.bondsWithin i hi D₁ →
      EqOnBondsIn (C.bondCells hi b) (ℓ.toDomainSeq.gaugedMove A.form₁ c₂)
        ((ℓ.toDomainSeq.gaugedMove (J₁).outer W₂).gauge k₂))
    (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i))
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hbY : b ∈ C.bondsWithin i hi D₁) :
    V₁ i b.1 b.2 = ((𝔖₁).linkData n D₁ J₁).transform k₂ i b.1 b.2 := by
  have hd := h𝒳.disjoint_chainNbhd_enlargeSites hY h₀
  have hD := thirdSetting_D'_eq_labelSeqOn (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) hd
  have hb' := hb
  rw [hD] at hb'
  have hB : b ∈ (𝔖₁).boundaryBonds n D₁ i hi ↔ b ∉ ℓ.toDomainSeq.layerBonds i hi := by
    rw [LocalisedSetting.boundaryBonds, hD]
    exact DomainSeq.mem_boundaryBonds_localisedSetting
      (hD := show ℓ.toDomainSeq.Ω (n + 1) = ∅ from ℓ.Ω_of_lt _ n.lt_succ_self)
      (hg := 𝔫.toBoundaryParams.two_mul_le_pi_side hL ℓ.ord_le) (by omega)
      𝔫.toBoundaryParams.M₁_le hb' hbY
  rw [ComplexData.transform, dite_eq_left hi, LocalisedSetting.linkData]
  by_cases h : b ∈ ℓ.toDomainSeq.layerBonds i hi
  · have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (outerSetting_Ω_succ _) hb
    have hU : (C.cells i hi).IsUnion D₁ :=
      (isUnion_unionSites Y₁).of_dvd (Scales.grid_side_dvd _ _ (by omega))
    obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hbY
    have hglue : Z.pairLabelData P.toOperationParams 𝒳 A D₁ i b.1 b.2 =
        C.complexAverages A.config i b.1 b.2 := by
      apply gluedLabelData_of_notMem (hi := hi)
      · simp [h₀, chainNbhd]
      · simp [h₀]
    rw [DomainSeq.linkData_of_mem hi h, hglue, havg i hi b hb hbY h,
      ComplexData.piecewise_apply_of_notMem hi (fun hm ↦ hB.1 hm h),
      Scales.complexAverages_of_le _ hi,
      Scales.complexAverage_congr (hW.mono (C.bondCells_subset hi hU hx hy)),
      Scales.complexAverage_gauge]
    simp only [thirdLinkArgument, smul_zero, expU_zero, one_mul, expMul_zero_left,
      Scales.complexAverages_of_le _ hi]
    rfl
  · rw [DomainSeq.linkData_of_notMem hi h, ComplexData.piecewise_apply_of_mem hi (hB.2 h),
      Scales.complexAverage_congr (hcov i hi b (hB.2 h) hbY), Scales.complexAverage_gauge,
      Scales.complexAverages_of_le _ hi]
    rfl

/-- `eq:third-configuration` for the actual third minimiser, given the centre and determining
gauge bounds of `lem:chain-link`, the small polydisc and the chart bounds for covariance.
Here `h₀ = 1`. In the normalisation of `DomainSeq.gaugedMove_gauge`, the gauge on the
cells is `k₂` (Core `prop:third-configuration`). -/
theorem IsSecondConfig.isFrame_thirdConfig_of_componentsIn_eq_empty
    (h₂ : h𝒳.IsSecondConfig hL 𝔫 ν Y₃ Y₂ Z Wp Cfl Cl e 𝔄 A J₂ y₂ k₂)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h₀ : ℓ.componentsIn 𝒳 D₁ = ∅)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂) (h₂₃ : D₂ ⊆ D₃)
    (hWp : D₁ ⊆ Wp ∪ ℓ.treatedRegion 𝒳) (hconfig : J₂.config = B.config)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hB : (𝔖₁).IsFlowBase 𝔫.cubeTest.hG ν U₁ M.centre τ B)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, A.form₁ b.1 b.2 ∈ G.lieC)
    (hsmall : ∀ x ∈ (𝔖₁).Y, h𝒳.secondBound hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 A.form₃ J₂ x +
      (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate ((U₁).extend 1).toConfig
        (AdF1 (fun z ↦ (k₂ z)⁻¹) A.form₁) x ≤ s)
    (hsm : (𝔖₁).IsSmallLinkArgument n D₁ (thirdLinkArgument B y₂ k₂ A.form₁))
    (hm : (𝔖₁).AreLinkMaps n D₁ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₁ M)
    (hc : (𝔖₁).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₁ 1
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams D₁ Z))
    {η : ℝ} (hτ : τ ≤ ϑ) (hη : 0 ≤ η) (hs : s + η ≤ ϑ)
    (hk : ∀ x ∈ (𝔖₁).Y, k₂ (bc (𝔖₁).D'.toDomSeq x) ∈ G.complexified ∧
      ‖(k₂ (bc (𝔖₁).D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η)
    (hmT : 2 ≤ C.mT) (hWp₂ : (𝔖₂).Y ⊆ Wp) (hcol : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (ha : 0 ≤ ν.a₀v) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc ν.a₀v (thirdAverageRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L))
    (hchart : ∀ i hi, ∀ b ∈ (𝔖₁).boundaryBonds n D₁ i hi, b ∈ C.bondsWithin i hi D₁ →
      ∀ x ∈ C.bondCells hi b, ℓ.toDomainSeq.MoveChartAt (J₁).outer W₂ x)
    (hAd : ∀ z ∈ D₁, ∀ X, ‖Ad (k₂ z) X‖ ≤ 2 * ‖X‖) :
    IsFrame G (C.spacing 0 : ℂ) D₁ B.config
      (h𝒳.thirdConfig 𝔫.toBoundaryParams hL Wp D₁ D₂ D₃ Z A)
      (expMul (C.spacing 0 : ℂ) (M.eval τ s J₁).field B.config)
      (h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge J₁ k₂) := by
  have hd := h𝒳.disjoint_chainNbhd_enlargeSites hY h₀
  have hsub := (C.pi n ℓ.ord_le).subset_enlargeSites 1 D₁
  have hD : (𝔖₁).Y = D₁ := sdiff_eq_self_of_disjoint (hd.symm.mono_left hsub)
  have hW : EqOnBondsIn D₁ c₂ ((W₂).gauge k₂) := by
    rw [← hconfig]
    exact h₂.eq_gauge.mono fun _ hx ↦ mem_sdiff.2
      ⟨h₁₂ (hsub hx), disjoint_right.1 hd (hsub hx)⟩
  have hJ := h₂.isLinkArgument_third hY h₀ h₁₂ h₂₃ hδ hCfl hCl he hB hH hsmall hsm
  have hblock : ℓ.toDomainSeq.IsBlockUnion D₁ :=
    DomainSeq.isBlockUnion_of_isUnion ℓ.ord_le
      ((isUnion_unionSites Y₁).of_dvd (Scales.grid_side_dvd _ _ (by omega)))
      fun x _ ↦ sc_toDomainSeq_le x
  have had : AdF1 k₂ (J₁).outer = A.form₁ := funext₂ fun μ x ↦ RetainedUnit.Ad_Ad_inv' _ _
  have hcov : ∀ i hi, ∀ b ∈ (𝔖₁).boundaryBonds n D₁ i hi, b ∈ C.bondsWithin i hi D₁ →
      EqOnBondsIn (C.bondCells hi b) (ℓ.toDomainSeq.gaugedMove A.form₁ c₂)
        ((ℓ.toDomainSeq.gaugedMove (J₁).outer W₂).gauge k₂) := by
    intro i hi b hb hbY
    have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (outerSetting_Ω_succ _)
      (mem_sdiff.1 (mem_inter.1 hb).1).1
    have hU : (C.cells i hi).IsUnion D₁ :=
      (isUnion_unionSites Y₁).of_dvd (Scales.grid_side_dvd _ _ (by omega))
    obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hbY
    have hcell := C.bondCells_subset hi hU hx hy
    have hd' := DomainSeq.gaugedMove_gauge (k := k₂) (hchart i hi b hb hbY)
      (fun x hx z hz ↦ hAd z (hblock x (hcell hx) hz))
    rw [had] at hd'
    intro d hd
    exact (DomainSeq.gaugedMove_congr hblock hW (fun _ _ ↦ rfl)
      (bondsIn_mono hcell hd)).trans (hd' d hd)
  have havg := h₂.averages_eq_of_componentsIn_eq_empty hY h₀ h₁₂ hmT hWp₂ hcol ha hz hp
  have hf := hm.isFrame (V := V₁) hτ hη hs hJ hc hk fun i hi b hb hbY ↦
    thirdLinkData_eq_transform hY h₀ hW havg hcov i hi b hb (hD ▸ hbY)
  rw [hD, thirdSetting_D'_eq_labelSeqOn (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) hd] at hf
  rw [thirdConfig, inter_eq_left.2 fun x hx ↦ (mem_union.1 (hWp hx)).resolve_right
    (notMem_treatedRegion_of_componentsIn_eq_empty hY h₀ hx)]
  exact hf

end Label.AreSmallOld

end CoreLean.WilsonLoop
