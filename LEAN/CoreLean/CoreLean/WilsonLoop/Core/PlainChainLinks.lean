module

public import CoreLean.WilsonLoop.Core.FrameBaseGauge
public import CoreLean.WilsonLoop.Core.PlainChainFrame
public import CoreLean.WilsonLoop.Core.PlainChain
public import CoreLean.WilsonLoop.Core.ThirdLinkData

/-!
# Frames of the plain configurations

## Main statements

* `LinkArgument.IsPlain.linkData_eq` removes the distinction between inner and boundary
  values of the data of the frame.
* `IsLinkChain.isFrame_plainFirst`, `IsLinkChain.isFrame_plainSecond` and
  `IsLinkChain.isFrame_plainThird` give the three frames of the plain minimisers.
* `IsPlainChainOf.agreeOnInner` verifies the two inner data comparisons at the background.

## Implementation notes

The first input transformation is one. At the other determining points one uses the
transformation of the preceding frame, as in `PlainChainFrame`. The inner data of the
plain minimisers use the original configuration. We make their agreement with the preceding
averages explicit. For the third setting with a hole we also need restriction to that
setting. With no component in the domain, this restriction is automatic.

## References

Core `def:plain-chain`, `lem:chain-link`, `eq:link-data`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SmallFieldBlocks SequenceIndex

variable {N : ℕ} {S : Scales} [NeZero N]

variable {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {𝔖 : LocalisedSetting he R he' R'} [NeZero R] {J : LinkArgument N S}
  {n : ℕ} {Y : Finset (Site S.size)}

/-- The three vanishing sources of `def:plain-chain` leave the averages of the preceding
frame on both parts of `eq:link-data`. -/
theorem LinkArgument.IsPlain.linkData_eq (hp : J.IsPlain) :
    𝔖.linkData n Y J = S.complexAverages J.before := by
  rw [LocalisedSetting.linkData, hp.outer_eq, hp.inner_eq, hp.exponent_eq,
    DomainSeq.gaugedMove_zero, expMul_zero_left]
  simp only [smul_zero, expU_zero, one_mul, ComplexData.piecewise_self]

/-- Agreement of the two prescriptions on inner bonds in `def:plain-chain`. -/
def DomainSeq.AgreeOnInner (D : DomainSeq S e he R) (D' : DomainSeq S e' he' R')
    (T : Finset (Site S.size)) (U V : Config N S.size) : Prop :=
  ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi T →
    b ∈ D.layerBonds i hi → S.complexAverages U i b.1 b.2 = S.complexAverages V i b.1 b.2

variable [NeZero R'] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}
  {ϑcol ϑf ϑ Cl Cfl cg τ s η : ℝ} {Cβ : ℝ → ℝ}

namespace LocalisedSetting

variable {d Q : ℕ} {hd : d ≤ S.mT} [NeZero Q] {D : DomainSeq S d hd Q}
  {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {M : LinkMaps N S G}
  {F V : Config N S.size} {T : Finset (Site S.size)} {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- For the plain chain the transformation of the preceding frame acts on both parts of
the data, including the boundary bonds (`def:plain-chain`, `eq:link`). -/
theorem IsChainLink.isFrame_plain
    (hl : 𝔖.IsChainLink n Y hr hG ν ϑcol ϑf ϑ Cl U M.centre M.cutoff τ s J
      (M.move J) (M.exponent J) (M.factor J))
    (hf : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U M.centre M.refConst τ
      ⟨J.toFlowBase, M.move J, M.exponent J⟩ (M.eval τ s J).field (M.eval τ s J).gauge)
    (hp : J.IsPlain) (hc : 𝔖.IsLinkCentre hr hG ν ϑf U 1 Z)
    (hs : s + η ≤ ϑ)
    (hk : ∀ x ∈ 𝔖.Y, k (bc 𝔖.D'.toDomSeq x) ∈ G.complexified ∧
      ‖(k (bc 𝔖.D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η)
    (hV : EqOnBondsIn T V (J.before.gauge k))
    (hcell : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      S.bondCells hi b ⊆ T)
    (ha : D.AgreeOnInner 𝔖.D' 𝔖.Y F V) :
    IsFrame G (S.spacing 0 : ℂ) 𝔖.Y J.config
      (D.linkMinimiser 𝔖.D' hG 𝔖.Y Z (S.complexAverages F) 0 V)
      (expMul (S.spacing 0 : ℂ) (M.eval τ s J).field J.config)
      (𝔖.linkGauge M.move M.exponent M.factor M.gauge J k) := by
  rw [DomainSeq.linkMinimiser_eq_minimiserAt]
  have hdata := hl.link 1 k Z (D.linkData (S.complexAverages F) 0 V) η hc hk hs
  refine ⟨⟨_, fun b hb ↦ hf.form_mem b (bondsIn_mono 𝔖.Y_subset_X hb), .refl _ _⟩,
    fun x hx ↦ mul_mem (mul_mem (hk x hx).1 (hl.factor_mem x hx)) (inv_mem (hf.gauge_mem x hx)),
    ?_⟩
  suffices heq : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      D.linkData (S.complexAverages F) 0 V i b.1 b.2 =
        (𝔖.linkData n Y J).transform (fun y ↦ k y * 1) i b.1 b.2 by
    have H := (hdata heq).2 _ _ hf.eq_expMul
    simp only [Pi.one_apply, mul_one] at H
    exact H
  intro i hi b hb hbY
  have heq : D.linkData (S.complexAverages F) 0 V i b.1 b.2 =
      S.complexAverages V i b.1 b.2 := by
    by_cases h : b ∈ D.layerBonds i hi
    · rw [DomainSeq.linkData_of_mem hi h, ha i hi b hb hbY h]
    rw [DomainSeq.linkData_of_notMem hi h, DomainSeq.gaugedMove_zero,
      Scales.complexAverages_of_le _ hi]
  rw [heq, hp.linkData_eq, ComplexData.transform, dite_eq_left hi,
    Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi,
    Scales.complexAverage_congr (hV.mono (hcell i hi b hb hbY)), Scales.complexAverage_gauge,
    mul_one, mul_one]
  rfl

end LocalisedSetting

namespace Label.AreSmallOld

open CubeGrid

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
  {Z : ℓ.ChainCentre G} {Zp : PlainCentre G C.toScales} {Wp : Finset (Site C.size)}
  {M₁ M₂ M₃ : LinkMaps N C.toScales G} {J₁ J₂ J₃ : LinkArgument N C.toScales}
  {τ₃ τ₂ τ₁ s₃ s₂ s₁ η₃ η₂ : ℝ} {U : Config N C.size}

local notation "𝔟" => StageNumbers.toBoundaryParams 𝔫
local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₁" => thirdSetting h𝒳 𝔟 hL D₁
local notation "𝔖₂" => secondSetting h𝒳 𝔟 hL D₂
local notation "𝔖₃" => firstSetting h𝒳 𝔟 hL D₃
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "c₃" => plainFirst h𝒳 𝔟 hL Wp D₃ Zp U
local notation "c₂" => plainSecond h𝒳 𝔟 hL Wp D₂ D₃ Zp U
local notation "c₁" => plainThird h𝒳 𝔟 hL Wp D₁ D₂ D₃ Zp U
local notation "k₃" => LocalisedSetting.linkGauge 𝔖₃
  (LinkMaps.move M₃) (LinkMaps.exponent M₃) (LinkMaps.factor M₃) (LinkMaps.gauge M₃) J₃ 1
local notation "k₂" => LocalisedSetting.linkGauge 𝔖₂
  (LinkMaps.move M₂) (LinkMaps.exponent M₂) (LinkMaps.factor M₂) (LinkMaps.gauge M₂) J₂ k₃
local notation "k₁" => plainGauge h𝒳 hL 𝔫 Y₁ Y₂ Y₃ M₁ M₂ M₃ J₁ J₂ J₃
local notation "W₃" => expMul (C.spacing 0 : ℂ)
  (LinkObjects.field (LinkMaps.eval M₃ τ₃ s₃ J₃)) (FlowBase.config (LinkArgument.toFlowBase J₃))
local notation "W₂" => expMul (C.spacing 0 : ℂ)
  (LinkObjects.field (LinkMaps.eval M₂ τ₂ s₂ J₂)) (FlowBase.config (LinkArgument.toFlowBase J₂))
local notation "W₁" => expMul (C.spacing 0 : ℂ)
  (LinkObjects.field (LinkMaps.eval M₁ τ₁ s₁ J₁)) (FlowBase.config (LinkArgument.toFlowBase J₁))

variable (H : h𝒳.IsLinkChain hL 𝔫 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
  Y₁ Y₂ Y₃ Z (M₁.eval τ₁ s₁ J₁) (M₂.eval τ₂ s₂ J₂) (M₃.eval τ₃ s₃ J₃))

include H in
/-- The first plain frame uses `h = 1` and `𝐔` on both parts of the data
(Core `def:plain-chain`). -/
theorem IsLinkChain.isFrame_plainFirst (hp : J₃.IsPlain) (hs : s₃ ≤ ϑ)
    (hc : (𝔖₃).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₃ 1 (h𝒳.plainLink₃ 𝔟 hL Zp))
    (hWp : D₃ ⊆ Wp ∪ ℓ.treatedRegion 𝒳) (hU : U = J₃.before) :
    IsFrame G (C.spacing 0 : ℂ) D₃ J₃.config c₃ W₃ k₃ := by
  rw [plainFirst, inter_eq_left.2 hWp]
  refine LocalisedSetting.IsChainLink.isFrame_plain (M := M₃) (T := univ) (η := 0)
    H.link₃ H.flow₃ hp hc (by simpa using hs) ?_ ?_ (fun _ _ _ _ _ ↦ subset_univ _) ?_
  · intro x _
    simp
  · rw [Config.gauge_one, hU]
    exact .refl _ _
  · exact fun _ _ _ _ _ _ ↦ rfl

include H in
/-- The second plain configuration has the frame with input transformation `kᵖ₃` on
the determining points (Core `def:plain-chain`). -/
theorem IsLinkChain.isFrame_plainSecond (hp : J₂.IsPlain)
    (hc : (𝔖₂).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₂ 1 (h𝒳.plainLink₂ 𝔟 hL Zp))
    (hWp : (𝔖₂).Y ⊆ Wp) (hconfig : J₂.config = J₃.config)
    (h₃ : IsFrame G (C.spacing 0 : ℂ) D₃ J₃.config c₃ W₃ k₃)
    (hs : s₂ + η₃ ≤ ϑ)
    (hk : ∀ x ∈ (𝔖₂).Y, ‖((k₃) (bc (𝔖₂).D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η₃)
    (ha : outerSeq[h𝒳, hL, 𝔟].AgreeOnInner (𝔖₂).D' (𝔖₂).Y U c₃) :
    IsFrame G (C.spacing 0 : ℂ) (𝔖₂).Y J₂.config c₂ W₂ k₂ := by
  have hsupp := inter_chainOuterRegion_inter_eq (ℓ := ℓ) (P := P) (T := D₂) hWp
  rw [plainSecond, hsupp]
  have hV : EqOnBondsIn D₃ c₃ (J₂.before.gauge k₃) := by
    have hfield : (M₃.eval τ₃ s₃ J₃).field = J₂.fluctuation := H.field₃_eq
    rw [LinkArgument.before, hconfig, ← hfield]
    exact h₃.eq_gauge
  refine LocalisedSetting.IsChainLink.isFrame_plain (M := M₂)
    H.link₂ H.flow₂ hp hc hs (fun x hx ↦ ⟨h₃.mem_complexified _ ?_, hk x hx⟩) hV ?_ ha
  · have hΩ : (𝔖₂).D'.Ω 1 ⊆ D₂ := by
      change (h𝒳.outerSeqOn 𝔟 hL D₂).Ω 1 ⊆ D₂
      rw [outerSeqOn, DomainSeq.localisedSeq_Ω_of_le H.one_le]
      exact inter_subset_right.trans (minimalDomain_subset (by decide))
    exact H.subset₂₃ ((𝔖₂).D'.bc_mem_of_Ω_one_subset hΩ (mem_sdiff.1 hx).1)
  · intro i hi b hb hbY
    have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (outerSetting_Ω_succ _) hb
    have hU : (C.cells i hi).IsUnion D₂ :=
      (isUnion_unionSites Y₂).of_dvd (Scales.grid_side_dvd _ _ (by omega))
    obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hbY
    exact (C.bondCells_subset hi hU (mem_sdiff.1 hx).1 (mem_sdiff.1 hy).1).trans H.subset₂₃

include H in
/-- On the complement of the hole, restrict the third minimiser to the localised sequence
of the third setting. This is the frame with the transformation `plainGauge`
(Core `def:plain-chain`). -/
theorem IsLinkChain.isFrame_plainThird {Z₁ : MinimiserCentre G C.toScales} (hp : J₁.IsPlain)
    (hc : (𝔖₁).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₁ 1 Z₁)
    (hconfig : J₁.config = J₂.config)
    (h₂ : IsFrame G (C.spacing 0 : ℂ) (𝔖₂).Y J₂.config c₂ W₂ k₂)
    (hs : s₁ + η₂ ≤ ϑ)
    (hk : ∀ x ∈ (𝔖₁).Y, ‖((k₂) (bc (𝔖₁).D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η₂)
    (hcol : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (ha : ℓ.toDomainSeq.AgreeOnInner (𝔖₁).D' (𝔖₁).Y U c₂)
    (hres : EqOnBondsIn (𝔖₁).Y c₁
      (ℓ.toDomainSeq.linkMinimiser (𝔖₁).D' 𝔫.cubeTest.hG (𝔖₁).Y Z₁
        (C.complexAverages U) 0 c₂)) :
    IsFrame G (C.spacing 0 : ℂ) (𝔖₁).Y J₁.config c₁ W₁ k₁ := by
  have hV : EqOnBondsIn (𝔖₂).Y c₂ (J₁.before.gauge k₂) := by
    have hfield : (M₂.eval τ₂ s₂ J₂).field = J₁.fluctuation := H.field₂_eq
    rw [LinkArgument.before, hconfig, ← hfield]
    exact h₂.eq_gauge
  have hsub : (𝔖₁).Y ⊆ (𝔖₂).Y := sdiff_subset_sdiff H.subset₁₂ subset_rfl
  have hcol' : (𝔖₁).D'.HasCollar (𝔖₂).Y :=
    hcol.of_Ω_one_subset (thirdSetting_Ω_subset_secondSetting H.subset₁₂ 1)
  have hcells := hcol'.containsLayerBlocks
    (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _))
  have hf := LocalisedSetting.IsChainLink.isFrame_plain (M := M₁) H.link₁ H.flow₁ hp hc hs
    (fun x hx ↦ ⟨h₂.mem_complexified _ ((𝔖₁).D'.bc_mem_of_Ω_one_subset
      hcol'.Ω_one_subset (hsub hx)), hk x hx⟩) hV
    (fun i hi b hb hbY ↦ hcells i hi b hb (hsub (Scales.mem_bondsWithin.1 hbY).1)
      (hsub (Scales.mem_bondsWithin.1 hbY).2)) ha
  exact ⟨hf.exists_form, hf.mem_complexified, hres.trans hf.eq_gauge⟩

include H in
/-- If the third domain contains no component, the plain minimiser needs no restriction.
The frame is on all of `Y₁` (Core `def:plain-chain`). -/
theorem IsLinkChain.isFrame_plainThird_of_componentsIn_eq_empty
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h₀ : ℓ.componentsIn 𝒳 D₁ = ∅)
    (hWp : D₁ ⊆ Wp ∪ ℓ.treatedRegion 𝒳) (hp : J₁.IsPlain)
    (hc : (𝔖₁).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₁ 1 (ℓ.plainLink₁ 𝔟 Zp))
    (hconfig : J₁.config = J₂.config)
    (h₂ : IsFrame G (C.spacing 0 : ℂ) (𝔖₂).Y J₂.config c₂ W₂ k₂)
    (hs : s₁ + η₂ ≤ ϑ)
    (hk : ∀ x ∈ (𝔖₁).Y, ‖((k₂) (bc (𝔖₁).D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η₂)
    (hcol : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (ha : ℓ.toDomainSeq.AgreeOnInner (𝔖₁).D' (𝔖₁).Y U c₂) :
    IsFrame G (C.spacing 0 : ℂ) D₁ J₁.config c₁ W₁ k₁ := by
  have hd := h𝒳.disjoint_chainNbhd_enlargeSites hY h₀
  have hy : (𝔖₁).Y = D₁ :=
    sdiff_eq_self_of_disjoint (hd.symm.mono_left ((C.pi n ℓ.ord_le).subset_enlargeSites 1 D₁))
  have hres : EqOnBondsIn (𝔖₁).Y c₁
      (ℓ.toDomainSeq.linkMinimiser (𝔖₁).D' 𝔫.cubeTest.hG (𝔖₁).Y (ℓ.plainLink₁ 𝔟 Zp)
        (C.complexAverages U) 0 c₂) := by
    rw [plainThird, inter_eq_left.2 fun x hx ↦ (mem_union.1 (hWp hx)).resolve_right
      (notMem_treatedRegion_of_componentsIn_eq_empty hY h₀ hx), hy,
      thirdSetting_D'_eq_labelSeqOn (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) hd]
  have hf := H.isFrame_plainThird hp hc hconfig h₂ hs hk hcol ha hres
  rw [hy] at hf
  exact hf

/-- At the new background both inner-bond conditions follow from the first two
restrictions in the remark after `def:plain-chain`. -/
theorem IsPlainChainOf.agreeOnInner {F : GField G C.size}
    (h : h𝒳.IsPlainChainOf 𝔟 hL Wp D₁ D₂ D₃ Zp U F)
    (hU : EqOnBondsIn D₃ U F.toConfig)
    (hWp₃ : D₃ ⊆ Wp ∪ ℓ.treatedRegion 𝒳) (hWp₂ : (𝔖₂).Y ⊆ Wp)
    (h₁₂ : D₁ ⊆ D₂) (h₂₃ : D₂ ⊆ D₃) (hcol : (𝔖₂).D'.HasCollar (𝔖₂).Y) :
    outerSeq[h𝒳, hL, 𝔟].AgreeOnInner (𝔖₂).D' (𝔖₂).Y U c₃ ∧
      ℓ.toDomainSeq.AgreeOnInner (𝔖₁).D' (𝔖₁).Y U c₂ := by
  have h₃ := h.first_eq
  have h₂ := h.second_eq
  rw [inter_eq_left.2 hWp₃] at h₃
  rw [inter_chainOuterRegion_inter_eq (ℓ := ℓ) (P := P) (T := D₂) hWp₂] at h₂
  have hsub : (𝔖₁).Y ⊆ (𝔖₂).Y := sdiff_subset_sdiff h₁₂ subset_rfl
  have hsub' : (𝔖₂).Y ⊆ D₃ := sdiff_subset.trans h₂₃
  have hcol' : (𝔖₁).D'.HasCollar (𝔖₂).Y :=
    hcol.of_Ω_one_subset (thirdSetting_Ω_subset_secondSetting h₁₂ 1)
  have hRM : 2 * C.L ≤ 27 * C.L ^ (𝔟).eMc :=
    Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  constructor
  · intro i hi b hb hbY _
    obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hbY
    rw [Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi]
    exact Scales.complexAverage_congr ((hU.trans h₃.symm).mono
      ((hcol.containsLayerBlocks hRM i hi b hb hx hy).trans hsub'))
  · intro i hi b hb hbY _
    obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hbY
    rw [Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi]
    exact Scales.complexAverage_congr (((hU.mono hsub').trans h₂.symm).mono
      (hcol'.containsLayerBlocks hRM i hi b hb (hsub hx) (hsub hy)))

end Label.AreSmallOld

end CoreLean.WilsonLoop
