module

public import CoreLean.WilsonLoop.Core.ThirdConfigDataBoundary

/-!
# The third configuration on a domain with no component

## Main statements

* `third_data_empty` gives the two zero sources and the identity reference.
* `third_centre_empty` needs a comparison of real averages only on the outer bonds.
* `IsSecondConfig.third_configuration_empty` gives the frame and the pointwise bound.

## References

Core `prop:third-configuration`, last sentence, `eq:third-configuration`,
`lem:chain-link`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SmallFieldBlocks SequenceIndex

variable {N : ℕ}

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

variable {Cfl Cl e : ℝ} {𝔄 y₂ : Form1 N C.size} {J₂ : LinkArgument N C.toScales}
  {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : ℓ.ChainArguments N}
  {Wp : Finset (Site C.size)}
variable [NeZero N] [CompactSpace G.carrier] {B : FlowBase N C.toScales}
  {τ s : ℝ}
variable {ϑcol ϑf ϑ cg : ℝ} {Cβ : ℝ → ℝ} {M : LinkMaps N C.toScales G}

variable {h v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {g : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {F : ThirdSurfaceFields N C} {d₂ : Form1 N C.size} {V : ComplexData N C.toScales}
  {W : Config N C.size}

local notation "ref₂" => secondReference h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃ g v
local notation "ref₁" => thirdReference h𝒳 hL ref₂ v
local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "old" => chainOldSeq h𝒳 hL

omit [NeZero N] [CompactSpace G.carrier] in
/-- With the empty family of stage cutoffs the inner form vanishes everywhere.
The exponent vanishes on every bond in the domain and the reference is one at
every site there. Neither assertion requires a condition on any stage field. -/
theorem third_data_empty (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h₀ : ℓ.componentsIn 𝒳 D₁ = ∅) :
    thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F K₂ d₂ 0 0 = 0 ∧
    (∀ i hi, ∀ b ∈ C.bondsWithin i hi D₁, h𝒳.thirdExponent hL 0 h V W i b.1 b.2 = 0) ∧
    ∀ x ∈ D₁, (ref₁) x = 1 := by
  have hn {x} (hx : x ∈ D₁) := notMem_treatedRegion_of_componentsIn_eq_empty hY h₀ hx
  have hr {x} (hx : x ∈ D₁) : x ∉ ℓ.chainReducedRegion P.toOperationParams 𝒳 :=
    fun hz ↦ hn hx (h𝒳.treatedBoxRegion_subset_treatedRegion
      (h𝒳.chainReducedRegion_subset_treatedBoxRegion hz))
  have hK : K₂ = ∅ := eq_empty_iff_forall_notMem.2 fun x hx ↦ hr (mem_inter.1 hx).1
    (h𝒳.chainNbhd_three_subset_chainReducedRegion
      (mem_inter.1 (mem_inter.1 (thirdBoxInner_subset_thirdBox
        (thirdSurface_subset_thirdBoxInner h𝒳 hY.subset_of_nonempty_inter hx))).1).2)
  refine ⟨?_, ?_, ?_⟩
  · funext μ x
    have he : (μ, x) ∉ bondsIn K₂ := fun h ↦ notMem_empty x (hK ▸ (mem_bondsIn.1 h).1)
    simp [thirdInner, he]
  · intro i hi b hb
    refine thirdExponent_eq_zero (hi := hi) ?_
    rintro ⟨_, _, ⟨_, X, hX, hB⟩ | ⟨X, _, z, _, hne⟩⟩
    · have ht := Scales.bondsMeeting_mono (show ℓ.treatedBoxShell P.toOperationParams X ⊆
        ℓ.treatedRegion 𝒳 from fun _ hz ↦ mem_treatedRegion.2
          ⟨X, hX, (h𝒳 X hX).treatedBox_subset_unionSites (mem_sdiff.1 hz).1⟩)
        (((h𝒳 X hX).mem_boxBonds hL).1 hB).2.1
      exact (Scales.mem_bondsMeeting.1 ht).elim (hn (Scales.mem_bondsWithin.1 hb).1)
        (hn (Scales.mem_bondsWithin.1 hb).2)
    exact hne rfl
  intro x hx
  have hU := isUnion_cells_unionSites ℓ Y₁
  have hy : bc (old).toDomSeq x ∈ D₁ :=
    (DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le hU (DomainSeq.sc_le_of_notMem
      (by rw [chainOldSeq_Ω, chainOldΩ_of_gt n.lt_succ_self]; exact notMem_empty _))).2 hx
  have hz : bc (𝔖₃).D'.toDomSeq (bc (old).toDomSeq x) ∈ D₁ :=
    (DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le hU (DomainSeq.sc_le_of_notMem
      (by rw [firstSetting_Ω_succ]; exact notMem_empty _))).2 hy
  rw [thirdReference, ite_eq_right (hr hx), secondReference, ite_eq_right (hr hy)]
  exact glueTransform_of_notMem fun X hX hxX ↦ hn hz (mem_treatedRegion.2 ⟨X, hX, hxX⟩)

local notation "Z₁" => Label.thirdLink (ROperationParams.toOperationParams P) 𝒳
  (StageNumbers.toBoundaryParams 𝔫) D₁ Z
local notation "hr₁" => CubeTestParams.hr
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hG₁" => CubeTestParams.hG
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "av" u:arg => Data.toComplex (Data.averages hr₁ u)

/-- With no component the real centre needs no change of frame. On inner
bonds the datum already equals the reference average. -/
theorem third_centre_empty (h₀ : ℓ.componentsIn 𝒳 D₁ = ∅)
    (hZ : (𝔖₁).D'.IsRegularCentre hr₁ hG₁ (𝔖₁).Y ν.a₀v ν.a₁v Z₁)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y) (hρ : ν.radius ≤ Z.radius)
    (hb : Z.bound = ν.bound) (hϑ : 0 ≤ ϑf)
    (ho : ∀ i hi, G.IsMoveOn (((𝔖₁).D'.layerBonds i hi \ ℓ.toDomainSeq.layerBonds i hi) ∩
      C.bondsWithin i hi (𝔖₁).Y) ((av Z.base) i) ϑf ((av Z.field₂) i)) :
    (𝔖₁).IsLinkCentre hr₁ hG₁ ν ϑf U₁ 1 Z₁ := by
  refine ⟨hZ, fun _ _ ↦ one_mem _, ⟨(Z₁).data, ?_, ?_⟩, hρ, hb⟩
  swap
  · intro i hi b _ _
    simp [ComplexData.transform, hi]
  intro i hi b h
  obtain ⟨hl, hy⟩ := mem_inter.1 h
  have hsub := (third_cells hc hl hy).trans
    (sdiff_subset.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _))
  have heq := Data.averages_apply_congr_of_restrict_eq (hr := hr₁)
    (SupportField.restrict_extend 1 U₁) hi hsub
  rw [Data.toComplex_apply, Data.toComplex_apply, heq, thirdLink, DomainSeq.realLinkData]
  dsimp only
  by_cases hm : b ∈ ℓ.toDomainSeq.layerBonds i hi
  · rw [Data.piecewise_apply_of_mem hi hm, ChainCentre.realLabelData,
      gluedLabelData_of_notMem (hi := hi) (by
        rw [h₀, chainNbhd, biUnion_empty, Scales.mem_bondsMeeting]
        simp)
        (by simp [h₀])]
    exact ⟨0, (G.lieCSubmodule hG₁).zero_mem, by simpa using hϑ, by simp⟩
  rw [Data.piecewise_apply_of_notMem hi hm]
  exact ho i hi b (mem_inter.2 ⟨mem_sdiff.2 ⟨hl, hm⟩, hy⟩)

local notation "J₁" => thirdLinkArgument B y₂ k₂ (ChainArguments.form₁ A)
local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 (ChainArguments.form₃ A) J₂
local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "bd" => LocalisedSetting.unitNormOn 𝔖₁
  (LocalisedSetting.boundarySites 𝔖₁ n D₁) (FlowNumbers.rate ν) V₁
  (AdF1 (fun x ↦ (k₂ x)⁻¹) (ChainArguments.form₁ A))
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config B)
local notation "out₁" => LinkMaps.eval M τ s J₁

/-- The last case of `prop:third-configuration`, with no stage hypotheses.
Use the zero inner field and exponent of `thirdLinkArgument` and the identity
reference. The weighted bound contains just the second and boundary terms. -/
theorem IsSecondConfig.third_configuration_empty
    (h₂ : h𝒳.IsSecondConfig hL 𝔫 ν Y₃ Y₂ Z Wp Cfl Cl e 𝔄 A J₂ y₂ k₂)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h₀ : ℓ.componentsIn 𝒳 D₁ = ∅)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂) (h₂₃ : D₂ ⊆ D₃)
    (hWp : D₁ ⊆ Wp ∪ ℓ.treatedRegion 𝒳) (hconfig : J₂.config = B.config)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hB : (𝔖₁).IsFlowBase hG₁ ν U₁ M.centre τ B)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, A.form₁ b.1 b.2 ∈ G.lieC)
    (hsmall : ∀ x ∈ (𝔖₁).Y, 𝔪₂ x + bd x ≤ s)
    (hsm : (𝔖₁).IsSmallLinkArgument n D₁ J₁)
    (hm : (𝔖₁).AreLinkMaps n D₁ hr₁ hG₁ ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₁ M)
    (hZ : (𝔖₁).D'.IsRegularCentre hr₁ hG₁ (𝔖₁).Y ν.a₀v ν.a₁v Z₁)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y) (hρ : ν.radius ≤ Z.radius)
    (hb : Z.bound = ν.bound) (hϑ : 0 ≤ ϑf)
    (ho : ∀ i hi, G.IsMoveOn (((𝔖₁).D'.layerBonds i hi \ ℓ.toDomainSeq.layerBonds i hi) ∩
      C.bondsWithin i hi (𝔖₁).Y) ((av Z.base) i) ϑf ((av Z.field₂) i))
    {η : ℝ} (hτ : τ ≤ ϑ) (hη : 0 ≤ η) (hs : s + η ≤ ϑ)
    (hk : ∀ x ∈ (𝔖₁).Y, k₂ (bc (𝔖₁).D'.toDomSeq x) ∈ G.complexified ∧
      ‖(k₂ (bc (𝔖₁).D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η)
    (hWp₂ : (𝔖₂).Y ⊆ Wp) (hcol : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (ha : 0 ≤ ν.a₀v) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc ν.a₀v (thirdAverageRadius hr₁ hG₁ C.L))
    (hchart : ∀ i hi, ∀ b ∈ (𝔖₁).boundaryBonds n D₁ i hi, b ∈ C.bondsWithin i hi D₁ →
      ∀ x ∈ C.bondCells hi b, ℓ.toDomainSeq.MoveChartAt (J₁).outer W₂ x)
    (hAd : ∀ z ∈ D₁, ∀ X, ‖Ad (k₂ z) X‖ ≤ 2 * ‖X‖) :
    IsFrame G (C.spacing 0 : ℂ) D₁ B.config
      (h𝒳.thirdConfig 𝔫.toBoundaryParams hL Wp D₁ D₂ D₃ Z A)
      (expMul (C.spacing 0 : ℂ) (out₁).field B.config)
      (h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge J₁ k₂) ∧
    ∀ x ∈ D₁, unitNorm V₁ (out₁).field ((𝔖₁).D.spacingAt x) x ≤
      2 * Cfl * (𝔪₂ x + Cl * bd x) := by
  have hZ' := third_centre_empty h₀ hZ hc hρ hb hϑ ho
  refine ⟨h₂.isFrame_thirdConfig_of_componentsIn_eq_empty hY h₀ h₁₂ h₂₃ hWp hconfig
    hδ hCfl hCl he hB hH hsmall hsm hm hZ' hτ hη hs hk C.two_le_mT hWp₂ hcol ha hz hp hchart
    hAd, ?_⟩
  have hJ := h₂.isLinkArgument_third hY h₀ h₁₂ h₂₃ hδ hCfl hCl he hB hH hsmall hsm
  obtain ⟨hl, hf⟩ := hm.eval hτ ((le_add_of_nonneg_right hη).trans hs) hJ
  have hd := h𝒳.disjoint_chainNbhd_enlargeSites hY h₀
  intro x hx
  have hy : x ∈ (𝔖₁).Y :=
    mem_sdiff.2 ⟨hx, disjoint_right.1 hd ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _ hx)⟩
  have hw := h₂.weightedUnitNorm_third_le h₁₂ h₂₃ hδ hCfl hCl he
    (fun z hz hn ↦ (disjoint_left.1 hd hn (mem_inter.1 hz).1).elim) hy
  apply (hl.unitNorm_le hCfl hf hy).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [thirdLinkArgument, ← LocalisedSetting.unitNormOn_plusSites,
    LocalisedSetting.unitNormOn_zero, LocalisedSetting.dataNorm_zero, add_zero]
  exact add_le_add hw le_rfl

end Label.AreSmallOld

end CoreLean.WilsonLoop
