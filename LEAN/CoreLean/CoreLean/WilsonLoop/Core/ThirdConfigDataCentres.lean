module

public import CoreLean.WilsonLoop.Core.ThirdConfigDataBoundary
public import CoreLean.WilsonLoop.Core.ChainFirstNearBoxes
public import CoreLean.WilsonLoop.Core.FrameBaseGauge

/-!
# The transformation at the centres of the third refinement

## Main statements

* `IsSecondOutput.flow_at_old_centre` evaluates the second gauge and bounds its flow
  factor on every old block needed in the third link.
* `IsSecondOutput.third_error` gives (iii) at all centres of the refinement.

## Implementation notes

In a reduced region the reference gauge at a label centre is the box gauge there,
while the second gauge is read at the old centre. We use axiality on the enclosing
new block to bound the difference, including on the stage supports.

## References

Core `prop:third-configuration` (iii), `eq:flow`, `eq:second-frame-factor`,
`lem:stage-frame` (ii), `eq:box-first-gauge`.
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
  {Cfl Cl cg e C₂₈ ϑcol ϑf ϑ t τ₀ ς β : ℝ} {Cβ : ℝ → ℝ}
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
local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 (ChainArguments.form₃ A) J₂
local notation "V₂" => GField.toConfig (SupportField.extend 1 U₂)

open AverageHolo SequenceIndex RetainedGauge

variable {x : Site C.size}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "old" => chainOldSeq h𝒳 hL
local notation "centre" y:arg => bc (DomainSeq.toDomSeq old) y
local notation "near₉" => siteNbhd hole (9 * C.L ^ mc * C.L ^ hₛ)
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "src" x:arg => LocalisedSetting.weightedUnitNorm 𝔖₂ (FlowNumbers.rate ν)
  V₂ 𝒜 x + LocalisedSetting.dataNorm 𝔖₂ (FlowNumbers.rate ν) E x
local notation "ref₂" => secondReference h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃ h₀ v
local notation "ref₁" => thirdReference h𝒳 hL ref₂ v
local notation "red" => Label.chainReducedRegion ℓ (ROperationParams.toOperationParams P) 𝒳

omit [NeZero N] [CompactSpace G.carrier] in
private theorem old_scale_le (x : Site C.size) : (old).toDomSeq.sc x ≤ n :=
  DomainSeq.sc_le_of_notMem (by rw [chainOldSeq_Ω, chainOldΩ_of_gt n.lt_succ_self]
                                exact notMem_empty _)

omit [NeZero N] [CompactSpace G.carrier] in
/-- A centre of the refinement on a stage support is a centre of the given
label (`lem:third-sequence`, `lem:stage-frame` (ii)). -/
theorem third_stage_centre {X : Finset (C.pi n ℓ.ord_le).Idx} (hXY : X ⊆ Y₁)
    (hb : x ∈ detB (𝔖₁).D'.toDomSeq) (hf : x ∉ near₉)
    (hs : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n)) :
    x ∈ detB ℓ.toDomainSeq.toDomSeq := by
  obtain ⟨y, hy, hd⟩ := mem_siteNbhd.1 hs
  have hdist (z) (hz : z ∉ D₁) : 4 * C.L ^ mc * C.L ^ n < dinf z x := by
    have ht := ℓ.distGE_componentInterior X 2 y hy z
      (mem_compl.2 fun h ↦ hz (unionSites_mono hXY h))
    have hm := 𝔫.toBoundaryParams.twelve_mul_le_pi_side hL ℓ.ord_le
    rw [CubeSystem.pi_side, mul_assoc] at hm
    have hr := Nat.mul_le_mul_right (C.L ^ n) (Nat.le_mul_of_pos_right C.M
      ((show 0 < C.R n from pow_pos C.L_pos _)))
    have := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos mc)
    have := pow_pos C.L_pos n
    have h := dinf_triangle z x y
    rw [dinf_comm y z] at ht
    rw [mul_assoc]
    omega
  have hw (w) (h : w ∈ hole) : 4 * C.L ^ mc * C.L ^ hₛ < dinf w x := by
    rw [dinf_comm]
    exact lt_of_not_ge fun e ↦ hf (mem_siteNbhd.2 ⟨w, h, e.trans (by gcongr; norm_num)⟩)
  rw [mem_detB_iff_bc_eq] at hb ⊢
  exact (DomainSeq.bc_eq_of_mem_Ω_iff («D₁» := (𝔖₁).D') («D₂» := ℓ.toDomainSeq)
    (mem_outerSetting_Ω_iff hdist hw)).symm.trans hb

namespace IsSecondOutput

/-- The second link has no boundary factor at a centre in the third domain.
The supremum in `eq:flow` need only be taken over its block in that domain. -/
theorem flow_at_old_centre (H : output₂)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂) (hc : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    (hx : x ∈ (𝔖₁).Y)
    (hbc : bc (𝔖₂).D'.toDomSeq x = centre x)
    (hsc : (𝔖₂).D'.toDomSeq.sc x = (old).toDomSeq.sc x)
    {m : ℝ} (hm : ∀ z ∈ (𝔖₁).Y, bc (𝔖₂).D'.toDomSeq z = centre x → src z ≤ m) :
    k₂ (centre x) = h (centre x) * (g₂ (centre x))⁻¹ ∧
      g₂ (centre x) ∈ G.complexified ∧ ‖(g₂ (centre x) : Mat) - 1‖ ≤ cg * m := by
  have hD : centre x ∈ D₁ :=
    (DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le (isUnion_cells_unionSites ℓ Y₁)
      (old_scale_le x)).2 (mem_sdiff.1 hx).1
  have hx₂ : x ∈ (𝔖₂).Y := mem_sdiff.2 ⟨h₁₂ ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _
    (mem_sdiff.1 hx).1), (mem_sdiff.1 hx).2⟩
  have hy : centre x ∈ (𝔖₂).Y := hbc ▸
    (𝔖₂).D'.bc_mem_of_Ω_one_subset hc.Ω_one_subset hx₂
  have he : bc (𝔖₂).D'.toDomSeq (centre x) = centre x := by rw [← hbc, bc_bc]
  have hs : (𝔖₂).D'.toDomSeq.sc (centre x) = (old).toDomSeq.sc (centre x) := by
    rw [sc_bc, ← hbc, sc_bc, hsc]
  have hf (z) (hz : z ∉ D₂) : (6 * C.L ^ mc + 1) * C.L ^ n < dinf (centre x) z := by
    apply 𝔫.toBoundaryParams.six_mul_add_one_mul_lt_of_pi_side_le hL (hn := ℓ.ord_le)
    by_contra! hlt
    exact hz (h₁₂ ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _
      (mem_siteNbhd.2 ⟨_, hD, by rw [mul_one, dinf_comm]; exact hlt.le⟩)))
  have hυ := H.chainLink.factor_eq_one _ hy fun i hi b hb ↦ by
    rw [he]
    exact LocalisedSetting.centre_ne_of_mem_boundaryBonds (outerSetting_Ω_succ _) hf hb
  rw [he] at hυ
  refine ⟨by rw [hk, he, hυ, mul_one], H.collarFlow.gauge_mem _ hy,
    H.collarFlow.norm_gauge_sub_one_le_of_bc_eq H.linkArgument.isFlowBase hy he hs ?_⟩
  intro z hz hz'
  have hzn : (𝔖₂).D'.toDomSeq.sc z ≤ n :=
    DomainSeq.sc_le_of_notMem (by rw [show (𝔖₂).D'.Ω (n + 1) = ∅ from outerSetting_Ω_succ _]
                                  exact notMem_empty _)
  exact hm z (mem_sdiff.2 ⟨(DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le
    (isUnion_cells_unionSites ℓ Y₁) hzn).1 (hz'.symm ▸ hD), (mem_sdiff.1 hz).2⟩) hz'

/-- The sum of the two second flow sources is bounded by the right hand side
of `eq:second-configuration` on the whole second domain. -/
theorem sources_le_secondBound (H : output₂) (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hC : 1 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hx : x ∈ (𝔖₂).Y) : src x ≤ 𝔪₂ x := by
  have ha := H.chainLink.weightedUnitNorm_le x hx
  have hb := H.chainLink.dataNorm_le x hx
  have hy := H.firstConfig.weightedUnitNorm_le h₂₃ hδ (by linarith) hCl he x
  change (𝔖₂).weightedUnitNorm _ _ (J₂).fluctuation x ≤ _ at hy
  have hn := add_nonneg (LocalisedSetting.weightedUnitNorm_nonneg.trans ha)
    (LocalisedSetting.dataNorm_nonneg.trans hb)
  unfold secondBound
  rw [mul_comm 2, mul_assoc]
  refine le_trans ?_ (le_mul_of_one_le_left ?_ hC)
  · linarith
  · linarith

end IsSecondOutput

variable {tΛ : ℝ}

local notation "variation" => DomainSeq.exists_norm_gauge_mul_inv_sub_one_le G (Scales.L
  (CubeSystem.toScales C))

/-- Control the change of the box gauge between a site and its old centre
by the axial gauge on the enclosing new block (`eq:box-first-gauge`).
This also applies when the two centres differ on a stage support. -/
theorem box_gauge_old_centre (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hsub : Y₁ ⊆ Y₂) (hsub' : Y₂ ⊆ Y₃)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ β tΛ Z.base.toConfig h₀ v A₀)
    (hc : (𝔖₃).D'.HasCollar D₃)
    (hU : IsReferenceField 𝔖₃ 𝔫.cubeTest.hG t U₃)
    (ht : t ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hax : ∀ y ∈ (𝔖₃).X, ∀ m < (𝔖₃).D.toDomSeq.sc y,
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG).chainStep 𝔫.cubeTest.hr
        ((U₃).extend 1) m y = 1)
    (htΛ : 0 ≤ tΛ) (hρ : tΛ ≤ (variation).choose)
    (hx : x ∈ D₁) (hr : x ∈ red) :
    ‖((v (centre x) * (v x)⁻¹ : GLN) : Mat) - 1‖ ≤ (variation).choose_spec.choose * tΛ := by
  obtain ⟨X, hX, hxX⟩ := mem_chainReducedRegion.1 hr
  have hxΛ := (h𝒳 X hX).reducedRegion_self_subset_treatedBox hxX
  have hXY := hY.subset_of_mem_unionSites hX ((h𝒳 X hX).treatedBox_subset_unionSites hxΛ)
    (unionSites_mono hsub hx)
  have hv := hF.isBoxFrame X hX hXY
  have hΛ := (h𝒳 X hX).treatedBox_subset_unionSites.trans (unionSites_mono (hXY.trans hsub'))
  have hΛX : ℓ.treatedBox P.toOperationParams X ⊆ (𝔖₃).X := hΛ.trans (𝔖₃).Y_subset_X
  have ht₀ := (hU.unitGauge x (hΛ hxΛ)).nonneg
  set p := determiningBlockOfFine (𝔖₃).D'.toSeqDom (x.cast (𝔖₃).D'.size_eq_N0)
  obtain ⟨hs, hxp⟩ := (𝔖₃).D'.sc_eq_and_mem_sites_of_ef_mem_Δy p
    (mem_determiningBlockOfFine (𝔖₃).D'.toSeqDom (x.cast (𝔖₃).D'.size_eq_N0))
  have hpn : n = p.val.1 :=
    (sc_firstSetting_D'_of_mem_treatedBox hX (hXY.trans hsub') hxΛ).symm.trans hs
  have hcell : (C.cells p.val.1 p.2.1).sites ((𝔖₃).D'.bptSite p) ⊆
      ℓ.treatedBox P.toOperationParams X := by
    rw [← mem_sites.1 hxp]
    exact ((h𝒳 X hX).isUnion_treatedBox.of_dvd (Scales.grid_side_dvd _ _ (by omega))) x hxΛ
  have hb : centre x ∈ (C.cells p.val.1 p.2.1).sites ((𝔖₃).D'.bptSite p) := by
    exact mem_sites.2 ((DomainSeq.cubeOf_bc_toDomSeq p.2.1
      ((old_scale_le (h𝒳 := h𝒳) (hL := hL) x).trans_eq hpn)).trans (mem_sites.1 hxp))
  have hΩ := hc.Ω_one_subset
  refine (variation).choose_spec.choose_spec.2.2 rfl (𝔖₃).D' p
    (F := ((U₃).extend 1).toConfig) (A := A₀) htΛ hρ (fun g hg ↦ ?_)
    (fun z _ ↦ hF.gauge_mem z) (fun b h ↦ ?_) (fun b h ↦ ?_) _ hb x hxp
  · exact DomainSeq.axialOnBlock_gauge_const (hr := 𝔫.cubeTest.hr) (hG := 𝔫.cubeTest.hG) ht₀ ht
      (fun i hi hik ↦ hU.hasSmallPlaquettes ht₀ hΩ hi hik)
      ((𝔖₃).isAxialGauge_of_chainStep hΩ hax) hg p
  · have hb' := bondsIn_mono hcell h
    exact ⟨G.lie_subset_lieC (hv.form_mem b hb'), hpn ▸ hv.norm_le b hb'⟩
  · have hb' := bondsIn_mono hcell h
    rw [moveC_one_smul_apply]
    exact (congrArg (fun V : GLN ↦ v b.2 * V * (v (b.2 + unit _ b.1))⁻¹)
      (SupportField.eqOnBondsIn_toConfig_extend_restrict _ Z.base 1 b
        (bondsIn_mono hΛX hb'))).trans (hv.gauge_eq b hb')

namespace IsSecondOutput

/-- At an old centre use `eq:second-frame-factor` off the reduced regions,
and the change of box gauge inside. These are the two factors in (iii). -/
theorem frame_at_old_centre (H : output₂)
    (hsub : Y₁ ⊆ Y₂) (hh : h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃)
    (hv : ∀ y, v y ∈ G.carrier) (hGc : G.carrier ≤ G.complexified)
    (hx : x ∈ D₁) {p : ℝ} (hp : C₂₈ * ς ≤ p)
    (hvx : x ∈ red → ‖((v (centre x) * (v x)⁻¹ : GLN) : Mat) - 1‖ ≤ p) :
    ∃ w ∈ G.complexified, ‖(w : Mat) - 1‖ ≤ p ∧ h (centre x) = w * (ref₁) x := by
  by_cases hr : x ∈ red
  · have hr' : centre x ∈ red := by
      obtain ⟨X, hX, hxX⟩ := mem_chainReducedRegion.1 hr
      have hu := ((h𝒳 X hX).isUnion_reducedRegion (h𝒳 X hX).oldOrder_lt le_rfl).of_dvd
        (C.cells_side_dvd_pi ℓ.ord_le)
      exact mem_chainReducedRegion.2 ⟨X, hX,
        (DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le hu (old_scale_le x)).2 hxX⟩
    refine ⟨_, hGc (mul_mem (hv _) (inv_mem (hv _))), hvx hr, ?_⟩
    rw [thirdReference, ite_eq_left hr, hh, secondPairTransform, secondTransform_of_mem hr',
      inv_mul_cancel_right]
  have hy := (DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le (isUnion_cells_unionSites ℓ Y₁)
    (old_scale_le (h𝒳 := h𝒳) (hL := hL) x)).2 hx
  obtain ⟨w, hw, hn, he⟩ := H.source.transform _ (unionSites_mono hsub hy)
  exact ⟨w, hw, hn.trans hp, by rw [thirdReference, ite_eq_right hr]; exact he⟩

end IsSecondOutput

variable {K qE ϑ₅ Hmax m₂ r' KE ϑbox δn δmax : ℝ} {δ' : ℕ → ℝ}
  {ω : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {DX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {dj : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}
  {eX kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {a₂ : Form1 N C.size}

local notation "F₁" => ThirdPairData.surfaceFields D H₁ H₂ a₂ θ v
local notation "h₁" => thirdTransform h𝒳 hL mc (ThirdSurfaceFields.gauge F₁) v χ kX k₂
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))

/-- Part (iii) of `prop:third-configuration` on any selection of
points in the region of `lem:stage-frame` (ii). -/
theorem IsSecondOutput.third_error_of_region (H : output₂)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hsub : Y₁ ⊆ Y₂) (hsub' : Y₂ ⊆ Y₃)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y) (hc₂ : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (hc₃ : (𝔖₃).D'.HasCollar D₃)
    (hU : IsReferenceField 𝔖₃ 𝔫.cubeTest.hG t U₃)
    (ht : t ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hax : ∀ y ∈ (𝔖₃).X, ∀ m < (𝔖₃).D.toDomSeq.sc y,
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG).chainStep 𝔫.cubeTest.hr
        ((U₃).extend 1) m y = 1)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀)
    (hh : h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    (hGc : G.carrier ≤ G.complexified)
    (hδ : 0 ≤ ν.rate) (hC : 1 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (htΛ : 0 ≤ tΛ) (hρ : tΛ ≤ (variation).choose) (htς : tΛ ≤ ς)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D)
    (hstage : ∀ X ∈ 𝒳, X ⊆ Y₁ → IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE ν.rate
      ϑbox δn δmax δ' ω DX dj Z.base.toConfig X)
    (hmem : ∀ X ∈ 𝒳, ∀ y ∈ detB ℓ.toDomainSeq.toDomSeq, χ X y ≠ 0 → eX X y ∈ G.complexified)
    (hsupp : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
      y ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) ∧
      ∀ z ∈ hole, chainWidth C n P.toOperationParams ≤ 2 * dinf y z)
    (hD : ∀ X ∈ 𝒳, ∀ y, 0 ≤ DX X y)
    (hqE : ∀ X ∈ 𝒳, X ⊆ Y₁ → KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE)
    (hK : 1 ≤ K) (h₂₈ : 4 * C₂₈ ≤ K) (hg : 4 * cg ≤ K)
    (hvar : 4 * (variation).choose_spec.choose ≤ K)
    (hKE : 0 ≤ KE) (heK : KE ≤ K) (heps : 7 * ε ≤ K * (ς + m₂ + r'))
    (hϑ : 0 ≤ ϑbox) (hς : ϑbox ≤ ς) (hn : 0 ≤ δn) (hmax : 0 ≤ δmax)
    (hm₂ : 0 ≤ m₂) (hr : 0 ≤ r') (hq₀ : 0 ≤ qE) (hH : 0 ≤ Hmax)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅) (hs : K * ϑ₅ ≤ 1 / 32)
    (hm : ∀ z ∈ (𝔖₁).Y, 𝔪₂ z ≤ m₂)
    (x : Site C.size) (hx : x ∈ (𝔖₁).Y) :
    (h₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq x) ∈ G.complexified ∧
      ‖((h₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq x) : Mat) - 1‖ ≤ 68 * K * (ς + m₂ + r') + qE := by
  have hK₀ : 0 ≤ K := by linarith
  have hς₀ := hϑ.trans hς
  have hx' := (𝔖₁).D'.bc_mem_of_Ω_one_subset hc.Ω_one_subset hx
  refine thirdError_centres (F := F₁) (a := a₂) (v := v) (θ := θ) (h₀₃ := ref₂)
    (k₂ := k₂) (kX := kX) (χ := χ) (aX := aX) (eX := eX) (δ' := δ') (ω := ω)
    (D := DX) (d := dj) (U := Z.base.toConfig) hY hI rfl hF.gauge_mem H.source.reference_mem
    hGc hK hK₀ hKE le_rfl heK heps hδ hϑ hς hn hmax hm₂ hr hq₀ hH hsmall hs hx'
    ((mem_detB_iff_bc_eq _ _).2 (bc_bc _ _)) ?_ ?_ (fun X hX ↦ hD X hX _)
    (fun X hX hn ↦ hqE X hX (hsupp X hX _ hn).1)
  · intro y hy _ hf
    have hyD : y ∈ D₁ := (mem_sdiff.1 hy).1
    have hΩ := mem_secondSetting_iff_old (h𝒳 := h𝒳) (hL := hL) h₁₂ hyD hf
    obtain ⟨hky, hgy, hn⟩ := H.flow_at_old_centre h₁₂ hc₂ hk hy
      (DomainSeq.bc_eq_of_mem_Ω_iff hΩ) (DomainSeq.sc_eq_of_mem_Ω_iff hΩ)
      (m := m₂) fun z hz _ ↦ (H.sources_le_secondBound h₂₃ hδ hC hCl he (mem_sdiff.2
        ⟨unionSites_mono hsub (mem_sdiff.1 hz).1, (mem_sdiff.1 hz).2⟩)).trans (hm z hz)
    have key {c d : ℝ} (hc : 4 * c ≤ K) (hd : 0 ≤ d) (hle : d ≤ ς + m₂ + r') :
        c * d ≤ K * (ς + m₂ + r') / 4 := by
      linarith only [mul_le_mul_of_nonneg_right hc hd, mul_le_mul_of_nonneg_left hle hK₀]
    obtain ⟨w, hw, hnw, hwy⟩ := H.frame_at_old_centre hsub hh hF.gauge_mem hGc hyD
      (key h₂₈ hς₀ (by linarith)) fun h ↦
        (box_gauge_old_centre hY₂ hsub hsub' hF hc₃ hU ht hax htΛ hρ hyD h).trans
          (key hvar htΛ (by linarith))
    exact ⟨w, g₂ (centre y), by rw [hky, hwy]; rfl, hw, hgy, hnw,
      hn.trans (key hg hm₂ (by linarith))⟩
  intro y _ hb hf X hX hχ
  obtain ⟨hXY, hnear, hfar⟩ := hsupp X hX y hχ
  have hdet := third_stage_centre hXY hb hf hnear
  exact ⟨hdet, hmem X hX y hdet hχ, hstage X hX hXY, hnear, hfar⟩

/-- The whole input `herr` to the third link (`prop:third-configuration` (iii)).
Here `r'` is the surface size, and `K` dominates the constants of the second
configuration, the axial estimate and the stage error. The two evaluation
identities are definitional for the output of `exists_isSecondConfig`. -/
theorem IsSecondOutput.third_error (H : output₂)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hsub : Y₁ ⊆ Y₂) (hsub' : Y₂ ⊆ Y₃)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y) (hc₂ : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (hc₃ : (𝔖₃).D'.HasCollar D₃)
    (hU : IsReferenceField 𝔖₃ 𝔫.cubeTest.hG t U₃)
    (ht : t ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hax : ∀ y ∈ (𝔖₃).X, ∀ m < (𝔖₃).D.toDomSeq.sc y,
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG).chainStep 𝔫.cubeTest.hr
        ((U₃).extend 1) m y = 1)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀)
    (hh : h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    (hGc : G.carrier ≤ G.complexified)
    (hδ : 0 ≤ ν.rate) (hC : 1 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (htΛ : 0 ≤ tΛ) (hρ : tΛ ≤ (variation).choose) (htς : tΛ ≤ ς)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D)
    (hstage : ∀ X ∈ 𝒳, X ⊆ Y₁ → IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE ν.rate
      ϑbox δn δmax δ' ω DX dj Z.base.toConfig X)
    (hmem : ∀ X ∈ 𝒳, ∀ y ∈ detB ℓ.toDomainSeq.toDomSeq, χ X y ≠ 0 → eX X y ∈ G.complexified)
    (hsupp : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (hD : ∀ X ∈ 𝒳, ∀ y, 0 ≤ DX X y)
    (hqE : ∀ X ∈ 𝒳, X ⊆ Y₁ → KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE)
    (hK : 1 ≤ K) (h₂₈ : 4 * C₂₈ ≤ K) (hg : 4 * cg ≤ K)
    (hvar : 4 * (variation).choose_spec.choose ≤ K)
    (hKE : 0 ≤ KE) (heK : KE ≤ K) (heps : 7 * ε ≤ K * (ς + m₂ + r'))
    (hϑ : 0 ≤ ϑbox) (hς : ϑbox ≤ ς) (hn : 0 ≤ δn) (hmax : 0 ≤ δmax)
    (hm₂ : 0 ≤ m₂) (hr : 0 ≤ r') (hq₀ : 0 ≤ qE) (hH : 0 ≤ Hmax)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅) (hs : K * ϑ₅ ≤ 1 / 32)
    (hm : ∀ z ∈ (𝔖₁).Y, 𝔪₂ z ≤ m₂)
    (x : Site C.size) (hx : x ∈ (𝔖₁).Y) :
    (h₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq x) ∈ G.complexified ∧
      ‖((h₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq x) : Mat) - 1‖ ≤ 68 * K * (ς + m₂ + r') + qE := by
  refine H.third_error_of_region hY hY₂ hsub hsub' h₁₂ h₂₃ hc hc₂ hc₃ hU ht hax hF hh hk hGc
    hδ hC hCl he htΛ hρ htς hI hstage hmem ?_ hD hqE hK h₂₈ hg hvar hKE heK heps hϑ hς hn hmax
    hm₂ hr hq₀ hH hsmall hs hm x hx
  intro X hX y hχ
  obtain ⟨hXY, z, hz, hd⟩ := hsupp X hX y hχ
  obtain ⟨hnear, hfar, -⟩ := stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hz hd (x := y) (by simp)
  exact ⟨hXY, hnear, hfar⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop
