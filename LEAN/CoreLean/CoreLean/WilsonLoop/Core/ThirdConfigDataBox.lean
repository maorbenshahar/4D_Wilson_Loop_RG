module

public import CoreLean.WilsonLoop.Core.ThirdConfigDataCentres
public import CoreLean.WilsonLoop.Core.ThirdExistsData
public import CoreLean.WilsonLoop.Core.WilsonLocalComplexData
public import CoreLean.WilsonLoop.Core.BoxPairReferenceMove
public import CoreLean.WilsonLoop.Core.ThirdInsideData
public import CoreLean.WilsonLoop.Core.GluedFieldStages

/-!
# Box bonds in the third link

## Main statements

* `IsThirdExponentBond.box_average` reads the last stage datum on the given label.
* `IsThirdExponentBond.second_trivial` recovers the identity on the cut sequence.
* `comparison_box_far` treats two far ends or a crossing, using the second flow.
* `comparison_box_near` treats two near ends using the surface fields.

## References

Core `prop:third-configuration` (ii), case (2), `eq:second-trivial`,
`prop:box-pair` (iv), `def:label-data`.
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
local notation "V₂" => GField.toConfig (SupportField.extend 1 U₂)

open AverageHolo SequenceIndex RetainedGauge

variable {x : Site C.size}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "old" => chainOldSeq h𝒳 hL
local notation "near₉" => siteNbhd hole (9 * C.L ^ mc * C.L ^ hₛ)
local notation "src" x:arg => LocalisedSetting.weightedUnitNorm 𝔖₂ (FlowNumbers.rate ν)
  V₂ 𝒜 x + LocalisedSetting.dataNorm 𝔖₂ (FlowNumbers.rate ν) E x
local notation "red" => Label.chainReducedRegion ℓ (ROperationParams.toOperationParams P) 𝒳

variable {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}

local notation "leftEnd" => CubeGrid.centre (C.cells i hi) (Prod.snd b)
local notation "rightEnd" => CubeGrid.centre (C.cells i hi)
  (Prod.snd b + unit _ (Prod.fst b))
local notation "lab" => Label.toDomainSeq ℓ
local notation "loc" => Label.labelSeqOn ℓ (StageNumbers.toBoundaryParams 𝔫) D₁
local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₁ D₂ D₃ Z A
local notation "c₂" => secondConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₂ D₃ Z A
local notation "Z₁" => Label.thirdLink (ROperationParams.toOperationParams P) 𝒳
  (StageNumbers.toBoundaryParams 𝔫) D₁ Z
local notation "V" => DomainSeq.linkData lab (ChainCentre.pairLabelData
  (ROperationParams.toOperationParams P) 𝒳 Z A D₁) (ChainArguments.form₁ A) c₂
local notation "supp" => D₁ ⊓ Wp

namespace IsThirdExponentBond

/-- On a common layer of the refinement and the given sequence, the prescribed
average of the minimiser is the recursive label datum on the component. The
exclusion of the fine stage bonds makes this the last datum. -/
theorem box_average (H : h𝒳.IsThirdExponentBond hL χ i hi b)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hin : i < n) (hx : b ∈ (h𝒳 X hX).boxBonds hL i hi)
    {Z' : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {W : ComplexData N C.toScales}
    {A' : StageForms N C n P.toOperationParams}
    (hlab : A.labelData X = (h𝒳 X hX).pairLabelData hL 𝔫 Z' W A' 0)
    (hc : (loc).HasCollar supp) (ha : 0 ≤ ν.a₀v) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc ν.a₀v (thirdAverageRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L))
    (hd : (loc).IsMinimiserAtDefined 𝔫.cubeTest.hG supp ν.a₀v Z₁ V)
    (hs : (𝔖₁).Y ⊆ supp)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y) :
    C.complexAverages c₁ i b.1 b.2 = W i b.1 b.2 := by
  have hI := bondsMeeting_componentInterior_two_subset hin.le
    ((h𝒳 X hX).boxBonds_subset_bondsMeeting_componentInterior_two hL hx)
  have hU := Scales.bondsWithin_mono (componentInterior_subset X) hI
  have hXY := unionSites_mono (hY.subset_of_mem_unionSites hX (Scales.mem_bondsWithin.1 hU).1
    (show leftEnd ∈ D₁ from (mem_sdiff.1 (Scales.mem_bondsWithin.1 hy).1).1))
  have hF := mt (h𝒳.mem_bondsMeeting_chainNbhd_componentsIn_iff hX hXY hU).1
    (((h𝒳 X hX).mem_boxBonds hL).1 hx).2.2
  have hl : b ∈ (loc).layerBonds i hi := by
    have hl := (DomainSeq.mem_layerBonds _).1 H.1
    have sub : (loc).Ω (i + 1) ⊆ (lab).Ω (i + 1) := inter_subset_left
    have sub' := (thirdSetting_Ω_subset_inter h𝒳 𝔫.toBoundaryParams hL D₁ i).trans inter_subset_left
    exact (DomainSeq.mem_layerBonds _).2
      ⟨((DomainSeq.mem_layerBonds _).1 hb).1.imp (@sub' _) (@sub' _),
        mt (@sub _) hl.2.1, mt (@sub _) hl.2.2⟩
  rw [thirdConfig_average hc ha hz hp hd hl (Scales.bondsWithin_mono hs hy),
    DomainSeq.linkData_of_mem hi H.1, ChainCentre.pairLabelData,
    h𝒳.gluedLabelData_of_mem_componentInterior (mem_componentsIn.2 ⟨hX, hXY⟩) hF hI, hlab]
  refine ((h𝒳 X hX).pairLabelData_apply_of_forall_notMem hL 𝔫 Z' W A' (Nat.zero_le _) hi
    ((h𝒳 X hX).mem_layerBonds_stageLocalSeq_zero hL 𝔫 H.1 hI) ?_).2
  intro m hm e
  subst i
  simpa using H.2.1 hm (Nat.le_add_right _ _) X hX

omit [NeZero N] in
/-- A box row of the refinement which is not prescribed by a stage is a row
of the second refinement and of the unlocalised cut. Both ends are reduced. -/
theorem box_cut (H : h𝒳.IsThirdExponentBond hL χ i hi b)
    (hsub : D₁ ⊆ D₂) (hin : i < n) (hx : b ∈ (h𝒳 X hX).boxBonds hL i hi)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y) :
    b ∈ (𝔖₂).D'.layerBonds i hi ∧ b ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds i hi ∧
    b ∈ ℓ.chainCutTrivialBonds P.toOperationParams 𝒳 i hi ∧ b ∈ C.bondsWithin i hi red := by
  have sub := thirdSetting_Ω_subset_secondSetting (h𝒳 := h𝒳) (hL := hL)
    (𝔫 := 𝔫) hsub i
  have hboth := ((DomainSeq.mem_layerBonds _).1 hb).1.imp (@sub _) (@sub _)
  have hold := (DomainSeq.mem_layerBonds _).1 H.mem_old_layer
  have hs (j) : (𝔖₂).D'.Ω j ⊆ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω j := inter_subset_left
  have ho := show outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω (i + 1) ⊆ (old).Ω (i + 1) from
    cutΩ_subset _
  have he : b ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds i hi :=
    (DomainSeq.mem_layerBonds _).2 ⟨hboth.imp (@hs _ _) (@hs _ _), mt (@ho _) hold.2.1,
      mt (@ho _) hold.2.2⟩
  have hm := (DomainSeq.mem_layerBonds _).1 he
  refine ⟨(DomainSeq.mem_layerBonds _).2
    ⟨hboth, mt (@hs _ _) hm.2.1, mt (@hs _ _) hm.2.2⟩, he, ?_⟩
  have hy' : b ∈ C.bondsWithin i hi (ℓ.chainOuterRegion P.toOperationParams 𝒳) :=
    Scales.bondsWithin_mono (fun _ hz ↦ mem_compl.2 (mem_sdiff.1 hz).2) hy
  have ht := Scales.bondsMeeting_mono (fun _ hz ↦ mem_treatedBoxRegion.2
    ⟨X, hX, (mem_sdiff.1 hz).1⟩) (((h𝒳 X hX).mem_boxBonds hL).1 hx).2.1
  have htr := ((h𝒳.eq_or_mem_chainCutTrivialBonds_of_chainOuterSeq 𝔫.toBoundaryParams hL he hy'
    ht).resolve_left hin.ne).2.1
  exact ⟨htr, (mem_bondsWithin_chainReducedRegion_of_lt hin he hy'
    (mem_chainCutTrivialBonds.1 htr).2.1).1⟩

/-- The identity of `eq:second-trivial` in the gauge of the actual second output. -/
theorem second_trivial (H : h𝒳.IsThirdExponentBond hL χ i hi b) (out₂ : output₂)
    (hsub : D₁ ⊆ D₂) (hin : i < n) (hx : b ∈ (h𝒳 X hX).boxBonds hL i hi)
    (hWp : (𝔖₂).Y ⊆ Wp) (hc : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (ha : 0 ≤ ν.a₀v) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc ν.a₀v (thirdAverageRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L))
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y) :
    k₂ leftEnd * C.complexAverages (expMul (C.spacing 0 : ℂ) y₂ B.config) i b.1 b.2 *
      (k₂ rightEnd)⁻¹ = 1 := by
  obtain ⟨hl, ho, ht, -⟩ := H.box_cut (hX := hX) hsub hin hx hb hy
  have hys : (𝔖₁).Y ⊆ (𝔖₂).Y := sdiff_subset_sdiff hsub Subset.rfl
  have hcell := hc.containsLayerBlocks
    (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _))
    i hi b hl (hys (Scales.mem_bondsWithin.1 hy).1) (hys (Scales.mem_bondsWithin.1 hy).2)
  have hsupp := inter_chainOuterRegion_inter_eq (ℓ := ℓ) (P := P) (T := D₂) hWp
  have hdef := out₂.secondConfig.isDefined
  rw [hsupp] at hdef
  have hv := (DomainSeq.exists_complexAverages_minimiserAt_eq
    𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L).choose_spec.2 rfl C.two_le_mT (𝔖₂).D'
    (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _))
    _ hc ν.a₀v (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) ha hp.a₀v_le hz hp.radius_le
    hp.bound_mul_radius_le _ hdef i hi b hl hcell
  rw [DomainSeq.linkData_of_mem hi ho, pairCutData_of_mem_chainCutTrivialBonds ht] at hv
  have he : C.complexAverages c₂ i b.1 b.2 = 1 := by
    rw [secondConfig, hsupp, DomainSeq.linkMinimiser_eq_minimiserAt]
    exact hv
  have hg : EqOnBondsIn (𝔖₂).Y c₂ ((expMul (C.spacing 0 : ℂ) y₂ B.config).gauge k₂) :=
    out₂.secondConfig.eq_gauge
  rw [Scales.complexAverages_of_le _ hi, Scales.complexAverage_congr (hg.mono hcell),
    Scales.complexAverage_gauge, Config.gauge] at he
  rw [Scales.complexAverages_of_le _ hi]
  exact he

variable {p sh : ℝ}
  {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "d₂" => movedForm (C.spacing 0) y₂ (-𝒜)
local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ (FlowBase.form B) A₀
local notation "F₁" => ThirdPairData.surfaceFields D H₁ H₂ a₂ θ v
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F₁ K₂ d₂ χ aX
local notation "S₂" => LocalisedSetting.linkSource 𝔖₂ (FlowNumbers.rate ν) β V₂ 𝒜 E
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config B)
local notation "W₁" => expMul (C.spacing 0 : ℂ) inner₁ W₂
local notation "h₁" => thirdTransform h𝒳 hL mc (ThirdSurfaceFields.gauge F₁) v χ kX k₂

/-- At a reduced end, the flow estimate needs no agreement between the
refined and old scales. The ratio of spacings in `eq:flow` is at most one. -/
theorem flow_reduced_end (out₂ : output₂)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (hh : h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    (hx : x ∈ (𝔖₁).Y) (hr : x ∈ red) (hb : bc (𝔖₂).D'.toDomSeq x = x)
    {m : ℝ} (hg : 0 ≤ cg) (hm : 0 ≤ m)
    (hs : ∀ z ∈ (𝔖₂).Y, bc (𝔖₂).D'.toDomSeq z = x → src z ≤ m) :
    k₂ x = v x * (g₂ x)⁻¹ ∧ IsThirdRowFactor G (cg * m) (g₂ x) := by
  obtain ⟨hd, hn⟩ := mem_sdiff.1 hx
  have hy : x ∈ (𝔖₂).Y := mem_sdiff.2 ⟨h₁₂ ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _ hd), hn⟩
  have hf (z) (hz : z ∉ D₂) : (6 * C.L ^ mc + 1) * C.L ^ n < dinf x z := by
    apply 𝔫.toBoundaryParams.six_mul_add_one_mul_lt_of_pi_side_le hL (hn := ℓ.ord_le)
    by_contra! hlt
    exact hz (h₁₂ ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _
      (mem_siteNbhd.2 ⟨_, hd, by rw [mul_one, dinf_comm]; exact hlt.le⟩)))
  have hυ := out₂.chainLink.factor_eq_one _ hy fun j hj c hc ↦ by
    rw [hb]
    exact LocalisedSetting.centre_ne_of_mem_boundaryBonds (outerSetting_Ω_succ _) hf hc
  rw [hb] at hυ
  refine ⟨by rw [hk, hb, hυ, mul_one, hh, secondPairTransform, secondTransform, ite_eq_left hr],
    Subgroup.mem_sup_left (out₂.collarFlow.gauge_mem x hy), ?_⟩
  have hn := out₂.collarFlow.norm_gauge_sub_one_le x hy m fun z hz he ↦ hs z hz (he.trans hb)
  have hbase := out₂.chainLink.isFlowArgument.isFlowBase.gauge_bc x hy
  rw [hb] at hn hbase
  rw [hbase, inv_one, mul_one] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hg
    ((div_le_one ((𝔖₂).D.spacingAt_pos _)).2 ((𝔖₂).spacingAt_le _))) hm)

omit [NeZero N] [CompactSpace G.carrier] in
/-- On the near end of a crossing row only sources within ten units are needed,
even at the edge of the third domain. -/
theorem sources_near_end (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hδ : 0 ≤ ν.rate) (hx : x ∈ (𝔖₁).Y) (hw : x ∈ near₉)
    (hsh : ∀ z ∈ (𝔖₁).Y, z ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ z ≤ sh)
    (u : Site C.size) (hu : u ∈ (𝔖₂).Y) (he : bc (𝔖₂).D'.toDomSeq u = x) :
    src u ≤ sh := by
  have hxK := (thirdSurface_stencil hY hx hw).1
  have hsc : (𝔖₂).D.toDomSeq.sc x = hₛ := h𝒳.sc_chainOldSeq_eq hL
    (mem_inter.1 (mem_inter.1 (thirdBoxInner_subset_thirdBox
      (thirdSurface_subset_thirdBoxInner h𝒳 hY hxK))).1).2
    (disjoint_left.1 h𝒳.disjoint_thirdSurface_chainNbhd_one hxK)
  have hs : (𝔖₂).D'.toDomSeq.sc u ≤ hₛ := by
    rw [← sc_bc, he, ← hsc]
    exact ((𝔖₂).D.toDomSeq.mem_iff x _).1 ((𝔖₂).Ω_subset _ ((𝔖₂).D'.toDomSeq.mem_sc x))
  have huD := (DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le (isUnion_cells_unionSites ℓ Y₁)
    (hs.trans (P.oldOrder_le n))).1 (he.symm ▸ (mem_sdiff.1 hx).1)
  have hd := (dinf_bc_lt (𝔖₂).D'.toDomSeq u).le.trans (Nat.pow_le_pow_right C.L_pos hs)
  rw [he, dinf_comm] at hd
  refine (LocalisedSetting.weightedUnitNorm_add_dataNorm_le_linkSource hδ).trans
    (hsh u (mem_sdiff.2 ⟨huD, (mem_sdiff.1 hu).2⟩) (mem_siteNbhd_of_dinf_le hw hd ?_))
  have := Nat.le_mul_of_pos_left (C.L ^ hₛ) (pow_pos C.L_pos mc)
  rw [mul_assoc, mul_assoc]
  omega

local notation "Vn" => Scales.complexAverages (CubeSystem.toScales C) (ChainArguments.config A) n
local notation "V₀" => boxPairReferenceAt ℓ P X 𝔫 (R X) s (z X) Vn
local notation "boxRadius" => IsSmallOld.exists_boxPairReferenceAt_mem_sup G C.L

/-- Case (2) with a far end from the last-stage coordinates of the component.
For two far ends one may take `p = 0`. For a crossing take
`p = max (7 * ε) (cg * sh)`. -/
theorem comparison_box_far
    (H : h𝒳.IsThirdExponentBond hL χ i hi b) (out₂ : output₂)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (hin : i < n) (hx : b ∈ (h𝒳 X hX).boxBonds hL i hi)
    (hχ : ∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0)
    (hf : leftEnd ∉ near₉ ∨ rightEnd ∉ near₉)
    {Z' : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
    {A' : StageForms N C n P.toOperationParams} {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat}
    {F : ComplexData N C.toScales} {δ ϑbox : ℝ}
    (hlab : A.labelData X = (h𝒳 X hX).pairLabelData hL 𝔫 Z'
      ((h𝒳 X hX).lastStageData hL 𝔫 Vn V₀ B' F) A' 0)
    (hB : B' i b ∈ G.lieC) (hn : ‖B' i b‖ ≤ δ) (hd : δ ≤ 1 / 2)
    (hbox : (h𝒳 X hX).BoxPairProperty hL 𝔫 (R X) s (z X) Vn ϑbox) (hq : ϑbox ≤ (boxRadius).choose)
    (hW : ∀ c ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), (Vn) c.1 c.2 ∈ G.complexified ⊔ G.carrier)
    (hc : (loc).HasCollar supp) (ha : 0 ≤ ν.a₀v) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc ν.a₀v (thirdAverageRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L))
    (hdef : (loc).IsMinimiserAtDefined 𝔫.cubeTest.hG supp ν.a₀v Z₁ V)
    (hs : (𝔖₁).Y ⊆ supp) (hWp : (𝔖₂).Y ⊆ Wp) (hc₂ : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hh : h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    (hv : ∀ x, v x ∈ G.carrier) (hGc : G.carrier ≤ G.complexified)
    (hg : 0 ≤ cg) (hcol : 0 ≤ ϑcol) (hsmall : cg * ϑcol ≤ 1 / 4)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D) (he : ε ≤ 1)
    (hδ : 0 ≤ ν.rate) (hsh₀ : 0 ≤ sh)
    (hsh : ∀ z ∈ (𝔖₁).Y, z ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ z ≤ sh)
    (hp₀ : 0 ≤ p) (hps : p ≤ 1 / 2)
    (hp' : leftEnd ∈ near₉ ∨ rightEnd ∈ near₉ → 7 * ε ≤ p ∧ cg * sh ≤ p) :
    IsThirdRowComparison G (max (2 * (ϑbox * (C.spacing i / C.spacing n) + δ)) (6 * p))
      ((C.complexAverages c₁).transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2)
      (C.complexAverages W₁ i b.1 b.2) := by
  have hsub := ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans h₁₂
  have hcut := H.box_cut (hX := hX) hsub hin hx hb hy
  have htr := H.second_trivial (hX := hX) out₂ hsub hin hx hWp hc₂ ha hz hp hb hy
  have hV := H.box_average (hX := hX) hY.subset_of_nonempty_inter hin hx hlab hc ha hz hp hdef
    hs hb hy
  rw [IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hi
    ((h𝒳 X hX).boxBonds_subset_stageDataBonds hL 𝔫 i hi hx),
    ComplexData.piecewise_apply_of_mem hi hx] at hV
  obtain ⟨hl, hr⟩ := (𝔖₂).D'.bc_centre_of_mem_layerBonds hcut.1
  obtain ⟨hlY, hrY⟩ := Scales.mem_bondsWithin.1 hy
  obtain ⟨hlR, hrR⟩ := Scales.mem_bondsWithin.1 hcut.2.2.2
  obtain ⟨heq, hgl⟩ := flow_reduced_end out₂ h₁₂ hh hk hlY hlR hl hg hcol
    fun z hz _ ↦ out₂.chainLink.isFlowArgument.isFlowSource.norm_le z hz
  have hm := (IsSmallOld.exists_boxPairReferenceAt_mem_sup G C.L).choose_spec.2 C rfl hL n ℓ
    P X (h𝒳 X hX) 𝔫 (R X) s (z X) Vn ϑbox hq hbox hW i hi b hx
  refine H.comparison_of_far_end (F := F₁) (kX := kX) (aX := aX)
    out₂.frame.isHoleCutoff hχ hf htr ?_ ?_
    𝔫.cubeTest.hG hV hB hn hd ⟨hm, hbox.norm_reference_sub_one_le_of_lt i hi hin b hx⟩
    hp₀ hps ?_
  · rw [heq]
    exact mul_mem (Subgroup.mem_sup_right (hv _)) (inv_mem hgl.1)
  · intro M
    have hnorm := (norm_Ad_mul_le_two (hgl.2.trans hsmall) (inv_mem (hv leftEnd)) M).1
    rw [heq, mul_inv_rev, inv_inv]
    exact hnorm
  intro x hx hw
  have hy' : x ∈ (𝔖₁).Y := hx.elim (fun he ↦ he.symm ▸ hlY) (fun he ↦ he.symm ▸ hrY)
  have hbc : bc (𝔖₂).D'.toDomSeq x = x := by rcases hx with rfl | rfl <;> assumption
  obtain ⟨hε, hcg⟩ := hp' (by
    rcases hx with rfl | rfl
    exacts [.inl hw, .inr hw])
  obtain ⟨hred, hmem, hn⟩ := thirdError_near (F := F₁) (a := a₂) (v := v) (θ := θ)
    hY hI rfl hGc he hy' hw
  obtain ⟨heq, hg⟩ := flow_reduced_end out₂ h₁₂ hh hk hy' hred hbc hg hsh₀
    (sources_near_end hY.subset_of_nonempty_inter hδ hy' hw hsh)
  exact ⟨hv _, ⟨Subgroup.mem_sup_left hmem, hn.trans hε⟩, g₂ x, heq, hg.mono hcg⟩

local notation "T₁" => ThirdSurfaceFields.field F₁
local notation "T₂" => ThirdSurfaceFields.secondField F₁ d₂
local notation "W₃" => expMul (C.spacing 0 : ℂ) y₃ (FlowBase.config B)
local notation "remA" => scaleForm (fun x ↦ (1 - θ x : ℂ)) a₂
local notation "s₂" => (1 + Cfl) * sh
local notation "q₂" => C.spacing hₛ / C.spacing n * (C₂₈ * ς)

/-- On the outer side of the hole the actual second field has the surface
representation. The excess uses the pointwise second source at the initial
site only, so this applies out to the edge of the cells of a near bond. -/
theorem second_on_surface (out₂ : output₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂) (hsub : Y₁ ⊆ Y₂)
    (hχ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hδ : 0 ≤ ν.rate) (hc : 0 ≤ Cfl) (hsh : 0 ≤ sh) (hs : s₂ ≤ 1 / 512)
    (hq : q₂ ≤ 1 / 256)
    {c : Fin 4 × Site C.size} (hK : c ∈ bondsIn K₂) (hy : c ∈ bondsIn (𝔖₁).Y)
    (hle : S₂ c.2 ≤ sh) :
    (W₂).gauge v c.1 c.2 = expMul (C.spacing 0 : ℂ) T₂ 1 c.1 c.2 ∧
      (T₂) c.1 c.2 ∈ G.lieC ∧ C.spacing hₛ * ‖(T₂) c.1 c.2‖ ≤ 2 * (2 * s₂ + q₂) := by
  have hx := (mem_bondsIn.1 hK).1
  obtain ⟨X, hX, hXY, hbox⟩ := h𝒳.exists_forall_mem_treatedBox hY hx
  have hXY := hXY.trans hsub
  have hb : c ∈ bondsIn (ℓ.treatedBox P.toOperationParams X) := by
    have hm : 14 ≤ C.L ^ mc := (by omega : 14 ≤ C.L).trans
      (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
    obtain ⟨hu, -, hw⟩ := thirdPair_numbers (C := C) n P (by omega) hm
      𝔫.toBoundaryParams.eMc_add_two_le
    have := Nat.le_mul_of_pos_left (C.L ^ hₛ) (pow_pos C.L_pos mc)
    exact mem_bondsIn.2 ⟨hbox _ (by simp), hbox _ ((dinf_self_add_unit _ _).trans (by omega))⟩
  have hf := out₂.frame.isFirstConfigInBox X hX hXY
  have hv := hf.gauge_mem _ (mem_bondsIn.1 hb).1
  have hsc : (𝔖₂).D.toDomSeq.sc c.2 = hₛ := h𝒳.sc_chainOldSeq_eq hL
    (mem_inter.1 (mem_inter.1 (thirdBoxInner_subset_thirdBox
      (thirdSurface_subset_thirdBoxInner h𝒳 hY hx))).1).2
    (disjoint_left.1 h𝒳.disjoint_thirdSurface_chainNbhd_one hx)
  have hy₂ : c ∈ bondsIn (𝔖₂).Y :=
    bondsIn_mono (sdiff_subset_sdiff (unionSites_mono hsub) Subset.rfl) hy
  have hx₂ := (mem_bondsIn.1 hy₂).1
  have hxX : c ∈ bondsIn (𝔖₂).X :=
    bondsIn_mono (sdiff_subset.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)) hy₂
  have hscale : (𝔖₂).D.spacingAt c.2 = C.spacing hₛ := congrArg C.spacing hsc
  have hm : C.spacing hₛ * ‖(-𝒜) c.1 c.2‖ ≤ sh := by
    rw [← hscale, Pi.neg_apply, Pi.neg_apply, norm_neg]
    exact (mul_norm_le_unitNorm ((𝔖₂).D.spacingAt_pos _).le c.1).trans
      ((le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans
        ((LocalisedSetting.unitNorm_add_unitHolder_le_linkSource hx₂).trans hle))
  have hfield : C.spacing hₛ * ‖y₂ c.1 c.2‖ ≤ Cfl * sh := by
    rw [← hscale]
    exact (mul_norm_le_unitNorm ((𝔖₂).D.spacingAt_pos _).le c.1).trans
      ((out₂.collarFlow.unitNorm_le_linkSource hδ hc hx₂).trans (mul_le_mul_of_nonneg_left hle hc))
  have hpos := mul_nonneg hc hsh
  have hs₀ := C.spacing_monotone (Nat.zero_le hₛ)
  have hd : C.spacing hₛ * ‖AdF1 v d₂ c.1 c.2‖ ≤ 2 * s₂ := by
    rw [AdF1, G.opNorm_Ad hv]
    exact (mul_norm_movedForm_le hs₀ hfield hm (by linarith) (by linarith)).trans (by linarith)
  obtain ⟨ha, han⟩ := hf.form_le c hb
  have ha' : C.spacing hₛ * ‖(remA) c.1 c.2‖ ≤ q₂ := by
    have hθ := out₂.frame.isHoleCutoff.isUnitCutoff.mem_Icc c.2
    rw [scaleForm_apply, norm_smul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 hθ.2)]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
      (sub_le_self _ hθ.1)) (C.spacing_pos _).le).trans ?_
    have hh := mul_le_mul_of_nonneg_left han
      (div_pos (C.spacing_pos hₛ) (C.spacing_pos n)).le
    rwa [← mul_assoc, div_mul_cancel₀ _ (C.spacing_pos _).ne'] at hh
  have small {M : Mat} {q : ℝ} (h : C.spacing hₛ * ‖M‖ ≤ q) (hle : q ≤ 1 / 256) :
      C.spacing 0 * ‖M‖ < 1 / 4 :=
    (mul_le_mul_of_nonneg_right hs₀ (norm_nonneg _)).trans_lt (h.trans_lt (by linarith))
  have hd₀ := small hd (by linarith)
  have ha₀ := small ha' hq
  refine ⟨?_, ?_, mul_norm_movedForm_le hs₀ hd ha' (by linarith) hq⟩
  · have hw : W₂ c.1 c.2 = expMul (C.spacing 0 : ℂ) d₂
        (expMul (C.spacing 0 : ℂ) (innerForm θ v a₂) W₃) c.1 c.2 := by
      have hmv := expU_move_of_mem_treatedBox hY₂ hχ out₂.chainLink
        (θ := θ) (v := v) (A := A₀) rfl hX hXY hb
      have he := (out₂.collarFlow.expMul_excess (β := β) hδ hc hxX
        (fun _ ↦ (mul_le_mul_of_nonneg_left hle (by positivity)).trans hs)).1
      refine he.trans ?_
      change expMul (C.spacing 0 : ℂ) d₂ (expMul (C.spacing 0 : ℂ) 𝒜 B.config) c.1 c.2 = _
      simp only [expMul, hmv, innerForm, secondForm_of_mem hX hXY (mem_bondsIn.1 hb).1,
        frameForm, movedForm_apply, AdF1, secondFrameGauge_of_mem hX hXY (mem_bondsIn.1 hb).1,
        secondBoxForm_of_mem hX hXY hb, mul_assoc]
      rfl
    rw [Config.gauge, hw]
    change (expMul (C.spacing 0 : ℂ) d₂
      (expMul (C.spacing 0 : ℂ) (innerForm θ v a₂) W₃)).gauge v c.1 c.2 =
        expMul (C.spacing 0 : ℂ) (movedForm (C.spacing 0) (AdF1 v d₂) remA) 1 c.1 c.2
    rw [← DirectAction.expMul_gauge', expMul, out₂.frame.gauge_expMul_innerForm_eq hX hXY c hb,
      moveC_one_smul_apply, expMul, expU_movedForm hd₀ ha₀]
    simp [scaleForm_apply]
  have hG := 𝔫.cubeTest.hG
  have hm' : (-𝒜) c.1 c.2 ∈ G.lieC :=
    (G.lieCSubmodule hG).neg_mem (out₂.chainLink.isFlowArgument.isFlowSource.move_mem c hxX)
  have mem := twiceMovedForm_mem_lieC (S := C.toScales) hG (w := fun _ ↦ 1)
    (fun _ ↦ one_mem _) (out₂.secondConfig.form_mem c hxX) hm'
    (small hfield (by linarith)) (small hm (by linarith))
  have hdm : d₂ c.1 c.2 ∈ G.lieC := by
    simpa only [twiceMovedForm, movedForm_apply, AdF1, inv_one, Ad_one] using mem
  have hAd : AdF1 v d₂ c.1 c.2 ∈ G.lieC :=
    GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (GaugeGroup.carrier_le_lieCStabilizer hv) hdm
  have h₂ : (remA) c.1 c.2 ∈ G.lieC := (G.lieCSubmodule hG).smul_mem _ ha
  have hmem := twiceMovedForm_mem_lieC (S := C.toScales) hG (w := fun _ ↦ 1)
    (fun _ ↦ one_mem _) hAd h₂ hd₀ ha₀
  change movedForm (C.spacing 0) (AdF1 v d₂) remA c.1 c.2 ∈ G.lieC
  simpa only [twiceMovedForm, movedForm_apply, AdF1, inv_one, Ad_one] using hmem

local notation "avgBounds" => IsThirdRowComparison.exists_surface G C.L

/-- Two near ends in case (2). This uses the source bound through ten units
on `Y₁ ∖ 𝒲₂`, the inside estimates on `K₂`, and the form bound of the first
configuration inside each box. -/
theorem comparison_box_near (out₂ : output₂)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁) (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hsub : Y₁ ⊆ Y₂) (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hi' : i ≤ hₛ) (hl : leftEnd ∈ near₉) (hr : rightEnd ∈ near₉)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D) (hD : D.third = c₁)
    (hv : ∀ x, v x ∈ G.carrier)
    (hχ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hδ : 0 ≤ ν.rate) (hC : 0 ≤ Cfl) (hsh₀ : 0 ≤ sh) (hβ : β ≤ 1)
    (hsh : ∀ z ∈ (𝔖₁).Y, z ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ z ≤ sh)
    (he : ε ≤ 1 / 131072) (ht : 512 * ε ≤ p) (hp : 0 ≤ p)
    (hq : 0 ≤ q₂) (h₂ : 2 * (2 * s₂ + q₂) ≤ p)
    (hs : p ≤ 1 / 1024) (ha : 10 * p ≤ (avgBounds).choose) :
    IsThirdRowComparison G ((avgBounds).choose_spec.2.choose * (10 * p))
      ((C.complexAverages c₁).transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2)
      (C.complexAverages W₁ i b.1 b.2) := by
  have hx := (Scales.mem_bondsWithin.1 hy).1
  have hK := (thirdSurface_stencil hY hx hl).1
  have ho := (mem_sdiff.1 hx).2
  have hy' := third_cells hc hb hy
  have hm : 14 ≤ C.L ^ mc := (by omega : 14 ≤ C.L).trans
    (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  obtain ⟨hu, hm', hw⟩ := thirdPair_numbers (C := C) n P (by omega) hm
    𝔫.toBoundaryParams.eMc_add_two_le
  have hi'' := Nat.pow_le_pow_right C.L_pos hi'
  have hK' : C.bondCells hi b ⊆ K₂ := fun _ hz ↦ mem_thirdSurface_of_dinf_le h𝒳 hY hK ho hl
    (Scales.dinf_le_two_mul_of_mem_bondCells (C.centre_mem_bondCells_left hi b) hz)
    (by rw [mul_assoc]; omega)
  have key (c) (h : c ∈ bondsIn (C.bondCells hi b)) :=
    second_on_surface (D := D) (H₁ := H₁) (H₂ := H₂) out₂ hY hY₂ hsub hχ hδ hC hsh₀
      (by linarith)
      (by have : 0 ≤ s₂ := by positivity
          linarith)
      (bondsIn_mono hK' h) (bondsIn_mono hy' h)
      (hsh _ (hy' (mem_bondsIn.1 h).1) (mem_siteNbhd_of_dinf_le hl
        (Scales.dinf_le_two_mul_of_mem_bondCells (C.centre_mem_bondCells_left hi b)
          (mem_bondsIn.1 h).1) (by rw [mul_assoc, mul_assoc]; omega)))
  have hT (c) (h : c ∈ bondsIn K₂) := hI.field_mem_and_third_eq (a := a₂) (θ := θ) (v := v)
    h𝒳 hY 𝔫.cubeTest.hG (by linarith) h
  have lower {M : Mat} := mul_le_mul_of_nonneg_right (C.spacing_monotone hi') (norm_nonneg M)
  refine comparison_surface (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (F := F₁) (aX := aX)
    (kX := kX) (χ := χ) (k₂ := k₂) hY C.two_le_mT hi' (mem_sdiff.1 hx).1 ho hl hr (hv _)
    out₂.frame.isHoleCutoff ?_ (fun c h ↦ (key _ h).1) ?_ ?_ hp hs ha
  · rw [← hD]
    exact fun c h ↦ (hT c h).2
  · intro c h
    have hf := hI.isUnitBoundAt_field (a := a₂) (θ := θ) (v := v) h𝒳 hY (by omega)
      hβ he (mem_bondsIn.1 h).1
    exact ⟨(hT c h).1, lower.trans (((mul_norm_le_unitNorm (C.spacing_pos _).le c.1).trans
      (hf.unitNorm_le _ (by simp [d1_self]))).trans ht)⟩
  · intro c h
    exact ⟨(key c h).2.1, lower.trans ((key c h).2.2.trans h₂)⟩

end IsThirdExponentBond

end Label.AreSmallOld

end CoreLean.WilsonLoop
