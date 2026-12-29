module

public import CoreLean.WilsonLoop.Core.ThirdConfigActualFrames
public import CoreLean.WilsonLoop.Core.ThirdConfigClosedCentre
public import CoreLean.WilsonLoop.Core.ThirdExistsDomains
public import CoreLean.WilsonLoop.Core.ThirdExistsDomainsBaseCentre

/-!
# Restriction of the third configuration at a chain pair

On the domain of the chain the support of the label is the whole domain.
Off the hole, the support of the refinement is likewise exactly its domain.
Thus the rows supplied by `lem:third-exists` are those needed in
`prop:third-configuration` (b), with no change of radius.

## Main statements

* `IsThirdCentreAt.third_restriction_pair` supplies the restriction and
  definedness assertions at the complex pair.
* `IsThirdCentreAt.third_link_centre_pair` constructs the link centre
  from the comparisons at the real pair.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports
open AverageHolo SequenceIndex RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ Y₃ X : Finset (C.pi n ℓ.ord_le).Idx}
  {Z : ℓ.ChainCentre G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "loc" => Label.labelSeqOn ℓ (StageNumbers.toBoundaryParams 𝔫) D₁
local notation "Z₁" => Label.thirdLink (ROperationParams.toOperationParams P) 𝒳
  (StageNumbers.toBoundaryParams 𝔫) D₁ Z
local notation "rad" => thirdAverageRadius
  (CubeTestParams.hr (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  (CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) C.L
local notation "args" => pairArguments h𝒳 hL 𝔫 R s 𝒵 U f H₁ H₂ H₃

variable {K : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
  {c₉ B₈ ε₀ ε a₀ a η b₀ β bᵣ : ℝ} {U₀ : GField G C.size}
  {Vo : Data G C.toScales}

local notation "hr₁" => CubeTestParams.hr
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hG₁" => CubeTestParams.hG
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "V₁" => Data.averages hr₁ (ChainCentre.field₁ Z)
local notation "Zr" => MinimiserCentre.mk V₁
  (ChainCentre.field₁ Z) (BackgroundFieldNumbers.Cd Kd * ε) (BackgroundFieldNumbers.B₆ Kd)
local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (Label.supportPlus ℓ) D₁ D₂ D₃ Z args
local notation "V" => pairThirdData h𝒳 hL 𝔫 R s 𝒵 f U H₁ H₂ H₃ D₁ D₂ D₃ Z
local notation "B₁" => DomainSeq.centredRows loc D₁ Z₁ V
local notation "centre" => IsThirdCentreAt h𝒳 hL 𝔫 R D₁ 𝒵 f K Kd c₉ B₈ ε₀ ε U₀ Z
local notation "rows" => HasThirdHypothesesOn h𝒳 hL 𝔫 D₁ X Vo Z₁ V a₀ a η b₀ ε β bᵣ

/-- The centred rows in (a) of `prop:third-inside` witness the move on
every layer bond in the support. -/
theorem HasThirdHypothesesOn.isMoveOn {T : Finset (Site C.size)}
    {Z' : MinimiserCentre G C.toScales} {V' : ComplexData N C.toScales}
    (H : h𝒳.HasThirdHypothesesOn hL 𝔫 T X Vo Z' V' a₀ a η b₀ ε β bᵣ)
    (i : ℕ) (hi : i ≤ C.k) :
    G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams T).layerBonds i hi ∩
      C.bondsWithin i hi (T ∩ ℓ.chainNewSupport 𝒳)) (Z'.data.toComplex i) η (V' i) := by
  intro b hb
  obtain ⟨hb, hw⟩ := mem_inter.1 hb
  let c := (ℓ.labelSeqOn 𝔫.toBoundaryParams T).toLBond hi b hb
  refine ⟨_, H.rows_mem.1 c, (norm_le_pi_norm _ c).trans H.rows_mem.2, ?_⟩
  have he := congrFun H.retainedBackgroundMovedData_eq c
  rw [retainedBackgroundMovedData, ComplexData.toLayer_toLBond,
    ComplexData.piecewise_apply_of_mem hi hw, ← ComplexData.toLayer_toComplex,
    ComplexData.toLayer_toLBond] at he
  exact he.symm

/-- On the punctured domain the support and fit estimates of
`lem:third-sequence` give the hypotheses of `thm:minimiser`. -/
theorem third_refinement_minimiserHyp
    (hK : K.IsMinimalOrbit hr₁ hG₁) (hO : 𝔫.toBoundaryParams.IsOfMinimiser K)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h1 : 1 ≤ hₛ) (hn : hₛ < n) :
    (𝔖₁).D'.MinimiserHyp hr₁ (𝔖₁).Y hG₁ K.a₀v K.a₁v K.B₃ := by
  have hh := isHoleRefinement_thirdSetting (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams)
    (hL := hL) h1 hn hY.isConn hY.subset_of_nonempty_inter
  have hM : 0 < 𝔫.toBoundaryParams.M₁ := hO.M₁_eq.symm ▸ K.M₁_pos
  obtain ⟨W', hW'⟩ : (𝔖₁).IsSupport K.eM₁ hO.eM₁_le K.R₂ :=
    isSupport_outerSetting hh hM hO.eM₁_le_eM hO.R₂_mul_M₁_le
  have hD' := K.fits_of_le rfl 𝔫.toBoundaryParams.heMc hO.R₂_mul_M₁_le (by norm_num) le_rfl (𝔖₁).D'
  have hmin' := hK.minimiserHyp hD' W'
  rw [hW'] at hmin'
  exact hmin'

/-- The original centre and the localised sequence in the restriction theorem,
with the constants of the minimiser. -/
theorem IsThirdCentreAt.third_minimiserHyp (hZ : centre)
    (hK : K.IsMinimalOrbit hr₁ hG₁) (hO : 𝔫.toBoundaryParams.IsOfMinimiser K)
    (hS : HasSupportMovedMinimiser K hr₁ hG₁ Kd)
    (hWp : D₁ ⊆ ℓ.chainNewSupport 𝒳) (he : 0 ≤ ε) (hCd : Kd.Cd' * ε ≤ K.a₁v) :
    (loc).IsRegularCentre hr₁ hG₁ D₁ K.a₀v K.a₁v Z₁ ∧
    (loc).MinimiserHyp hr₁ D₁ hG₁ K.a₀v K.a₁v K.B₃ := by
  have hg := 𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi
    (isUnion_unionSites (g := C.pi n ℓ.ord_le) Y₁)
  obtain ⟨W, hW⟩ := hO.exists_support_labelSeqOn_chainNewSupport h𝒳 hL hg
  have H := hZ.isCentreAt
  have hd := hZ.isRegularData
  rw [show 𝔫.cubeTest.a₀v = K.a₀v from hO.a₀v_eq,
    show 𝔫.cubeTest.a₁v = K.a₁v from hO.a₁v_eq, ← hW] at H
  rw [← hW] at hd
  have hD := K.fits_of_le rfl 𝔫.toBoundaryParams.heMc hO.R₂_mul_M₁_le (by norm_num) le_rfl loc
  have hreg := H.isRegularCentre hS hK hD hO.L_mul_R₂_mul_M₁_le le_rfl he hCd hd
  have hmin := hK.minimiserHyp hD W
  rw [hW, inter_eq_left.2 hWp] at hreg hmin
  exact ⟨hreg, hmin⟩

local notation "restriction" hK:arg => MinimiserConstants.IsMinimalOrbit.exists_restrict_minimiserAt
  hK (BackgroundFieldNumbers.B₆_nonneg Kd)
local notation "defined" =>
  DomainSeq.IsRegularCentre.exists_isComplexAxialMinimiserDefined_movedData
  (G := G) (r := 𝔫.cubeTest.r) hG₁ (Scales.L (CubeSystem.toScales C))

/-- At the actual pair the localised minimiser is defined and agrees,
off the hole, with the minimiser about the restricted centre. In a
nonempty domain of components the global row and refinement estimates
can be read from any one instance of `lem:third-exists`. -/
theorem IsThirdCentreAt.third_restriction_pair (hZ : centre)
    (hK : K.IsMinimalOrbit hr₁ hG₁) (hO : 𝔫.toBoundaryParams.IsOfMinimiser K)
    (hS : HasSupportMovedMinimiser K hr₁ hG₁ Kd)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hWp : D₁ ⊆ ℓ.chainNewSupport 𝒳) (he : 0 ≤ ε) (hCd : Kd.Cd' * ε ≤ K.a₁v)
    (H : rows)
    (ha : 0 ≤ a) (ha' : a ≤ K.a₁v) (hac : a ≤ (restriction hK).choose)
    (haB : K.B₃ * a ≤ (defined).choose)
    (hη : 0 ≤ η) (hη' : η < Real.log 2) (hηr : η ≤ Kd.Cd * ε)
    (hηB : Kd.B₆ * η ≤ (defined).choose)
    (hc : ‖B₁‖ ≤ (restriction hK).choose)
    (hρ : (restriction hK).choose_spec.choose * ‖B₁‖ ≤ Kd.Cd * ε) :
    (loc).IsMinimiserAtDefined hG₁ D₁ K.a₀v Z₁ V ∧
    (𝔖₁).D'.IsRegularCentre hr₁ hG₁ (𝔖₁).Y K.a₀v K.a₁v Zr ∧
    (𝔖₁).D'.IsMinimiserAtDefined hG₁ (𝔖₁).Y K.a₀v Zr (C.complexAverages c₁) ∧
      EqOnBondsIn (𝔖₁).Y c₁ ((𝔖₁).D'.minimiserAt hG₁ (𝔖₁).Y Zr (C.complexAverages c₁)) := by
  obtain ⟨hreg, hmin⟩ := hZ.third_minimiserHyp hK hO hS hWp he hCd
  have hd := H.isRegularData
  have hr := H.rows_mem
  have heq := H.retainedBackgroundMovedData_eq
  have hm := H.isMoveOn
  rw [inter_eq_left.2 hWp] at hd hr heq hm
  have hav := H.averages_refinement
  rw [inter_chainOuterRegion_inter_eq (P := P) (h𝒳.sdiff_chainNbhd_subset_supportPlus hWp)] at hav
  have hbd := hZ.isCentreAt.bound_eq
  have hrad := hηr.trans_eq hZ.isCentreAt.radius_eq.symm
  refine ⟨?_, third_restriction (A := args) (Y₂ := Y₂) (Y₃ := Y₃) hK hO hS hY h1 hn
    hWp hreg hd hbd ha hac he hCd hav hm hη hη' hc (hr.2.trans hrad) hρ⟩
  rw [DomainSeq.IsMinimiserAtDefined, ← heq]
  exact (defined).choose_spec.2 rfl hmin K.B₃_nonneg hreg
    (hbd.symm ▸ Kd.B₆_nonneg) hd ha ha' haB hη' hrad (hbd.symm ▸ hηB) _ hr
local notation "s₀" => c₉ * ((CubeSystem.M C : ℝ)⁻¹ ^ 10)
local notation "Uᵣ" => GField.toConfig (ChainCentre.base Z)
local notation "Aᵣ" => pairArguments h𝒳 hL 𝔫 R s₀ 𝒵 Uᵣ f 0 0 0
local notation "Vn" => Data.averages hr₁ (ChainCentre.base Z) n
local notation "labSize" => IsSmallOld.exists_pairLabelData_eq K hr₁ hG₁
local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))

/-- Evaluation of the recursion at the real part of the pair.
Only the outer bonds of the component are needed for the last stage. -/
theorem IsThirdCentreAt.labelData_base (hZ : centre)
    (hS : HasSupportMovedMinimiser K hr₁ hG₁ Kd)
    (h𝔫 : 𝔫.MinimiserSetting K hr₁ hG₁ mc) (hMc : C.L * K.R₂ * K.M₁ ≤ C.L ^ mc)
    (hCd : Kd.Cd' * (2 * P.aStar) ≤ K.a₁v) (ha : 2 * P.aStar ≤ (labSize).choose)
    (hX : X ∈ ℓ.componentsIn 𝒳 D₁)
    (hB : ∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ (labSize).choose)
    (hout : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), C.complexAverages Uᵣ n b.1 b.2 =
        (Vn).toConfig b.1 b.2) :
    (Aᵣ).labelData X = (Z.labelData X).toComplex ∧
    h𝒳.labelConfig hL 𝔫 R s₀ (mem_componentsIn.1 hX).1 𝒵 Uᵣ f =
      ((𝒵.label X).field 0).toConfig := by
  have h := hZ.label X hX
  rw [← hZ.base_eq] at h
  have hx := (mem_componentsIn.1 hX).1
  have hT := h𝒳 X hx
  have H := (labSize).choose_spec.2 𝔫 h𝔫 hT hL
    (hS.isBackgroundCentre hMc h𝔫 (by have := P.aStar_pos; positivity) hCd h.isRegularCentre)
    (fun m hm ↦ (h.isRegularCentre.isRegularData _ (by omega)).mono ha)
    (by rw [h.coord_eq]; exact hB) 0
  have hlast := hT.lastStageData_congr hL 𝔫 (B := (f X).box) (B' := (f X).box)
    (F := (f X).old.toComplex) (F' := (f X).old.toComplex) hout
    (fun _ _ _ hb ↦ hT.boxPairReferenceAt_apply_congr hL (𝔫 := 𝔫) (s := s₀)
      (z := 𝒵.box X) (R := R X) hout (.inr hb))
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
  rw [h.box_eq] at hlast
  simp only [pairArguments, dite_eq_left hx, labelConfig, h.box_eq, hlast, ← h.coord_eq,
    hZ.labelData_eq X hX]
  rw [h.data_eq] at H
  exact ⟨H.1, H.2 (by simpa using hT.oldOrder_lt.le)⟩

local notation "base₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (Label.supportPlus ℓ) D₁ D₂ D₃ Z Aᵣ
local notation "base₂" => secondConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (Label.supportPlus ℓ) D₂ D₃ Z Aᵣ
local notation "real₁" => GField.toConfig (ChainCentre.field₁ Z)
local notation "real₂" => GField.toConfig (ChainCentre.field₂ Z)

/-- The third minimiser at the zero forms is the field of the centre.
The input on the second minimiser comes from
`exists_firstConfig_secondConfig_base`. -/
theorem thirdConfig_base (hWp : D₁ ⊆ ℓ.chainNewSupport 𝒳)
    (hreg : (loc).IsRegularCentre hr₁ hG₁ D₁ K.a₀v K.a₁v Z₁)
    (hav : (loc).AveragesAgree hr₁ D₁ Z.base) (hav₂ : (loc).AveragesAgree hr₁ D₁ Z.field₂)
    (hdata : ∀ X ∈ ℓ.componentsIn 𝒳 D₁, (Aᵣ).labelData X = (Z.labelData X).toComplex)
    (h₂ : base₂ = real₂) : base₁ = real₁ := by
  unfold chainNewSupport at hWp
  rw [thirdConfig, h₂, inter_eq_left.2 hWp]
  refine DomainSeq.linkMinimiser_zero (D := ℓ.toDomainSeq)
    (W := Z.realLabelData P.toOperationParams 𝒳 hr₁ D₁) hreg.isBase rfl hav₂ ?_
  intro i hi b hb hw _
  refine Eq.trans ?_ (Z.pairLabelData_arguments_apply (hav i hi b hb hw))
  unfold ChainCentre.pairLabelData gluedLabelData
  split
  · rfl
  refine Function.piecewiseFamily_congr (fun X hX ↦ ?_) (fun _ ↦ rfl)
  rw [hdata X hX.1]
  rfl

variable {F : ThirdSurfaceFields N C} {α t τ Cfl Cl e cg ϑf M : ℝ} {Cβ : ℝ → ℝ}
  {ν : FlowNumbers} {Z₂ : MinimiserCentre G C.toScales}
  {J : FlowArgument N C.toScales} {J₂ : LinkArgument N C.toScales}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}
  {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {h₀₃ k₂ g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {𝔄 d₂ y₂ : Form1 N C.size} {W₂ : Config N C.size}

local notation "h₁" => thirdTransformAt ℓ P 𝒳 mc (ThirdSurfaceFields.gauge F)
  (ThirdSurfaceFields.v F) χ kX k₂
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "moves" => DomainSeq.exists_complexAverage_eq_of_two_moves hr₁ hG₁
  (Scales.L (CubeSystem.toScales C))
local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F K₂ d₂ χ aX
local notation "W₁" => expMul (C.spacing 0 : ℂ) inner₁ W₂
local notation "block" => thirdTransform h𝒳 hL mc (ThirdSurfaceFields.gauge F)
  (ThirdSurfaceFields.v F) χ kX k₂
local notation "avg" W:arg => Scales.complexAverages (CubeSystem.toScales C) W
local notation "strip" => Label.chainStrip ℓ (ROperationParams.toOperationParams P) 𝒳
  (6 * C.L ^ mc * C.L ^ hₛ)
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "ref" => thirdReference h𝒳 hL h₀₃ (ThirdSurfaceFields.v F)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "pre" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config (FlowArgument.toFlowBase J))
local notation "cost" => (1 + Cfl * s) * τ + Cfl * s

local notation "Vr" => pairThirdData h𝒳 hL 𝔫 R s₀ 𝒵 f Uᵣ 0 0 0 D₁ D₂ D₃ Z
local notation "supp" => D₁ ⊓ (Label.supportPlus ℓ ⊔ Label.treatedRegion ℓ 𝒳)

/-- The centre for the link maps, at the same real pair as the second
output. The exceptional comparisons and the stage identities are read
at the pair itself, before identifying its two minimisers. -/
theorem IsThirdCentreAt.third_link_centre_pair (hZ : centre)
    (hK : K.IsMinimalOrbit hr₁ hG₁) (hO : 𝔫.toBoundaryParams.IsOfMinimiser K)
    (hS : HasSupportMovedMinimiser K hr₁ hG₁ Kd)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hWp : D₁ ⊆ ℓ.chainNewSupport 𝒳) (he : 0 ≤ ε) (hCd : Kd.Cd' * ε ≤ K.a₁v)
    (hν : ν.a₀v = K.a₀v) (hν' : ν.a₁v = K.a₁v)
    (hreg : (𝔖₁).D'.IsRegularCentre hr₁ hG₁ (𝔖₁).Y K.a₀v K.a₁v Zr)
    (hρ : ν.radius ≤ Kd.Cd * ε) (hbd : Kd.B₆ = ν.bound)
    (hav : (loc).AveragesAgree hr₁ D₁ Z.base) (hav₂ : (loc).AveragesAgree hr₁ D₁ Z.field₂)
    (h𝔫 : 𝔫.MinimiserSetting K hr₁ hG₁ mc)
    (hstar : Kd.Cd' * (2 * P.aStar) ≤ K.a₁v) (hsize : 2 * P.aStar ≤ (labSize).choose)
    (hB : ∀ X ∈ ℓ.componentsIn 𝒳 D₁, ∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ (labSize).choose)
    (houter : ∀ X ∈ ℓ.componentsIn 𝒳 D₁,
      ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X), C.complexAverages Uᵣ n b.1 b.2 =
          (Vn).toConfig b.1 b.2)
    (hres : IsRegularData hr₁ (𝔖₁).D'
      (D₁ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) V₁ ε)
    (hsmall : K.B₃ * ε ≤
      (DomainSeq.exists_averagesAgree_of_restrict_eq_axialMinimiser hr₁ C.L).choose)
    (h₂ : base₂ = real₂)
    (hout : h𝒳.IsSecondConfig hL 𝔫 ν Y₃ Y₂ Z ℓ.supportPlus Cfl Cl e 𝔄 Aᵣ J₂ y₂ k₂)
    (hWp₂ : (𝔖₂).Y ⊆ ℓ.supportPlus) (hc₂ : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (hp : Z.HasSmallPolydisc ν.a₀v rad)
    (hdef : (loc).IsMinimiserAtDefined hG₁ D₁ K.a₀v Z₁ Vr)
    (hJ : J₂.config = J.config)
    (hv : ∀ x, F.v x ∈ G.carrier) (h₃ : ∀ x, h₀₃ x ∈ G.carrier)
    (hη : 0 ≤ η) (hs : 8 * η ≤ 1 / 16)
    (hlog : η ≤ (exists_bondRows_mem_lieC G).choose)
    (hsup : 64 * η ≤ (G.exists_isMoveOn_of_mem_sup).choose) (ht : 128 * η ≤ ϑf)
    (herr : ∀ x ∈ (𝔖₁).Y, ‖((h₁ * (ref)⁻¹) (bc (𝔖₁).D'.toDomSeq x) : Mat) - 1‖ ≤ η)
    (hU : IsReferenceField 𝔖₁ hG₁ α U₁)
    (hα : 0 ≤ α) (hα' : α ≤ (moves).choose)
    (ha : 0 ≤ a) (ht₀ : 0 ≤ t) (hst : a + t ≤ (moves).choose)
    (hm : (moves).choose_spec.2.choose * (a + t) ≤ η)
    (hsub : Y₁ ⊆ Y₂)
    (hf : (𝔖₂).IsCollarFlow hG₁ ν Cfl cg Cβ U₂ Z₂ α τ J y₂ g₂)
    (hsource : ∀ x ∈ (𝔖₂).Y, (𝔖₂).weightedUnitNorm ν.rate ((U₂).extend 1).toConfig J.move x +
      (𝔖₂).dataNorm ν.rate J.exponent x ≤ s)
    (hcost : cost ≤ a) (hpre : W₂ = pre)
    (hI : ∀ b ∈ bondsIn (𝔖₁).Y, (inner₁) b.1 b.2 ∈ G.lieC ∧
      ℓ.toDomainSeq.spacingAt b.2 * ‖(inner₁) b.1 b.2‖ ≤ t)
    (hθ : IsHoleCutoff C.toScales mc hₛ hole F.θ)
    (hu : EqOnBondsIn K₂ real₁ ((expMul (C.spacing 0 : ℂ) F.field 1).gauge F.gauge))
    (hw : EqOnBondsIn (D₁ ∩ strip) ((W₁).gauge F.v) (expMul (C.spacing 0 : ℂ) F.field 1))
    (hχ : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → ∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ 2 * C.L ^ sc z)
    (hone : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ sc z) → χ X y = 1)
    (hcomp : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → ∃ t ≤ M,
      IsThirdRowComparison G t ((avg base₁).transform (fun x ↦ ((block) x)⁻¹) i b.1 b.2)
        ((avg W₁) i b.1 b.2))
    (hM : 68 * M ≤ η)
    (hframe : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∈ ℓ.toDomainSeq.layerBonds i hi → ∀ X ∈ 𝒳, (∃ z ∈ C.bondCells hi b, χ X z ≠ 0) →
      ∃ cX, (avg base₁) i b.1 b.2 = (avg cX) i b.1 b.2 ∧ EqOnBondsIn (C.bondCells hi b) cX
        ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X))) :
    (𝔖₁).IsLinkCentre hr₁ hG₁ ν ϑf U₁ ref Zr := by
  obtain ⟨h₀, H₀⟩ := hZ.third_minimiserHyp hK hO hS hWp he hCd
  have H := third_refinement_minimiserHyp (h𝒳 := h𝒳) (hL := hL) hK hO hY h1 hn
  have hdata := fun X hX ↦ (hZ.labelData_base hS h𝔫 hO.L_mul_R₂_mul_M₁_le hstar hsize
    hX (hB X hX) (houter X hX)).1
  have h₁r := thirdConfig_base hWp h₀ hav hav₂ hdata h₂
  rw [inter_chainOuterRegion_inter_eq (P := P) (h𝒳.sdiff_chainNbhd_subset_supportPlus hWp)] at hres
  have hz : 0 ≤ Z.bound := Kd.B₆_nonneg.trans_eq hZ.isCentreAt.bound_eq.symm
  have hle := Kd.le_of_Cd'_mul_le he hCd
  rw [← hν, ← hν'] at h₀ H₀ H hreg
  rw [← hν'] at hle
  have hp₁ : D₁ ∩ ℓ.chainNewSupport 𝒳 = D₁ := inter_eq_left.2 hWp
  rw [← hν] at hdef
  have hd : (loc).IsMinimiserAtDefined hG₁ supp ν.a₀v Z₁ Vr := by
    change (loc).IsMinimiserAtDefined _ (D₁ ∩ ℓ.chainNewSupport 𝒳) _ _ _
    rwa [hp₁]
  have hc : (loc).HasCollar supp := by
    change (loc).HasCollar (D₁ ∩ ℓ.chainNewSupport 𝒳)
    rw [hp₁]
    exact H₀.hasCollar
  refine third_link_centre_of_comparisons hY h1 hn H.hasCollar hreg hρ hbd
    H.toMinimiserUniquenessHyp K.B₃_nonneg he hle hres hsmall hav₂
    H₀.toMinimiserUniquenessHyp h₀ hv h₃ hη hs hlog hsup ht herr hU hα hα' ha ht₀ hst hm
    hsub hf hsource hcost hpre hI hθ ?_ hu hw hχ hone ?_ ?_ ?_
  · rw [← h₂, hpre, ← hJ]
    exact hout.eq_gauge.mono (sdiff_subset_sdiff (unionSites_mono hsub) Subset.rfl)
  · intro i hi b hb hy hex
    obtain ⟨u, hu, H⟩ := hcomp i hi b hb hy hex
    rw [← h₁r]
    exact ⟨u, (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 68)).trans hM, H⟩
  · intro i hi b hb hy hl hin _ X hX hstg
    have hx := C.centre_mem_bondCells_left hi b
    obtain ⟨z, hz, hdz⟩ := stage_plateau hl hin hstg hx
    have hcell := stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hz (hdz.trans (by omega))
      (x := (C.cells i hi).centre b.2) (by simp)
    have hXY := hY.subset_of_nonempty_inter.subset_of_mem_unionSites hX hcell.2.2
      (mem_sdiff.1 (Scales.mem_bondsWithin.1 hy).1).1
    rw [← h₁r]
    exact hframe i hi b hb hy hl X hX ⟨_, hx, (hone X hX hXY _ ⟨z, hz, hdz⟩).trans_ne one_ne_zero⟩
  intro i hi b hb hy hl ho hbox _
  rw [← h₁r, ← h₂]
  exact hout.thirdConfig_average_plain (unionSites_mono hsub) hWp₂ hc₂ hc
    (hν.symm ▸ K.a₀v_pos.le) hz hp hd hb hy hl ho hbox

end CoreLean.WilsonLoop.Label.AreSmallOld
