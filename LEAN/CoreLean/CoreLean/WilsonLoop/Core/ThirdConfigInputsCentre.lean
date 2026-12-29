module

public import CoreLean.WilsonLoop.Core.ThirdConfigInputsLink
public import CoreLean.WilsonLoop.Core.ChainCentreDomainsApply

/-!
# The centre and restriction inputs to the third configuration

## Main statements

* `IsChainCentreAt.third_restriction_inputs` specialises the centre and the
  rows of `lem:third-exists` on the domain of `prop:third-configuration`.
* `HasSupportMovedMinimiser.exists_third_label_inputs` gives definedness in
  all the component frames at the complex pair by `lem:label-data-complex`.
* `IsChainCentreAt.third_real_inputs` evaluates the second map at the
  real pair with vanishing forms for the centre of the third link.
* `IsChainCentreAt.third_link_inputs` constructs the link centre from
  this output, the rows and the real comparisons.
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
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
  {Z : ℓ.ChainCentre G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "loc" => Label.labelSeqOn ℓ (StageNumbers.toBoundaryParams 𝔫) D₁
local notation "Z₁" => Label.thirdLink (ROperationParams.toOperationParams P) 𝒳
  (StageNumbers.toBoundaryParams 𝔫) D₁ Z
local notation "rad" => thirdAverageRadius
  (CubeTestParams.hr (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  (CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) C.L
local notation "args" => pairArguments h𝒳 hL 𝔫 R s 𝒵 U f H₁ H₂ H₃

variable {K : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
  {c₉ B₈ ε₀ ε a₀ a η b₀ β bᵣ : ℝ} {U₀ : GField G C.size}
  {ϑ₁ aᵥ t tΛ : ℝ} {ν : FlowNumbers} {Z₃ Z₂ : MinimiserCentre G C.toScales}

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

local notation "restriction" hK:arg => MinimiserConstants.IsMinimalOrbit.exists_restrict_minimiserAt
  hK (BackgroundFieldNumbers.B₆_nonneg Kd)
local notation "defined" =>
  DomainSeq.IsRegularCentre.exists_isComplexAxialMinimiserDefined_movedData
  (G := G) (r := 𝔫.cubeTest.r) hG₁ (Scales.L (CubeSystem.toScales C))

local notation "supp" => D₁ ⊓ Label.chainNewSupport ℓ 𝒳

/-- Inputs at a complex pair from the conclusions of
`MinimiserConstants.exists_hasThirdHypothesesOn_of_isChainCentreTerm`.
For `prop:third-configuration` with a component in the first domain, the
centred row bound at any such component controls the entire restriction.
Only numerical tests on the radii remain. -/
theorem IsChainCentreAt.third_restriction_inputs
    (hZ : h𝒳.IsChainCentreAt hL 𝔫 R D₁ Y₂ Y₃ 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε₀ ε t tΛ Z₃ Z₂ U₀ Z)
    (hK : K.IsMinimalOrbit hr₁ hG₁) (hO : 𝔫.toBoundaryParams.IsOfMinimiser K)
    (hS : HasSupportMovedMinimiser K hr₁ hG₁ Kd)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hWp : D₁ ⊆ ℓ.chainNewSupport 𝒳) (he : 0 ≤ ε)
    (hν : ν.a₀v = K.a₀v) (hav : aᵥ ≤ rad)
    (hcomp : (ℓ.componentsIn 𝒳 D₁).Nonempty)
    (H : ∀ X ∈ ℓ.componentsIn 𝒳 D₁,
      h𝒳.HasThirdHypothesesOn hL 𝔫 D₁ X (f X).old Z₁ V a₀ a η b₀ ε β bᵣ)
    (ha : 0 ≤ a) (ha' : a ≤ K.a₁v) (hac : a ≤ (restriction hK).choose)
    (haB : K.B₃ * a ≤ (defined).choose)
    (hη : 0 ≤ η) (hη' : η < Real.log 2) (hηr : η ≤ Kd.Cd * ε)
    (hηB : Kd.B₆ * η ≤ (defined).choose)
    (hc : η ≤ (restriction hK).choose)
    (hρ : (restriction hK).choose_spec.choose * η ≤ Kd.Cd * ε) :
    (loc).HasCollar supp ∧ (𝔖₁).Y ⊆ supp ∧ 0 ≤ Z.bound ∧ Z.HasSmallPolydisc ν.a₀v rad ∧
    (loc).IsMinimiserAtDefined hG₁ supp ν.a₀v Z₁ V ∧
    (𝔖₁).D'.IsRegularCentre hr₁ hG₁ (𝔖₁).Y K.a₀v K.a₁v Zr ∧
    EqOnBondsIn (𝔖₁).Y c₁ ((𝔖₁).D'.minimiserAt hG₁ (𝔖₁).Y Zr (C.complexAverages c₁)) := by
  obtain ⟨X, hX⟩ := hcomp
  have h := H X hX
  have hb := h.rows_mem.2
  rw [inter_eq_left.2 hWp] at hb
  have hKh := (restriction hK).choose_spec.choose_spec.2.1
  obtain ⟨hdef, hreg, -, hres⟩ := hZ.isThirdCentreAt.third_restriction_pair hK hO hS
    hY h1 hn hWp he hZ.star_le h ha ha' hac haB hη hη' hηr hηB (hb.trans hc)
    ((mul_le_mul_of_nonneg_left hb hKh).trans hρ)
  have hmin := (hZ.isThirdCentreAt.third_minimiserHyp hK hO hS hWp he hZ.star_le).2
  have hz : 0 ≤ Z.bound :=
    Kd.B₆_nonneg.trans_eq hZ.isThirdCentreAt.isCentreAt.bound_eq.symm
  rw [inter_eq_left.2 hWp]
  exact ⟨hmin.hasCollar, fun _ hx ↦ (mem_sdiff.1 hx).1, hz,
    hZ.hasSmallNumbers.toHasSmallPolydisc.mono hav, hν.symm ▸ hdef, hreg, hres⟩

local notation "s₀" => c₉ * ((CubeSystem.M C : ℝ)⁻¹ ^ 10)
local notation "Uᵣ" => GField.toConfig (ChainCentre.base Z)
local notation "Aᵣ" => pairArguments h𝒳 hL 𝔫 R s₀ 𝒵 Uᵣ f 0 0 0
local notation "Vn" => Data.averages hr₁ (ChainCentre.base Z) n
local notation "labSize" => IsSmallOld.exists_pairLabelData_eq K hr₁ hG₁
local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))

local notation "base₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (Label.supportPlus ℓ) D₁ D₂ D₃ Z Aᵣ
local notation "base₂" => secondConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (Label.supportPlus ℓ) D₂ D₃ Z Aᵣ
local notation "real₁" => GField.toConfig (ChainCentre.field₁ Z)
local notation "real₂" => GField.toConfig (ChainCentre.field₂ Z)

variable {F : ThirdSurfaceFields N C} {τ Cfl Cl e cg ϑf M : ℝ} {Cβ : ℝ → ℝ}
  {J₂ : LinkArgument N C.toScales} {A₂ : Form1 N C.size}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {B : FlowBase N C.toScales} {A₀ y₃ : Form1 N C.size}
  {u₀ k₃ h υ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {χ₂ : Site C.size → ℝ} {ar ηr tI ϑ ϑcol ς C₂₈ : ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}
  {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {k₂ g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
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
local notation "h₀₃" => secondReference h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃ h₀
  (ThirdSurfaceFields.v F)
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "J" => FlowArgument.mk (LinkArgument.toFlowBase J₂) A₂ E
local notation "ref" => thirdReference h𝒳 hL h₀₃ (ThirdSurfaceFields.v F)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "pre" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config (FlowArgument.toFlowBase J))
local notation "cost" => (1 + Cfl * s) * τ + Cfl * s

local notation "Vr" => pairThirdData h𝒳 hL 𝔫 R s₀ 𝒵 f Uᵣ 0 0 0 D₁ D₂ D₃ Z
/-- The centre used by `IsSecondOutput.third_configuration_cells`.
Use the real second configuration and its flow at the pair of the
reference field, and the rows of `lem:third-exists` at that same pair.
The real comparisons are those of `prop:third-configuration` before
the refinement is identified with the minimiser. -/
theorem IsChainCentreAt.third_link_inputs
    (hZ : h𝒳.IsChainCentreAt hL 𝔫 R D₁ Y₂ Y₃ 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε₀ ε t tΛ Z₃ Z₂ U₀ Z)
    (hK : K.IsMinimalOrbit hr₁ hG₁) (hO : 𝔫.toBoundaryParams.IsOfMinimiser K)
    (hS : HasSupportMovedMinimiser K hr₁ hG₁ Kd)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hWp : D₁ ⊆ ℓ.chainNewSupport 𝒳) (he : 0 ≤ ε)
    (hν : ν.a₀v = K.a₀v) (hν' : ν.a₁v = K.a₁v)
    (hD : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃) (havr : aᵥ ≤ rad)
    (hne : (ℓ.componentsIn 𝒳 D₁).Nonempty)
    (H : ∀ X ∈ ℓ.componentsIn 𝒳 D₁,
      h𝒳.HasThirdHypothesesOn hL 𝔫 D₁ X (f X).old Z₁ Vr a₀ ar ηr b₀ ε β bᵣ)
    (har : 0 ≤ ar) (har' : ar ≤ K.a₁v) (hac : ar ≤ (restriction hK).choose)
    (haB : K.B₃ * ar ≤ (defined).choose)
    (hηr : 0 ≤ ηr) (hηr' : ηr < Real.log 2) (hηc : ηr ≤ Kd.Cd * ε)
    (hηB : Kd.B₆ * ηr ≤ (defined).choose) (hc : ηr ≤ (restriction hK).choose)
    (hρ : (restriction hK).choose_spec.choose * ηr ≤ Kd.Cd * ε)
    (hav : (loc).AveragesAgree hr₁ D₁ Z.base) (hav₂ : (loc).AveragesAgree hr₁ D₁ Z.field₂)
    (h𝔫 : 𝔫.MinimiserSetting K hr₁ hG₁ mc)
    (hstar : Kd.Cd' * (2 * P.aStar) ≤ K.a₁v) (hsize : 2 * P.aStar ≤ (labSize).choose)
    (hB : ∀ X ∈ ℓ.componentsIn 𝒳 D₁, ∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ (labSize).choose)
    (houter : ∀ X ∈ ℓ.componentsIn 𝒳 D₁,
      ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X), C.complexAverages Uᵣ n b.1 b.2 =
          (Vn).toConfig b.1 b.2)
    (hsmall : K.B₃ * ε ≤
      (DomainSeq.exists_averagesAgree_of_restrict_eq_axialMinimiser hr₁ C.L).choose)
    (h₂ : base₂ = real₂)
    (hout : h𝒳.IsSecondOutput hL 𝔫 ν Y₃ Y₂ Z₂ Z ℓ.supportPlus Cfl Cl e C₂₈ ϑcol ϑf ϑ cg Cβ
      t τ ς B 𝔄 Aᵣ h₀ F.v A₀ F.θ u₀ y₃ k₃ χ₂ J₂ h A₂ E υ y₂ g₂ k₂)
    (hv : ∀ x, F.v x ∈ G.carrier)
    (hη : 0 ≤ η) (hs : 8 * η ≤ 1 / 16)
    (hlog : η ≤ (exists_bondRows_mem_lieC G).choose)
    (hsup : 64 * η ≤ (G.exists_isMoveOn_of_mem_sup).choose) (ht : 128 * η ≤ ϑf)
    (herr : ∀ x ∈ (𝔖₁).Y, ‖((h₁ * (ref)⁻¹) (bc (𝔖₁).D'.toDomSeq x) : Mat) - 1‖ ≤ η)
    (hU : IsReferenceField 𝔖₁ hG₁ t U₁)
    (ht' : t ≤ (moves).choose)
    (ha : 0 ≤ a) (ht₀ : 0 ≤ tI) (hst : a + tI ≤ (moves).choose)
    (hm : (moves).choose_spec.2.choose * (a + tI) ≤ η)
    (hsub : Y₁ ⊆ Y₂)
    (hsource : ∀ x ∈ (𝔖₂).Y, (𝔖₂).weightedUnitNorm ν.rate ((U₂).extend 1).toConfig (J).move x +
      (𝔖₂).dataNorm ν.rate (J).exponent x ≤ s)
    (hcost : cost ≤ a) (hpre : W₂ = pre)
    (hI : ∀ b ∈ bondsIn (𝔖₁).Y, (inner₁) b.1 b.2 ∈ G.lieC ∧
      ℓ.toDomainSeq.spacingAt b.2 * ‖(inner₁) b.1 b.2‖ ≤ tI)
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
  obtain ⟨-, -, -, hp, hdef, hreg, -⟩ := hZ.third_restriction_inputs
    hK hO hS hY h1 hn hWp he hν havr hne H har har' hac haB hηr hηr' hηc hηB hc hρ
  rw [show supp = D₁ from inter_eq_left.2 hWp, hν] at hdef
  have hWp₂ : (𝔖₂).Y ⊆ ℓ.supportPlus := h𝒳.sdiff_chainNbhd_subset_supportPlus
    ((unionSites_mono hD.second_subset_first).trans hD.subset_union_treatedRegion)
  have hc₂ := (hK.minimiserHyp_secondSetting h𝔫.toUsesMinimiserConstants
    hO.R₂_mul_M₁_le h𝒳 hL h1 hn hD.second.isConn hD.second.subset_of_nonempty_inter).hasCollar
  obtain ⟨X, hX⟩ := hne
  have hρ' : ν.radius ≤ Kd.Cd * ε := hZ.isFirstCentre.radius_le.trans_eq
    hZ.isThirdCentreAt.isCentreAt.radius_eq
  have hbd : Kd.B₆ = ν.bound :=
    hZ.isThirdCentreAt.isCentreAt.bound_eq.symm.trans hZ.isFirstCentre.bound_eq
  exact hZ.isThirdCentreAt.third_link_centre_pair («J» := J) («h₀₃» := h₀₃) (F := F)
    (W₂ := W₂) hK hO hS hY h1 hn hWp he hZ.star_le
    hν hν' hreg hρ' hbd hav hav₂ h𝔫 hstar hsize hB houter (H X hX).averages_refinement hsmall
    h₂ hout.secondConfig hWp₂ hc₂ hp hdef rfl hv (secondReference_mem hv)
    hη hs hlog hsup ht herr hU (hZ.isFirstCentre.nonneg hD.first.isConn.nonempty) ht'
    ha ht₀ hst hm hsub hout.collarFlow hsource hcost hpre hI hout.frame.isHoleCutoff
    hu hw hχ hone hcomp hM hframe

end CoreLean.WilsonLoop.Label.AreSmallOld

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}

/-- The label inputs of `prop:third-configuration` at the pair, with
the constants chosen as for the data moves in `lem:third-exists`.
The same centre supplies both the real label and the chart for each
component of the first domain. -/
theorem HasSupportMovedMinimiser.exists_third_label_inputs
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc₁₄ : 0 < c₁₄) (hC₂₄ : 1 ≤ C₂₄)
    (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄) :
    ∃ Kc Cτ c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cτ ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c > (0 : ℝ),
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesAxialOrMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳},
      P.aStar = a → ∀ {ε rc α τ : ℝ},
      IsWilsonMoveSmall C n P.toOperationParams c₁₀ c Kc C₂₄ Cτ ε rc α τ →
      ∀ {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Y : Finset (Site C.size)},
      (C.pi n ℓ.ord_le).unionSites Y₁ ⊆ Y →
      ∀ {U₀ : GField G C.size} {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {Z : ℓ.ChainCentre G},
      ∀ {ν : FlowNumbers} {ϑ₁ aᵥ εs t tΛ : ℝ} {Z₃ Z₂ : MinimiserCentre G C.toScales},
      h𝒳.IsChainCentreAt hL 𝔫 R ((C.pi n ℓ.ord_le).unionSites Y₁) Y₂ Y₃ 𝒵 f
        K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs t tΛ Z₃ Z₂ U₀ Z →
      (∀ X (hX : X ∈ ℓ.componentsIn 𝒳 ((C.pi n ℓ.ord_le).unionSites Y₁)), ∀ i (hi : i ≤ C.k),
        ∀ b ∈ (h𝒳 X (Label.mem_componentsIn.1 hX).1).boxBonds hL i hi,
          (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ c) →
      (∀ X ∈ ℓ.componentsIn 𝒳 ((C.pi n ℓ.ord_le).unionSites Y₁),
        ∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ c) →
      ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size}
        {F : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' F →
      (∀ m ≤ n, bd.plaq m ≤ α) → (∀ m ≤ n, bd.form m ≤ τ) →
      ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ →
        h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε (Data.averages 𝔫.cubeTest.hr U₀ n) ∧
        (h𝒳 X hX).IsLabelDataDefined hL 𝔫 (𝒵.label X)
          ((h𝒳 X hX).lastStageData hL 𝔫 (C.complexAverages q.toConfig n)
            (ℓ.boxPairReferenceAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (𝒵.box X)
              (C.complexAverages q.toConfig n)) (f X).box (f X).old.toComplex)
          ((f X).starForms ℓ X) := by
  obtain ⟨cA, Cτ, hcA, -, HA⟩ :=
    Label.AreSmallOld.exists_averages_on_of_isLayerPairRep (N := N) hr hG L
  obtain ⟨Kc, _, c₀, hKc, -, hc₀, H⟩ := hS.exists_isMovedConfig_labelConfig hK hMc hc₁₄ hC₂₄ hbox
  refine ⟨Kc, max 1 Cτ, c₀, hKc, le_max_left _ _, hc₀, fun a ha ha₀ ↦ ?_⟩
  obtain ⟨c, hc, H⟩ := H a ha ha₀
  refine ⟨min (min c c₀) cA, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 hPa ε rc α τ hsm Y₁ Y₂ Y₃ Y hY U₀ U hU R f 𝒵 Z ν
    ϑ₁ aᵥ εs t tΛ Z₃ Z₂ hZ hB hA βd Br bd q A' F hq hbα hbτ X hX hXY
  have hm : X ∈ ℓ.componentsIn 𝒳 ((C.pi n ℓ.ord_le).unionSites Y₁) :=
    Label.mem_componentsIn.2 ⟨hX, CubeGrid.unionSites_mono hXY⟩
  have hlabel := hZ.isThirdCentreAt.label X hm
  refine ⟨hlabel, ?_⟩
  have hbox₀ := hsm.box_le
  have hlab := hsm.labelMoveSize_le
  simp only [le_min_iff] at hbox₀ hlab hB hA
  have hC₂₄' : 0 ≤ C₂₄ := zero_le_one.trans hC₂₄
  have hrc := hsm.rc_pos
  have hεA : ε ≤ cA := (le_mul_of_one_le_left (hrc.le.trans hsm.rc_le)
    (one_le_mul_of_one_le_of_one_le hC₂₄ (one_le_pow₀ C.one_le_cast_M))).trans hbox₀.2
  have hτ : τ ≤ rc :=
    (le_mul_of_one_le_left hsm.form_nonneg (le_max_left 1 Cτ)).trans hsm.form_le
  have hCτ : Cτ * τ ≤ rc :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hsm.form_nonneg).trans hsm.form_le
  have hα := le_mul_of_one_le_left hsm.plaq_nonneg
    (one_le_pow₀ (n := 2) (show (1 : ℝ) ≤ C.L by exact_mod_cast C.L_pos))
  have hαε := hsm.plaq_le
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨hcomp, -⟩ := HA rfl h𝔟 hK h𝒳 hL hU hq hsm.plaq_nonneg (by linarith) hsm.form_nonneg
    (hτ.trans (hsm.rc_le.trans hεA)) hbα hbτ
  have hin := hcomp X hX ((CubeGrid.unionSites_mono hXY).trans hY)
  exact (H h𝔫 h𝔱 hPa hrc hsm.rc_le hsm.pow_mul_le hsm.pow_mul_R_le hbox₀.1.2
    (hin.1.mono (by linarith)) (fun i hi b hb ↦
      ⟨(hB X hm i hi b hb).1, (hB X hm i hi b hb).2.1.2⟩)
    (fun m hm' ↦ (hA X hm m hm').1.2) hlabel hlab.1.1
    (hin.2.mono (fun _ hb ↦ (Scales.mem_outerBonds.1 hb).1) hCτ)).1

namespace Label.AreSmallOld

open Blocks CubeGrid RetainedGauge

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ : Finset (Site C.size)} {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {Z : ℓ.ChainCentre G} {U₀ : GField G C.size} {ν : FlowNumbers}
  {Z₃ Z₂ : MinimiserCentre G C.toScales}
  {ϑ₁ aᵥ t tΛ τ₀ ε εs ς ϑ₁' ϑ₄ ρ B₆ C₃ Cfl Cl e C₂₈ ϑcol ϑf ϑ cg : ℝ} {Cβ : ℝ → ℝ}
  {B : FlowBase N C.toScales} {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "s₀" => c₉ * ((CubeSystem.M C : ℝ)⁻¹ ^ 10)
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "W₀" => expMul (C.spacing 0 : ℂ) (FlowBase.form B)
  (GField.toConfig (ChainCentre.base Z))
local notation "Bᵣ" => FlowBase.mk W₀ (FlowBase.form B) (FlowBase.gauge B)
local notation "Aᵣ" => pairArguments h𝒳 hL 𝔫 R s₀ 𝒵
  (GField.toConfig (ChainCentre.base Z)) f 0 0 0
local notation "𝔄ᵣ" => -(FlowBase.form B)
local notation "ϑbox" => C₂₄ * (CubeSystem.M C : ℝ) ^ 7 * ε
local notation "e₃" => 32000 * B₈ * (CubeSystem.M C : ℝ) ^ 7 * ε
local notation "base" => exists_firstConfig_secondConfig_base (G := G) hr L

variable {χ₂ : Site C.size → ℝ}
  {y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size}
  {k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size →
    (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A₀ : Form1 N C.size} {θ : Site C.size → ℝ}
  {𝒜 : LinkArgument N C.toScales → Form1 N C.size}
  {E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {υ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {y₂ : FlowArgument N C.toScales → Form1 N C.size}
  {g₂ : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "y" => y₃ Bᵣ 𝔄ᵣ 0
local notation "k" => k₃ Bᵣ 𝔄ᵣ 0
local notation "J" => secondPairArgument ℓ P 𝒳 𝔫 R s₀ (BodyCentre.box 𝒵) Y₂ v A₀ θ Bᵣ g₀ Aᵣ y k
local notation "h" => secondPairTransform ℓ P 𝒳 𝔫 R s₀ (BodyCentre.box 𝒵) v Aᵣ k
local notation "J₂" => FlowArgument.mk (LinkArgument.toFlowBase J) (𝒜 J) (E J)

/-- The second output and its input at the real pair of `def:chain-pair`
for the proof of `prop:third-configuration`. The maps are those in the
term version of `lem:third-exists`. No choice of a second output at the
centre, or equality with the field of the centre, is assumed. -/
theorem IsChainCentreAt.third_real_inputs
    (hZ : h𝒳.IsChainCentreAt hL 𝔫 R Y₁ Y₂ Y₃ 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs t tΛ Z₃ Z₂ U₀ Z)
    (hK : K.IsMinimalOrbit hr hG) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc) (hL₀ : 0 < L)
    (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v)
    (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hD : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃)
    (hδ : 0 ≤ ν.rate) (hB₈ : 1 ≤ B₈) (hC₂₄ : 0 ≤ C₂₄) (hε : 0 ≤ ε)
    (ht : t ≤ (exists_isArgument_base hr hG hL₀).choose)
    (ht' : t ≤ (base).choose) (ha : aᵥ ≤ (base).choose)
    (hB : h𝒳.IsCentreBase hL 𝔫 R s₀ ν Y₃ Y₂ 𝒵.box Z Z₃ Z₂ hr c₉ B₈ ρ B₆ C₃ t τ₀ ε B g₀)
    (hmap : h𝒳.IsSecondOutputMap hL 𝔫 R s₀ ν Y₃ Y₂ 𝒵.box Z₃ Z₂ Z ℓ.supportPlus hr
      c₉ B₈ ρ B₆ C₃ t tΛ ε ϑ₁' ϑbox e₃ ϑ₄ Cfl Cl e C₂₈ ϑcol ϑf ϑ cg Cβ
      χ₂ y₃ k₃ h₀ v A₀ θ 𝒜 E υ y₂ g₂)
    (hs : t + 2 * τ₀ + tΛ + (C₂₄ + 32000 * B₈) * (C.M : ℝ) ^ 7 * ε ≤ ς)
    (hς : ς ≤ ϑ₁') (hM : C.M * ς ≤ ϑ₄) :
    h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus D₂ D₃ Z Aᵣ = Z.field₂.toConfig ∧
    h𝒳.IsRealArgument hL 𝔫 Y₃ Y₂ Bᵣ g₀ 𝔄ᵣ Aᵣ ∧
    h𝒳.IsSecondArgument hL 𝔫 R s₀ ν Y₃ Y₂ 𝒵.box Z₂ Z t τ₀ tΛ ϑbox e₃ ς Bᵣ g₀ 𝔄ᵣ Aᵣ k ∧
    h𝒳.IsSecondOutput hL 𝔫 ν Y₃ Y₂ Z₂ Z ℓ.supportPlus Cfl Cl e C₂₈ ϑcol ϑf ϑ cg Cβ t τ₀ ς
      Bᵣ 𝔄ᵣ Aᵣ h₀ v A₀ θ (ℓ.referenceTransform P 𝒳 𝔫 R s₀ 𝒵.box Z.base.toConfig)
      y k χ₂ J h (𝒜 J) (E J) (υ J) (y₂ J₂) (g₂ J₂) (h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g₂ J h) := by
  have hz := hZ.isFirstCentre
  obtain ⟨ϑ₀, A₀', A', A, hA⟩ := hB.exists_isFirstArgument
  obtain ⟨h₁, h₂, hr'⟩ := (exists_isArgument_base hr hG hL₀).choose_spec.2
    (𝒵 := 𝒵) (f := f) hK hMc hδ hB₈ hC₂₄ h𝔫 h1 hn hD hε ht hz hA hB.isRealSecondBase
    hB.form_mem hB.gauge_mem hZ.tΛ_nonneg hs hς
  refine ⟨?_, hr', h₂ k, hmap h₁ (h₂ k) hM _ _ rfl rfl⟩
  have hmin := hK.minimiserHyp_firstSetting h𝔫
    ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hL₀)).trans hMc) h𝒳 hL Y₃
  rw [← hν₀, ← hν₁] at hmin
  have reg := Set.mem_of_eq_of_mem hz.isRegularCentre.restrict_field
    (hmin.toMinimiserUniquenessHyp.isMinimal_axialMinimiser
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG)
        hz.isRegularCentre.isRegularData).1.1
  have hw := (unionSites_mono hD.second_subset_first).trans hD.subset_union_treatedRegion
  exact ((base).choose_spec.2 (𝒵 := 𝒵) (f := f) h𝔫.L_eq h𝔫.r_eq hD
    (hz.nonneg hD.first.isConn.nonempty) ht' hz 0).2 hZ.isSecondCentre
    (h𝒳.sdiff_chainNbhd_subset_supportPlus hw) (hν₀ ▸ K.a₀v_pos.le)
    (hZ.hasSmallNumbers.a₀v_le.trans ha) reg

end Label.AreSmallOld

end CoreLean.WilsonLoop
