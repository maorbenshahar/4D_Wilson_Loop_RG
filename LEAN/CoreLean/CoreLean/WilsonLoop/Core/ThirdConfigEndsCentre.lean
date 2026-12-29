module

public import CoreLean.WilsonLoop.Core.ThirdConfigInputsCentre

/-!
# The real averages and the radii of the third configuration

## Main statements

* `IsChainCentreAt.third_config_at_centre` evaluates the third minimiser at the real pair.
* `IsChainCentreAt.third_boundary_average` compares the two fields on the boundary bonds.
* `IsChainCentreAt.third_restriction_of_rows` gives restriction under uniform size tests.

In `prop:third-configuration` use the reference field on `Y₃^∼` for the
averages of the base. The second minimiser is needed only on the bonds added
by localisation. Its continuation into the holes need not be regular there.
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
  {c₉ B₈ ε₀ ε a₀ η b₀ β bᵣ : ℝ} {U₀ : GField G C.size}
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

local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "avgSize" => exists_fieldAverage_extend_eq_complexAverage hr₁
  (Scales.L (CubeSystem.toScales C))

/-- The reference field on the enlarged first domain gives the comparison
both on rows of the localisation and at the top of the treated components. -/
theorem IsChainCentreAt.third_base_averages
    (hZ : h𝒳.IsChainCentreAt hL 𝔫 R D₁ Y₂ Y₃ 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε₀ ε t tΛ Z₃ Z₂ U₀ Z)
    (hD : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃) (hsub : D₁ ⊆ D₂)
    (hc : (loc).HasCollar D₁) (ht : t ≤ (avgSize).choose) :
    (loc).AveragesAgree hr₁ D₁ Z.base ∧
    ∀ X ∈ ℓ.componentsIn 𝒳 D₁,
      ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X), C.complexAverages Uᵣ n b.1 b.2 =
          (Vn).toConfig b.1 b.2 := by
  have hW : D₁ ⊆ (𝔖₃).X :=
    (hsub.trans (unionSites_mono hD.second_subset_first)).trans (𝔖₃).Y_subset_X
  have H {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
      (hb : b ∈ C.bondsMeeting i hi ((𝔖₃).D.Ω i)) (hw : C.bondCells hi b ⊆ D₁) :
      C.complexAverage i hi Z.base.toConfig b.1 b.2 =
        (fieldAverage C.toScales hr₁ i hi Z.base b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
    have he := (avgSize).choose_spec.2 rfl (𝔖₃).D C.two_mul_L_le_mul_pow_eM hG₁
      (hZ.isFirstCentre.nonneg hD.first.isConn.nonempty) ht
      hZ.isFirstCentre.isReferenceField.mem_regularFields rfl Z.base hi b hb (hw.trans hW)
    rw [SupportField.extend_restrict] at he
    exact he.symm
  constructor
  · intro i hi b hb hy
    refine H (Scales.bondsMeeting_mono ?_
      (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb).1)) ?_
    · exact (DomainSeq.localisedSeq_Ω_subset i).trans
        ((h𝒳.Ω_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ i))
    · exact hc.containsLayerBlocks
        (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _))
        i hi b hb (Scales.mem_bondsWithin.1 hy).1 (Scales.mem_bondsWithin.1 hy).2
  · intro X hX b hb
    obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 (Scales.mem_outerBonds.1 hb).1
    have hm := h𝒳.unionSites_subset_chainNewSeq_Ω hL (mem_componentsIn.1 hX).1
    exact Scales.complexAverages_toConfig_apply (H (hi := ℓ.ord_le) (b := b)
      (Scales.mem_bondsMeeting.2 (.inl (hm hx)))
      ((C.bondCells_subset ℓ.ord_le (isUnion_cells_unionSites ℓ X) hx hy).trans
        (mem_componentsIn.1 hX).2))

/-- The comparison for the second minimiser on every bond added to the
label by localisation. Both cells lie in the second minimisation domain,
where regularity follows from minimality. -/
theorem IsChainCentreAt.third_second_average
    (hZ : h𝒳.IsChainCentreAt hL 𝔫 R D₁ Y₂ Y₃ 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε₀ ε t tΛ Z₃ Z₂ U₀ Z)
    (hK : K.IsMinimalOrbit hr₁ hG₁) (hO : 𝔫.toBoundaryParams.IsOfMinimiser K)
    (h𝔫 : 𝔫.MinimiserSetting K hr₁ hG₁ mc)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hν : ν.a₀v = K.a₀v) (hν' : ν.a₁v = K.a₁v)
    (hD : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃)
    {Y : Finset (Site C.size)} (hY : ℓ.IsChainDomains 𝔫.toBoundaryParams 𝒳 D₁ D₂ D₃ Y)
    (hc : (loc).HasCollar D₁) (ha : aᵥ ≤ (avgSize).choose)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (loc).layerBonds i hi) (hy : b ∈ C.bondsWithin i hi D₁)
    (hbℓ : b ∉ ℓ.toDomainSeq.layerBonds i hi) :
    C.complexAverage i hi Z.field₂.toConfig b.1 b.2 =
      (fieldAverage C.toScales hr₁ i hi Z.field₂ b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  have hmin := hK.minimiserHyp_secondSetting h𝔫.toUsesMinimiserConstants
    hO.R₂_mul_M₁_le h𝒳 hL h1 hn hD.second.isConn hD.second.subset_of_nonempty_inter
  rw [← hν, ← hν'] at hmin
  have hreg := hZ.isSecondCentre.isRegularCentre
  have reg := Set.mem_of_eq_of_mem hreg.restrict_field
    (hmin.toMinimiserUniquenessHyp.isMinimal_axialMinimiser
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) hreg.isRegularData).1.1
  have hcells := hc.containsLayerBlocks
    (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _))
    i hi b hb (Scales.mem_bondsWithin.1 hy).1 (Scales.mem_bondsWithin.1 hy).2
  have hd := bondCells_subset_boundaryLayer_of_mem_layerBonds_labelSeqOn hL 𝔫.one_le_eMc
    hb hbℓ hcells
  have hx {x} (h : x ∈ C.bondCells hi b) := forall_notMem_componentInterior_of_mem_boundaryStrip
    hL hY.unionSites_subset (boundaryLayer_subset_boundaryStrip (mem_inter.1 (hd h)).1)
  have hW : C.bondCells hi b ⊆ (𝔖₂).Y := fun _ h ↦ mem_sdiff.2
    ⟨hY.subset₁₂ (hcells h), h𝒳.notMem_chainNbhd_of_forall_notMem (hx h) (by decide)⟩
  have hm : b ∈ C.bondsMeeting i hi ((𝔖₂).D'.Ω i) := by
    have h := C.centre_mem_bondCells_left hi b
    refine Scales.mem_bondsMeeting.2 (.inl ?_)
    exact (h𝒳.mem_outerSeqOn_Ω_iff_labelSeqOn_of_forall_notMem hL 𝔫.toBoundaryParams
      (Y := D₂) (hx h) i).2 ((mem_labelSeqOn_Ω_iff_of_distGE_compl hL 𝔫.toBoundaryParams
        (hY.distGE (by omega)) (hcells h) i).2 (mem_inter.1 (hd h)).2)
  have he := (avgSize).choose_spec.2 rfl (𝔖₂).D' hmin.two_mul_L_le hG₁
    (hν ▸ K.a₀v_pos.le) (hZ.hasSmallNumbers.a₀v_le.trans ha) reg rfl
    (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).field
    hi b hm hW
  rw [SupportField.extend_restrict] at he
  exact he.symm

/-- At the real reference pair the third configuration equals its centre.
Use the second configuration at this same pair (as in
`IsChainCentreAt.third_real_inputs`). No comparison for the continuation of
the second minimiser inside a hole is required. -/
theorem IsChainCentreAt.third_config_at_centre
    (hZ : h𝒳.IsChainCentreAt hL 𝔫 R D₁ Y₂ Y₃ 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε₀ ε t tΛ Z₃ Z₂ U₀ Z)
    (hK : K.IsMinimalOrbit hr₁ hG₁) (hO : 𝔫.toBoundaryParams.IsOfMinimiser K)
    (h𝔫 : 𝔫.MinimiserSetting K hr₁ hG₁ mc)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hν : ν.a₀v = K.a₀v) (hν' : ν.a₁v = K.a₁v)
    (hD : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃)
    {Y : Finset (Site C.size)} (hY : ℓ.IsChainDomains 𝔫.toBoundaryParams 𝒳 D₁ D₂ D₃ Y)
    (hS : HasSupportMovedMinimiser K hr₁ hG₁ Kd)
    (hWp : D₁ ⊆ ℓ.chainNewSupport 𝒳) (he : 0 ≤ ε)
    (ht : ϑ₁ ≤ (avgSize).choose) (ha : aᵥ ≤ (avgSize).choose)
    (hstar : Kd.Cd' * (2 * P.aStar) ≤ K.a₁v) (hsize : 2 * P.aStar ≤ (labSize).choose)
    (hB : ∀ X ∈ ℓ.componentsIn 𝒳 D₁, ∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ (labSize).choose)
    (h₂ : base₂ = real₂) : base₁ = real₁ := by
  obtain ⟨hreg, hmin⟩ :=
    hZ.isThirdCentreAt.third_minimiserHyp hK hO hS hWp he hZ.star_le
  obtain ⟨hav, hout⟩ := hZ.third_base_averages hD hY.subset₁₂ hmin.hasCollar (hZ.t_le.trans ht)
  have hdata := fun X hX ↦ (hZ.isThirdCentreAt.labelData_base hS h𝔫 hO.L_mul_R₂_mul_M₁_le
    hstar hsize hX (hB X hX) (hout X hX)).1
  unfold chainNewSupport at hWp
  rw [thirdConfig, h₂, inter_eq_left.2 hWp]
  refine DomainSeq.linkMinimiser_centre (D := ℓ.toDomainSeq) hreg.isBase ?_
  intro i hi b hb hw
  rw [show (Z₁).data = ℓ.toDomainSeq.realLinkData hr₁
    (Z.realLabelData P.toOperationParams 𝒳 hr₁ D₁) Z.field₂ from rfl]
  by_cases h : b ∈ ℓ.toDomainSeq.layerBonds i hi
  · rw [DomainSeq.linkData_of_mem hi h, DomainSeq.realLinkData, Data.piecewise_apply_of_mem hi h]
    refine Eq.trans ?_ (Z.pairLabelData_arguments_apply (hav i hi b hb hw))
    unfold ChainCentre.pairLabelData gluedLabelData
    split
    · rfl
    refine Function.piecewiseFamily_congr (fun X hX ↦ ?_) (fun _ ↦ rfl)
    rw [hdata X hX.1]
    rfl
  · rw [DomainSeq.linkData_of_notMem hi h, show (Aᵣ).form₁ = 0 from rfl,
      DomainSeq.gaugedMove_zero, DomainSeq.realLinkData, Data.piecewise_apply_of_notMem hi h,
      Data.averages_apply_of_le _ _ hi]
    exact hZ.third_second_average hK hO h𝔫 h1 hn hν hν' hD hY hmin.hasCollar ha hb hw h

private theorem exists_restriction_tests {r v A b D d B H R : ℝ}
    (hr : 0 < r) (hv : 0 < v) (hA : 0 < A) (hb : 0 ≤ b) (hD : 0 < D) (hd : 0 < d)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hR : 0 < R) :
    ∃ c > (0 : ℝ), c ≤ r ∧ c ≤ v ∧
      ∀ {a η ε : ℝ}, 0 ≤ ε → a ≤ c → η ≤ c → η ≤ c * ε →
      a ≤ A ∧ a ≤ R ∧ b * a ≤ D ∧ η < Real.log 2 ∧ η ≤ d * ε ∧
      B * η ≤ D ∧ η ≤ R ∧ H * η ≤ d * ε := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨c, hc, hcr, hcv, ha, hR', hb', hl', hd', hB', hH'⟩ :
      ∃ c > (0 : ℝ), c ≤ r ∧ c ≤ v ∧ c ≤ A ∧ c ≤ R ∧ b * c ≤ D ∧ c ≤ Real.log 2 / 2 ∧
        c ≤ d ∧ B * c ≤ D ∧ H * c ≤ d := by
    simpa using exists_pos_forall_mul_le [(1, r), (1, v), (1, A), (1, R), (b, D),
      (1, Real.log 2 / 2), (1, d), (B, D), (H, d)] (by simp [hr, hv, hA, hR, hD, hl, hd])
  refine ⟨c, hc, hcr, hcv, fun he ha' hη hη' ↦ ⟨ha'.trans ha, ha'.trans hR',
    (mul_le_mul_of_nonneg_left ha' hb).trans hb', hη.trans_lt (hl'.trans_lt (by linarith)),
    hη'.trans (mul_le_mul_of_nonneg_right hd' he),
    (mul_le_mul_of_nonneg_left hη hB).trans hB', hη.trans hR',
    (mul_le_mul_of_nonneg_left hη' hH).trans ?_⟩⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hH' he

section

variable {r : ℝ} {L : ℕ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Km : MinimiserConstants G r L}

local notation "defSize" =>
  DomainSeq.IsRegularCentre.exists_isComplexAxialMinimiserDefined_movedData
    (G := G) (r := r) hG L

/-- The restriction threshold before the lattice and stage numbers are chosen.
It specialises to the threshold in `prop:third-configuration` by definition. -/
theorem exists_third_restriction_size_of_minimiser
    (hK : Km.IsMinimalOrbit hr hG) :
    ∃ c > (0 : ℝ), c ≤ thirdAverageRadius hr hG L ∧
      c ≤ (exists_fieldAverage_extend_eq_complexAverage hr L).choose ∧
      ∀ {a η ε : ℝ}, 0 ≤ ε → a ≤ c → η ≤ c → η ≤ c * ε →
      a ≤ Km.a₁v ∧ a ≤ (restriction hK).choose ∧ Km.B₃ * a ≤ (defSize).choose ∧
      η < Real.log 2 ∧ η ≤ Kd.Cd * ε ∧ Kd.B₆ * η ≤ (defSize).choose ∧
      η ≤ (restriction hK).choose ∧ (restriction hK).choose_spec.choose * η ≤ Kd.Cd * ε := by
  exact exists_restriction_tests (thirdAverageRadius_pos hr hG L)
    (exists_fieldAverage_extend_eq_complexAverage hr L).choose_spec.1
    Km.a₁v_pos Km.B₃_nonneg (defSize).choose_spec.1 Kd.Cd_pos Kd.B₆_nonneg
    (restriction hK).choose_spec.choose_spec.2.1 (restriction hK).choose_spec.choose_spec.1

end

/-- A uniform choice of the smallness tests for restriction in
`prop:third-configuration`. The two bounds on the row radius distinguish
the absolute tests from the tests relative to the radius of the centre.
In particular the choice works at the row and data sizes of
`MinimiserConstants.exists_hasThirdHypothesesOn_of_isChainCentreTerm`
when its free parameters satisfy these tests. -/
theorem exists_third_restriction_size
    (hK : K.IsMinimalOrbit hr₁ hG₁) :
    ∃ c > (0 : ℝ), c ≤ rad ∧ c ≤ (avgSize).choose ∧
      ∀ {a η ε : ℝ}, 0 ≤ ε → a ≤ c → η ≤ c → η ≤ c * ε →
      a ≤ K.a₁v ∧ a ≤ (restriction hK).choose ∧ K.B₃ * a ≤ (defined).choose ∧
      η < Real.log 2 ∧ η ≤ Kd.Cd * ε ∧ Kd.B₆ * η ≤ (defined).choose ∧
      η ≤ (restriction hK).choose ∧ (restriction hK).choose_spec.choose * η ≤ Kd.Cd * ε := by
  exact exists_third_restriction_size_of_minimiser (Kd := Kd) hK

local notation "sizeAt" hK:arg => Exists.choose (exists_third_restriction_size (Kd := Kd) hK)

/-- Restriction at a pair from the centre and the rows returned together by
`MinimiserConstants.exists_hasThirdHypothesesOn_of_isChainCentreTerm`.
This gives the two collars, the polydisc, definedness, regularity and the
restriction identity of the third pair inputs on a domain meeting a component.
The centre size bounds `ν.a₀v` from above, so it is tested against the
average radius independently of the data threshold (at most `K.a₁v`). -/
theorem IsChainCentreAt.third_restriction_of_rows
    (hZ : h𝒳.IsChainCentreAt hL 𝔫 R D₁ Y₂ Y₃ 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε₀ ε t tΛ Z₃ Z₂ U₀ Z)
    (hK : K.IsMinimalOrbit hr₁ hG₁) (hO : 𝔫.toBoundaryParams.IsOfMinimiser K)
    (hS : HasSupportMovedMinimiser K hr₁ hG₁ Kd)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hWp : D₁ ⊆ ℓ.chainNewSupport 𝒳) (he : 0 ≤ ε)
    (hν : ν.a₀v = K.a₀v) (hav : aᵥ ≤ rad)
    (hcomp : (ℓ.componentsIn 𝒳 D₁).Nonempty)
    (H : ∀ X ∈ ℓ.componentsIn 𝒳 D₁,
      h𝒳.HasThirdHypothesesOn hL 𝔫 D₁ X (f X).old Z₁ V a₀ (2 * P.aStar) η b₀ ε β bᵣ)
    (ha : 2 * P.aStar ≤ sizeAt hK) (hη : 0 ≤ η)
    (hη' : η ≤ sizeAt hK) (hηr : η ≤ sizeAt hK * ε) :
    (𝔖₁).D'.HasCollar (𝔖₁).Y ∧ (loc).HasCollar supp ∧ (𝔖₁).Y ⊆ supp ∧
    0 ≤ Z.bound ∧ Z.HasSmallPolydisc ν.a₀v rad ∧
    (loc).IsMinimiserAtDefined hG₁ supp ν.a₀v Z₁ V ∧
    (𝔖₁).D'.IsRegularCentre hr₁ hG₁ (𝔖₁).Y K.a₀v K.a₁v Zr ∧
    EqOnBondsIn (𝔖₁).Y c₁ ((𝔖₁).D'.minimiserAt hG₁ (𝔖₁).Y Zr (C.complexAverages c₁)) := by
  obtain ⟨-, -, -, hs⟩ := (exists_third_restriction_size (Kd := Kd) hK).choose_spec
  obtain ⟨ha', hac, haB, hl, hηc, hηB, hc, hρ⟩ := hs he ha hη' hηr
  exact ⟨(third_refinement_minimiserHyp hK hO hY h1 hn).hasCollar,
    hZ.third_restriction_inputs hK hO hS hY h1 hn hWp he hν hav hcomp H
      (by have := P.aStar_pos; positivity) ha' hac haB hη hl hηc hηB hc hρ⟩

/-- The real frame identity on the boundary rows of the third link.
The third field gives the regular data of the link there, and these data
are read from the second field, outside the holes. -/
theorem IsChainCentreAt.third_boundary_average
    (hZ : h𝒳.IsChainCentreAt hL 𝔫 R D₁ Y₂ Y₃ 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε₀ ε t tΛ Z₃ Z₂ U₀ Z)
    (hK : K.IsMinimalOrbit hr₁ hG₁) (hO : 𝔫.toBoundaryParams.IsOfMinimiser K)
    (h𝔫 : 𝔫.MinimiserSetting K hr₁ hG₁ mc)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hν : ν.a₀v = K.a₀v) (hν' : ν.a₁v = K.a₁v)
    (hD : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃)
    {Y : Finset (Site C.size)} (hY : ℓ.IsChainDomains 𝔫.toBoundaryParams 𝒳 D₁ D₂ D₃ Y)
    (hS : HasSupportMovedMinimiser K hr₁ hG₁ Kd)
    (hWp : D₁ ⊆ ℓ.chainNewSupport 𝒳) (he : 0 ≤ ε) (ha : aᵥ ≤ (avgSize).choose)
    (hDom : ℓ.IsConfigDomain 𝒳 Y₁)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (𝔖₁).boundaryBonds n D₁ i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y) :
    C.complexAverages real₁ i b.1 b.2 = C.complexAverages real₂ i b.1 b.2 := by
  obtain ⟨hreg, hmin⟩ := hZ.isThirdCentreAt.third_minimiserHyp hK hO hS hWp he hZ.star_le
  have H := hmin.toMinimiserUniquenessHyp
  have hdata : (V₁).EqOnLayers loc D₁ (Z₁).data := by
    refine H.containsLayerBlocks.averages_eqOnLayers_of_restrict_mem ?_
    change SupportField.restrict D₁ (Z₁).field ∈ _
    rw [hreg.restrict_field]
    exact (H.isMinimal_axialMinimiser _ hreg.isRegularData).1.2
  have hc := (third_refinement_minimiserHyp (h𝒳 := h𝒳) (hL := hL) hK hO hDom h1 hn).hasCollar
  obtain ⟨hl, hnot⟩ := mem_sdiff.1 (mem_inter.1 hb).1
  have hloc : b ∈ (loc).layerBonds i hi := by
    refine (DomainSeq.mem_layerBonds_congr fun j x _ hx ↦ mem_thirdSetting_iff_labelSeqOn
      (third_boundary_cells hDom hc hb hy (x := x) ?_).1 j).1 hl
    rcases hx with rfl | rfl
    exacts [C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b]
  have hw : b ∈ C.bondsWithin i hi D₁ := Scales.bondsWithin_mono sdiff_subset hy
  obtain ⟨hx, hx'⟩ := Scales.mem_bondsWithin.1 hw
  have hav₂ := hZ.third_second_average hK hO h𝔫 h1 hn hν hν' hD hY hmin.hasCollar ha hloc hw hnot
  have reg := Set.mem_of_eq_of_mem hreg.restrict_field
    (H.isMinimal_axialMinimiser (TransportRule.mean C.toScales hr₁ hG₁) hreg.isRegularData).1.1
  have hav := (avgSize).choose_spec.2 rfl loc H.two_mul_L_le hG₁ K.a₀v_pos.le
    (hν.ge.trans (hZ.hasSmallNumbers.a₀v_le.trans ha)) reg rfl (Z₁).field hi b
    (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hloc).1)
    (H.containsLayerBlocks i hi b hloc hx hx')
  rw [SupportField.extend_restrict] at hav
  change C.complexAverages (Z₁).field.toConfig i b.1 b.2 = _
  rw [Scales.complexAverages_toConfig_apply hav.symm, Scales.complexAverages_toConfig_apply hav₂,
    Data.toComplex_apply, Data.toComplex_apply]
  change ((V₁ i b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) = _
  rw [hdata.layer i hi b hloc hx hx', thirdLink, DomainSeq.realLinkData]
  exact congrArg Subtype.val (Data.piecewise_apply_of_notMem hi hnot)

end CoreLean.WilsonLoop.Label.AreSmallOld
