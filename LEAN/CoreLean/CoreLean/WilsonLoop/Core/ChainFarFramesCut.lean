module

public import CoreLean.WilsonLoop.Core.ChainFarFrames
public import CoreLean.WilsonLoop.Core.ChainFarFinalCut
public import CoreLean.WilsonLoop.Core.LabelDataComplexLast

/-!
# Restriction of a link at a new centre

## Main statements

`IsMinimalOrbit.exists_representative_restrict` identifies the restricted minimiser
with the move at any nearby regular centre on the smaller support. The radius
needed at that centre is a fixed multiple of the size of the original rows and
of the displacement of the two regular data on the smaller sequence.

## Implementation notes

On the real slice use uniqueness after restriction. Continue the equality in
the original rows, including the rows on bonds removed by the cut.

## References

Core `lem:chain-far`, “The domain of the third link”, `lem:minimiser-function`(ii),
`lem:frame-base`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open DomainSeq RetainedVariational SequenceIndex SupportField

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- Compose the two small moves of the averages in Core `lem:chain-far`.
The first is the change of regular datum and the second is the move of the
original minimiser. This is the zero initial exponent case of `lem:product`. -/
theorem _root_.CoreLean.GaugeGroup.exists_isMoveOn_trans (hG : G.LieInput) :
    ∃ c > (0 : ℝ), ∀ {m : ℕ} {T : Finset (Fin 4 × Site m)}
      {U V W : Config N m} {s t : ℝ}, 0 ≤ s → 0 ≤ t → s + t ≤ c →
      G.IsMoveOn T U s V → G.IsMoveOn T V t W → G.IsMoveOn T U (16 * (s + t)) W := by
  obtain ⟨c, hc, h⟩ := G.exists_isMoveOn_expU_mul
  refine ⟨c, hc, ?_⟩
  intro m T U V W s t hs ht hst hv hw b hb
  obtain ⟨A, hA, hn, he⟩ := hw b hb
  have h' := h (B := 0) (B' := fun _ ↦ A) hs ht hst
    (fun _ _ ↦ ⟨(G.lieCSubmodule hG).zero_mem, norm_zero.trans_le hc.le⟩)
    (fun _ _ ↦ ⟨hA, by simpa using hn⟩) hv b hb
  simpa [he] using h'

namespace MinimiserConstants

variable [NeZero N] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {B₆ : ℝ}

/-- A uniform restriction theorem for Core `lem:chain-far`. The smallness
test on the new layers concerns only the original **real** configuration.
The new centre can thus be chosen before either complex configuration. -/
def GivesRepresentativeRestriction (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (B₆ c C : ℝ) : Prop :=
  ∀ ⦃S : Scales⦄, 2 ≤ S.mT →
    ∀ ⦃e R : ℕ⦄ ⦃he : e ≤ S.mT⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄, K.Fits D →
    ∀ ⦃e' R' : ℕ⦄ ⦃he' : e' ≤ S.mT⦄ [NeZero R'] ⦃D' : DomainSeq S e' he' R'⦄, K.Fits D' →
    (∀ j, D'.Ω j ⊆ D.Ω j) → ∀ ⦃hm hm' : K.eM₁ ≤ S.mT + S.k⦄
    (W : D.Support K.eM₁ hm K.R₂) (Y : D'.Support K.eM₁ hm' K.R₂), Y.sites ⊆ W.sites →
    ∀ ⦃Z Zr : MinimiserCentre G S⦄ ⦃V : ComplexData N S⦄ ⦃s : ℝ⦄, 0 ≤ s → s ≤ c →
    D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z →
    D'.IsRegularCentre hr hG Y.sites K.a₀v K.a₁v Zr →
    IsRegularData hr D W.sites Z.data c → IsRegularData hr D' Y.sites Zr.data c →
    Z.bound = B₆ → Zr.bound = B₆ → C * s ≤ Zr.radius →
    (∀ i hi, G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi Y.sites)
      (Zr.data.toComplex i) s (S.complexAverages Z.field.toConfig i)) →
    D.IsCentredMinimiserDefined hG W.sites K.a₀v Z V → ‖D.centredRows W.sites Z V‖ ≤ s →
    D'.IsLinkRepresentative hG Y.sites K.a₀v Zr
      (S.complexAverages (D.centredMinimiser hG W.sites Z V)) 1
      (D.centredMinimiser hG W.sites Z V)

/-- **A common centre after restriction**, Core `lem:chain-far`. The larger
polydisc is only used up to the norm of the extended rows. The complex
averages on the cut layers are defined throughout that polydisc. -/
theorem IsMinimalOrbit.exists_representative_restrict (hK : K.IsMinimalOrbit hr hG)
    (hB : 0 ≤ B₆) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ K.GivesRepresentativeRestriction hr hG B₆ c C := by
  obtain ⟨c₁, A, hc₁, hA, hmove⟩ := exists_isMovedConfig_complexAxialMinimiser hG L
  obtain ⟨c₂, B, hc₂, hB', hav⟩ := exists_isMoveOn_complexAverage hG L
  obtain ⟨c₃, hc₃, hprod⟩ := GaugeGroup.exists_isMoveOn_trans hG
  obtain ⟨c₄, E, hc₄, hE, hEc, hreal⟩ := hK.exists_data_of_mem_rowPolydisc
  have hA₀ := zero_le_one.trans hA
  have hB₀ := zero_le_one.trans hB'
  have hE₀ := zero_le_one.trans hE
  let p := B₆ + A * B₆
  let q := 1 + B * p
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 < q := by unfold q; positivity
  have hreg := regAvgSmallConst_pos G hr.pos K.L_pos
  obtain ⟨c, hc, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, ha, hb⟩ :
      ∃ c > (0 : ℝ), c ≤ c₄ ∧ K.B₃ * c ≤ c₁ ∧ K.B₃ * c ≤ c₂ ∧
      c ≤ c₁ ∧ B₆ * c ≤ c₁ ∧ p * c ≤ c₂ ∧ q * c ≤ c₃ ∧
      16 * q * c ≤ c₁ ∧ B₆ * (16 * q) * c ≤ c₁ ∧
      (L : ℝ) ^ 2 * K.B₃ * E * c ≤ regAvgSmallConst G r L ∧
      2 * (L : ℝ) ^ 2 * K.B₃ * E * c ≤ K.a₁v := by
    simpa using exists_pos_forall_mul_le [(1, c₄), (K.B₃, c₁), (K.B₃, c₂), (1, c₁),
      (B₆, c₁), (p, c₂), (q, c₃), (16 * q, c₁), (B₆ * (16 * q), c₁),
      ((L : ℝ) ^ 2 * K.B₃ * E, regAvgSmallConst G r L),
      (2 * (L : ℝ) ^ 2 * K.B₃ * E, K.a₁v)]
      (by simp [hc₁, hc₂, hc₃, hc₄, hreg, K.a₁v_pos])
  refine ⟨c, 16 * q, hc, by positivity, ?_⟩
  intro S hmT e R he _ D hD e' R' he' _ D' hD' hΩ hm hm' W Y hy Z Zr V s hs hsc
    hz hrz hzc hrzc hbd hrbd hrad hnear hv hvs
  obtain rfl : S.L = L := hD.L_eq
  have H := hK.minimiserHyp hD W
  have H' := hK.minimiserHyp hD' Y
  have hEc' := (mul_le_mul_of_nonneg_left h₁ hE₀).trans hEc
  have hc' := (le_mul_of_one_le_left hc.le hE).trans hEc'
  have hBc := mul_nonneg K.B₃_nonneg hc.le
  have hU := H.axialMinimiser_mem_regularFields (TransportRule.mean S hr hG) hc.le hc' hzc
  have hU' := H'.axialMinimiser_mem_regularFields (TransportRule.mean S hr hG) hc.le hc' hrzc
  rw [← hz.restrict_field] at hU
  rw [← hrz.restrict_field] at hU'
  have hbase := hz.isBase
  rw [hbd] at hbase
  let b := D.centredRows W.sites Z V
  let M := fun u ↦ D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius B₆
    (retainedBackgroundMovedData (Z.data.toLayer D) u)
  have hbs : ‖b‖ ≤ c := hvs.trans hsc
  have hbr : ‖b‖ ≤ Z.radius := hv.layerRows_mem.2
  have hcells i hi d (hd : d ∈ D'.layerBonds i hi) (hy' : d ∈ S.bondsWithin i hi Y.sites) :
      d ∈ S.bondsMeeting i hi (D.Ω i) ∧ S.bondCells hi d ⊆ W.sites :=
    ⟨Scales.mem_bondsMeeting.2 ((D'.mem_layerBonds.1 hd).1.imp (hΩ i ·) (hΩ i ·)),
      (H'.containsLayerBlocks i hi d hd (Scales.mem_bondsWithin.1 hy').1
        (Scales.mem_bondsWithin.1 hy').2).trans hy⟩
  have move u (hu : u ∈ rowPolydiscC G (LBond D.toSeqDom) ‖b‖) :
      D.IsComplexAxialMinimiserDefined hG W.sites K.a₀v Z.data Z.field Z.radius B₆
        (retainedBackgroundMovedData (Z.data.toLayer D) u) ∧
      D.IsMovedConfig Z.field (B₆ * ‖u‖) (A * (B₆ * ‖u‖)) (M u) := by
    obtain ⟨V', heq, hm⟩ := Z.data.exists_complexData_toLayer_eq D hu.1
    have h := hmove rfl hmT D H.two_mul_L_le _ H.hasCollar _ _ _ _ _ hbase hB _ hBc h₂ hU
      V' ‖u‖ (norm_nonneg _) (hu.2.trans hbr) ((hu.2.trans hbs).trans h₄)
      ((mul_le_mul_of_nonneg_left (hu.2.trans hbs) hB).trans h₅) hm
    rw [heq] at h
    exact h
  have avg u (hu : u ∈ rowPolydiscC G (LBond D.toSeqDom) ‖b‖) i (hi : i ≤ S.k) :=
    hav rfl hmT D H.two_mul_L_le hBc h₃ hU (by positivity) (by positivity)
      (show B₆ * ‖u‖ + A * (B₆ * ‖u‖) ≤ c₂ by
        rw [← mul_assoc, ← add_mul]
        exact (mul_le_mul_of_nonneg_left (hu.2.trans hbs) hp).trans h₆)
      (move u hu).2 hi (T := D'.layerBonds i hi ∩ S.bondsWithin i hi Y.sites)
      fun d hd ↦ hcells i hi d (mem_inter.1 hd).1 (mem_inter.1 hd).2
  have defined u (hu : u ∈ rowPolydiscC G (LBond D.toSeqDom) ‖b‖) :
      D'.IsMinimiserAtDefined hG Y.sites K.a₀v Zr (S.complexAverages (M u)) := by
    apply And.left (b := D'.IsMovedConfig Zr.field (B₆ * (16 * q * s))
      (A * (B₆ * (16 * q * s))) (D'.centredMinimiser hG Y.sites Zr (S.complexAverages (M u))))
    unfold IsMinimiserAtDefined centredMinimiser
    rw [hrbd]
    have base := hrz.isBase
    rw [hrbd] at base
    refine hmove rfl hmT D' H'.two_mul_L_le _ H'.hasCollar _ _ _ _ _ base hB _ hBc h₂ hU'
      _ _ (by positivity) hrad ((mul_le_mul_of_nonneg_left hsc (by positivity)).trans h₈)
      (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_left hsc (by positivity)).trans h₉) ?_
    intro i hi
    refine GaugeGroup.IsMoveOn.piecewise (hi := hi)
      (s := fun i hi ↦ S.bondsWithin i hi Y.sites) ?_ hG (by positivity)
    have h := (avg u hu i hi).2
    rw [← Scales.complexAverages_of_le _ hi, ← Scales.complexAverages_of_le _ hi,
      ← mul_assoc A, ← add_mul] at h
    have ht : s + B * (p * ‖u‖) ≤ q * s := by
      unfold q
      rw [add_mul 1 (B * p) s, one_mul, mul_assoc B p s]
      gcongr
      exact hu.2.trans hvs
    exact (hprod hs (by positivity) (ht.trans ((mul_le_mul_of_nonneg_left hsc hq.le).trans h₇))
      (hnear i hi) h).mono Subset.rfl
        ((mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 16)).trans_eq
          (mul_assoc 16 q s).symm)
  have han d (hd : d ∈ bondsIn Y.sites) :
      AnalyticOnNhd ℂ (fun u ↦ (M u d.1 d.2 : Mat)) (rowPolydiscC G _ ‖b‖) :=
    fun u hu ↦ (move u hu).1.analyticAt H.hasCollar.Ω_one_subset
      (retained_background_moved_data_analyticAt _ u) (bondsIn_mono hy hd)
  have hu : b ∈ rowPolydiscC G _ ‖b‖ := ⟨hv.layerRows_mem.1, le_rfl⟩
  have eq : EqOnBondsIn Y.sites (M b)
      ((D'.minimiserAt hG Y.sites Zr (S.complexAverages (M b))).gauge 1) := by
    refine eqOnBondsIn_gauge_minimiserAt_of_analyticOnNhd (g := fun _ ↦ 1)
      (sℝ := rowPolydisc G _ ‖b‖) (fun f hf h0 _ ht ↦
        eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG hf (fun _ _ ↦ analyticAt_const) h0 ht)
      H'.hasCollar.Ω_one_subset han ?_ (fun _ _ _ _ ↦ analyticAt_const) ?_ defined ?_ hu
    · intro i hi d hd hy' f hf
      exact han f (bondsIn_mono (H'.containsLayerBlocks i hi d hd
        (Scales.mem_bondsWithin.1 hy').1 (Scales.mem_bondsWithin.1 hy').2) hf)
    · exact fun u hu i hi d hd hy' ↦ (avg u hu i hi).1 d (mem_inter.2 ⟨hd, hy'⟩)
    intro u hur
    have hu' := rowPolydisc_subset_rowPolydiscC hur
    have hdef := (move u hu').1
    rw [← hbd] at hdef
    obtain ⟨V', _, hreg', heq, hav', _⟩ :=
      (hreal hD W hc.le h₁ (hbs.trans h₁) hz hzc hbr).2 u hur hdef
    rw [max_eq_left hbs] at hreg'
    rw [hbd] at heq hav'
    let F := (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V').extend 1
    have hF := H.axialMinimiser_mem_regularFields (TransportRule.mean S hr hG)
      (mul_nonneg hE₀ hc.le) hEc' hreg'
    have hF' : restrict W.sites F = _ := restrict_extend _ _
    rw [← hF'] at hF
    have hregF := ((HasSmallPlaquettesOn.of_restrict_mem_regularFields
      (mul_nonneg K.B₃_nonneg (mul_nonneg hE₀ hc.le)) hF).isRegularData_averages
        hr H'.two_mul_L_le hΩ hy H'.hasCollar
        (mul_nonneg K.B₃_nonneg (mul_nonneg hE₀ hc.le))
        (by simpa only [mul_assoc] using ha)).mono
          (show 2 * ((S.L : ℝ) ^ 2 * (K.B₃ * (E * c))) ≤ K.a₁v by
            simpa only [mul_assoc] using hb)
    have hmin := H.restrict_eq_axialMinimiser_averages H.hasCollar H'.toMinimiserUniquenessHyp
      H'.hasCollar hy hΩ (hreg'.mono hEc') hF' hregF
    obtain ⟨U, he, he'⟩ := hrz.exists_centredMinimiser_eq H'.toMinimiserUniquenessHyp
      H'.hasCollar (V := S.complexAverages (M u)) (fun i hi d hd hy' ↦
        (hav' i hi d (hcells _ _ _ hd hy').1 (hcells _ _ _ hd hy').2).symm) hregF (defined u hu')
    rw [Config.gauge_one]
    apply (heq.mono hy).trans
    change EqOnBondsIn Y.sites F.toConfig (D'.centredMinimiser _ _ _ _)
    rw [he]
    exact fun d hd ↦ congrArg Subtype.val (congrFun (hmin.trans he'.symm) ⟨d, hd⟩)
  have hMb : M b = D.centredMinimiser hG W.sites Z V := by
    have he : retainedBackgroundMovedData (Z.data.toLayer D) b =
        (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) V Z.data.toComplex).toLayer
        D :=
      funext fun d ↦ expU_I_smul_layerRows_mul (hv.norm_mul_inv_sub_one_lt d)
    unfold M centredMinimiser
    rw [he, hbd]
  have hd := defined b hu
  rw [hMb] at hd eq
  have ht (v : ComplexData N S) : v.transform (1 : Site S.size → GLN)⁻¹ = v := by
    funext i μ x
    simp [ComplexData.transform]
  exact ⟨by rw [ht]; exact hd, by rw [ht]; exact eq⟩

end MinimiserConstants

namespace Label.AreSmallOld

open Blocks CubeGrid Cubes

variable [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {𝔟 : BoundaryParams C G}
  {K : MinimiserConstants G 𝔟.r C.L} {B₆ s c M : ℝ} {h𝒳 : ℓ.AreSmallOld P 𝒳}
  {hL : 28 ≤ C.L} {Y₁ Y₂ Y₃ : Finset (Site C.size)} {Z : ℓ.ChainCentre G}
  {A : ℓ.ChainArguments N} {Zp : PlainCentre G C.toScales} {Zr : MinimiserCentre G C.toScales}

local notation "D₁" => ℓ.labelSeqOn 𝔟 Y₁
local notation "Y₀" => ℓ.chainFarCut 𝒳 Y₁
local notation "D₀" => ℓ.labelSeqOn 𝔟 Y₀
local notation "W₁" => Min.min Y₁ (ℓ.chainNewSupport 𝒳)
local notation "W₀" => Min.min Y₀ (ℓ.chainNewSupport 𝒳)
local notation "Z₁" => ℓ.thirdLink P 𝒳 𝔟 Y₁ Z
local notation "V₁" => ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y₁) A.form₁
  (h𝒳.secondConfig 𝔟 hL ℓ.supportPlus Y₂ Y₃ Z A)
local notation "Z₀" => ℓ.plainLink₁ 𝔟 Zp
local notation "V₀" => ℓ.toDomainSeq.linkData (C.complexAverages A.config) 0
  (h𝒳.plainSecond 𝔟 hL ℓ.supportPlus Y₂ Y₃ Zp A.config)
local notation "u" => h𝒳.thirdConfig 𝔟 hL ℓ.supportPlus Y₁ Y₂ Y₃ Z A
local notation "v" => h𝒳.plainThird 𝔟 hL ℓ.supportPlus Y₁ Y₂ Y₃ Zp A.config

/-- Both minimisers on the cut of Core `lem:chain-far`, at **one** centre
and with the averages of each configuration as its prescription. The
proximity tests compare real averages on the cut, before complex motion. -/
theorem third_representatives_cut (hK : 𝔟.IsOfMinimiser K)
    (h : K.GivesRepresentativeRestriction 𝔟.hr 𝔟.hG B₆ c M)
    {hg : 𝔟.eMc + 1 ≤ C.mT + C.k} (hY : (C.grid (𝔟.eMc + 1) hg).IsUnion Y₁)
    (hs : 0 ≤ s) (hc : s ≤ c) (hr : M * s ≤ Zr.radius)
    (hz : (D₀).IsRegularCentre 𝔟.hr 𝔟.hG W₀ K.a₀v K.a₁v Zr)
    (hzc : IsRegularData 𝔟.hr D₀ W₀ Zr.data c) (hb : Zr.bound = B₆)
    (hu : (D₁).IsRegularCentre 𝔟.hr 𝔟.hG W₁ K.a₀v K.a₁v Z₁)
    (hv : (D₁).IsRegularCentre 𝔟.hr 𝔟.hG W₁ K.a₀v K.a₁v Z₀)
    (huc : IsRegularData 𝔟.hr D₁ W₁ (Z₁).data c) (hvc : IsRegularData 𝔟.hr D₁ W₁ (Z₀).data c)
    (hbu : Z.bound = B₆) (hbv : Zp.bound = B₆)
    (hnu : ∀ i hi, G.IsMoveOn ((D₀).layerBonds i hi ∩ C.bondsWithin i hi W₀)
      (Zr.data.toComplex i) s (C.complexAverages (Z₁).field.toConfig i))
    (hnv : ∀ i hi, G.IsMoveOn ((D₀).layerBonds i hi ∩ C.bondsWithin i hi W₀)
      (Zr.data.toComplex i) s (C.complexAverages (Z₀).field.toConfig i))
    (hdu : (D₁).IsCentredMinimiserDefined 𝔟.hG W₁ K.a₀v Z₁ V₁)
    (hdv : (D₁).IsCentredMinimiserDefined 𝔟.hG W₁ K.a₀v Z₀ V₀)
    (hsu : ‖(D₁).centredRows W₁ Z₁ V₁‖ ≤ s) (hsv : ‖(D₁).centredRows W₁ Z₀ V₀‖ ≤ s) :
    (D₀).IsLinkRepresentative 𝔟.hG W₀ K.a₀v Zr (C.complexAverages u) 1 u ∧
    (D₀).IsLinkRepresentative 𝔟.hG W₀ K.a₀v Zr (C.complexAverages v) 1 v := by
  have hY' : (C.grid (𝔟.eMc + 1) hg).IsUnion Y₀ :=
    hY.sdiff (𝔟.isUnion_grid_of_isUnion_pi (hn := ℓ.ord_le)
      (IsUnion.biUnion fun _ _ ↦ isUnion_unionSites _))
  obtain ⟨W, hw⟩ := hK.exists_support_labelSeqOn_chainNewSupport h𝒳 hL hY
  obtain ⟨W', hw'⟩ := hK.exists_support_labelSeqOn_chainNewSupport h𝒳 hL hY'
  have hy : W'.sites ⊆ W.sites := by
    rw [hw', hw]
    exact inter_subset_inter sdiff_subset Subset.rfl
  have hm : 2 ≤ C.mT := by have := C.eM_le_mT; have := 𝔟.eMc_add_two_le; omega
  have hfit := K.fits_of_le rfl 𝔟.heMc hK.R₂_mul_M₁_le (by norm_num : 0 < 27) le_rfl D₁
  have hfit' := K.fits_of_le rfl 𝔟.heMc hK.R₂_mul_M₁_le (by norm_num : 0 < 27) le_rfl D₀
  have key (z : MinimiserCentre G C.toScales) (w : ComplexData N C.toScales) :=
    h hm hfit hfit' Label.chainFarCut_Ω_subset W W' hy (Z := z) (Zr := Zr) (V := w) hs hc
  rw [hw, hw'] at key
  unfold thirdConfig plainThird
  simp only [linkMinimiser_eq_centredMinimiser]
  exact ⟨key _ _ hu hz huc hzc hbu hb hr hnu hdu hsu,
    key _ _ hv hz hvc hzc hbv hb hr hnv hdv hsv⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop
