module

public import CoreLean.WilsonLoop.Core.ThirdExistsData
public import CoreLean.WilsonLoop.Core.ThirdInsideDataReal
public import CoreLean.WilsonLoop.Core.ThirdLinkDefined

/-!
# The third configuration exists

The hypotheses (a) and (b) of `prop:third-inside` hold for the third configuration of the chain at
a pair (Core, `lem:third-exists`), on a domain `Y_1` of the chain, in every component `X ⊆ Y_1`,
with `ε_1 = 2a_⋆` and `ε'_1 = ε_⋆`:

* the data `𝖣_1^r` at the centre are regular with `2a_⋆`: in the components they are those of the
  label, and elsewhere the averages of `c_2^r`, whose plaquettes are small;
* the rows `B̂_1` of the data at the pair lie in every given polydisc, if the fields of the links
  and of the label are small enough, and in `X` they have the bounds of "The data of the boxes";
* the averages of `c_1^r` are regular with `4L²B₃a_⋆ ≤ ε_⋆` on the layers of the sequence of the
  box and on those of the refinement `eq:third-sequence` on `Y_1 ∖ 𝒲₂`, and the former are
  `e^{iB_r}D_h`.

## Main definitions

* `Label.AreSmallOld.HasThirdHypothesesOn`: the conclusions of `lem:third-exists` in one component
  of a domain; `HasThirdHypotheses` for the body of a component.

## Main statements

* `MinimiserConstants.exists_hasThirdHypothesesOn_of_isMoveOn`: `lem:third-exists` on a domain, for
  data which are a move of those of the centre; `exists_hasThirdHypotheses_of_isMoveOn` for the body
  of a component.
* `MinimiserConstants.exists_hasThirdHypotheses`: `lem:third-exists` at real representatives of the
  first two configurations.
* `Label.AreSmallOld.exists_isThirdRealConfig_isInsideDatum_one`: the hypotheses of
  `prop:third-inside` hold together at trivial data.

## References

* Core, `lem:third-exists`, `prop:third-inside`, `eq:third-sequence`, `eq:a-star`,
  `lem:two-minimisers`(i), `lem:label-data-real`(i), `cor:axial-straight`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex SupportField

variable {N : ℕ} {G : GaugeGroup N}

namespace Label.AreSmallOld

variable [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The hypotheses (a) and (b) of `prop:third-inside` at the third configuration, in a component
`X`** (Core, `lem:third-exists`), for a domain `Y_1 ⊃ X` of the chain with the support
`Y_1 ∩ (W⁺ ∪ 𝒵)`, the centre `(𝖣_1^r, c_1^r)` and the data `V = 𝖣_1` at the pair:

* the data `𝖣_1^r` are regular with `ε₁`;
* `𝖣_1 = e^{iB̂_1}𝖣_1^r` with `B̂_1` in `𝔤^c` and `‖B̂_1‖ ≤ η`; and `B̂_1` vanishes at the bonds
  with an end in `W_h^{∼1}` and is at most `b₀` on `𝐁₀`;
* the averages of `c_1^r` are regular with `ε'` on the layers of the sequence of the box and on
  those of the refinement `eq:third-sequence` on `Y_1 ∖ 𝒲₂`;
* the averages of `c_1^r` on the layers of the sequence of the box are `e^{iB_r}D_h`, `‖B_r‖ ≤ β`,
  with `B_r = 0` at the bonds with an end in `W_h^{∼1}` and `‖B_r‖ ≤ b_r` on `𝐁₀`, for the field
  `V_o` of the term. -/
structure HasThirdHypothesesOn (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (Y₁ : Finset (Site C.size)) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (Vo : Data G C.toScales) (Z : MinimiserCentre G C.toScales) (V : ComplexData N C.toScales)
    (a₀ ε₁ η b₀ ε' β bᵣ : ℝ) : Prop where
  /-- The data `𝖣_1^r` are regular. -/
  isRegularData : IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁)
    (Y₁ ∩ ℓ.chainNewSupport 𝒳) Z.data ε₁
  /-- The rows `B̂_1` lie in the complex polydisc. -/
  rows_mem : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).centredRows (Y₁ ∩ ℓ.chainNewSupport 𝒳) Z V ∈
    rowPolydiscC G
      (LBond (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).toSeqDom) η
  /-- `𝖣_1 = e^{iB̂_1}𝖣_1^r` on the bonds with both ends in the support. -/
  retainedBackgroundMovedData_eq : retainedBackgroundMovedData
      (Z.data.toLayer (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁))
      ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).centredRows (Y₁ ∩ ℓ.chainNewSupport 𝒳) Z V) =
    (ComplexData.piecewise (fun i hi ↦ C.bondsWithin i hi (Y₁ ∩ ℓ.chainNewSupport 𝒳))
      V Z.data.toComplex).toLayer (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁)
  /-- "The data of the boxes", for `B̂_1`. -/
  isInsideDatum : ℓ.IsInsideDatum P X 𝔫 Y₁
    ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).centredRows (Y₁ ∩ ℓ.chainNewSupport 𝒳) Z V) b₀
  /-- The averages of `c_1^r` on the layers of the sequence of the box. -/
  averages_box : IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
    (Data.averages 𝔫.cubeTest.hr Z.field) ε'
  /-- The averages of `c_1^r` on the layers of the refinement on `Y_1 ∖ 𝒲₂`. -/
  averages_refinement : IsRegularData 𝔫.cubeTest.hr
    (h𝒳.thirdSetting 𝔫.toBoundaryParams hL Y₁).D'
      (Y₁ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
        (Data.averages 𝔫.cubeTest.hr Z.field) ε'
  /-- The averages of `c_1^r` are `e^{iB_r}D_h`. -/
  exists_isThirdRealConfig : ∃ B, ℓ.IsThirdRealConfig P X 𝔫 Vo
    (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) Z.data a₀
      (SupportField.restrict (Y₁ ∩ ℓ.chainNewSupport 𝒳) Z.field) B β bᵣ

/-- **The hypotheses (a) and (b) of `prop:third-inside` at the third configuration of the body of a
component `X`** (Core, `lem:third-exists`): `HasThirdHypothesesOn` for the domain `Y_1 = 𝖻_X`. -/
abbrev HasThirdHypotheses (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (X : Finset (C.pi n ℓ.ord_le).Idx) (Vo : Data G C.toScales)
    (Z : MinimiserCentre G C.toScales) (V : ComplexData N C.toScales)
    (a₀ ε₁ η b₀ ε' β bᵣ : ℝ) : Prop :=
  h𝒳.HasThirdHypothesesOn hL 𝔫 (ℓ.bodyDomain X 0) X Vo Z V a₀ ε₁ η b₀ ε' β bᵣ

end Label.AreSmallOld

open Label

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The third configuration exists** (Core, `lem:third-exists`), for a domain `Y_1` of the chain
and data `𝖣_1` which are a move of those of the centre.  There are `c > 0` and `C_s ≥ 1`, which
depend on `G`, `r_G` and `L`, and for every `a_⋆ > 0` there is `ϑ₇ > 0`, which depends on these and
on `a_⋆` only, with the following property.  Let the numbers satisfy

* `2B₃a_⋆ ≤ c` and `4L²B₃a_⋆ ≤ ε_⋆`, `C'_d ε_⋆ ≤ a^v_1` (`eq:a-star`);
* `ϑ = C₂₄M⁷ε ≤ ϑ₇`, in the setting of `prop:box-pair` at `ε`, and `‖B'‖ ≤ δ ≤ ϑ₇` for the fields
  `B'` of the boxes of the components in `Y_1`.

Let `Y_1` and `Y_2` be unions of cubes of the side `L M_c`, `Y_1` at the distance `(7M_c + 3)a_n`
from the complement of `Y_2` (`Label.HasChainCollars.distGE`), and let `Y_1` contain the
treated components which it meets.  At a centre of the third link on `Y_1` over `U₀`
(`Label.AreSmallOld.IsThirdCentreAt`), let the plaquettes of the second configuration `c_2^r` be at
most `ϑ₇(a₀/a_i)²` on the domains of its sequence on `Y_2`, and let the data `𝖣_1`, formed at `𝐔`
and at the forms `𝐇₁`, `𝐇₂`, `𝐇₃`, be a move of those of the centre by at most `η < log 2`.  Then
the averages of `c_1^r` on the layers of the refinement `eq:third-sequence` are regular with
`ε'₁ = ε_⋆`, and in every component `X ⊆ Y_1` the hypotheses (a) and (b) of `prop:third-inside` hold
with `ε₁ = 2a_⋆` and `ε'₁` (`HasThirdHypothesesOn`), with

* `‖B̂_1‖ ≤ η`, and `6ϑ a_h/a_n` on `𝐁₀`;
* `‖B_r‖ ≤ 2(2C_sB₃a_⋆ + ϑ a_h/a_n + δ)`, and `2(ϑ a_h/a_n + δ)` on `𝐁₀`.

The number `a₀ ≥ 2B₃a_⋆` is that of the set in which `c_1^r` is critical. -/
theorem MinimiserConstants.exists_hasThirdHypothesesOn_of_isMoveOn (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL₀ : 0 < L) :
    ∃ c > (0 : ℝ), ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ {aStar : ℝ}, 0 < aStar → ∃ ϑ₇ > (0 : ℝ),
    ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ}
      {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}, HasSupportMovedMinimiser K hr hG Kd →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.B₃ * (2 * aStar) ≤ c →
    ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {Y₁ Y₂ Y₃ : Finset (Site C.size)} {hg : 𝔫.toBoundaryParams.eMc + 1 ≤ C.mT + C.k},
      (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁ →
      (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₂ →
      DistGE ((7 * C.L ^ 𝔫.toBoundaryParams.eMc + 3) * C.L ^ n) Y₁ Y₂ᶜ →
      (∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
        (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) → P.aStar = aStar →
    ∀ {ε εs δ : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀ →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ → 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ ϑ₇ → 0 ≤ δ → δ ≤ ϑ₇ →
      4 * (L : ℝ) ^ 2 * K.B₃ * aStar ≤ εs → Kd.Cd' * εs ≤ K.a₁v →
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {U₀ : GField G C.size}
      {Z : ℓ.ChainCentre G},
      h𝒳.IsThirdCentreAt hL 𝔫 R Y₁ 𝒵 f K Kd c₉ B₈ ε εs U₀ Z →
      (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε
        (Data.averages 𝔫.cubeTest.hr U₀ n)) →
      (∀ X (hX : X ∈ ℓ.componentsIn 𝒳 Y₁), ∀ hh,
        ∀ b ∈ (h𝒳 X (mem_componentsIn.1 hX).1).boxBonds hL (P.oldOrder n) hh,
          (f X).box (P.oldOrder n) b ∈ G.lie ∧ ‖(f X).box (P.oldOrder n) b‖ ≤ δ) →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) 𝔫.cubeTest.a₀v
          𝔫.cubeTest.a₁v (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).PlaqDevLE
        (Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) ϑ₇ Z.field₂ →
    ∀ {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size} {η : ℝ}, 0 ≤ η → η < Real.log 2 →
      (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, G.IsMoveOn (C.outerBonds n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X))
          (Data.averages 𝔫.cubeTest.hr U₀ n).toConfig ε (C.complexAverages U n)) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩
          C.bondsWithin i hi (Y₁ ∩ ℓ.chainNewSupport 𝒳))
        ((ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data.toComplex i) η
          (h𝒳.pairThirdData hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 f U H₁ H₂ H₃ Y₁ Y₂ Y₃ Z i)) →
    ∀ {a₀ : ℝ}, K.B₃ * (2 * aStar) ≤ a₀ →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.thirdSetting 𝔫.toBoundaryParams hL Y₁).D'
        (Y₁ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
          (Data.averages 𝔫.cubeTest.hr Z.field₁) εs ∧
      ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, h𝒳.HasThirdHypothesesOn hL 𝔫 Y₁ X (f X).old
        (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z)
        (h𝒳.pairThirdData hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 f U H₁ H₂ H₃ Y₁ Y₂ Y₃ Z) a₀
        (2 * aStar) η (6 * (C₂₄ * (C.M : ℝ) ^ 7 * ε) * (C.spacing (P.oldOrder n) / C.spacing n)) εs
        (2 * (Cs * (K.B₃ * (2 * aStar)) +
          (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ)))
        (2 * (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ)) := by
  obtain ⟨Cs, hCs, cs, hcs, Hreal⟩ := exists_isThirdRealConfig_thirdLink hr hG
  obtain ⟨c₂, Cr, hc₂, hCr, Hreg⟩ :=
    AreSmallOld.exists_isRegularData_thirdLink_of_plaqDevLE (N := N) hr hG hL₀
  have hCs₀ := one_pos.trans_le hCs
  have hCr₀ := one_pos.trans_le hCr
  have hr₀ := hr.pos
  refine ⟨min cs (r / (2 * Cs)), by positivity, Cs, hCs, fun {aStar} ha ↦
    ⟨min (min c₂ (aStar / Cr)) (min (1 / 6) (r / 4)), by positivity, ?_⟩⟩
  intro K Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ hKd hbox hMc hBa C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 Y₁ Y₂ Y₃ hg hY hY₂
    hY₁₂ hYX hPa ε εs δ hε h16 h5 h₁₄ hϑ₀ hϑ hδ hδϑ hεs hCd R f 𝒵 U₀ Z h𝒵 hV hB hz hp U H₁ H₂ H₃ η
    hη hη₂ hU hmove a₀ ha₀
  subst hPa
  simp only [le_min_iff] at hϑ hδϑ hBa
  obtain ⟨hB₁, hB₂⟩ := hBa
  rw [le_div_iff₀ (by positivity)] at hB₂
  have hK := h𝔫.isMinimalOrbit
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hB₀ := K.B₃_nonneg
  -- the centre is regular
  obtain ⟨W, hW⟩ := h𝔟.exists_support_labelSeqOn_chainNewSupport h𝒳 hL hY
  have H₀ := hK.minimiserHyp (h𝔫.fits le_rfl (by norm_num) _) W
  rw [hW] at H₀
  have h₄ : 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * (2 * P.aStar))) ≤ εs := by linarith
  have hεs₀ : 0 ≤ εs := le_trans (by positivity) h₄
  have hεa := Kd.le_of_Cd'_mul_le hεs₀ hCd
  have hbase := h𝒵.isCentreAt
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq, ← hW] at hbase
  have hbase := hbase.isRegularCentre hKd hK (h𝔫.fits le_rfl (by norm_num) _) hMc le_rfl hεs₀ hCd
    (hW ▸ h𝒵.isRegularData)
  rw [hW] at hbase
  -- "The regular data"
  have hreg := Hreg rfl rfl h𝔟 hK hY hY₂ hY₁₂ hYX h𝒵 hz (by positivity)
    ((min_le_left _ _).trans (min_le_left _ _))
    ((le_div_iff₀' hCr₀).1 ((min_le_left _ _).trans (min_le_right _ _))) hp
  have h₂a : 2 * P.aStar ≤ K.a₁v := by
    have h₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
    have h₂ := le_mul_of_one_le_left (show 0 ≤ 2 * P.aStar by positivity) K.one_le_B₃
    nlinarith
  obtain ⟨hrows, hdata⟩ := DomainSeq.centredRows_mem_rowPolydiscC hG hη hη₂ hmove
  -- "The averages of `c_1^r`"
  obtain ⟨hav, hav'⟩ := AreSmallOld.isRegularData_averages_thirdLink h𝔫 hMc h𝒳 hL hY
    (by positivity) (h₄.trans hεa) hreg hbase.restrict_field
  refine ⟨hav'.mono h₄, fun X hXY ↦ ?_⟩
  obtain ⟨hX, hXY₁⟩ := mem_componentsIn.1 hXY
  have hYh : ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ Y₁ ∩ ℓ.chainNewSupport 𝒳 :=
    (h𝒳.oldNbhd_three_subset hX).trans (inter_subset_inter_right hXY₁)
  have hρ : C.spacing (P.oldOrder n) / C.spacing n ≤ 1 :=
    (div_le_one (C.spacing_pos n)).2 (C.spacing_monotone (h𝒳 X hX).oldOrder_lt.le)
  have hϑρ := mul_le_of_le_one_right hϑ₀ hρ
  exact {
    isRegularData := hreg
    rows_mem := hrows
    retainedBackgroundMovedData_eq := hdata
    isInsideDatum := hbox.isInsideDatum_centredRows h𝔫 h𝔱.usesAxialOrMeanTransports hε h16 h5 h₁₄
      hϑ₀ hϑ.2.1 (hV X hXY) (fun hh b hb ↦ (hB X hXY hh b hb).1) (h𝒵.label X hXY)
      (h𝒵.labelData_eq X hXY) (hU X hXY) hXY₁ _ H₁ H₂ H₃ H₁ _
    averages_box := (hav X hXY).mono h₄
    averages_refinement := hav'.mono h₄
    exists_isThirdRealConfig := Hreal hbox h𝔫 h𝔱 hε h16 h5 h₁₄ hϑ₀ (hV X hXY) hδ (hB X hXY)
      (h𝒵.label X hXY) (h𝒵.labelData_eq X hXY) (h𝒵.oldField_eq X hXY) hXY₁ hYh H₀ hbase
      (by positivity) h₂a hreg hB₁ (by linarith [hϑ.2.2, hδϑ.2.2]) ha₀ }

/-- **The third configuration exists** (Core, `lem:third-exists`), for the domain `Y_1 = 𝖻_X` and
data `𝖣_1` which are a move of those of the centre.  There are `c > 0` and `C_s ≥ 1`, which depend
on `G`, `r_G` and `L`, and for every `a_⋆ > 0` there is `ϑ₇ > 0`, which depends on these and on
`a_⋆` only, with the following property.  Let the numbers satisfy

* `2B₃a_⋆ ≤ c` and `4L²B₃a_⋆ ≤ ε_⋆`, `C'_d ε_⋆ ≤ a^v_1` (`eq:a-star`);
* `ϑ = C₂₄M⁷ε ≤ ϑ₇`, in the setting of `prop:box-pair` at `ε`, and `‖B'‖ ≤ δ ≤ ϑ₇` for the field
  `B'` of the box.

At the centres of the Wilson part at `U₀`, let the plaquettes of the second configuration `c_2^r` be
at most `ϑ₇(a₀/a_i)²` on the domains of its sequence, and let the data `𝖣_1`, formed at `𝐔` and at
the forms `𝐇₁`, `𝐇₂`, `𝐇₃`, be a move of those of the centre by at most `η < log 2`.  Then the
hypotheses (a) and (b) of `prop:third-inside` hold with `ε₁ = 2a_⋆` and `ε'₁ = ε_⋆`
(`HasThirdHypotheses`), with

* `‖B̂_1‖ ≤ η`, and `6ϑ a_h/a_n` on `𝐁₀`;
* `‖B_r‖ ≤ 2(2C_sB₃a_⋆ + ϑ a_h/a_n + δ)`, and `2(ϑ a_h/a_n + δ)` on `𝐁₀`.

The number `a₀ ≥ 2B₃a_⋆` is that of the set in which `c_1^r` is critical. -/
theorem MinimiserConstants.exists_hasThirdHypotheses_of_isMoveOn (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL₀ : 0 < L) :
    ∃ c > (0 : ℝ), ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ {aStar : ℝ}, 0 < aStar → ∃ ϑ₇ > (0 : ℝ),
    ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ}
      {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}, HasSupportMovedMinimiser K hr hG Kd →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.B₃ * (2 * aStar) ≤ c →
    ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = aStar →
    ∀ {ε εs δ : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀ →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ → 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ ϑ₇ → 0 ≤ δ → δ ≤ ϑ₇ →
      4 * (L : ℝ) ^ 2 * K.B₃ * aStar ≤ εs → Kd.Cd' * εs ≤ K.a₁v →
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {U₀ : GField G C.size},
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U₀ →
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε
        (Data.averages 𝔫.cubeTest.hr U₀ n) →
      (∀ hh, ∀ b ∈ (h𝒳 X hX).boxBonds hL (P.oldOrder n) hh,
        (f X).box (P.oldOrder n) b ∈ G.lie ∧ ‖(f X).box (P.oldOrder n) b‖ ≤ δ) →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRegularCentre 𝔫.cubeTest.hr
        𝔫.cubeTest.hG (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩
          ℓ.supportPlus)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
            (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X))) →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).PlaqDevLE
        (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) ϑ₇
          𝒵.chain.field₂ →
    ∀ {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size} {η : ℝ}, 0 ≤ η → η < Real.log 2 →
      G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) (Data.averages 𝔫.cubeTest.hr U₀ n).toConfig ε
          (C.complexAverages U n) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn
        ((ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).layerBonds i hi ∩
          C.bondsWithin i hi (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳))
        ((AreSmallOld.bodyCentre 𝒳 𝔫 X 𝒵 f).data.toComplex i) η
          (h𝒳.bodyData hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f U H₁ H₂ H₃ i)) →
    ∀ {a₀ : ℝ}, K.B₃ * (2 * aStar) ≤ a₀ →
      h𝒳.HasThirdHypotheses hL 𝔫 X (f X).old (AreSmallOld.bodyCentre 𝒳 𝔫 X 𝒵 f)
        (h𝒳.bodyData hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f U H₁ H₂ H₃) a₀ (2 * aStar) η
        (6 * (C₂₄ * (C.M : ℝ) ^ 7 * ε) * (C.spacing (P.oldOrder n) / C.spacing n)) εs
        (2 * (Cs * (K.B₃ * (2 * aStar)) +
          (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ)))
        (2 * (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ)) := by
  obtain ⟨c, hc, Cs, hCs, H⟩ := exists_hasThirdHypothesesOn_of_isMoveOn (N := N) hr hG hL₀
  refine ⟨c, hc, Cs, hCs, fun {aStar} ha ↦ ?_⟩
  obtain ⟨ϑ₇, hϑ₇, H⟩ := H ha
  refine ⟨ϑ₇, hϑ₇, ?_⟩
  intro K Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ hKd hbox hMc hBa C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε εs δ hε h16
    h5 h₁₄ hϑ₀ hϑ hδ hδϑ hεs hCd R f 𝒵 U₀ h𝒵 hV hB hz hp U H₁ H₂ H₃ η hη hη₂ hU hmove a₀ ha₀
  have hY (k) := 𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi
    (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := k))
  have hcomp := h𝒳.componentsIn_bodyDomain hX (Nat.zero_le 3)
  have hXc : X ∈ ℓ.componentsIn 𝒳 (ℓ.bodyDomain X 0) := hcomp ▸ mem_singleton_self X
  have hone {X'} (hX' : X' ∈ ℓ.componentsIn 𝒳 (ℓ.bodyDomain X 0)) : X' = X :=
    mem_singleton.1 (hcomp ▸ hX')
  refine (H hKd hbox hMc hBa h𝔫 h𝔱 (hY 0) (hY 1)
    ((h𝒳.isChainDomains_bodyDomain hX 𝔫.toBoundaryParams).distGE (by omega))
    (h𝒳.isChainDomains_bodyDomain hX 𝔫.toBoundaryParams).unionSites_subset hPa hε h16 h5 h₁₄ hϑ₀ hϑ
    hδ hδϑ hεs hCd h𝒵.isThirdCentreAt (fun X' hX' ↦ ?_) (fun X' hX' ↦ ?_) hz hp hη hη₂
    (fun X' hX' ↦ ?_) hmove ha₀).2 X hXc
  · obtain rfl := hone hX'
    exact hV
  · obtain rfl := hone hX'
    exact hB
  · obtain rfl := hone hX'
    exact hU

/-- **The third configuration exists, at real representatives of the first two configurations**
(Core, `lem:third-exists`), for the domain `Y_1 = 𝖻_X`.  There are `c > 0` and `C_s ≥ 1`, which
depend on `G`, `r_G` and `L`, and for every `a_⋆ > 0` and every `0 < η < log 2` there is `ϑ₇ > 0`,
which depends on these, on `a_⋆` and on `η` only, with the property of
`MinimiserConstants.exists_hasThirdHypotheses_of_isMoveOn`, where the condition on the data `𝖣_1` is
replaced by conditions on the fields of the links.  Let the second configuration at the pair be a
gauge field `F₂`, regular with `α ≤ ϑ₇` as `c_2^r` is; let `𝐇₁` be real with `a_n‖𝐇₁‖ ≤ ϑ₇` on the
part of `𝖻_X` outside `X^{∼1}`, which contains the blocks of the outer bonds; and let the data of
the label and the averages at the pair be moves of those at the centre by at most `ϑ₇`.  Then
`‖B̂_1‖ ≤ η`.

As `η` is arbitrary, `‖B̂_1‖ ≤ C_d ε₁` and `K_h‖B̂_1‖ ≤ C_d ε_⋆` can be reached, by the choice of
`ϑ₇`. -/
theorem MinimiserConstants.exists_hasThirdHypotheses (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL₀ : 0 < L) :
    ∃ c > (0 : ℝ), ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ {aStar : ℝ}, 0 < aStar →
    ∀ {η : ℝ}, 0 < η → η < Real.log 2 → ∃ ϑ₇ > (0 : ℝ),
    ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ}
      {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}, HasSupportMovedMinimiser K hr hG Kd →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.B₃ * (2 * aStar) ≤ c →
    ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = aStar →
    ∀ {ε εs δ : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀ →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ → 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ ϑ₇ → 0 ≤ δ → δ ≤ ϑ₇ →
      4 * (L : ℝ) ^ 2 * K.B₃ * aStar ≤ εs → Kd.Cd' * εs ≤ K.a₁v →
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {U₀ : GField G C.size},
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U₀ →
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε
        (Data.averages 𝔫.cubeTest.hr U₀ n) →
      (∀ hh, ∀ b ∈ (h𝒳 X hX).boxBonds hL (P.oldOrder n) hh,
        (f X).box (P.oldOrder n) b ∈ G.lie ∧ ‖(f X).box (P.oldOrder n) b‖ ≤ δ) →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRegularCentre 𝔫.cubeTest.hr
        𝔫.cubeTest.hG (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩
          ℓ.supportPlus)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
            (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X))) →
      0 ≤ 𝒵.chain.bound → (𝒵.chainAt (f X)).HasSmallPolydisc 𝔫.cubeTest.a₀v c →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).PlaqDevLE
        (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) ϑ₇
          𝒵.chain.field₂ →
    ∀ {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size} {F₂ : GField G C.size} {α : ℝ},
      G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) (Data.averages 𝔫.cubeTest.hr U₀ n).toConfig ε
          (C.complexAverages U n) →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRealMinimiser 𝔫.cubeTest.hG
        (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
          𝔫.cubeTest.a₀v (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
            (h𝒳.bodySecondData hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f U H₁ H₂ H₃) F₂ α →
      0 ≤ α → α ≤ ϑ₇ →
      (∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
        H₁ b.1 b.2 ∈ G.lie ∧ C.spacing n * ‖H₁ b.1 b.2‖ ≤ ϑ₇) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn (((h𝒳 X hX).stageLocalSeq hL 𝔫 0).layerBonds i hi)
        ((𝒵.chain.labelData X).toComplex i) ϑ₇ ((h𝒳.pairArguments hL 𝔫 R
          (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 U f H₁ H₂ H₃).labelData X i)) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.chainNewSeq hL).layerBonds i hi ∩
        C.bondsWithin i hi (ℓ.bodyDomain X 0)) ((Data.averages 𝔫.cubeTest.hr U₀).toComplex i) ϑ₇
          (C.complexAverages U i)) →
    ∀ {a₀ : ℝ}, K.B₃ * (2 * aStar) ≤ a₀ →
      h𝒳.HasThirdHypotheses hL 𝔫 X (f X).old (AreSmallOld.bodyCentre 𝒳 𝔫 X 𝒵 f)
        (h𝒳.bodyData hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f U H₁ H₂ H₃) a₀ (2 * aStar) η
        (6 * (C₂₄ * (C.M : ℝ) ^ 7 * ε) * (C.spacing (P.oldOrder n) / C.spacing n)) εs
        (2 * (Cs * (K.B₃ * (2 * aStar)) +
          (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ)))
        (2 * (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ)) := by
  obtain ⟨c₁, hc₁, Cs, hCs, Hex⟩ := exists_hasThirdHypotheses_of_isMoveOn (N := N) hr hG hL₀
  obtain ⟨cp, hcp, Hp⟩ := AreSmallOld.exists_isMoveOn_bodyData (N := N) hr hG L
  refine ⟨min c₁ cp, by positivity, Cs, hCs, fun {aStar} ha {η} hη hη₂ ↦ ?_⟩
  obtain ⟨ϑ, hϑ, Hex⟩ := Hex ha
  obtain ⟨δ₀, hδ₀, Hp⟩ := Hp hη
  refine ⟨min (min ϑ aStar) (min δ₀ (cp / (L : ℝ) ^ 2)), by positivity, ?_⟩
  intro K Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ hKd hbox hMc hBa C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε εs δ hε h16
    h5 h₁₄ hϑ₀ hϑ₁ hδ hδϑ hεs hCd R f 𝒵 U₀ h𝒵 hV hB hz hbd hpoly hp U H₁ H₂ H₃ F₂ α hU hF hα hαϑ hH
    hlab havg a₀ ha₀
  simp only [le_min_iff] at hϑ₁ hδϑ hαϑ
  have h₇ : min (min ϑ aStar) (min δ₀ (cp / (L : ℝ) ^ 2)) ≤ ϑ :=
    (min_le_left _ _).trans (min_le_left _ _)
  have h₈ : min (min ϑ aStar) (min δ₀ (cp / (L : ℝ) ^ 2)) ≤ δ₀ :=
    (min_le_right _ _).trans (min_le_left _ _)
  refine Hex hKd hbox hMc (hBa.trans (min_le_left _ _)) h𝔫 h𝔱 (hX := hX) hPa hε h16 h5 h₁₄ hϑ₀
    hϑ₁.1.1 hδ hδϑ.1.1 hεs hCd h𝒵 hV hB hz
    (fun i hi p hpp ↦ (hp i hi p hpp).trans (by gcongr)) hη.le hη₂ hU ?_ ha₀
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  -- the blocks of the outer bonds lie in the last layer of the second link
  have hsub : ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1 ⊆
      ℓ.bodyDomain X 0 \ ℓ.componentInterior X 2 := sdiff_subset_sdiff subset_rfl
    ((componentInterior_subset X).trans (ℓ.unionSites_subset_componentNbhd X))
  have hTW := hsub.trans (h𝒳.bodyDomain_sdiff_subset_secondSupport hX (Nat.zero_le 1) (by norm_num))
  have hTΩ := hsub.trans ((h𝒳.isBodySeq_outerSeqOn hX 𝔫.toBoundaryParams hL (k := 1)
    (by norm_num)).bodyDomain_sdiff_subset_Ω hL)
  have hαc : (C.L : ℝ) ^ 2 * α ≤ cp := (le_div_iff₀' (by positivity)).1 hαϑ.2.2
  refine Hp rfl rfl h𝔟 h𝔫.isMinimalOrbit (hX := hX) hz hbd
    (hpoly.mono (min_le_right _ _)) hF hα hαϑ.2.1 hαc ?_ (fun p hpp ↦ ?_)
    (fun b hb ↦ ⟨(hH b hb).1, (hH b hb).2.trans h₈⟩) (fun i hi ↦ (hlab i hi).mono subset_rfl h₈) ?_
  · rw [h𝔫.a₁v_eq]
    have h₁ : (C.L : ℝ) ^ 2 * α ≤ (C.L : ℝ) ^ 2 * (K.B₃ * aStar) := mul_le_mul_of_nonneg_left
      (hαϑ.1.2.trans (le_mul_of_one_le_left ha.le K.one_le_B₃)) (by positivity)
    have h₂ : 0 ≤ (C.L : ℝ) ^ 2 * (K.B₃ * aStar) := by have := K.B₃_nonneg; positivity
    exact le_trans (by linarith) (Kd.le_of_Cd'_mul_le (le_trans (by linarith) hεs) hCd)
  · exact (hp n ℓ.ord_le p (plaquettesIn_mono (subset_inter hTW hTΩ) hpp)).trans (by gcongr)
  · rw [h𝒵.chain_base]
    exact fun i hi ↦ (havg i hi).mono subset_rfl h₈

/-- **The hypotheses of `prop:third-inside` in a component can be met together** (Core,
`prop:third-inside`, `lem:third-exists`): at the data `1` and the field `1` of the term, on a union
`Y₁ ⊇ X` of cubes of `π_n`, the minimal configuration in the axial gauge has the properties
`Label.IsThirdRealConfig` with the bounds `0`, and the rows `0` those of `Label.IsInsideDatum`. -/
theorem Label.AreSmallOld.exists_isThirdRealConfig_isInsideDatum_one
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {C : CubeSystem} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    {Y₁ : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).IsUnion Y₁)
    (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) {a₀ : ℝ} (ha₀ : 0 ≤ a₀) :
    ∃ (U : SupportField G (Y₁ ∩ ℓ.chainNewSupport 𝒳))
      (B : (j : ℕ) → Fin 4 × Site (C.cellNum j) → GaugeGroup.LieSpace 𝔫.cubeTest.hG),
      ℓ.IsThirdRealConfig P X 𝔫 1 (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) 1 a₀ U B 0 0 ∧
        ℓ.IsInsideDatum P X 𝔫 Y₁ 0 0 := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := Label.exists_isThirdRealConfig_of_agreeIn hr hG
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have HY := h𝔟.minimiserHyp_labelSeqOn_chainNewSupport h𝔫.isMinimalOrbit h𝒳 hL
    (𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi hY)
  have hreg : IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁)
      (Y₁ ∩ ℓ.chainNewSupport 𝒳) 1 0 := isRegularData_one _ _ _
  have hmem := HY.axialMinimiser_mem_regularFields 𝔫.𝔱 le_rfl HY.a₁v_nonneg hreg
  have hreg₁ := hreg.mono HY.a₁v_nonneg
  have hcrit := HY.minimalOrbit.isCritical_of_isMinimal HY.a₁v_nonneg le_rfl hreg₁
    (HY.isMinimal_axialMinimiser 𝔫.𝔱 hreg₁)
  have hax := HY.isAxialGaugeOn_axialMinimiser 𝔫.𝔱 hreg₁
  rw [mul_zero] at hmem
  obtain ⟨B, hB⟩ := H hL rfl h𝔱 (h𝒳 X hX) HY.two_mul_L_le HY.hasCollar
    ((h𝒳.oldNbhd_three_subset hX).trans (inter_subset_inter_right hXY))
    ((h𝒳 X hX).labelSeqOn_agreeIn_depth hL 𝔫 hXY)
    ((hcrit.of_mem_regularFields hmem).mono ha₀) hmem le_rfl hcs.le hax (V := 1)
    (fun _ _ _ _ _ _ ↦ rfl) le_rfl (fun _ _ _ ↦ by simp) (by simpa using 𝔫.cubeTest.hr.pos.le)
  refine ⟨_, B, by simpa using hB, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ by simp⟩

end CoreLean.WilsonLoop
