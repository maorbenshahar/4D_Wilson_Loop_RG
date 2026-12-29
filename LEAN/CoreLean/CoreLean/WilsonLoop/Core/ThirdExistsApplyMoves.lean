module

public import CoreLean.WilsonLoop.Core.ThirdExists
public import CoreLean.WilsonLoop.Core.ThirdExistsMoves
public import CoreLean.WilsonLoop.Core.ThirdExistsMovesLink

/-!
# The third configuration from the second one as a move of the reference field

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:third-exists`.  The proof reads
the first two configurations at two places only: on the boundary layer of `Y₁` the second
configuration at the pair and the field `c_2^r` of the centre are transforms of small moves of the
reference field by transformations near one function with values in `G`, and `c_2^r` has small
plaquettes.  Here these are the hypotheses.  So the statement does not depend on the maps of
`lem:chain-link` and `lem:collar-flow` from which the pair is built.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_hasThirdHypothesesOn_of_isFramedMoveOn`:
  `lem:third-exists` from these properties of the second configuration.

## References

* Core, `lem:third-exists`, `eq:third-exists`, `eq:third-sequence`, `prop:second-configuration`,
  `prop:third-inside`, `lem:label-data-complex`, `def:evaluation-pairs`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The third configuration exists, from the second one as a move of the reference field** (Core,
the proof of `lem:third-exists`), for every domain `Y₁` of the chain, at complex pairs.  The numbers
are as in `MinimiserConstants.exists_hasThirdHypothesesOn_at_complexPair`; those of `lem:chain-link`
and `lem:collar-flow` do not enter, and `K_⋄`, `C_τ` and the bound `c₀` of `2a_⋆` are chosen before
`a_⋆`.  Let the centre `Z` of the chain be formed at the reference
field `U₀`, which satisfies the hypotheses of the first two configurations with `t ≤ c'`, and let
the pair satisfy the explicit conditions of `def:evaluation-pairs`.  Let moreover, on the boundary
layer of `Y₁`,

* `c₂` at the pair and the field `c_2^r` of the centre be `(e^{ia₀F}U₀)^k` with `F` in `𝔤^c`,
  `a_i‖F‖ ≤ c'`, and `k` within `c'` of one function `κ` with values in `G`;
* `𝐇₁` be in `𝔤^c` with `a_i‖𝐇₁‖ ≤ c'`;

and let the plaquettes of `c_2^r` be at most `c'` on its support.  Then the averages of `c_1^r` are
regular with `ε_⋆` on the layers of `eq:third-sequence`, and the hypotheses (a) and (b) of
`prop:third-inside` hold in every component `X ⊆ Y₁`. -/
theorem MinimiserConstants.exists_hasThirdHypothesesOn_of_isFramedMoveOn (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL₀ : 0 < L) :
    ∃ c > (0 : ℝ), ∃ Cs : ℝ, 1 ≤ Cs ∧
    ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ} {ν : FlowNumbers}
      {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}, K.IsMinimalOrbit hr hG →
      HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
    ∃ Kc Cτ c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cτ ∧ 0 < c₀ ∧ ∀ {aStar : ℝ}, 0 < aStar →
      K.B₃ * (2 * aStar) ≤ c → 2 * aStar ≤ c₀ → ∀ {η : ℝ}, 0 < η → η < Real.log 2 →
      ∃ c' > (0 : ℝ),
    ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳},
      P.aStar = aStar →
    -- the domains
    ∀ {Y₁ Y₄ : Finset (Site C.size)} {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsChainDomains 𝔫.toBoundaryParams 𝒳 Y₁ ((C.pi n ℓ.ord_le).unionSites Y₂)
        ((C.pi n ℓ.ord_le).unionSites Y₃) Y₄ →
      ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃ →
    ∀ {ε rc α τ εs δ : ℝ},
      IsWilsonMoveSmall C n P.toOperationParams c₁₀ c' Kc C₂₄ Cτ ε rc α τ →
      0 ≤ δ → δ ≤ c' → 4 * (L : ℝ) ^ 2 * K.B₃ * aStar ≤ εs → Kd.Cd' * εs ≤ K.a₁v →
    -- the centre and the fields of the components
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {Z : ℓ.ChainCentre G}
      {t tΛ : ℝ} {Zr Zr₂ : MinimiserCentre G C.toScales} {U₀ : GField G C.size}, t ≤ c' →
      h𝒳.IsThirdCentreAt hL 𝔫 R Y₁ 𝒵 f K Kd c₉ B₈ ε εs U₀ Z →
      h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ 𝒵.box Zr Z t →
      h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₂ 𝒵.box Zr₂ Z t tΛ →
      (∀ X (hX : X ∈ ℓ.componentsIn 𝒳 Y₁), ∀ i (hi : i ≤ C.k),
        ∀ b ∈ (h𝒳 X (mem_componentsIn.1 hX).1).boxBonds hL i hi,
          (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ c') →
      (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, ∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ c') →
      (∀ X (hX : X ∈ ℓ.componentsIn 𝒳 Y₁), ∀ hh,
        ∀ b ∈ (h𝒳 X (mem_componentsIn.1 hX).1).boxBonds hL (P.oldOrder n) hh,
          ‖(f X).box (P.oldOrder n) b‖ ≤ δ) →
    -- the pair with the explicit conditions
    ∀ {Y : Finset (Site C.size)}, Y₁ ⊆ Y → ∀ {U : SupportField G Y},
      SupportField.restrict Y U₀ = U →
    ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size}
      {F : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' F →
      (∀ m ≤ n, bd.plaq m ≤ α) → (∀ m ≤ n, bd.form m ≤ τ) →
    -- the second configurations at the pair and at the centre
    ∀ {H₁ H₂ H₃ : Form1 N C.size} {κ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      (∀ x ∈ ℓ.boundaryLayer 𝔫.toBoundaryParams Y₁, κ x ∈ G.carrier) →
      ℓ.toDomainSeq.IsFramedMoveOn G (ℓ.boundaryLayer 𝔫.toBoundaryParams Y₁) Z.base κ c'
        (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus ((C.pi n ℓ.ord_le).unionSites Y₂)
          ((C.pi n ℓ.ord_le).unionSites Y₃) Z
            (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 q.toConfig f H₁ H₂ H₃)) →
      ℓ.toDomainSeq.IsFramedMoveOn G (ℓ.boundaryLayer 𝔫.toBoundaryParams Y₁) Z.base κ c'
        Z.field₂.toConfig →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).PlaqDevLE
        ((C.pi n ℓ.ord_le).unionSites Y₂ ∩
          (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) c' Z.field₂ →
      (∀ b ∈ bondsIn (ℓ.boundaryLayer 𝔫.toBoundaryParams Y₁),
        H₁ b.1 b.2 ∈ G.lieC ∧ ℓ.toDomainSeq.spacingAt b.2 * ‖H₁ b.1 b.2‖ ≤ c') →
    ∀ {a₀ : ℝ}, K.B₃ * (2 * aStar) ≤ a₀ →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.thirdSetting 𝔫.toBoundaryParams hL Y₁).D'
        (Y₁ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
          (Data.averages 𝔫.cubeTest.hr Z.field₁) εs ∧
      ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, h𝒳.HasThirdHypothesesOn hL 𝔫 Y₁ X (f X).old
        (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z)
        (h𝒳.pairThirdData hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 f q.toConfig H₁ H₂ H₃ Y₁
          ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y₃) Z) a₀ (2 * aStar) η
        (6 * (C₂₄ * (C.M : ℝ) ^ 7 * ε) * (C.spacing (P.oldOrder n) / C.spacing n)) εs
        (2 * (Cs * (K.B₃ * (2 * aStar)) +
          (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ)))
        (2 * (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ)) := by
  obtain ⟨c, hc, Cs, hCs, Hex⟩ := exists_hasThirdHypothesesOn_of_isMoveOn (N := N) hr hG hL₀
  refine ⟨c, hc, Cs, hCs, ?_⟩
  intro K Kd eMc ν c₉ B₈ c₁₀ c₁₄ C₂₄ hK hKd hMc hν₀ hν₁ hc₁₄ hC₂₄ hbox
  have hC₂₄' := zero_le_one.trans hC₂₄
  obtain ⟨Kc, Cτ, c₀, hKc, hCτ, hc₀, H⟩ := hKd.exists_hasDataMovesOn hK hMc hc₁₄ hC₂₄ hbox
  refine ⟨Kc, Cτ, c₀, hKc, hCτ, hc₀, fun {aStar} haS hBa ha₀ {η} hη hη₂ ↦ ?_⟩
  obtain ⟨ϑ₇, hϑ₇, Hex⟩ := Hex haS
  obtain ⟨δ₁, hδ₁, Hmove⟩ := AreSmallOld.exists_isMoveOn_pairThirdData hr hG L hη
  obtain ⟨c₁, hc₁, H⟩ := H aStar haS ha₀
  refine ⟨min (min c₁ c₁₄) (min ϑ₇ δ₁), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 hPa Y₁ Y₄ Y₂ Y₃ hY hD ε rc α τ εs δ hsm hδ hδc hεs hstar R f
    𝒵 Z t tΛ Zr Zr₂ U₀ htc h𝒵 hZ hZ₂ hB hA hBδ
  have hdiff := h𝒳.sdiff_chainNbhd_subset_supportPlus
    ((CubeGrid.unionSites_mono hD.second_subset_first).trans hD.subset_union_treatedRegion)
  have hε := hsm.rc_pos.trans_le hsm.rc_le
  have hbox₀ := hsm.box_le
  have hlab := hsm.labelMoveSize_le
  simp only [le_min_iff] at hbox₀ hlab hδc
  -- the boundary layer of `Y₁`
  have hYdist := hY.distGE (by omega)
  have hTX : ∀ x ∈ ℓ.boundaryLayer 𝔫.toBoundaryParams Y₁, ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2 :=
    fun x hx ↦ forall_notMem_componentInterior_of_mem_boundaryStrip hL hY.unionSites_subset
      (boundaryLayer_subset_boundaryStrip hx)
  have hT₁ := hYdist.mono le_rfl (boundaryLayer_subset (ℓ := ℓ) (𝔟 := 𝔫.toBoundaryParams))
    subset_rfl
  have hYcell : (C.cells n ℓ.ord_le).IsUnion Y₁ := hY.isUnion₁.of_dvd
    (Scales.grid_side_dvd _ _ (by omega))
  intro Y hYY U hU βd Br bd q A' F hq hbα hbτ H₁ H₂ H₃ κ hκ hc₂ hc₂' hplaq hH a₀ ha₀'
  have hd₁ : min (min c₁ c₁₄) (min ϑ₇ δ₁) ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hdϑ : min (min c₁ c₁₄) (min ϑ₇ δ₁) ≤ ϑ₇ := (min_le_right _ _).trans (min_le_left _ _)
  have hdδ : min (min c₁ c₁₄) (min ϑ₇ δ₁) ≤ δ₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hdata := H h𝔫 h𝔱.usesAxialOrMeanTransports hPa (hsm.of_le le_rfl hd₁ le_rfl le_rfl) hYcell
    hYY hU h𝒵.label h𝒵.labelData_eq
    (fun X hX i hi b hb ↦ ⟨(hB X hX i hi b hb).1, (hB X hX i hi b hb).2.trans hd₁⟩)
    (fun X hX m hm ↦ (hA X hX m hm).trans hd₁) hq hbα hbτ (le_min hlab.2.1 hlab.2.2)
  have hz := hZ₂.isRegularCentre
  rw [hν₀, hν₁, ← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq] at hz
  have hthird := Hmove h𝔫.L_eq h𝔫.r_eq (h𝒳 := h𝒳) hYcell hY.unionSites_subset
    (hZ.plaqDevLE_base (hZ.nonneg hD.first.isConn.nonempty) (boundaryLayer_subset.trans
      (hY.subset₁₂.trans (hY.subset₂₃.trans (CubeGrid.subset_enlargeSites _ 1 _))))
        |>.mono (fun _ ↦ subset_rfl) subset_rfl (htc.trans hdδ))
    (h𝒳.plaqDevLE_of_outerSeqOn (hplaq.mono (fun _ ↦ subset_rfl) subset_rfl hdδ) hdiff hT₁ hTX)
    hκ (hc₂.mono subset_rfl hdδ) (hc₂'.mono subset_rfl hdδ)
    (fun b hb ↦ ⟨(hH b hb).1, (hH b hb).2.trans hdδ⟩)
    (fun X hX hXY i hi ↦ (hdata.isMoveOn_labelData X (mem_componentsIn.2 ⟨hX, hXY⟩) H₁ H₂ H₃ i
      hi).mono subset_rfl (min_le_right _ _))
    (fun i hi ↦ h𝒵.base_eq ▸ (hdata.isMoveOn_averages i hi).mono subset_rfl (min_le_right _ _))
  exact Hex hKd hbox hMc hBa h𝔫 h𝔱 (hY.isUnion₁.of_dvd (Scales.grid_side_dvd _ _ (by omega)))
    (𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi hY.isUnion₂) hYdist hY.unionSites_subset hPa hε
    hsm.pow_mul_le hsm.pow_mul_R_le hbox₀.1.2
    (by positivity) hbox₀.2.1 hδ hδc.2.1 hεs hstar h𝒵
    hdata.plaqSmallOn (fun X hX hh b hb ↦ ⟨(hB X hX _ hh b hb).1, hBδ X hX hh b hb⟩)
    (AreSmallOld.inter_chainOuterRegion_inter_eq (P := P) (𝒳 := 𝒳) hdiff ▸ hz)
    (hplaq.mono (fun _ ↦ subset_rfl) subset_rfl hdϑ) hη.le hη₂
    (fun X hX ↦ (hdata.isMoveOn_top X hX).mono (fun _ hb ↦ (Scales.mem_outerBonds.1 hb).1) le_rfl)
    hthird ha₀'

end CoreLean.WilsonLoop
