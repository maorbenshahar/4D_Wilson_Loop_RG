module

public import CoreLean.WilsonLoop.Core.ThirdExistsMovesLink
public import CoreLean.WilsonLoop.Core.ThirdExistsMovesPair
public import CoreLean.WilsonLoop.Core.WilsonTailAtConstructionPairs

/-!
# The third configuration at a complex pair — `lem:third-exists`

The hypotheses (a) and (b) of `prop:third-inside` at a pair which satisfies the explicit conditions
of `def:evaluation-pairs` and the hypotheses of `prop:first-configuration` and
`prop:second-configuration`, and which need not be real.  The second configuration at the pair
enters through these hypotheses only, and the bounds of the plaquettes of the second configuration
of the centre are proved.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_hasThirdHypotheses_at_complexPair`.

## Implementation notes

* **The bases.**  The first entry of the pair, the forms `𝐇₁`, `𝐇₂`, `𝐇₃` and the base of the pair
  are complex.  Besides there is a real base over the reference field
  (`Label.AreSmallOld.IsCentreBase`), over which the second configuration of the centre is formed;
  in the Core it is the base at the real part of the quantities on which `W₀` depends
  (`def:chain-base`(iii)).

## References

* Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:third-exists`, `eq:third-exists`,
  `prop:second-configuration`, `lem:label-data-complex`, `def:evaluation-pairs`, `def:chain-base`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The third configuration exists** (Core, `lem:third-exists`), for the domain `Y_1 = 𝖻_X`, at
complex pairs.  There are `c, a > 0` and `C_s ≥ 1`, which depend on `G`, `r_G` and
`L`; for every `a_⋆ > 0` and `0 < η < log 2`, and for the numbers of `thm:minimiser`,
`prop:free-data`, `prop:box-pair`, `lem:collar-flow` and `lem:chain-link` with `2B₃a_⋆ ≤ c`, there
are `K_⋄, C_τ ≥ 1` and `c₀ > 0`; and if `2a_⋆ ≤ c₀` there are `c₁₀'', c', ϑ₁ > 0` and
`C₃, C₂₉ ≥ 1` with the following property (`c'` is the number `ϑ₇` of the Core).  Let

* the numbers `ε`, `r_⋄`, `α`, `τ` be small in terms of `c₁₀''` and `c'` (`IsWilsonMoveSmall`);
* the centres of the body be formed at the reference field `U₀`, which satisfies the hypotheses of
  `prop:first-configuration` and `prop:second-configuration` with `t ≤ ϑ₁`
  (`Label.AreSmallOld.IsWilsonTailCentreAt`), and at real fields of the component of size at most
  `c'`, those of the box at most `δ ≤ c'`.

Then there are the field `y₃` and the transformation `k₃` of the first configuration
(`Label.AreSmallOld.IsBodyFirstMap`), such that the hypotheses (a) and (b) of `prop:third-inside`
hold (`HasThirdHypotheses`) with the constants of `MinimiserConstants.exists_hasThirdHypotheses` at
every pair `𝐔 = e^{ia₀A'}U` and forms `𝐇₁, 𝐇₂, 𝐇₃`

* with the explicit conditions of `def:evaluation-pairs`, `α` the bound of the plaquettes of `U` and
  `τ` that of `A'`;
* which satisfies the hypotheses of the two propositions at a number `ς` with `Mς ≤ c'`, when there
  is a real base over `U₀` with a constant at most `ς` whose transformation in the second link is
  within `ς` of that of the base of the pair;
* with `𝐇₁` in `𝔤^c` and `a_n‖𝐇₁‖ ≤ c'` on the part of `𝖻_X` outside `X^{∼1}`. -/
theorem MinimiserConstants.exists_hasThirdHypotheses_at_complexPair (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL28 : 28 ≤ L) :
    ∃ c > (0 : ℝ), ∃ aᵥ₀ > (0 : ℝ), ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ {aStar : ℝ}, 0 < aStar →
    ∀ {η : ℝ}, 0 < η → η < Real.log 2 →
    ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ} {ν : FlowNumbers}
      {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}, K.IsMinimalOrbit hr hG →
      HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ →
      0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ → K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑl Cl → K.B₃ * (2 * aStar) ≤ c →
    ∃ Kc Cτ c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cτ ∧ 0 < c₀ ∧ (2 * aStar ≤ c₀ →
      ∃ c₁₀'' > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ ϑ₁ > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₉ ≥ (1 : ℝ),
    ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = aStar →
    ∀ {ε rc α τ εs δ : ℝ},
      IsWilsonMoveSmall C n P.toOperationParams c₁₀'' c' Kc C₂₄ Cτ ε rc α τ →
      0 ≤ δ → δ ≤ c' → 4 * (L : ℝ) ^ 2 * K.B₃ * aStar ≤ εs →
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {aᵥ t tΛ : ℝ}
      {Zr Zr₂ : MinimiserCentre G C.toScales} {U₀ : GField G C.size}, aᵥ ≤ aᵥ₀ →
      h𝒳.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs t tΛ Zr Zr₂ U₀ →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
        (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ c') →
      (∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ c') →
      (∀ hh, ∀ b ∈ (h𝒳 X hX).boxBonds hL (P.oldOrder n) hh, ‖(f X).box (P.oldOrder n) b‖ ≤ δ) →
    ∃ (y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size)
      (k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size →
        (Matrix (Fin N) (Fin N) ℂ)ˣ),
      h𝒳.IsBodyFirstMap hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν X 𝒵 f Zr hr c₉ B₈ C₂₄
        (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ C₂₉ t ε ϑ₁ y₃ k₃ ∧
    -- the pair with the explicit conditions
    ∀ {Y : Finset (Site C.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U : SupportField G Y},
      SupportField.restrict Y U₀ = U →
    ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size}
      {F : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' F →
      (∀ m ≤ n, bd.plaq m ≤ α) → (∀ m ≤ n, bd.form m ≤ τ) →
    -- its arguments, and the base of the centre
    ∀ {H₁ H₂ H₃ : Form1 N C.size} {τ₀ ς : ℝ} {B : FlowBase N C.toScales}
      {g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔄 A'' : Form1 N C.size},
      h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
        (𝒵.chainAt (f X)) hr c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A''
          (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 q.toConfig f H₁ H₂ H₃) →
      h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1)
        𝒵.box Zr₂ (𝒵.chainAt (f X)) t τ₀ tΛ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
          (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς B g₂ 𝔄
            (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 q.toConfig f H₁ H₂ H₃)
              (k₃ B 𝔄 H₃) →
    ∀ {τ₁ : ℝ} {B₁ : FlowBase N C.toScales} {g₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      h𝒳.IsCentreBase hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2)
        (ℓ.bodyCubes X 1) 𝒵.box (𝒵.chainAt (f X)) Zr Zr₂ hr c₉ B₈
        (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₁ ε B₁ g₁ → τ₁ ≤ ς →
      (∀ x ∈ ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1, AnchorBound (g₂ x * (g₁ x)⁻¹) ς) →
      C.M * ς ≤ c' →
      (∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
        H₁ b.1 b.2 ∈ G.lieC ∧ C.spacing n * ‖H₁ b.1 b.2‖ ≤ c') →
    ∀ {a₀ : ℝ}, K.B₃ * (2 * aStar) ≤ a₀ →
      h𝒳.HasThirdHypotheses hL 𝔫 X (f X).old (AreSmallOld.bodyCentre 𝒳 𝔫 X 𝒵 f)
        (h𝒳.bodyData hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f q.toConfig H₁ H₂ H₃) a₀ (2 * aStar) η
        (6 * (C₂₄ * (C.M : ℝ) ^ 7 * ε) * (C.spacing (P.oldOrder n) / C.spacing n)) εs
        (2 * (Cs * (K.B₃ * (2 * aStar)) +
          (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ)))
        (2 * (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ))) := by
  have hL₀ : 0 < L := by omega
  obtain ⟨c, hc, Cs, hCs, Hex⟩ := exists_hasThirdHypotheses_of_isMoveOn (N := N) hr hG hL₀
  obtain ⟨a, ha, Hconf⟩ := AreSmallOld.exists_isFramedMoveOn_secondConfig (G := G) hr hG hL₀
  refine ⟨c, hc, a, ha, Cs, hCs, fun {aStar} haS {η} hη hη₂ ↦ ?_⟩
  obtain ⟨ϑ₇, hϑ₇, Hex⟩ := Hex haS
  obtain ⟨δ₁, hδ₁, Hmove⟩ := AreSmallOld.exists_isMoveOn_pairThirdData hr hG L hη
  intro K Kd eMc ν c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg Cβ hK hKd hMc hν₀ hν₁ hδr hBd hβ₀
    hβ₁ hfree hgen hc₁₀' hc₁₄ hC₂₄ hbox hfl hl hBa
  have hC₂₄' := zero_le_one.trans hC₂₄
  obtain ⟨Kc, Cm, Cτ, c₀, hKc, hCm, hCτ, hc₀, H⟩ :=
    hKd.exists_hasDataMoves hK hL28 hMc hfree hgen hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c₃, hc₃, C₃, hC₃, C₂₉, hC₂₉, Hconf⟩ :=
    Hconf hK hMc hν₀ hν₁ hδr hBd hβ₀ hβ₁ hfree hc₁₀' hC₂₄' hbox hfl hl
  refine ⟨Kc, Cτ, c₀, hKc, hCτ, hc₀, fun ha₀ ↦ ?_⟩
  obtain ⟨c₁₀'', c₁, h₁₀, -, h₁₀le, hc₁, H⟩ := H aStar haS ha₀
  have hCm₀ := one_pos.trans_le hCm
  have hC₂₉₀ := one_pos.trans_le hC₂₉
  -- the size of the moves
  set d := min ϑ₇ δ₁ with hd
  have hd₀ : 0 < d := by positivity
  have hdϑ : d ≤ ϑ₇ := min_le_left _ _
  have hdδ : d ≤ δ₁ := min_le_right _ _
  refine ⟨min c₁₀'' (c₃ / 5), by positivity,
    min (min c₁ c₁₄) (min (min d (d / Cm)) (min ϑ₄ (d / C₂₉))), by positivity, ϑ₁, hϑ₁, C₃, hC₃,
    C₂₉, hC₂₉, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε rc α τ εs δ hsm hδ hδc hεs R f 𝒵 aᵥ t tΛ Zr Zr₂ U₀ haᵥ
    h𝒵 hB hA hBδ
  have hε := hsm.rc_pos.trans_le hsm.rc_le
  have h₁₀₁ := min_le_left c₁₀'' (c₃ / 5)
  have h₁₀₂ := min_le_right c₁₀'' (c₃ / 5)
  have hbox₀ := hsm.box_le
  have hlab := hsm.labelMoveSize_le
  simp only [le_min_iff] at hbox₀ hlab hδc
  have h𝔱' : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [TransportRule.ofRetained_mean, h𝔱.transport_eq, h𝔫.mean_eq]
  -- the boundary layer of the body
  have hTs := (boundaryLayer_subset_boundaryStrip (𝔟 := 𝔫.toBoundaryParams)).trans
    (boundaryStrip_bodyDomain_subset hL (ℓ := ℓ) (X := X))
  have hT₁ : DistGE ((7 * C.L ^ 𝔫.toBoundaryParams.eMc + 3) * C.L ^ n)
      (ℓ.boundaryLayer 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)) (ℓ.bodyDomain X 1)ᶜ :=
    ((h𝒳.isChainDomains_bodyDomain hX 𝔫.toBoundaryParams).distGE (by omega)).mono le_rfl
      boundaryLayer_subset subset_rfl
  have hXs := (h𝒳.isChainDomains_bodyDomain hX 𝔫.toBoundaryParams).unionSites_subset
  have hTX : ∀ x ∈ ℓ.boundaryLayer 𝔫.toBoundaryParams (ℓ.bodyDomain X 0), ∀ X' ∈ 𝒳,
      x ∉ ℓ.componentInterior X' 2 := fun x hx ↦
    forall_notMem_componentInterior_of_mem_boundaryStrip hL hXs
        (boundaryLayer_subset_boundaryStrip hx)
  have hYcell := (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 0)).of_dvd
      (C.cells_side_dvd_pi ℓ.ord_le)
  have hcell := isUnion_boundaryLayer (ℓ := ℓ) (𝔟 := 𝔫.toBoundaryParams) hYcell
  obtain ⟨y₃, k₃, hmap, Hconf⟩ := Hconf h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂
    h𝔱' (h𝒳 X hX).isActive.one_le_oldOrder (h𝒳 X hX).oldOrder_lt (h𝒳.areConfigDomains_bodyCubes hX)
    (h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (by norm_num)) hcell hT₁ hTX hε
    (hsm.pow_mul_le.trans (by linarith)) (hsm.pow_mul_R_le.trans (by linarith)) hbox₀.1.2 h𝒵.t_le
    h𝒵.tΛ_nonneg h𝒵.isFirstCentre h𝒵.isSecondCentre (h𝒵.hasSmallNumbers.mono haᵥ)
  refine ⟨y₃, k₃, hmap, ?_⟩
  intro Y hY U hU βd Br bd q A' F hq hbα hbτ H₁ H₂ H₃ τ₀ ς B g₂ 𝔄 A'' hA₁ hA₂ τ₁ B₁ g₁ hB₁
    hτ₁ hg₁ hς hH a₀ ha₀'
  simp only [le_min_iff] at hς
  obtain ⟨-, ⟨hςd, -⟩, hς₄, hςC⟩ := hς
  rw [le_div_iff₀' hC₂₉₀] at hςC
  have hP := h𝒵.isWilsonPartCentreAt
  have hdata := H h𝔫 h𝔱.usesAxialOrMeanTransports hPa (hsm.of_le h₁₀₁
    ((min_le_left _ _).trans (min_le_left _ _)) le_rfl le_rfl) hY hU
    hP.toIsWilsonCentreAt hP.chain_labelData
    (fun i hi b hb ↦ ⟨(hB i hi b hb).1, (hB i hi b hb).2.trans
      ((min_le_left _ _).trans (min_le_left _ _))⟩)
    (fun m hm ↦ (hA m hm).trans ((min_le_left _ _).trans (min_le_left _ _))) hq hbα hbτ
    ((le_div_iff₀' hCm₀).1 hlab.2.1.2)
  -- the second configurations at the pair and at the centre
  obtain ⟨hς₀, hconf, κ, hκ, hc₂, hc₂'⟩ := Hconf hA₁ hA₂ hB₁ hτ₁ (fun x hx ↦ hg₁ x (hTs hx)) hς₄
  have hz := h𝒵.isSecondCentre.isRegularCentre
  rw [hν₀, hν₁, ← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq] at hz
  have hne := (h𝒳.areConfigDomains_bodyCubes hX).first.isConn.nonempty
  have ht₀ := h𝒵.isFirstCentre.nonneg hne
  have htς : t ≤ δ₁ := by
    obtain ⟨m₃, m₂, hm₃, hm₂, -, hle⟩ := hA₂.exists_le
    have hm₃₀ := hm₃.nonneg hne
    have hτ₀ := hA₁.nonneg hne
    have htΛ := h𝒵.tΛ_nonneg
    have hB₈ := zero_le_one.trans hfree.one_le
    have he₁ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε := by positivity
    have he₂ : 0 ≤ 32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
    have := le_mul_of_one_le_left hς₀ C.one_le_cast_M
    linarith
  have hd₁ : min (min c₁ c₁₄) (min (min d (d / Cm)) (min ϑ₄ (d / C₂₉))) ≤ d :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hdiff := h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (k := 1) (by norm_num)
  have hcomp := h𝒳.componentsIn_bodyDomain hX (Nat.zero_le 3)
  have hbody := Hmove h𝔫.L_eq h𝔫.r_eq (h𝒳 := h𝒳) hYcell hXs
    ((h𝒵.isFirstCentre.plaqDevLE_base ht₀ (boundaryLayer_subset.trans
      ((bodyDomain_mono (Nat.zero_le 2)).trans (CubeGrid.subset_enlargeSites _ 1 _)))).mono
        (fun _ ↦ subset_rfl) subset_rfl htς)
    (h𝒳.plaqDevLE_of_outerSeqOn (hconf.second.mono (hςC.trans hdδ)).plaqDev_le hdiff hT₁ hTX)
    hκ (hc₂.mono subset_rfl (hςC.trans hdδ)) (hc₂'.mono subset_rfl (hςC.trans hdδ))
    (fun b hb ↦ ⟨(hH b (bondsIn_mono hTs hb)).1, (mul_le_mul_of_nonneg_right
      (C.spacing_monotone (ℓ.sc_le _)) (norm_nonneg _)).trans
        ((hH b (bondsIn_mono hTs hb)).2.trans (hd₁.trans hdδ))⟩)
    (fun X' hX' hXY i hi ↦ by
      obtain rfl : X' = X := mem_singleton.1 (hcomp ▸ mem_componentsIn.2 ⟨hX', hXY⟩)
      exact (hdata.isMoveOn_labelData H₁ H₂ H₃ i hi).mono subset_rfl hdδ)
    (fun i hi ↦ hP.chain_base ▸ (hdata.isMoveOn_averages i hi).mono (inter_subset_inter_left
      (Scales.bondsWithin_mono (bodyDomain_mono (Nat.zero_le 2)))) hdδ)
  exact Hex hKd hbox hMc hBa h𝔫 h𝔱 (hX := hX) hPa hε (hsm.pow_mul_le.trans (by linarith))
    (hsm.pow_mul_R_le.trans (by linarith)) hbox₀.1.2 (by positivity) (hbox₀.2.1.1.trans hdϑ) hδ
    (hδc.2.1.1.trans hdϑ) hεs h𝒵.star_le hP
    hdata.plaqSmallOn (fun hh b hb ↦ ⟨(hB _ hh b hb).1, hBδ hh b hb⟩)
    (AreSmallOld.inter_chainOuterRegion_inter_eq (P := P) (𝒳 := 𝒳)
      (h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (k := 1) (by norm_num)) ▸ hz)
    (hconf.second.mono (hςC.trans hdϑ)).plaqDev_le hη.le hη₂
    (hdata.isMoveOn_top.mono (fun _ hb ↦ (Scales.mem_outerBonds.1 hb).1) le_rfl) hbody ha₀'

end CoreLean.WilsonLoop
