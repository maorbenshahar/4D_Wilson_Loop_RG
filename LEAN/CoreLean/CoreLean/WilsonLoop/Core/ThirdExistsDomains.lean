module

public import CoreLean.WilsonLoop.Core.ThirdExists
public import CoreLean.WilsonLoop.Core.ThirdExistsMoves
public import CoreLean.WilsonLoop.Core.ThirdExistsMovesLink

/-!
# The third configuration on a domain of the chain at a complex pair — `lem:third-exists`

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:third-exists`, for every domain `Y₁` of
`def:chain-pair`: a union of cubes of `π_n` or of the finer grid, which contains the treated
components it meets, with the fields of the term given in all these components.  The pair satisfies
the explicit conditions of `def:evaluation-pairs` and the hypotheses of `prop:first-configuration`
and `prop:second-configuration` on `Y₃` and `Y₂`, and need not be real.  Then the hypotheses (a)
and (b) of `prop:third-inside` hold in every component `X ⊆ Y₁`, and the averages of `c_1^r` are
regular with `ε_⋆` on the layers of the refinement `eq:third-sequence`.

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.IsChainCentreAt`: the centre of the chain at a gauge field
  satisfies the hypotheses of the three configurations on `Y₃`, `Y₂` and `Y₁`.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_hasThirdHypothesesOn_at_complexPair`:
  `lem:third-exists`.

## Implementation notes

* **The bases.**  The first entry of the pair, the forms `𝐇₁`, `𝐇₂`, `𝐇₃` and the base of the pair
  are complex.  Besides there is a real base over the reference field
  (`Label.AreSmallOld.IsCentreBase`), over which the second configuration of the centre is formed;
  in the Core it is the base at the real part of the quantities on which `W₀` depends
  (`def:chain-base`(iii)).
* **The form `𝐇₁`.**  The bound is asked for `𝐇₁` in place of `𝐇'_1 = Ad_{k₂}^{-1}𝐇₁`, on the
  boundary layer of `Y₁` (`Label.boundaryLayer`), a part of the sites within `6M_c a_n` of the
  complement of `Y₁`.

## References

* Core, `lem:third-exists`, `eq:third-exists`, `eq:third-sequence`, `def:chain-pair`,
  `prop:second-configuration`, `prop:third-inside`, `lem:label-data-complex`,
  `def:evaluation-pairs`, `def:chain-base`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The conditions on the centre of the chain at the gauge field `U` of the base** (Core, the
setting and the hypotheses of `lem:third-exists` at the reference field), on the domains `Y₁`, `Y₂`
and `Y₃` of `def:chain-pair`: the centre of the third link is formed at `U` and at the real fields
`f` of the components `X ⊆ Y₁` (`IsThirdCentreAt`), with the number `ε` and the constant `ε_⋆` of
the regular data of `c₁`; and `U` satisfies the hypotheses of `prop:first-configuration` on `Y₃`
with the constant `t ≤ ϑ₁` and those of `prop:second-configuration` on `Y₂` with the constants `t`
and `t_Λ ≥ 0`, where the numbers of the centres are at most `aᵥ`. -/
structure Label.AreSmallOld.IsChainCentreAt {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (Y₁ : Finset (Site C.size))
    (Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers) (ν : FlowNumbers)
    (c₉ B₈ ϑ₁ aᵥ ε εs t tΛ : ℝ) (Zr Zr₂ : MinimiserCentre G C.toScales) (U : GField G C.size)
    (Z : ℓ.ChainCentre G) : Prop where
  /-- The centre of the third link on `Y₁` is formed at `U` and at `f`. -/
  isThirdCentreAt : h𝒳.IsThirdCentreAt hL 𝔫 R Y₁ 𝒵 f K Kd c₉ B₈ ε εs U Z
  /-- The data of `c₁` are regular enough for `thm:background-field`. -/
  star_le : Kd.Cd' * εs ≤ K.a₁v
  /-- The constant of the reference field is small. -/
  t_le : t ≤ ϑ₁
  /-- The constant of the gauge of the box is not negative. -/
  tΛ_nonneg : 0 ≤ tΛ
  /-- The hypotheses of `prop:first-configuration`. -/
  isFirstCentre : h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ 𝒵.box Zr Z t
  /-- The hypotheses of `prop:second-configuration`. -/
  isSecondCentre : h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₂ 𝒵.box Zr₂ Z t tΛ
  /-- The numbers of the centres are small. -/
  hasSmallNumbers : Z.HasSmallNumbers Zr ν.a₀v aᵥ

/-- **The third configuration exists** (Core, `lem:third-exists`), for every domain `Y₁` of the
chain, at complex pairs.  There are `c, a > 0` and `C_s ≥ 1`, which depend on `G`, `r_G` and `L`;
for every `a_⋆ > 0` and `0 < η < log 2`, and for the numbers of `thm:minimiser`, `prop:free-data`,
`prop:box-pair`, `lem:collar-flow` and `lem:chain-link` with `2B₃a_⋆ ≤ c`, there are
`K_⋄, C_τ ≥ 1` and `c₀ > 0`; and if `2a_⋆ ≤ c₀` there are `c₁₀'', c', ϑ₁ > 0` and `C₃, C₂₉ ≥ 1`
with the following property (`c'` is the number `ϑ₇` of the Core).  Let

* `Y₁`, `Y₂`, `Y₃` be domains of the chain (`Label.IsChainDomains`, with either grid of `Y₁`;
  `Label.AreConfigDomains`);
* the numbers `ε`, `r_⋄`, `α`, `τ` be small in terms of `c₁₀''` and `c'` (`IsWilsonMoveSmall`),
  which contains `b₀ ≤ c'`;
* the centre `Z` of the chain be formed at the reference field `U₀`, which satisfies the hypotheses
  of `prop:first-configuration` and `prop:second-configuration` with `t ≤ ϑ₁` (`IsChainCentreAt`),
  and at real fields of size at most `c'` in every component `X ⊆ Y₁`, those of the boxes at most
  `δ ≤ c'`.

Then there are the field `y₃` and the transformation `k₃` of the first configuration
(`Label.AreSmallOld.IsFirstMap`), such that at every pair `𝐔 = e^{ia₀A'}U` on `Y ⊇ Y₁` and forms
`𝐇₁, 𝐇₂, 𝐇₃`

* with the explicit conditions of `def:evaluation-pairs`, `α` the bound of the plaquettes of `U` and
  `τ` that of `A'`;
* which satisfies the hypotheses of the two propositions at a number `ς` with `Mς ≤ c'`, when there
  is a real base over `U₀` with a constant at most `ς` whose transformation in the second link is
  within `ς` of that of the base of the pair;
* with `𝐇₁` in `𝔤^c` and `N(𝐇₁) ≤ c'` on the boundary layer of `Y₁`, in the units of the label,

the averages of `c_1^r` on the layers of the refinement `eq:third-sequence` of the sequence of the
label on `Y₁ ∖ 𝒲₂` are regular with `ε_⋆`, and for every component `X ⊆ Y₁` the hypotheses (a) and
(b) of `prop:third-inside` hold with `ε₁ = 2a_⋆`, `ε'₁ = ε_⋆` and the constants of
`MinimiserConstants.exists_hasThirdHypothesesOn_of_isMoveOn` (`HasThirdHypothesesOn`), where
`‖B̂_1‖ ≤ η`.  As `η` is chosen before the other numbers, `K_h‖B̂_1‖ ≤ C_d ε_⋆` is the case
`η ≤ C_d ε_⋆/K_h`. -/
theorem MinimiserConstants.exists_hasThirdHypothesesOn_at_complexPair (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL₀ : 0 < L) :
    ∃ c > (0 : ℝ), ∃ aᵥ₀ > (0 : ℝ), ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ {aStar : ℝ}, 0 < aStar →
    ∀ {η : ℝ}, 0 < η → η < Real.log 2 →
    ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ} {ν : FlowNumbers}
      {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}, K.IsMinimalOrbit hr hG →
      HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑl Cl → K.B₃ * (2 * aStar) ≤ c →
    ∃ Kc Cτ c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cτ ∧ 0 < c₀ ∧ (2 * aStar ≤ c₀ →
      ∃ c₁₀'' > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ ϑ₁ > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₉ ≥ (1 : ℝ),
    ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳},
      1 ≤ P.oldOrder n → P.oldOrder n < n → P.aStar = aStar →
    -- the domains
    ∀ {Y₁ Y₄ : Finset (Site C.size)} {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsChainDomains 𝔫.toBoundaryParams 𝒳 Y₁ ((C.pi n ℓ.ord_le).unionSites Y₂)
        ((C.pi n ℓ.ord_le).unionSites Y₃) Y₄ →
      ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃ →
    ∀ {ε rc α τ εs δ : ℝ},
      IsWilsonMoveSmall C n P.toOperationParams c₁₀'' c' Kc C₂₄ Cτ ε rc α τ →
      0 ≤ δ → δ ≤ c' → 4 * (L : ℝ) ^ 2 * K.B₃ * aStar ≤ εs →
    -- the centre and the fields of the components
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {Z : ℓ.ChainCentre G}
      {aᵥ t tΛ : ℝ} {Zr Zr₂ : MinimiserCentre G C.toScales} {U₀ : GField G C.size}, aᵥ ≤ aᵥ₀ →
      h𝒳.IsChainCentreAt hL 𝔫 R Y₁ Y₂ Y₃ 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs t tΛ Zr Zr₂ U₀ Z →
      (∀ X (hX : X ∈ ℓ.componentsIn 𝒳 Y₁), ∀ i (hi : i ≤ C.k),
        ∀ b ∈ (h𝒳 X (mem_componentsIn.1 hX).1).boxBonds hL i hi,
          (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ c') →
      (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, ∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ c') →
      (∀ X (hX : X ∈ ℓ.componentsIn 𝒳 Y₁), ∀ hh,
        ∀ b ∈ (h𝒳 X (mem_componentsIn.1 hX).1).boxBonds hL (P.oldOrder n) hh,
          ‖(f X).box (P.oldOrder n) b‖ ≤ δ) →
      ∃ (y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size)
        (k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size →
          (Matrix (Fin N) (Fin N) ℂ)ˣ),
        h𝒳.IsFirstMap hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ Z 𝒵 f Zr hr c₉ B₈ C₂₄
          (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ C₂₉ t ε ϑ₁ y₃ k₃ ∧
    -- the pair with the explicit conditions
    ∀ {Y : Finset (Site C.size)}, Y₁ ⊆ Y → ∀ {U : SupportField G Y},
      SupportField.restrict Y U₀ = U →
    ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size}
      {F : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' F →
      (∀ m ≤ n, bd.plaq m ≤ α) → (∀ m ≤ n, bd.form m ≤ τ) →
    -- its arguments, and the base of the centre
    ∀ {H₁ H₂ H₃ : Form1 N C.size} {τ₀ ς : ℝ} {B : FlowBase N C.toScales}
      {g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔄 A'' : Form1 N C.size},
      h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ 𝒵.box Zr Z hr c₉ B₈
        (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A''
          (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 q.toConfig f H₁ H₂ H₃) →
      h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ 𝒵.box Zr₂ Z t τ₀ tΛ
        (C₂₄ * (C.M : ℝ) ^ 7 * ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς B g₂ 𝔄
          (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 q.toConfig f H₁ H₂ H₃)
            (k₃ B 𝔄 H₃) →
    ∀ {τ₁ : ℝ} {B₁ : FlowBase N C.toScales} {g₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      h𝒳.IsCentreBase hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ 𝒵.box Z Zr Zr₂ hr c₉ B₈
        (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₁ ε B₁ g₁ → τ₁ ≤ ς →
      (∀ x ∈ ℓ.boundaryLayer 𝔫.toBoundaryParams Y₁, AnchorBound (g₂ x * (g₁ x)⁻¹) ς) →
      C.M * ς ≤ c' →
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
        (2 * (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ))) := by
  obtain ⟨c, hc, Cs, hCs, Hex⟩ := exists_hasThirdHypothesesOn_of_isMoveOn (N := N) hr hG hL₀
  obtain ⟨a, ha, Hconf⟩ := AreSmallOld.exists_isFramedMoveOn_secondConfig (G := G) hr hG hL₀
  refine ⟨c, hc, a, ha, Cs, hCs, fun {aStar} haS {η} hη hη₂ ↦ ?_⟩
  obtain ⟨ϑ₇, hϑ₇, Hex⟩ := Hex haS
  obtain ⟨δ₁, hδ₁, Hmove⟩ := AreSmallOld.exists_isMoveOn_pairThirdData hr hG L hη
  intro K Kd eMc ν c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg Cβ hK hKd hMc hν₀ hν₁ hδr hBd hβ₀ hβ₁
    hfree hc₁₀ hc₁₄ hC₂₄ hbox hfl hl hBa
  have hC₂₄' := zero_le_one.trans hC₂₄
  obtain ⟨Kc, Cτ, c₀, hKc, hCτ, hc₀, H⟩ := hKd.exists_hasDataMovesOn hK hMc hc₁₄ hC₂₄ hbox
  obtain ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c₃, hc₃, C₃, hC₃, C₂₉, hC₂₉, Hconf⟩ :=
    Hconf hK hMc hν₀ hν₁ hδr hBd hβ₀ hβ₁ hfree hc₁₀ hC₂₄' hbox hfl hl
  refine ⟨Kc, Cτ, c₀, hKc, hCτ, hc₀, fun ha₀ ↦ ?_⟩
  obtain ⟨c₁, hc₁, H⟩ := H aStar haS ha₀
  have hC₂₉₀ := one_pos.trans_le hC₂₉
  -- the size of the moves
  set d := min ϑ₇ δ₁ with hd
  have hd₀ : 0 < d := by positivity
  have hdϑ : d ≤ ϑ₇ := min_le_left _ _
  have hdδ : d ≤ δ₁ := min_le_right _ _
  refine ⟨min c₁₀ (c₃ / 5), by positivity, min (min c₁ c₁₄) (min d (min ϑ₄ (d / C₂₉))),
    by positivity, ϑ₁, hϑ₁, C₃, hC₃, C₂₉, hC₂₉, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 h1 hhn hPa Y₁ Y₄ Y₂ Y₃ hY hD ε rc α τ εs δ hsm hδ hδc hεs R f
    𝒵 Z aᵥ t tΛ Zr Zr₂ U₀ haᵥ hZ hB hA hBδ
  have hdiff := h𝒳.sdiff_chainNbhd_subset_supportPlus
    ((CubeGrid.unionSites_mono hD.second_subset_first).trans hD.subset_union_treatedRegion)
  have hε := hsm.rc_pos.trans_le hsm.rc_le
  have h₁₀₁ := min_le_left c₁₀ (c₃ / 5)
  have h₁₀₂ := min_le_right c₁₀ (c₃ / 5)
  have hbox₀ := hsm.box_le
  have hlab := hsm.labelMoveSize_le
  simp only [le_min_iff] at hbox₀ hlab hδc
  have h𝔱' : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [TransportRule.ofRetained_mean, h𝔱.transport_eq, h𝔫.mean_eq]
  -- the boundary layer of `Y₁`
  have hYdist := hY.distGE (by omega)
  have hTX : ∀ x ∈ ℓ.boundaryLayer 𝔫.toBoundaryParams Y₁, ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2 :=
    fun x hx ↦ forall_notMem_componentInterior_of_mem_boundaryStrip hL hY.unionSites_subset
      (boundaryLayer_subset_boundaryStrip hx)
  have hT₁ := hYdist.mono le_rfl (boundaryLayer_subset (ℓ := ℓ) (𝔟 := 𝔫.toBoundaryParams))
    subset_rfl
  have hYcell : (C.cells n ℓ.ord_le).IsUnion Y₁ := hY.isUnion₁.of_dvd
    (Scales.grid_side_dvd _ _ (by omega))
  obtain ⟨y₃, k₃, hmap, Hconf⟩ := Hconf h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂
    h𝔱' h1 hhn hD hdiff (isUnion_boundaryLayer hYcell) hT₁ hTX hε
    (hsm.pow_mul_le.trans (by linarith)) (hsm.pow_mul_R_le.trans (by linarith)) hbox₀.1.2 hZ.t_le
    hZ.tΛ_nonneg hZ.isFirstCentre hZ.isSecondCentre (hZ.hasSmallNumbers.mono haᵥ)
  refine ⟨y₃, k₃, hmap, ?_⟩
  intro Y hYY U hU βd Br bd q A' F hq hbα hbτ H₁ H₂ H₃ τ₀ ς B g₂ 𝔄 A'' hA₁ hA₂ τ₁ B₁ g₁ hB₁
    hτ₁ hg₁ hς hH a₀ ha₀'
  simp only [le_min_iff] at hς
  obtain ⟨-, hςd, hς₄, hςC⟩ := hς
  rw [le_div_iff₀' hC₂₉₀] at hςC
  have h𝒵 := hZ.isThirdCentreAt
  have hd₁ : min (min c₁ c₁₄) (min d (min ϑ₄ (d / C₂₉))) ≤ c₁ :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hdata := H h𝔫 h𝔱.usesAxialOrMeanTransports hPa (hsm.of_le h₁₀₁ hd₁ le_rfl le_rfl) hYcell hYY
    hU h𝒵.label h𝒵.labelData_eq
    (fun X hX i hi b hb ↦ ⟨(hB X hX i hi b hb).1, (hB X hX i hi b hb).2.trans hd₁⟩)
    (fun X hX m hm ↦ (hA X hX m hm).trans hd₁) hq hbα hbτ hlab.2.1
  -- the second configurations at the pair and at the centre
  obtain ⟨hς₀, hconf, κ, hκ, hc₂, hc₂'⟩ := Hconf hA₁ hA₂ hB₁ hτ₁ hg₁ hς₄
  have hz := hZ.isSecondCentre.isRegularCentre
  rw [hν₀, hν₁, ← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq] at hz
  have hne := hD.first.isConn.nonempty
  have ht₀ := hZ.isFirstCentre.nonneg hne
  have htς : t ≤ δ₁ := by
    obtain ⟨m₃, m₂, hm₃, hm₂, -, hle⟩ := hA₂.exists_le
    have hm₃₀ := hm₃.nonneg hne
    have hτ₀ := hA₁.nonneg hne
    have htΛ := hZ.tΛ_nonneg
    have hB₈ := zero_le_one.trans hfree.one_le
    have he₁ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε := by positivity
    have he₂ : 0 ≤ 32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
    have := le_mul_of_one_le_left hς₀ C.one_le_cast_M
    linarith
  have hthird := Hmove h𝔫.L_eq h𝔫.r_eq (h𝒳 := h𝒳) hYcell hY.unionSites_subset
    (hZ.isFirstCentre.plaqDevLE_base ht₀ (boundaryLayer_subset.trans
      (hY.subset₁₂.trans (hY.subset₂₃.trans (CubeGrid.subset_enlargeSites _ 1 _))))
        |>.mono (fun _ ↦ subset_rfl) subset_rfl htς)
    (h𝒳.plaqDevLE_of_outerSeqOn (hconf.second.mono (hςC.trans hdδ)).plaqDev_le hdiff hT₁ hTX)
    hκ (hc₂.mono subset_rfl (hςC.trans hdδ)) (hc₂'.mono subset_rfl (hςC.trans hdδ))
    (fun b hb ↦ ⟨(hH b hb).1, (hH b hb).2.trans
      (((min_le_right _ _).trans (min_le_left _ _)).trans hdδ)⟩)
    (fun X hX hXY i hi ↦ (hdata.isMoveOn_labelData X (mem_componentsIn.2 ⟨hX, hXY⟩) H₁ H₂ H₃ i
      hi).mono subset_rfl hdδ)
    (fun i hi ↦ h𝒵.base_eq ▸ (hdata.isMoveOn_averages i hi).mono subset_rfl hdδ)
  exact Hex hKd hbox hMc hBa h𝔫 h𝔱 (hY.isUnion₁.of_dvd (Scales.grid_side_dvd _ _ (by omega)))
    (𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi hY.isUnion₂) hYdist hY.unionSites_subset hPa hε
    (hsm.pow_mul_le.trans (by linarith)) (hsm.pow_mul_R_le.trans (by linarith)) hbox₀.1.2
    (by positivity) (hbox₀.2.1.trans hdϑ) hδ (hδc.2.1.trans hdϑ) hεs hZ.star_le h𝒵
    hdata.plaqSmallOn (fun X hX hh b hb ↦ ⟨(hB X hX _ hh b hb).1, hBδ X hX hh b hb⟩)
    (AreSmallOld.inter_chainOuterRegion_inter_eq (P := P) (𝒳 := 𝒳) hdiff ▸ hz)
    (hconf.second.mono (hςC.trans hdϑ)).plaqDev_le hη.le hη₂
    (fun X hX ↦ (hdata.isMoveOn_top X hX).mono (fun _ hb ↦ (Scales.mem_outerBonds.1 hb).1) le_rfl)
    hthird ha₀'

end CoreLean.WilsonLoop
