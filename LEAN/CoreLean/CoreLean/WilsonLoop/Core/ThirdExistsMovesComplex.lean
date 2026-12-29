module

public import CoreLean.WilsonLoop.Core.ThirdExistsDomains
public import CoreLean.WilsonLoop.Core.WilsonTailAtConstructionPairs

/-!
# The third configuration of the body at a complex pair — `lem:third-exists`

The case `Y₁ = 𝖻_X` of `MinimiserConstants.exists_hasThirdHypothesesOn_at_complexPair`: the
hypotheses (a) and (b) of `prop:third-inside` at a pair which satisfies the explicit conditions
of `def:evaluation-pairs` and the hypotheses of `prop:first-configuration` and
`prop:second-configuration`, and which need not be real.  The second configuration at the pair
enters through these hypotheses only, and the bounds of the plaquettes of the second configuration
of the centre are proved.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_hasThirdHypotheses_at_complexPair`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsWilsonTailCentreAt.isChainCentreAt`: the centres of the
  body satisfy the conditions of the general case.

## References

* Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:third-exists`, `eq:third-exists`,
  `prop:second-configuration`, `lem:component-hypotheses`, `def:evaluation-pairs`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The centres of the body are centres of the chain** on the domains `𝖻_X`, `𝖻_X^{∼1}` and
`𝖻_X^{∼2}` (Core, `lem:component-hypotheses`(ii), `lem:third-exists`). -/
theorem Label.AreSmallOld.IsWilsonTailCentreAt.isChainCentreAt {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {hX : X ∈ 𝒳} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {ν : FlowNumbers}
    {c₉ B₈ ϑ₁ aᵥ ε εs t tΛ : ℝ} {Zr Zr₂ : MinimiserCentre G C.toScales} {U : GField G C.size}
    (h : h𝒳.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs t tΛ Zr Zr₂ U) :
    h𝒳.IsChainCentreAt hL 𝔫 R (ℓ.bodyDomain X 0) (ℓ.bodyCubes X 1) (ℓ.bodyCubes X 2) 𝒵 f K Kd ν
      c₉ B₈ ϑ₁ aᵥ ε εs t tΛ Zr Zr₂ U (𝒵.chainAt (f X)) where
  isThirdCentreAt := h.isWilsonPartCentreAt.isThirdCentreAt
  star_le := h.star_le
  t_le := h.t_le
  tΛ_nonneg := h.tΛ_nonneg
  isFirstCentre := h.isFirstCentre
  isSecondCentre := h.isSecondCentre
  hasSmallNumbers := h.hasSmallNumbers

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
  obtain ⟨c, hc, a, ha, Cs, hCs, H⟩ := exists_hasThirdHypothesesOn_at_complexPair (N := N) hr hG hL₀
  refine ⟨c, hc, a, ha, Cs, hCs, fun {aStar} haS {η} hη hη₂ ↦ ?_⟩
  intro K Kd eMc ν c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg Cβ hK hKd hMc hν₀ hν₁ hδr hBd hβ₀ hβ₁
    hfree hc₁₀ hc₁₄ hC₂₄ hbox hfl hl hBa
  obtain ⟨Kc, Cτ, c₀, hKc, hCτ, hc₀, H⟩ := H haS hη hη₂ hK hKd hMc hν₀ hν₁ hδr hBd hβ₀ hβ₁ hfree
    hc₁₀ hc₁₄ hC₂₄ hbox hfl hl hBa
  refine ⟨Kc, Cτ, c₀, hKc, hCτ, hc₀, fun ha₀ ↦ ?_⟩
  obtain ⟨c₁₀', h₁₀, c', hc', ϑ₁, hϑ₁, C₃, hC₃, C₂₉, hC₂₉, H⟩ := H ha₀
  refine ⟨c₁₀', h₁₀, c', hc', ϑ₁, hϑ₁, C₃, hC₃, C₂₉, hC₂₉, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε rc α τ εs δ hsm hδ hδc hεs R f 𝒵 aᵥ t tΛ Zr Zr₂ U₀ haᵥ
    h𝒵 hB hA hBδ
  have hcomp := h𝒳.componentsIn_bodyDomain hX (Nat.zero_le 3)
  have hXc : X ∈ ℓ.componentsIn 𝒳 (ℓ.bodyDomain X 0) := hcomp ▸ mem_singleton_self X
  have hone {X'} (hX' : X' ∈ ℓ.componentsIn 𝒳 (ℓ.bodyDomain X 0)) : X' = X :=
    mem_singleton.1 (hcomp ▸ hX')
  obtain ⟨y₃, k₃, hmap, H⟩ := H (h𝒳 := h𝒳) h𝔫 h𝔱 (h𝒳 X hX).isActive.one_le_oldOrder
    (h𝒳 X hX).oldOrder_lt hPa (h𝒳.isChainDomains_bodyDomain hX 𝔫.toBoundaryParams)
    (h𝒳.areConfigDomains_bodyCubes hX) hsm hδ hδc hεs haᵥ h𝒵.isChainCentreAt
    (fun X' hX' ↦ by obtain rfl := hone hX'; exact hB)
    (fun X' hX' ↦ by obtain rfl := hone hX'; exact hA)
    (fun X' hX' ↦ by obtain rfl := hone hX'; exact hBδ)
  refine ⟨y₃, k₃, hmap, ?_⟩
  intro Y hY U hU βd Br bd q A' F hq hbα hbτ H₁ H₂ H₃ τ₀ ς B g₂ 𝔄 A'' hA₁ hA₂ τ₁ B₁ g₁ hB₁
    hτ₁ hg₁ hς hH a₀ ha₀'
  have hTs := (boundaryLayer_subset_boundaryStrip (𝔟 := 𝔫.toBoundaryParams)).trans
    (boundaryStrip_bodyDomain_subset hL (ℓ := ℓ) (X := X))
  exact (H ((bodyDomain_mono (Nat.zero_le 2)).trans hY) hU hq hbα hbτ hA₁ hA₂ hB₁ hτ₁
    (fun x hx ↦ hg₁ x (hTs hx)) hς (fun b hb ↦ ⟨(hH b (bondsIn_mono hTs hb)).1,
      (mul_le_mul_of_nonneg_right (C.spacing_monotone (ℓ.sc_le _)) (norm_nonneg _)).trans
        (hH b (bondsIn_mono hTs hb)).2⟩) ha₀').2 X hXc

end CoreLean.WilsonLoop
