module

public import CoreLean.WilsonLoop.Core.ThirdExists
public import CoreLean.WilsonLoop.Core.ThirdExistsMoves

/-!
# The third configuration at a pair with a real second configuration — `lem:third-exists`

`MinimiserConstants.exists_hasThirdHypotheses` proves the hypotheses (a) and (b) of
`prop:third-inside` from the moves of the averages and of the data of the label at `𝐔`.  Here `𝐔` is
the configuration of a pair with the explicit conditions of `def:evaluation-pairs`, for which these
moves are small (`HasSupportMovedMinimiser.exists_hasDataMoves`), and the smallness is that of the
numbers of the pair (`IsWilsonMoveSmall`).

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_hasThirdHypotheses_at_pair`.

## References

* Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:third-exists`, `eq:third-exists`,
  `lem:label-data-complex`, `def:evaluation-pairs`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The third configuration exists at a pair with a real second configuration** (Core,
`lem:third-exists`), for the domain `Y_1 = 𝖻_X`.  There are `c > 0` and `C_s ≥ 1`, which depend on
`G`, `r_G` and `L`, and for every `a_⋆ > 0` and `0 < η < log 2` there is `ϑ₇ > 0`; for the numbers
of `thm:minimiser`, `prop:free-data` and `prop:box-pair` with `2B₃a_⋆ ≤ c` there are `K_⋄, C_τ ≥ 1`
and `c₀ > 0`, and if `2a_⋆ ≤ c₀` numbers `c₁₀'', c' > 0`, with the following property.  Let

* the numbers `ε`, `r_⋄`, `α`, `τ` be small in terms of `c₁₀''` and `c'` (`IsWilsonMoveSmall`),
  which contains `C₂₄M⁷ε ≤ c'` and `K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c'` of `eq:third-exists`;
* the centres of the Wilson part be formed at `U₀`, whose restriction to `Y ⊇ 𝖻_X^{∼2}` is `U`, and
  at real fields of the component of size at most `c'`, those of the box at most `δ ≤ ϑ₇`;
* `𝐔 = e^{ia₀A'}U` be a pair with the explicit conditions of `def:evaluation-pairs`, `α` the bound
  of the plaquettes of `U` and `τ` that of `A'`;
* the second configuration at the pair be a gauge field `F₂`, regular with `α₂ ≤ ϑ₇` as `c_2^r` is,
  and `𝐇₁` real with `a_n‖𝐇₁‖ ≤ ϑ₇` on the part of `𝖻_X` outside `X^{∼1}`.

Then the hypotheses (a) and (b) of `prop:third-inside` hold (`HasThirdHypotheses`) with the
constants of `MinimiserConstants.exists_hasThirdHypotheses`. -/
theorem MinimiserConstants.exists_hasThirdHypotheses_at_pair (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL28 : 28 ≤ L) :
    ∃ c > (0 : ℝ), ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ {aStar : ℝ}, 0 < aStar →
    ∀ {η : ℝ}, 0 < η → η < Real.log 2 → ∃ ϑ₇ > (0 : ℝ),
    ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ}
      {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, K.IsMinimalOrbit hr hG →
      HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ →
      0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ → K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      K.B₃ * (2 * aStar) ≤ c →
    ∃ Kc Cτ c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cτ ∧ 0 < c₀ ∧ (2 * aStar ≤ c₀ →
      ∃ c₁₀'' c' : ℝ, 0 < c₁₀'' ∧ 0 < c' ∧
    ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = aStar →
    ∀ {ε rc α τ εs δ : ℝ},
      IsWilsonMoveSmall C n P.toOperationParams c₁₀'' c' Kc C₂₄ Cτ ε rc α τ →
      0 ≤ δ → δ ≤ ϑ₇ → 4 * (L : ℝ) ^ 2 * K.B₃ * aStar ≤ εs → Kd.Cd' * εs ≤ K.a₁v →
    ∀ {Y : Finset (Site C.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G C.size}
      {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U₀ →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
        (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ c') →
      (∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ c') →
      (∀ hh, ∀ b ∈ (h𝒳 X hX).boxBonds hL (P.oldOrder n) hh, ‖(f X).box (P.oldOrder n) b‖ ≤ δ) →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRegularCentre 𝔫.cubeTest.hr
        𝔫.cubeTest.hG (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩
          ℓ.supportPlus)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
            (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X))) →
      0 ≤ 𝒵.chain.bound → (𝒵.chainAt (f X)).HasSmallPolydisc 𝔫.cubeTest.a₀v c →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).PlaqDevLE
        (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) ϑ₇
          𝒵.chain.field₂ →
    ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size}
      {F : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' F →
      (∀ m ≤ n, bd.plaq m ≤ α) → (∀ m ≤ n, bd.form m ≤ τ) →
    ∀ {H₁ H₂ H₃ : Form1 N C.size} {F₂ : GField G C.size} {α₂ : ℝ},
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRealMinimiser 𝔫.cubeTest.hG
        (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
          𝔫.cubeTest.a₀v (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
            (h𝒳.bodySecondData hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f q.toConfig H₁ H₂ H₃) F₂ α₂ →
      0 ≤ α₂ → α₂ ≤ ϑ₇ →
      (∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
        H₁ b.1 b.2 ∈ G.lie ∧ C.spacing n * ‖H₁ b.1 b.2‖ ≤ ϑ₇) →
    ∀ {a₀ : ℝ}, K.B₃ * (2 * aStar) ≤ a₀ →
      h𝒳.HasThirdHypotheses hL 𝔫 X (f X).old (AreSmallOld.bodyCentre 𝒳 𝔫 X 𝒵 f)
        (h𝒳.bodyData hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f q.toConfig H₁ H₂ H₃) a₀ (2 * aStar) η
        (6 * (C₂₄ * (C.M : ℝ) ^ 7 * ε) * (C.spacing (P.oldOrder n) / C.spacing n)) εs
        (2 * (Cs * (K.B₃ * (2 * aStar)) +
          (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ)))
        (2 * (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ))) := by
  obtain ⟨c, hc, Cs, hCs, Hex⟩ := exists_hasThirdHypotheses (N := N) hr hG (by omega : 0 < L)
  refine ⟨c, hc, Cs, hCs, fun {aStar} ha {η} hη hη₂ ↦ ?_⟩
  obtain ⟨ϑ₇, hϑ₇, Hex⟩ := Hex ha hη hη₂
  refine ⟨ϑ₇, hϑ₇, ?_⟩
  intro K Kd eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hK hKd hMc hfree hgen hc₁₀' hc₁₄ hC₂₄ hbox hBa
  obtain ⟨Kc, Cm, Cτ, c₀, hKc, hCm, hCτ, hc₀, H⟩ :=
    hKd.exists_hasDataMoves hK hL28 hMc hfree hgen hc₁₀' hc₁₄ hC₂₄ hbox
  refine ⟨Kc, Cτ, c₀, hKc, hCτ, hc₀, fun ha₀ ↦ ?_⟩
  obtain ⟨c₁₀'', c₁, h₁₀, -, h₁₀le, hc₁, H⟩ := H aStar ha ha₀
  have hCm₀ := one_pos.trans_le hCm
  refine ⟨c₁₀'', min c₁ (min c₁₄ (min ϑ₇ (ϑ₇ / Cm))), h₁₀, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε rc α τ εs δ hsm hδ hδϑ hεs hCd Y hY U₀ U hU R f 𝒵 h𝒵 hB
    hA hBδ hz hbd hpoly hp βd Br bd q A' F hq hbα hbτ H₁ H₂ H₃ F₂ α₂ hF hα hαϑ hH a₀ ha₀
  have hε := hsm.rc_pos.trans_le hsm.rc_le
  have hC₂₄' := zero_le_one.trans hC₂₄
  have hbox₀ := hsm.box_le
  have hlab := hsm.labelMoveSize_le
  simp only [le_min_iff] at hbox₀ hlab
  have hdata := H h𝔫 h𝔱.usesAxialOrMeanTransports hPa (hsm.mono (min_le_left _ _) le_rfl) hY hU
    h𝒵.toIsWilsonCentreAt h𝒵.chain_labelData
    (fun i hi b hb ↦ ⟨(hB i hi b hb).1, (hB i hi b hb).2.trans (min_le_left _ _)⟩)
    (fun m hm ↦ (hA m hm).trans (min_le_left _ _)) hq hbα hbτ
    ((le_div_iff₀' hCm₀).1 hlab.2.2.2)
  exact Hex hKd hbox hMc hBa h𝔫 h𝔱 (hX := hX) hPa hε (hsm.pow_mul_le.trans (by linarith))
    (hsm.pow_mul_R_le.trans (by linarith)) hbox₀.2.1 (by positivity) hbox₀.2.2.1 hδ hδϑ hεs hCd h𝒵
    hdata.plaqSmallOn (fun hh b hb ↦ ⟨(hB _ hh b hb).1, hBδ hh b hb⟩) hz hbd hpoly hp
    (hdata.isMoveOn_top.mono (fun _ hb ↦ (Scales.mem_outerBonds.1 hb).1) le_rfl) hF hα hαϑ hH
    (hdata.isMoveOn_labelData H₁ H₂ H₃) (fun i hi ↦ (hdata.isMoveOn_averages i hi).mono
      (inter_subset_inter_left (Scales.bondsWithin_mono (bodyDomain_mono (Nat.zero_le 2)))) le_rfl)
    ha₀

end CoreLean.WilsonLoop
