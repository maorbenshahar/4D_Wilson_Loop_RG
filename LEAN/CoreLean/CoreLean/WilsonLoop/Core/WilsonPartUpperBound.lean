module

public import CoreLean.WilsonLoop.Core.LabelConfigRealPair
public import CoreLean.WilsonLoop.Core.LocalPartReal
public import CoreLean.WilsonLoop.Core.WilsonTailAtPair

/-!
# The Wilson part of a component at a real pair — `prop:lumped-real`

By `lem:wilson-tail` the Wilson part `𝖶_X` at a real pair differs from its local part `W^loc_X` by
`ω_T + 3(N + 1)β 𝒩_𝖻 t²`.  The configurations `c^{(0)}_X` and `U^r_0` of the pair are those of the
label and of the box at a gauge field `V'` of `T^{(n)}`, whose plaquettes are at most `5ε`
(`HasSupportMovedMinimiser.exists_isRealLabelStagesAt_and_isRealFields`).  So the bound of the local
part (`Core/LocalPartReal.lean`) gives one of `𝖶_X`.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_re_wilsonPart_le`:
  `𝖶_X ≤ -A(g''(·)⁻²χ_{W_h}, U_{h,1/2}(F)) + η_W(5ε) + 3ω' + ω₅ + ω_T + 3(N + 1)β 𝒩_𝖻(t² + t'²)`,
  `t' = 2L²B₃a_⋆`.

## Implementation notes

* The centres of the box and of the label are formed at a field `V` with plaquettes of at most `ε`,
  and the averages of the pair are moved from `V` by at most `r_⋄ ≤ ε`; so `η_W` is taken at `5ε`,
  the bound of the plaquettes of `V'`.
* `𝖶_X` is the Wilson part of `def:wilson-part` at the parameters one, the piece with the empty
  triple (`Label.AreSmallOld.wilsonPart`), and `ω_T` is the number of `lem:wilson-tail` for its
  difference from `W^loc_X`.  The pieces with a nonempty triple (`lem:term-pieces`(iii), the number
  `ω'_T` of `prop:lumped-real`) are in neither.
* The coupling terms have together the factor `6` for `t = t'`, where the Core has `12`.
* What is left of `prop:lumped-real` is listed in `Core/LocalPartReal.lean`.

## References

* Core, `prop:lumped-real` (the proof), `lem:wilson-tail`, `lem:component-hypotheses`(ii),
  `lem:label-data-complex`, the remarks after `def:chain-pair` and `def:box-pair`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Label SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {r : ℝ} {L : ℕ} {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers}

/-- **The bound of the Wilson part of a component at a real pair** (Core, `prop:lumped-real`, the
proof, "The local part", with `lem:wilson-tail`).  The numbers come in the order of
`HasSupportMovedMinimiser.exists_re_localWilsonPartInner_le`, with `C_s`, `c_s` of `lem:wilson-tail`
first and `c₁₀'`, `c₁₄`, `C₂₄` of `prop:box-pair` beside `c₁₀`.  Let the centres `𝒵` of the box and
of the label of a small and old component `X` be formed at a field `V` with plaquettes of at most
`ε` in `X` and at real fields with the bounds of `lem:label-data-real`; let the averages of the
gauge field `U` of the pair be, on the bonds in `X` with no end in `Λ_X`, a gauge field
`V₁ = e^{iB}V`, `‖B‖ ≤ r_⋄ ≤ ε`; let `ε`, the data and `r_⋄` be small, and let the hypotheses of
`lem:wilson-tail` hold at `U` with `b` and `t` (`HasWilsonTailAt`).  Then

`𝖶_X ≤ -A(g''(·)⁻²χ_{W_h}, U_{h,1/2}(F)) + η_W(5ε) + 3ω' + ω₅ + 3(N + 1)β 𝒩_𝖻 (2L²B₃a_⋆)²
  + ω_T + 3(N + 1)β 𝒩_𝖻 t²`,

`ω_T = A'(g_n⁻²𝒩_𝖻 + N g_n⁻²(LMR_{h+1})⁴)(a_⋆ + b)² e^{-δ₂MR_n/8}`, and the other numbers those of
the bound of the local part. -/
theorem HasSupportMovedMinimiser.exists_re_wilsonPart_le (hL28 : 28 ≤ L)
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    {Q' : ComparisonConstants} (hQ' : Q'.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (Cs cs Co Cω : ℝ) (eMc₀ : ℕ), 1 ≤ Cs ∧ 0 < cs ∧ 0 ≤ Co ∧ 0 ≤ Cω ∧
      ∀ ⦃eMc : ℕ⦄ ⦃c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ⦄ ⦃Q : LocalisedBackgroundConstants⦄,
      eMc₀ ≤ eMc → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ →
      0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ → K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      K.TwoMinimisersComparison hr hG eMc Kd Q →
      summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc →
    ∃ Kc a₀ δ C₀ c A A' : ℝ, 1 ≤ Kc ∧ 0 < a₀ ∧ 0 < δ ∧ 0 ≤ C₀ ∧ 0 < c ∧ 0 ≤ A ∧ 0 ≤ A' ∧
      ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
        (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
        (X : Finset (C.pi n ℓ.ord_le).Idx) (hX : X ∈ 𝒳), P.aStar = a →
      ∀ ε rc : ℝ, 0 < rc → rc ≤ ε →
      (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀'' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀'' →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ cX → Label.labelDataSize C P n δ ε ≤ cX →
      labelMoveSize C P.toOperationParams Kc C₂₄ rc ≤ cX →
      ∀ (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4))
        (f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G)
        (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) (V : GField G (C.cellNum n)),
      h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε V →
      (h𝒳 X hX).IsRealFields hL 𝔫 ε V (f X).old (f X).box (𝒵.label X).coord →
      ∀ (U : GField G C.size) (V₁ : GField G (C.cellNum n)),
      (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X),
          C.complexAverages U.toConfig n b.1 b.2 = V₁ b.1 b.2) →
      G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) V.toConfig rc V₁.toConfig →
      ∀ (H₁ H₂ H₃ : Form1 N C.size) (b t : ℝ),
      K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cs cs P.aStar b →
      h𝒳.HasWilsonTailAt hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 U f H₁ H₂ H₃ b t →
      ∀ (s : StepNumbers) (D : ThresholdData) (β : ℝ) (φ : ℕ → Site C.size → ℝ),
        ℓ.Separated → ℓ.AreCutoffs φ → s.IsAdmissible D C → 𝔫.g = s.g →
        (∀ i, P.oldOrder n ≤ i → i ≤ n → |(s.g (i - 1) ^ 2)⁻¹ - (s.g i ^ 2)⁻¹| ≤ β) →
        (1 + D.β₀) * Real.sqrt P.depth ≤ Real.log (s.ĝ n ^ (-2 : ℤ)) →
        D.γ ≤ Real.exp (-(9 * β)) →
        (h𝒳.wilsonPart hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X φ 𝒵 U.toConfig f H₁ H₂ H₃).re ≤
          -(weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator
              (invCouplingSq 𝔫.g φ n))
              ((ℓ.boxHalfMinimiser P X 𝔫 (f X).old).extend
              (f X).old.background).toConfig).re +
            wilsonTermsBound C P n C₀ c (𝔫.g n) (5 * ε) +
            3 * oldRegionActionBound C P n Co Cω (Q'.δ₂ / 2) (𝔫.g n) +
            A * (𝔫.g n ^ 2)⁻¹ * (C.L * C.M * C.R n) ^ 4 * P.aStar ^ 2 *
              Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) +
            3 * (P.depth + 1) * β * ℓ.wilsonCount P.toOperationParams X
              (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc *
              (2 * (C.L : ℝ) ^ 2 * K.B₃ * P.aStar) ^ 2 +
            (A' * ((𝔫.g n ^ 2)⁻¹ * ℓ.wilsonCount P.toOperationParams X
                (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc +
              P.depth * (𝔫.g n ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) *
              (P.aStar + b) ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) +
            3 * (P.depth + 1) * β * ℓ.wilsonCount P.toOperationParams X
              (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc * t ^ 2) := by
  obtain ⟨Cs, hCs, cs, hcs, HT⟩ :=
    MinimiserConstants.exists_norm_wilsonPart_sub_labelConfig_le hr hG K
  obtain ⟨Co, Cω, eMc₀, hCo, hCω, HL⟩ := hS.exists_re_localWilsonPartInner_le hL28 hK hQ'
  refine ⟨Cs, cs, Co, Cω, eMc₀, hCs, hcs, hCo, hCω, ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ Q heMc₀ hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ hsum
  obtain ⟨A', hA', HT⟩ := HT Q
  obtain ⟨a₁, δ₁, C₀, c, A, ha₁, hδ₁, hC₀, hc₀, hA, HL⟩ := HL heMc₀ hMc hc hb hQ hsum
  obtain ⟨Kc, a₂, δ₂, hKc, ha₂, hδ₂, HR⟩ :=
    hS.exists_isRealLabelStagesAt_and_isRealFields hK hL28 hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  refine ⟨Kc, min a₁ (a₂ / 2), min δ₁ δ₂, C₀, c, A, A', hKc, by positivity, by positivity, hC₀, hc₀,
    hA, hA', fun a ha haa ↦ ?_⟩
  obtain ⟨haa₁, haa₂⟩ := le_min_iff.1 haa
  obtain ⟨c₁, X₁, hc₁, -, hX₁, HL⟩ := HL a ha haa₁
  obtain ⟨c₂, X₂, hc₂, hle, hle', hX₂, HR⟩ := HR a ha (by linarith)
  refine ⟨min (c₁ / 5) c₂, min (X₁ / 5) X₂, by positivity, (min_le_right _ _).trans hle,
    (min_le_right _ _).trans hle', by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε rc hrc hrcε h16 h5 hsm hsize hmove R f 𝒵 V h𝒵 hF U V₁ hU
    hV₁ H₁ H₂ H₃ b t hnum htail s D β φ hℓ hφ hs hg hβ hdepth hγ
  have hε : 0 < ε := hrc.trans_le hrcε
  have hm₁ := min_le_left (c₁ / 5) c₂
  have hm₂ := min_le_right (c₁ / 5) c₂
  obtain ⟨hs₁, hs₂⟩ := le_min_iff.1 hsize
  obtain ⟨V', W, -, hreal, hW, hF'⟩ := HR h𝔫 h𝔱 hPa hrc hrcε (h16.trans (by linarith))
    (h5.trans (by linarith)) (hsm.trans (min_le_right _ _))
    ((Label.labelDataSize_antitone (min_le_right _ _)).trans hs₂)
    (hmove.trans (min_le_right _ _)) h𝒵 hF hU hV₁
  obtain ⟨W', hW', HL⟩ := HL C hL 𝔫 h𝔫 h𝔱 n ℓ P X (h𝒳 X hX) hPa (5 * ε) (by positivity)
    (by linarith) (by linarith)
    ((Label.labelDataSize_mul_le (by norm_num)).trans (by
      linarith [(Label.labelDataSize_antitone (C := C) (P := P) (n := n) (ε := ε)
        (min_le_left δ₁ δ₂)).trans hs₁])) (R X) V' (f X).old (f X).box _ hF'
  obtain rfl : W' = W := Data.toComplex_injective (hW'.trans hW.symm)
  have hlog : 32 * Real.log C.L ≤ 27 * Q.δ₂ * (C.L : ℝ) ^ eMc := by
    rw [hnum.L_eq]
    exact log_le_of_summationR1_le Q.δ₂_pos hsum
  have h₁ := HT 𝔫 h𝔫 hQ hnum hlog h𝒳 hℓ hφ hs hg hβ hdepth hγ hX htail
  have heq := (h𝒳 X hX).extend_realLabelConfig_eqOnBondsIn (F := (f X).old)
    hreal.data_eq (𝒵.label X).coord 0
  rw [localWilsonPartInner_congr (hreal.labelConfig_eq.trans heq.symm) hreal.box_eq] at h₁
  have h₂ := (Complex.re_le_norm _).trans h₁
  rw [Complex.sub_re] at h₂
  linarith [HL s D β φ hℓ hφ hs hg hβ]

end CoreLean.WilsonLoop
