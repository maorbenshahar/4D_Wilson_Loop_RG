module

public import CoreLean.WilsonLoop.Core.WilsonConfigurationsTwoPairs

/-!
# The moves of the data of a label and of the averages at a pair — `lem:label-data-complex`

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:third-exists`: at a pair `𝐔` over
the gauge field `U₀` the data `𝖣_1` of the third configuration are, on the inner bonds, those of the
label and the averages of `𝐔`.  They differ from those of the centre by multiples of
`b₀ = K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄` (`lem:label-data-complex`) and of the forms of the pair
(`prop:relative-average-order`(vi)), so by at most `ϑ₇` under `eq:third-exists`.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.HasDataMovesOn`: the averages of the base are regular in
  the components of a domain, and the averages of the pair and the data of the labels at the pair
  are small moves of those of the base; `HasDataMoves` for the body of one component.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_hasDataMovesOn`, `exists_hasDataMoves`: the
  pairs with the explicit conditions of `def:evaluation-pairs` have these properties.

## References

* Core, `lem:label-data-complex`, `lem:third-exists`, `eq:third-exists`,
  `prop:relative-average-order`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)

/-- **The averages and the data of the label at `𝐔` are moves of those of the centre** (Core, the
proof of `lem:third-exists`, "The function `B̂_1`" on the inner bonds; `lem:label-data-complex`),
for a component `X` and a gauge field `U₀`, the base of the pair:

* the plaquettes of `M^n(U₀)` in `X` are at most `ε`, and `M^n(𝐔) = e^{i𝔠}M^n(U₀)` with
  `‖𝔠‖ ≤ ε` on the bonds in `X`, as `prop:box-pair` asks;
* the data `𝖵^{(0)}_X[𝐔]` are `e^{iB}` times those of the centre, and on `𝖻_X^{∼2}` the averages of
  `𝐔` are `e^{iB}` times those of `U₀`, with `‖B‖ ≤ ϑ`.

All the forms have their values in `𝔤^c`. -/
structure HasDataMoves (ε ϑ : ℝ) (U₀ : GField G C.size) (U : Config N C.size) : Prop where
  /-- The plaquettes of `M^n(U₀)` in `X`. -/
  plaqSmallOn : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε
    (Data.averages 𝔫.cubeTest.hr U₀ n)
  /-- The averages `M^n(𝐔)` in `X`. -/
  isMoveOn_top : G.IsMoveOn (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
    (Data.averages 𝔫.cubeTest.hr U₀ n).toConfig ε (C.complexAverages U n)
  /-- The data of the label. -/
  isMoveOn_labelData : ∀ (H₁ H₂ H₃ : Form1 N C.size) i (hi : i ≤ C.k),
    G.IsMoveOn (((h𝒳 X hX).stageLocalSeq hL 𝔫 0).layerBonds i hi)
      ((𝒵.chain.labelData X).toComplex i) ϑ
        ((h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).labelData X i)
  /-- The averages of `𝐔` on the layers of the new sequence. -/
  isMoveOn_averages : ∀ i (hi : i ≤ C.k), G.IsMoveOn
    ((h𝒳.chainNewSeq hL).layerBonds i hi ∩ C.bondsWithin i hi (ℓ.bodyDomain X 2))
      ((Data.averages 𝔫.cubeTest.hr U₀).toComplex i) ϑ (C.complexAverages U i)

/-- **The averages and the data of the labels at `𝐔` are moves of those of the centre, on a domain
`Y₁`** (Core, the proof of `lem:third-exists`, "The function `B̂_1`" on the inner bonds;
`lem:label-data-complex`), for a centre `Z` of the chain and a gauge field `U₀`, the base of the
pair:

* in every component `X ⊆ Y₁` the plaquettes of `M^n(U₀)` are at most `ε`, and
  `M^n(𝐔) = e^{i𝔠}M^n(U₀)` with `‖𝔠‖ ≤ ε` on the bonds in `X`, as `prop:box-pair` asks;
* for these `X` the data `𝖵^{(0)}_X[𝐔]` are `e^{iB}` times those of the centre, and on `Y₁` the
  averages of `𝐔` are `e^{iB}` times those of `U₀`, with `‖B‖ ≤ ϑ`.

All the forms have their values in `𝔤^c`. -/
structure HasDataMovesOn (Y₁ : Finset (Site C.size)) (Z : ℓ.ChainCentre G) (ε ϑ : ℝ)
    (U₀ : GField G C.size) (U : Config N C.size) : Prop where
  /-- The plaquettes of `M^n(U₀)` in the components. -/
  plaqSmallOn : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, C.PlaqSmallOn n ℓ.ord_le
    ((C.pi n ℓ.ord_le).unionSites X) ε (Data.averages 𝔫.cubeTest.hr U₀ n)
  /-- The averages `M^n(𝐔)` in the components. -/
  isMoveOn_top : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁,
    G.IsMoveOn (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
      (Data.averages 𝔫.cubeTest.hr U₀ n).toConfig ε (C.complexAverages U n)
  /-- The data of the labels. -/
  isMoveOn_labelData : ∀ X (hX : X ∈ ℓ.componentsIn 𝒳 Y₁) (H₁ H₂ H₃ : Form1 N C.size) i
    (hi : i ≤ C.k), G.IsMoveOn
      (((h𝒳 X (mem_componentsIn.1 hX).1).stageLocalSeq hL 𝔫 0).layerBonds i hi)
        ((Z.labelData X).toComplex i) ϑ
          ((h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).labelData X i)
  /-- The averages of `𝐔` on the layers of the new sequence. -/
  isMoveOn_averages : ∀ i (hi : i ≤ C.k), G.IsMoveOn
    ((h𝒳.chainNewSeq hL).layerBonds i hi ∩ C.bondsWithin i hi Y₁)
      ((Data.averages 𝔫.cubeTest.hr U₀).toComplex i) ϑ (C.complexAverages U i)

end Label.AreSmallOld

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}

/-- **The averages and the data of the labels at a pair are moves of those of the centre, on a
domain `Y₁`** (Core, `lem:label-data-complex` for `m = 0`, `prop:relative-average-order`(vi), as
they are used in the proof of `lem:third-exists`): there are `K_⋄, C_τ ≥ 1` and `c₀ > 0`, and for
every `a_⋆ ≤ c₀/2` a number `c > 0`, with the following property.  Let

* the numbers be small (`IsWilsonMoveSmall`), and `Y₁` be a union of cells of `T^{(n)}`;
* `𝐔 = e^{ia₀A'}U` be a pair on `Y ⊇ Y₁` with the explicit conditions of `def:evaluation-pairs` for
  the new sequence, with the bounds `α` of the plaquettes of `U` and `τ` of `A'`, and `U₀` a gauge
  field which is `U` on `Y`;
* in every component `X ⊆ Y₁` the centres of the box and of the data of the label be formed at `U₀`
  and at real fields `f X` of size at most `c`, and the centre `Z` of the chain have these data.

Then `Label.AreSmallOld.HasDataMovesOn` holds with `ε` and every number `ϑ ≥ b₀`. -/
theorem HasSupportMovedMinimiser.exists_hasDataMovesOn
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
      ∀ {Y₁ Y : Finset (Site C.size)}, (C.cells n ℓ.ord_le).IsUnion Y₁ → Y₁ ⊆ Y →
      ∀ {U₀ : GField G C.size} {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {Z : ℓ.ChainCentre G},
      (∀ X (hX : X ∈ ℓ.componentsIn 𝒳 Y₁),
        h𝒳.IsLabelCentreAt hL 𝔫 R (Label.mem_componentsIn.1 hX).1 𝒵 f K Kd c₉ B₈ ε
          (Data.averages 𝔫.cubeTest.hr U₀ n)) →
      (∀ X (hX : X ∈ ℓ.componentsIn 𝒳 Y₁), Z.labelData X =
        (h𝒳 X (Label.mem_componentsIn.1 hX).1).realLabelData hL 𝔫 (𝒵.label X).data
          (𝒵.label X).coord 0) →
      (∀ X (hX : X ∈ ℓ.componentsIn 𝒳 Y₁), ∀ i (hi : i ≤ C.k),
        ∀ b ∈ (h𝒳 X (Label.mem_componentsIn.1 hX).1).boxBonds hL i hi,
          (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ c) →
      (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, ∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ c) →
      ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size}
        {F : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' F →
      (∀ m ≤ n, bd.plaq m ≤ α) → (∀ m ≤ n, bd.form m ≤ τ) →
      ∀ {ϑ : ℝ}, labelMoveSize C P.toOperationParams Kc C₂₄ rc ≤ ϑ →
      h𝒳.HasDataMovesOn hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 f Y₁ Z ε ϑ U₀ q.toConfig := by
  obtain ⟨cA, Cτ, hcA, -, HA⟩ :=
    Label.AreSmallOld.exists_averages_on_of_isLayerPairRep (N := N) hr hG L
  obtain ⟨Kc, _, c₀, hKc, -, hc₀, H⟩ := hS.exists_isMovedConfig_labelConfig hK hMc hc₁₄ hC₂₄ hbox
  refine ⟨Kc, max 1 Cτ, c₀, hKc, le_max_left _ _, hc₀, fun a ha ha₀ ↦ ?_⟩
  obtain ⟨c, hc, H⟩ := H a ha ha₀
  refine ⟨min (min c c₀) cA, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 hPa ε rc α τ hsm Y₁ Y hY₁ hY U₀ U hU R f 𝒵 Z hlabel hdata hB hA βd
    Br bd q A' F hq hbα hbτ ϑ hϑ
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
  have hrcϑ : rc ≤ ϑ := ((le_mul_of_one_le_left hrc.le (le_add_of_nonneg_right
    (by positivity))).trans (le_labelMoveSize hKc hC₂₄' hrc.le)).trans hϑ
  have h𝔫' := h𝔫
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨hcomp, havg⟩ := HA rfl h𝔟 hK h𝒳 hL hU hq hsm.plaq_nonneg (by linarith) hsm.form_nonneg
    (hτ.trans (hsm.rc_le.trans hεA)) hbα hbτ
  have hin {X} (hX : X ∈ ℓ.componentsIn 𝒳 Y₁) :=
    hcomp X (Label.mem_componentsIn.1 hX).1 ((Label.mem_componentsIn.1 hX).2.trans hY)
  exact {
    plaqSmallOn := fun X hX ↦ (hin hX).1.mono (by linarith)
    isMoveOn_top := fun X hX ↦ (hin hX).2.mono subset_rfl (hCτ.trans hsm.rc_le)
    isMoveOn_labelData := fun X hX H₁ H₂ H₃ i hi ↦ by
      rw [hdata X hX]
      simpa only [Label.AreSmallOld.pairArguments,
        dite_eq_left (Label.mem_componentsIn.1 hX).1] using
        ((H h𝔫 h𝔱 hPa hrc hsm.rc_le hsm.pow_mul_le hsm.pow_mul_R_le hbox₀.1.2
          ((hin hX).1.mono (by linarith)) (fun i hi b hb ↦ ⟨(hB X hX i hi b hb).1,
            (hB X hX i hi b hb).2.1.2⟩) (fun m hm ↦ (hA X hX m hm).1.2) (hlabel X hX) hlab.1.1
              ((hin hX).2.mono (fun _ hb ↦ (Scales.mem_outerBonds.1 hb).1) hCτ)).2.1 i hi).mono
                subset_rfl hϑ
    isMoveOn_averages := fun i hi ↦ (havg hY₁ hY i hi).mono subset_rfl (hCτ.trans hrcϑ) }

/-- **The averages and the data of the label at a pair are moves of those of the centre** (Core,
`lem:label-data-complex` for `m = 0`, `prop:relative-average-order`(vi), as they are used in the
proof of `lem:third-exists`): there are `K_⋄, C_m, C_τ ≥ 1` and `c₀ > 0`, and for every
`a_⋆ ≤ c₀/2` numbers `0 < c₁₀'' ≤ min (c₁₀, c₁₀')` and `c > 0`, with the following property.  Let
the numbers be small (`IsWilsonMoveSmall`), let the centres of the body be formed at a gauge field
`U₀` whose restriction to `Y ⊇ 𝖻_X^{∼2}` is `U`, and at real fields `f` of the component of size at
most `c`, let the centre of the chain have the data of the label in `X`, and let `𝐔 = e^{ia₀A'}U` be
a pair with the explicit conditions of `def:evaluation-pairs` for the new sequence, with the bounds
`α` of the plaquettes of `U` and `τ` of `A'`.  Then `Label.AreSmallOld.HasDataMoves` holds with `ε`
and every number `ϑ ≥ C_m b₀`. -/
theorem HasSupportMovedMinimiser.exists_hasDataMoves
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄) (hC₂₄ : 1 ≤ C₂₄)
    (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄) :
    ∃ Kc Cm Cτ c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cm ∧ 1 ≤ Cτ ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c₁₀'' c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesAxialOrMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = a →
      ∀ {ε rc α τ : ℝ},
      IsWilsonMoveSmall C n P.toOperationParams c₁₀'' c Kc C₂₄ Cτ ε rc α τ →
      ∀ {Y : Finset (Site C.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G C.size}
        {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      h𝒳.IsWilsonCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε U₀ →
      𝒵.chain.labelData X =
        (h𝒳 X hX).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0 →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
        (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ c) →
      (∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ c) →
      ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size}
        {F : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' F →
      (∀ m ≤ n, bd.plaq m ≤ α) → (∀ m ≤ n, bd.form m ≤ τ) →
      ∀ {ϑ : ℝ}, Cm * labelMoveSize C P.toOperationParams Kc C₂₄ rc ≤ ϑ →
      h𝒳.HasDataMoves hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) hX 𝒵 f ε ϑ U₀ q.toConfig := by
  obtain ⟨Kc, Cτ, c₀, hKc, hCτ, hc₀, H⟩ := hS.exists_hasDataMovesOn hK hMc hc₁₄ hC₂₄ hbox
  refine ⟨Kc, 1, Cτ, c₀, hKc, le_rfl, hCτ, hc₀, fun a ha ha₀ ↦ ?_⟩
  obtain ⟨c, hc, H⟩ := H a ha ha₀
  refine ⟨min c₁₀ c₁₀', c, lt_min hb.pos hc₁₀', min_le_left _ _, min_le_right _ _, hc, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε rc α τ hsm Y hY U₀ U hU R f 𝒵 h𝒵 hlab hB hA βd Br bd q A'
    F hq hbα hbτ ϑ hϑ
  have hcomp := h𝒳.componentsIn_bodyDomain hX (by norm_num : 2 ≤ 3)
  have hXc : X ∈ ℓ.componentsIn 𝒳 (ℓ.bodyDomain X 2) := hcomp ▸ mem_singleton_self X
  have hone {X'} (hX' : X' ∈ ℓ.componentsIn 𝒳 (ℓ.bodyDomain X 2)) : X' = X :=
    mem_singleton.1 (hcomp ▸ hX')
  have h := H h𝔫 h𝔱 (h𝒳 := h𝒳) hPa (hsm.of_le (min_le_right _ _) le_rfl le_rfl le_rfl)
    Label.isUnion_cells_bodyDomain hY hU (R := R) (f := f) (𝒵 := 𝒵) (Z := 𝒵.chain)
    (fun X' hX' ↦ by obtain rfl := hone hX'; exact h𝒵.label)
    (fun X' hX' ↦ by obtain rfl := hone hX'; exact hlab)
    (fun X' hX' ↦ by obtain rfl := hone hX'; exact hB)
    (fun X' hX' ↦ by obtain rfl := hone hX'; exact hA) hq hbα hbτ (by rwa [one_mul] at hϑ : _ ≤ ϑ)
  exact ⟨h.plaqSmallOn X hXc, h.isMoveOn_top X hXc, h.isMoveOn_labelData X hXc,
    h.isMoveOn_averages⟩

end CoreLean.WilsonLoop
