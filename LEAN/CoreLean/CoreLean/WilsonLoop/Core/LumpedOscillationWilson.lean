module

public import CoreLean.WilsonLoop.Core.WilsonPartComplexSmall

/-!
# Local Wilson parts at the two pairs of Core `lem:lumped-oscillation`

In part (1), compare directly to the real pair with averages `V`. The hypothesis on the
other averages is needed only on the outer bonds of the box. The common real fields of
the step stay fixed, including the coordinates of the stages. We use
`prop:wilson-local-complex` once with the radius `3 C'₃ ρ₁,n` of `lem:real-point`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {r : ℝ} {L : ℕ} {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers}

/-- **Local Wilson difference at fixed fields** (Core `lem:lumped-oscillation`(1),
`prop:wilson-local-complex`). The smallness threshold is uniform over both pairs and the
fields. The constants of the explicit bound precede the admissible system and the requested
error. The two radii may be any sizes up to the corresponding admissible radii.
The centre for the chain is at the fields of the term. Agreement with the centre at zero
fields used in the local estimate follows from `lem:label-data-complex`. -/
theorem HasSupportMovedMinimiser.exists_norm_localWilsonPartInner_sub_le
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL : 28 ≤ L) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      ∃ Kc C δ a₀ : ℝ, 1 ≤ Kc ∧ 0 ≤ C ∧ 0 < δ ∧ 0 < a₀ ∧
      ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
      ∀ a : AdmissibleConstants, 0 ≤ a.p₀ → 0 ≤ a.q₀ → a.q₀ ≤ a.q₁ →
      ∀ (M : ℕ) (C₃ Bβ η : ℝ), 0 < C₃ → 0 < η → ∃ γ₀ > (0 : ℝ),
      ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ →
      ∀ {hL' : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
        {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳},
      𝔫.HasSystemNumbers n → P.aStar = aStar → P.depth = S.depth a ĝ n →
      (∀ j, P.oldOrder n ≤ j → j ≤ n → P.δ' j = a.opThreshold ĝ j) →
      ℓ.Separated → ∀ {φ : ℕ → Site S.size → ℝ}, ℓ.AreCutoffs φ →
      ∀ {β : ℝ}, β ≤ Bβ → (∀ i, P.oldOrder n ≤ i → i ≤ n →
        |(S.coupling (i - 1) ^ 2)⁻¹ - (S.coupling i ^ 2)⁻¹| ≤ β) →
      ∀ {ε ρ₁ : ℝ}, 0 < ε → ε ≤ 2 * S.α₀ n → 0 < ρ₁ → ρ₁ ≤ S.α₁ n →
      ∀ {V : GField G (S.cellNum n)} {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (S.pi n ℓ.ord_le).Idx → ComponentFields S.toCubeSystem n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      h𝒳.IsLabelCentreAt hL' 𝔫 R hX 𝒵 f K Kd c₉ B₈ √(ĝ n) V →
      (h𝒳 X hX).IsRealFields hL' 𝔫 ε V (f X).old (f X).box (𝒵.label X).coord →
      softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 (f X).old / 𝔫.ε (P.oldOrder n)) ≠ 0 →
      ∀ {Y : Finset (Site S.size)} {q₀ q : PairOn N Y},
      (∀ b ∈ S.outerBonds n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X),
        S.complexAverages q₀.toConfig n b.1 b.2 = V.toConfig b.1 b.2) →
      G.IsMoveOn (S.outerBonds n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) V.toConfig (3 * C₃ * ρ₁)
        (S.complexAverages q.toConfig n) →
      ‖ℓ.localWilsonPartInner X 𝔫.g φ
          (h𝒳.labelConfig hL' 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hX 𝒵 q.toConfig f)
          (𝒵.boxConfig 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X q.toConfig) -
        ℓ.localWilsonPartInner X 𝔫.g φ
          (h𝒳.labelConfig hL' 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hX 𝒵 q₀.toConfig f)
          (𝒵.boxConfig 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X q₀.toConfig)‖ ≤
        wilsonComplexBound S.toCubeSystem P n C δ C₂₄ Kc S.κs (S.coupling n)
          (S.ε (P.oldOrder n)) β ε √(ĝ n) (3 * C₃ * ρ₁) ∧
      wilsonComplexBound S.toCubeSystem P n C δ C₂₄ Kc S.κs (S.coupling n)
        (S.ε (P.oldOrder n)) β ε √(ĝ n) (3 * C₃ * ρ₁) ≤ η := by
  obtain ⟨ϱ, HL⟩ := hS.exists_norm_localWilsonFamily_sub_le hL hK
  refine ⟨ϱ, ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb he hf hC hbox Kd' Q hQ
  obtain ⟨Kc, C, δ, a₁, hk, hC₀, hδ, ha₁, HL⟩ := HL hMc hϱ hc hb he hf hC hbox hQ
  obtain ⟨Ke, δe, a₂, hke, hδe, ha₂, HE⟩ :=
    hS.exists_pairLabelConfig_eq_of_isRealFields hK hL hMc hc hb he hf hC hbox hQ
  refine ⟨Kc, C, δ, min a₁ a₂, hk, hC₀, hδ, lt_min ha₁ ha₂, ?_⟩
  intro aStar ha haa a hp hq₀ hq M C₃ Bβ η h₃ hη
  have hL₁ : 1 < L := by omega
  obtain ⟨ha', ha''⟩ := le_min_iff.mp haa
  obtain ⟨γ₁, hg₁, HL⟩ := HL aStar ha ha' a M Bβ
  obtain ⟨c, hc', HE⟩ := HE aStar ha ha''
  obtain ⟨γ₂, hg₂, Hs⟩ :=
    a.exists_isWilsonComplexSmall hL₁ M hδe (zero_le_one.trans hC) hke hc' aStar Bβ
  obtain ⟨γ₃, hg₃, Hη⟩ := a.exists_wilsonComplexBound_le hp hq₀ hq hL₁ M hC₀ hδ
    (zero_le_one.trans hC) hk aStar (A := max 2 (3 * C₃)) (b := Bβ) hη
  obtain ⟨γ₄, hg₄, HM⟩ := a.exists_isWilsonPartMoveSmall hL₁ M one_pos one_pos le_rfl
    le_rfl one_pos le_rfl 0 (4 * (3 * C₃)) a.Cα₀ a.q₀ a.Cα₁ a.q₁
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), by positivity, ?_⟩
  intro S ĝ hSa hSM hg hL' 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hsys hPa hdep hop hsep φ hφ β hβB hβ
    ε ρ₁ hε hε' hρ₁ hρ₁' V R f 𝒵 hz hF hχ Y q₀ q hv hm
  simp only [le_min_iff] at hg
  obtain ⟨⟨g₁, g₂⟩, g₃, g₄⟩ := hg
  have hn := ℓ.ord_le
  have hXs := h𝒳 X hX
  have hSL := h𝔫.L_eq
  have hsm := Hs hSa hSL hSM g₂ P hPa n hn hXs.oldOrder_lt hdep hop β hβB
  have ha₀ := S.α₀_pos n hn
  have ha₁ := S.α₁_pos n hn
  have hsize := HM hSa hSL hSM g₄ P.toOperationParams n hn hdep le_rfl le_rfl
    ha₀.le (hSa.α₀_eq n hn).le ha₁.le (hSa.α₁_eq n hn).le
  have hrd := hsize.rc_pos
  have he' : ε ≤ √(ĝ n) := hε'.trans (le_trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ha₀.le
      (one_le_pow₀ (by exact_mod_cast S.L_pos))) (by norm_num)) hsize.plaq_le)
  have hρ : 0 < 3 * C₃ * ρ₁ := by positivity
  have hρ' : 3 * C₃ * ρ₁ ≤ √(ĝ n) / 4 := by
    linarith only [hsize.form_le, mul_le_mul_of_nonneg_left hρ₁' (show 0 ≤ 3 * C₃ by positivity)]
  refine ⟨?_, Hη hSa hSL hSM g₃ P hPa n hn hXs.oldOrder_lt hdep hop
    ((abs_nonneg _).trans (hβ n hXs.oldOrder_lt.le le_rfl)) hβB hε.le
    (hε'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha₀.le)) hρ.le
    (mul_le_mul (le_max_right _ _) hρ₁' hρ₁.le (by positivity))⟩
  obtain ⟨x, hxF, hx, hx'⟩ := hF.exists_orderCoordinates hG
  obtain ⟨⟨Z, W, hZ⟩, H⟩ := HL hSa hSM g₁ hL' h𝔫 h𝔱 hXs hsys hPa hdep hop hsep hφ hβB hβ
    hε he' hxF hx hχ (R X)
  have hF' : hXs.IsRealFields hL' 𝔫 √(ĝ n) V (f X).old (f X).box (𝒵.label X).coord :=
    { hF with plaqSmallOn := hF.plaqSmallOn.mono he' }
  have agree (u : ℓ.OuterCoordinates P.toOperationParams X hG) (hu : ‖u‖ ≤ 3 * C₃ * ρ₁) :=
    HE le_rfl h𝔫 h𝔱 hPa hrd hsm hF' (R := R X) (𝔠 := u) (by linarith only [hu, hρ', hrd])
      (Z := 𝒵.label X) (Z' := Z) (by
        intro z hz'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
        rcases hz' with rfl | rfl
        · exact ⟨hPa ▸ hz.isRegularCentre, _, hF', hz.data_eq⟩
        · exact ⟨hZ.isRegularCentre, 0, by rw [hZ.centre_coord]; exact hF'.zero, hZ.centre_data⟩)
      0 (Nat.zero_le _)
  obtain ⟨u, hu, hw⟩ := hm.exists_form hG hρ.le
  rw [hz.localWilsonPartInner_eq_localWilsonFamily hx hx' (U := q.toConfig) (fun b hb ↦ by
        rw [OuterCoordinates.move, AverageHolo.moveC, extendLieC_apply_of_mem _ hb]
        exact hw ⟨b, hb⟩) (agree u hu),
      hz.localWilsonPartInner_eq_localWilsonFamily hx hx' (U := q₀.toConfig) (fun b hb ↦ by
        rw [OuterCoordinates.move_zero]
        exact hv b hb) (agree 0 (by simpa using hρ.le))]
  exact H hZ hρ hρ' hu

end CoreLean.WilsonLoop
