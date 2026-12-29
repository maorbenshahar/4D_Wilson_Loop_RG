module

public import CoreLean.WilsonLoop.Core.ComparisonNumbers
public import CoreLean.WilsonLoop.Core.ThirdFieldAtRealPair
public import CoreLean.WilsonLoop.Core.ThirdLinkDefined

/-!
# The frame of the third field from a base of the real pair

## Main statements

* `MinimiserConstants.isRealThirdField_of_isRealFirstBase` constructs the second gauge field
  and proves `Label.AreSmallOld.IsRealThirdField` in the resulting frame.
* `MinimiserConstants.exists_hasWilsonBodyOuterBound_of_realBases` uses this frame for the terms
  of the body outside the inner part in `prop:lumped-real`, with `c₁` defined by `lem:third-exists`.

## Implementation notes

* The number `ς` of the base is `ς₃` in `lem:boundary-field-second`. The second argument has size
  `2ς`, and the plaquette bound for the two real minimisers is `D · M · (2ς)`. This last number
  is the input called `ς` in `isRealThirdField_of_hasScaledConditions`.
* The threshold for `B₃aᵛ₁` comes before the minimiser and walk constants. Choose `C₃₇` after
  the walks, then `a_⋆`, then the bound for `Mς`, then `M` and finally the coupling threshold.
* The first frame uses the gauge field supplied by the bound for the first two fields. The
  second field reads only this frame, so it is already fixed when choosing `F₂`. The source
  estimate and the third field then use the same glued configuration and transformation.

## References

Core, `def:chain-fields`, `lem:boundary-field-second`, `lem:boundary-field-third`,
`eq:cut-source-supposition`, `lem:third-exists`, `prop:membership-operation`,
`lem:component-hypotheses`(ii),
`prop:lumped-real`.
-/

@[expose] public section

open Filter Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label SequenceIndex SupportField

namespace MinimiserConstants

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The frame of the third field from a base for both links** (Core, `lem:boundary-field-third`,
`prop:membership-operation`). At a real pair with the scaled conditions, take the real regular
representative `F₃` of the first configuration and form `𝐇₂` in its frame with gauge one.
Given the two bases, `Mς ≤ c₀` and the reality of `𝐇₂`, there is a gauge field `F₂` representing
the second configuration. For every term field `F₀` with regular half-box data which agrees with
the component near its old region, glue `F₂` to its inner field. Assume `IsRegularOffSupportPlus`
for that field. The operator tests outside `W⁺` remain open (MathePhysics#87).
The resulting frame satisfies
`IsRealThirdField` for every gauge in `G` for which the source has the decay of
`eq:cut-source-supposition` with `e^{112κ₁}Σ ≤ c₁₂/2`. -/
theorem isRealThirdField_of_isRealFirstBase (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL28 : 28 ≤ L) :
    ∃ cd > (0 : ℝ), ∀ {A₀ : ArgumentNumbers}, A₀.Supplies hG L →
    ∃ aᵥ₀ > (0 : ℝ), ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      K.B₃ * K.a₁v ≤ cd →
    ∀ᶠ eMc in atTop, ∀ {Kd Kd' : BackgroundFieldNumbers} {Qb : LocalisedBackgroundConstants}
      {ν : FlowNumbers} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, HasSupportMovedMinimiser K hr hG Kd →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ →
      0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ → K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      K.TwoMinimisersComparison hr hG eMc Kd' Qb →
    ∀ {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
    ∃ ϑ₂ > (0 : ℝ), ∃ D₃ : ℝ, ∃ D ≥ (1 : ℝ),
    ∀ {C₂₉ : ℝ}, 1 ≤ C₂₉ → ∀ (W : LocalisationWalkConstants L) (κ₀ : ℝ) {cE : ℝ}, 0 < cE →
    ∃ C₃₇ ≥ (0 : ℝ), ∃ a₁ > (0 : ℝ), ∀ {aStar : ℝ}, 0 < aStar → aStar ≤ a₁ →
    ∃ c₀ > (0 : ℝ), ∀ (aₛ : AdmissibleConstants) (M : ℕ), ∃ γ₀ > (0 : ℝ),
    ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible aₛ ĝ → S.M = M → ĝ S.k ≤ γ₀ →
      2 ≤ W.rates.δ₅ * S.M →
    ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = aStar →
      P.depth = S.depth aₛ ĝ n → (∀ i ≤ n, P.δ' i = aₛ.opThreshold ĝ i) →
    ∀ {κ γ : ℝ} {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ}, κ ≤ κ₀ →
      C₃₇ * S.M * Real.exp (112 * κ - W.rates.δ₅ * S.M) ≤ 1 → E.IsSupplied W γ →
      E.outer.IsPairFunction → E.AdmitsSmallArguments A₀ cE →
      E.AdmitsSmallLabelArguments A₀ cE →
    ∀ {Y : Finset (Site S.size)} (hY : ℓ.bodyDomain X 3 ⊆ Y) {U₀ : GField G S.size}
      {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
    ∀ {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (S.pi n ℓ.ord_le).Idx →
        ComponentFields S.toCubeSystem n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {ϑ₁ aᵥ εs t tΛ : ℝ}
      {Zr Zr₂ : MinimiserCentre G S.toScales}, aᵥ ≤ aᵥ₀ →
      h𝒳.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ √(ĝ n) εs t tΛ Zr Zr₂ U₀ →
    ∀ {Ps : PairSpaceParams N S.toCubeSystem G} {Rρ : EvaluationRadii} {κ' : ConstructionKind}
      {q : PairOn N Y} {𝔄₀ : Form1 N S.size},
      HasScaledConditions Ps (h𝒳.chainNewSeq hL).Ω Rρ κ' n q U 𝔄₀ →
      (∀ i ≤ n, Rρ.ρ₀ i ≤ S.α₀ i) → (∀ i ≤ n, Rρ.ρ₁ i ≤ S.α₁ i) →
    ∀ {F : GField G S.size}, (q.restrict hY).toConfig = F.toConfig →
    ∀ {𝔓 : PairFrame N S.size}, 𝔓.pairConfig = F.toConfig →
    ∀ {τ : ℓ.ChainParameters}, CubeSystem.IsCubeParameters κ
        (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1)) (Cubes.shrink 1 (ℓ.bodyCubes X 1)) τ.s₁ →
      CubeSystem.IsCubeParameters κ (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2))
        (Cubes.shrink 1 (ℓ.bodyCubes X 2)) τ.s₂ →
    ∀ {H₃ : Form1 N S.size},
      H₃ = h𝒳.bodyFirstField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 τ →
    -- the base of the pair
    ∀ {ς β τ₀ m : ℝ} {B : FlowBase N S.toScales} {𝔄 A' : Form1 N S.size}
      {g₂ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      h𝒳.IsRealFirstBase hL 𝔫 R ν X 𝒵 f Zr hr c₉ B₈ C₂₄ (Kd.trivialRadius K.a₁v) Kd.B₆ ϑ₂ D₃ t
        √(ĝ n) ς F.toConfig H₃ β tΛ τ₀ m B 𝔄 A' → S.M * ς ≤ c₀ →
      h𝒳.IsRealSecondBase hL 𝔫 ν X Zr₂ (𝒵.chainAt (f X)) τ₀ B g₂ →
    ∀ {F₃ : GField G S.size}, EqOnBondsIn (ℓ.bodyDomain X 2)
      (h𝒳.bodyFirstConfig hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ) F₃.toConfig →
      SupportField.restrict (ℓ.bodyDomain X 2) F₃ ∈ regularFields
        (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)) (ℓ.bodyDomain X 2)
          𝔫.cubeTest.hG (C₂₉ * ς) →
    ∀ {𝔣₁ : PairFrame N S.size} {H₂ : Form1 N S.size},
      𝔣₁ = .ofPair F₃.toConfig (current (S.spacing 0 : ℂ) 𝔫.cubeTest.hG F₃.toConfig) →
      H₂ = h𝒳.bodySecondField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ ⟨𝔣₁, 𝔣₁, 1⟩ →
      ℓ.HasRealSecondForm G X H₂ →
    ∃ F₂ : GField G S.size,
      h𝒳.AreBodyConfigsReal hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f F.toConfig 0 H₂ H₃ F₃ F₂
        (D * (S.M * (2 * ς))) ∧
    -- the field `F₀` of the term, whose data `D_h` are regular in every component
    ∀ {F₀ : Data G S.toScales}, (∀ X' ∈ 𝒳, IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X' 𝔫)
        (ℓ.boxHalfSites P X') (ℓ.boxHalfData P X' F₀) P.aStar) →
      (∀ i (hi : i ≤ S.k), i ≤ P.oldOrder n →
        ∀ b ∈ S.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1),
          F₀ i b.1 b.2 = (f X).old i b.1 b.2) →
      ℓ.IsRegularOffSupportPlus 𝔫.toBoundaryParams X
        (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F₀ F₂) (K.B₃ * (2 * aStar)) →
    -- the third frame, and `lem:cut-source-size` for it
    ∀ {k : Site S.size → G.carrier} {𝔣₂ : PairFrame N S.size} {ρ : ℝ},
      𝔣₂ = .ofPairGauge (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F₀ F₂).toConfig
        (current (S.spacing 0 : ℂ) 𝔫.toBoundaryParams.hG
          (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F₀ F₂).toConfig) (fun x ↦ k x) →
      0 ≤ ρ → Real.exp (112 * κ) * ρ ≤ E.label.c₁₂ / 2 →
      (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).DecaysFrom (ℓ.cutSourceNbhd P.toOperationParams 𝒳)
        (𝔣₂.config.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0) E.label.β
          (E.label.θ / 2) ρ
        ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).cubeForce E.label
          (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1)) τ.s₁ 𝔣₂
          (h𝒳.smoothPairSource 𝔫.toBoundaryParams hL 𝔣₂.pairConfig
            (𝔣₂.pairEntry (S.spacing 0 : ℂ)))) →
      h𝒳.IsRealThirdField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ
        ⟨𝔣₁, 𝔣₂, (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F₀).toConfig⟩ := by
  obtain ⟨cd, hcd, Hthird⟩ := isRealThirdField_of_hasScaledConditions (G := G) hr hG hL28
  refine ⟨cd, hcd, fun {A₀} hA₀ ↦ ?_⟩
  obtain ⟨aᵥ₀, haᵥ₀, Hconf⟩ :=
    exists_areBodyConfigsReal_of_isRealFirstBase (G := G) hr hG (by omega : 0 < L) hA₀
  refine ⟨min cd aᵥ₀, by positivity, ?_⟩
  obtain ⟨Q, hQ⟩ := exists_comparesAt_minimiserConstants L hr hG
  intro K hK hBa
  filter_upwards [Hthird hK hBa (hQ K), (tendsto_pow_atTop_atTop_of_one_lt
    (by omega : 1 < L)).eventually_ge_atTop (L * K.R₂ * K.M₁)] with eMc Hthird hMc
  intro Kd Kd' Qb ν c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hKd hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQb ϑcol ϑf ϑ Cl
    Cfl cg Cβ hν₀ hν₁ hδ hBd hβ₀ hβ₁ hfl hl
  obtain ⟨ϑ₂, hϑ₂, D₃, D, hD, Hconf⟩ := Hconf hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀' hc₁₄
    (zero_le_one.trans hC₂₄) hbox hfl hl
  refine ⟨ϑ₂, hϑ₂, D₃, D, hD, fun {C₂₉} hC₂₉ W κ₀ {cE} hcE ↦ ?_⟩
  obtain ⟨C₃₇, hC₃₇, cB, hcB, Hconf⟩ := Hconf W κ₀ hcE hC₂₉
  obtain ⟨a₁, ha₁, Hthird⟩ := Hthird hKd hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQb hν₀ hν₁ hBd hA₀ W κ₀ hcE
  refine ⟨C₃₇, hC₃₇, a₁, ha₁, fun {aStar} ha hale ↦ ?_⟩
  obtain ⟨cT, hcT, Hthird⟩ := Hthird ha hale
  have hD₀ : 0 < D := one_pos.trans_le hD
  refine ⟨min cB (cT / (2 * D)), by positivity, fun aₛ M ↦ ?_⟩
  obtain ⟨γB, hγB, Hconf⟩ := Hconf aₛ M
  obtain ⟨γT, hγT, Hthird⟩ := Hthird aₛ M
  refine ⟨min γB γT, lt_min hγB hγT, ?_⟩
  intro S ĝ hS hSM hg hδM hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa hdep hδ' κ γ E hκ hroom hE hEp hEA hEL
    Y hY U₀ U hU R f 𝒵 ϑ₁ aᵥ εs t tΛ Zr Zr₂ haᵥ hZ Ps Rρ κ' q 𝔄₀ hq hρ₀ hρ₁ F hF 𝔓 h𝔓 τ hs₁ hs₂
    H₃ hH₃ ς β τ₀ m B 𝔄 A' g₂ hB hς hB₂ F₃ hF₃ hreg 𝔣₁ H₂ h𝔣₁ hH₂ hreal₂
  obtain ⟨hgB, hgT⟩ := le_min_iff.1 hg
  obtain ⟨hςB, hςT⟩ := le_min_iff.1 hς
  rw [Label.AreSmallOld.bodyFirstConfig, h𝔓, ← hH₃, ← Label.AreSmallOld.firstConfig_chainAt _ _
    (f X)] at hF₃
  have hH₂' := hH₂
  rw [Label.AreSmallOld.bodySecondField, h𝔓, h𝔣₁] at hH₂'
  obtain ⟨hς₀, F₂, hconf⟩ := Hconf hS hSM hgB hδM h𝔫 h𝔱 hκ hroom hE hEp hEA
    (haᵥ.trans (min_le_right _ _)) hZ hB hςB hB₂ hF₃ hreg hs₂ hH₂' hreal₂
  have hα : D * (S.M * (2 * ς)) ≤ cT := by
    rw [le_div_iff₀ (by positivity)] at hςT
    linarith
  refine ⟨F₂, hconf 0, fun {F₀} hF₀ hF₀X ↦ ?_⟩
  exact Hthird hS hSM hgT h𝔫 h𝔱 hPa hdep hδ' hκ hE hEL hY hU
    (haᵥ.trans (min_le_left _ _)) hZ hF₀ hF₀X hq hρ₀ hρ₁ hF h𝔓 hs₁ hH₃ hH₂ (hconf 0)
      (by positivity) hα

/-- **The bound of `ω'_T` with the frame of the third field constructed from the real bases**
(Core, `prop:lumped-real`, `lem:component-hypotheses`(ii)). The numbers of the two configurations
and of the label give those of the Wilson tail by `exists_isWilsonTailConstants`.

For a real pair with the scaled conditions and the centres of the body, take a real base for
both links with `Mς ≤ c₀`. The first configuration gives the frame in which to form `𝐇₂`. If this
form is real, the second configuration gives the field to glue to the inner field of the term.
Assume `IsRegularOffSupportPlus` for the glued field.
The operator tests outside `W⁺` remain open (MathePhysics#87).
Given regular half-box data, agreement near the old region and `eq:cut-source-supposition` in
the glued frame, let `𝐇₁` be real. If the radius of the centre is at least `a_⋆` and the
plaquettes of its second configuration off `X^{∼1}` have size at most `c₀` in the units of
order `n`, then `c₁` is defined and the bound holds. The second conclusion keeps the bound
whenever `c₁` is defined by other means. -/
theorem exists_hasWilsonBodyOuterBound_of_realBases (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL28 : 28 ≤ L) :
    ∃ cd > (0 : ℝ), ∀ {A₀ : ArgumentNumbers}, A₀.Supplies hG L →
    ∀ W : LocalisationWalkConstants L, ∃ aᵥ₀ > (0 : ℝ),
    ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG → K.B₃ * K.a₁v ≤ cd →
    ∃ Cs ≥ (1 : ℝ), ∀ {Q : LocalisedBackgroundConstants} {cA : ℝ}, Cs ≤ Q.Cs → 0 < cA →
    ∃ A ≥ (0 : ℝ), ∀ᶠ eMc in atTop, ∀ {Kd' : BackgroundFieldNumbers},
      K.TwoMinimisersComparison hr hG eMc Kd' Q → K.TwoAveragesComparison hr hG eMc Kd' Q cA →
    ∀ {Kd : BackgroundFieldNumbers} {ν : FlowNumbers} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ},
      HasSupportMovedMinimiser K hr hG Kd →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ →
      0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ → K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
    ∀ {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
    ∀ {a ϑ₁' C₃' C₂₉ : ℝ}, K.IsBodyFieldsBound hr hG Kd eMc ν c₉ B₈ C₂₄ A₀ a ϑ₁' C₃' C₂₉ →
      0 < ϑ₁' →
    ∀ {aᵥ : ℝ}, aᵥ ≤ aᵥ₀ → aᵥ ≤ a → ∃ ϑ₁ > (0 : ℝ), ∃ D ≥ (1 : ℝ),
    ∀ (κ₀ : ℝ) {cE : ℝ}, 0 < cE →
    ∃ ϑ₂ > (0 : ℝ), ∃ D₃ : ℝ, ∃ C₃₇ ≥ (0 : ℝ), ∃ a₀ > (0 : ℝ),
    ∀ {aStar : ℝ}, 0 < aStar → aStar ≤ a₀ → ∃ c₀ > (0 : ℝ),
    ∀ (aₛ : AdmissibleConstants) (M : ℕ), ∃ γ₀ > (0 : ℝ),
    ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible aₛ ĝ → S.M = M → ĝ S.k ≤ γ₀ →
      2 ≤ W.rates.δ₅ * S.M →
    ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = aStar →
      P.depth = S.depth aₛ ĝ n → (∀ i ≤ n, P.δ' i = aₛ.opThreshold ĝ i) →
    ∀ {κ γ : ℝ} {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ}, κ ≤ κ₀ →
      C₃₇ * S.M * Real.exp (112 * κ - W.rates.δ₅ * S.M) ≤ 1 → E.IsSupplied W γ →
      E.outer.IsPairFunction → E.AdmitsSmallArguments A₀ cE →
      E.AdmitsSmallLabelArguments A₀ cE →
    ∀ {Y : Finset (Site S.size)} (hY : ℓ.bodyDomain X 3 ⊆ Y) {U₀ : GField G S.size}
      {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
    ∀ {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (S.pi n ℓ.ord_le).Idx →
        Label.ComponentFields S.toCubeSystem n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {εs t tΛ : ℝ}
      {Zr Zr₂ : MinimiserCentre G S.toScales}, t ≤ c₀ →
      h𝒳.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ √(ĝ n) εs t tΛ Zr Zr₂ U₀ →
    ∀ {Ps : PairSpaceParams N S.toCubeSystem G} {Rρ : EvaluationRadii} {κ' : ConstructionKind}
      {q : PairOn N Y} {𝔄₀ : Form1 N S.size}, 1 / 2 ≤ Ps.βd →
      HasScaledConditions Ps (h𝒳.chainNewSeq hL).Ω Rρ κ' n q U 𝔄₀ →
      (∀ i ≤ n, Rρ.ρ₀ i ≤ S.α₀ i) → (∀ i ≤ n, Rρ.ρ₁ i ≤ S.α₁ i) →
    ∀ {F : GField G S.size}, (q.restrict hY).toConfig = F.toConfig →
    ∃ Φ : SecondEntryForms N S.size,
      Φ.IsFormOf G (S.spacing 0) (U.extend 1).toConfig Y q.J ∧
      ∀ {𝔓 : PairFrame N S.size}, 𝔓 =
          (q.restrict hY).frame (S.spacing 0) Φ (ℓ.bodyFieldSites X) →
      ∀ {τ : ℓ.ChainParameters}, ℓ.IsChainParameters P.toOperationParams 𝒳 κ (ℓ.bodyCubes X 3)
        (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1) τ.s₃ τ.s₂ τ.s₁ →
      ∀ {H₃ : Form1 N S.size},
        H₃ = h𝒳.bodyFirstField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 τ →
      -- the base of the pair
      ∀ {ς β τ₀ m : ℝ} {B : FlowBase N S.toScales} {𝔄 A' : Form1 N S.size}
        {g₂ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
        h𝒳.IsRealFirstBase hL 𝔫 R ν X 𝒵 f Zr hr c₉ B₈ C₂₄ (Kd.trivialRadius K.a₁v) Kd.B₆ ϑ₂ D₃ t
          √(ĝ n) ς F.toConfig H₃ β tΛ τ₀ m B 𝔄 A' → S.M * ς ≤ c₀ →
        h𝒳.IsRealSecondBase hL 𝔫 ν X Zr₂ (𝒵.chainAt (f X)) τ₀ B g₂ →
      ∃ F₃ : GField G S.size,
        EqOnBondsIn (ℓ.bodyDomain X 2)
          (h𝒳.bodyFirstConfig hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ) F₃.toConfig ∧
        SupportField.restrict (ℓ.bodyDomain X 2) F₃ ∈ regularFields
          (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)) (ℓ.bodyDomain X 2)
            𝔫.cubeTest.hG (C₂₉ * ς) ∧
        ∀ {𝔣₁ : PairFrame N S.size} {H₂ : Form1 N S.size},
          𝔣₁ = .ofPair F₃.toConfig (current (S.spacing 0 : ℂ) 𝔫.cubeTest.hG F₃.toConfig) →
          H₂ = h𝒳.bodySecondField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ ⟨𝔣₁, 𝔣₁, 1⟩ →
          ℓ.HasRealSecondForm G X H₂ →
        ∃ F₂ : GField G S.size,
          h𝒳.AreBodyConfigsReal hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f F.toConfig 0 H₂ H₃ F₃ F₂
            (D * (S.M * (2 * ς))) ∧
        -- the field `F₀` of the term, whose data `D_h` are regular in every component
        ∀ {F₀ : Data G S.toScales}, (∀ X' ∈ 𝒳, IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X' 𝔫)
            (ℓ.boxHalfSites P X') (ℓ.boxHalfData P X' F₀) P.aStar) →
          (∀ i (hi : i ≤ S.k), i ≤ P.oldOrder n →
            ∀ b ∈ S.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1),
              F₀ i b.1 b.2 = (f X).old i b.1 b.2) →
          ℓ.IsRegularOffSupportPlus 𝔫.toBoundaryParams X
            (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F₀ F₂) (K.B₃ * (2 * aStar)) →
        -- the third frame, and `lem:cut-source-size` for it
        ∀ {k : Site S.size → G.carrier} {𝔣₂ : PairFrame N S.size} {ρ : ℝ},
          𝔣₂ = .ofPairGauge (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F₀ F₂).toConfig
            (current (S.spacing 0 : ℂ) 𝔫.toBoundaryParams.hG
              (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F₀ F₂).toConfig) (fun x ↦ k x) →
          0 ≤ ρ → Real.exp (112 * κ) * ρ ≤ E.label.c₁₂ / 2 →
          (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).DecaysFrom (ℓ.cutSourceNbhd P.toOperationParams 𝒳)
            (𝔣₂.config.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0) E.label.β
              (E.label.θ / 2) ρ
            ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).cubeForce E.label
              (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1)) τ.s₁ 𝔣₂
              (h𝒳.smoothPairSource 𝔫.toBoundaryParams hL 𝔣₂.pairConfig
                (𝔣₂.pairEntry (S.spacing 0 : ℂ)))) →
        ∀ {𝔣 : ChainFrames N S.size},
          𝔣 = ⟨𝔣₁, 𝔣₂, (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F₀).toConfig⟩ →
        ∀ {H₁ : Form1 N S.size},
          H₁ = h𝒳.bodyThirdField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ 𝔣 →
          ℓ.HasRealThirdForm G X H₁ →
          (aStar ≤ 𝒵.chain.radius →
            (∀ p ∈ plaquettesIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
              (plaqDev 𝒵.chain.field₂ p : ℝ) ≤ c₀ * (S.spacing 0 / S.spacing n) ^ 2) →
            h𝒳.IsBodyConfigDefined hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f F.toConfig H₁ H₂ H₃ ∧
            h𝒳.HasWilsonBodyOuterBound hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 F.toConfig f H₁ H₂ H₃ A
              Q.δ₂ W.rates.δ₅ aStar (2 * (L : ℝ) ^ 2 * K.B₃ * aStar)) ∧
          (h𝒳.IsBodyConfigDefined hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f F.toConfig H₁ H₂ H₃ →
            h𝒳.HasWilsonBodyOuterBound hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 F.toConfig f H₁ H₂ H₃ A
              Q.δ₂ W.rates.δ₅ aStar (2 * (L : ℝ) ^ 2 * K.B₃ * aStar)) := by
  obtain ⟨cd, hcd, Hthird⟩ := isRealThirdField_of_isRealFirstBase (G := G) hr hG hL28
  obtain ⟨aT, haT, Htail⟩ := exists_isWilsonTailConstants (G := G) hr hG hL28
  obtain ⟨cp, hcp, Hd⟩ := isBodyConfigDefined_of_areBodyConfigsReal (G := G) hr hG L
  refine ⟨min cd cp, lt_min hcd hcp, fun {A₀} hA₀ W ↦ ?_⟩
  obtain ⟨aB, haB, H⟩ := exists_hasWilsonBodyOuterBound_of_isRealFirstBase hr hG hA₀ W
  obtain ⟨aF, haF, Hthird⟩ := Hthird hA₀
  refine ⟨min (min aT (min aB aF)) cp, by positivity, fun {K} hK hBa ↦ ?_⟩
  obtain ⟨hBa, hBp⟩ := le_min_iff.1 hBa
  obtain ⟨Cs, hCs, H⟩ := H K
  refine ⟨Cs, hCs, fun {Q cA} hCsQ hcA ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H hCsQ hcA
  refine ⟨A, hA, ?_⟩
  filter_upwards [Hthird hK hBa, (tendsto_pow_atTop_atTop_of_one_lt
    (by omega : 1 < L)).eventually_ge_atTop (L * K.R₂ * K.M₁)] with eMc Hthird hMc
  intro Kd' hmin hav Kd ν c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hKd hc hb hc₁₀' hc₁₄ hC₂₄ hbox ϑcol ϑf ϑ Cl
    Cfl cg Cβ hν₀ hν₁ hδ hBd hβ₀ hβ₁ hfl hl a ϑ₁' C₃' C₂₉ hfields hϑ₁' aᵥ haᵥ haᵥ'
  obtain ⟨haᵥ, haᵥp⟩ := le_min_iff.1 haᵥ
  simp only [le_min_iff] at haᵥ
  obtain ⟨aD, haD, Hd⟩ := Hd W hK hBp hMc hKd hb hc₁₀' hc₁₄ hC₂₄ hbox hν₀ hν₁ hBd
  obtain ⟨ϑ₁, hϑ₁, C₃, -, K₁, hK₁, a₁, ha₁, Htail⟩ := Htail haᵥ.1 hKd hK hMc hc hb hc₁₀' hc₁₄
    hC₂₄ hbox hmin hν₀ hν₁ hδ hBd hβ₀ hβ₁ hfl hl
  obtain ⟨ϑF, hϑF, DF, D, hD, Hthird⟩ := Hthird hKd hc hb hc₁₀' hc₁₄ hC₂₄ hbox hmin hν₀ hν₁ hδ
    hBd hβ₀ hβ₁ hfl hl
  refine ⟨ϑ₁, hϑ₁, D, hD, fun κ₀ {cE} hcE ↦ ?_⟩
  obtain ⟨a₂, ha₂, H⟩ := H hMc hmin hav
  obtain ⟨ϑB, hϑB, DB, CB, hCB, H⟩ := H hK hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀' hc₁₄
    (zero_le_one.trans hC₂₄) hbox hfl hl hfields hϑ₁' κ₀ (C₃ := C₃) hcE hϑ₁ hK₁
  obtain ⟨CF, -, a₃, ha₃, Hthird⟩ := Hthird hfields.one_le_C₂₉ W κ₀ hcE
  refine ⟨min ϑB ϑF, by positivity, max DB DF, max CB CF, le_max_of_le_left hCB,
    min (min (a₁ / 2) (min a₂ a₃)) aD, by positivity, fun {aStar} ha hale ↦ ?_⟩
  obtain ⟨hale, haleD⟩ := le_min_iff.1 hale
  simp only [le_min_iff] at hale
  obtain ⟨c, hc₀, Htail⟩ := Htail aStar ha (by linarith)
  obtain ⟨cB, hcB, H⟩ := H ha hale.2.1 hc₀
  obtain ⟨cF, hcF, Hthird⟩ := Hthird ha hale.2.2
  obtain ⟨cD, hcD, Hd⟩ := Hd ha haleD
  have hD₀ := one_pos.trans_le hD
  set c₀ := min (min cB cF) (cD / (2 * D))
  have hcD' : c₀ ≤ cD := (min_le_right _ _).trans (div_le_self hcD.le (by linarith))
  refine ⟨c₀, by positivity, fun aₛ M ↦ ?_⟩
  obtain ⟨γT, hγT, htail⟩ := Htail aₛ M
  obtain ⟨γB, hγB, H⟩ := H aₛ M
  obtain ⟨γF, hγF, Hthird⟩ := Hthird aₛ M
  obtain ⟨γD, hγD, Hd⟩ := Hd aₛ M
  refine ⟨min (min (min γB γT) γF) γD, by positivity, ?_⟩
  intro S ĝ hS hSM hg hδM hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa hdep hδ' κ γ E hκ hroom hE hEp hEA hEL
    Y hY U₀ U hU R f 𝒵 εs t tΛ Zr Zr₂ htc hZ Ps Rρ κ' q 𝔄₀ hβd hq hρ₀ hρ₁ F hF
  obtain ⟨hg, hgD⟩ := le_min_iff.1 hg
  obtain ⟨hgB, hgF⟩ := le_min_iff.1 hg
  replace htc := htc.trans (min_le_left _ _)
  have hroom' {C : ℝ} (hC : C ≤ max CB CF) :
      C * S.M * Real.exp (112 * κ - W.rates.δ₅ * S.M) ≤ 1 := le_trans (by gcongr) hroom
  obtain ⟨Φ, hΦ, H⟩ := H haᵥ.2.1 haᵥ' htail hS hSM hgB hδM h𝔫 h𝔱 hPa hdep hδ' hκ
    (hroom' (le_max_left _ _)) hE hEp hEA hY hU (htc.trans (min_le_left _ _)) hZ hβd hq hρ₀ hρ₁ hF
  refine ⟨Φ, hΦ, fun {𝔓} h𝔓 {τ} hτ {H₃} hH₃ {ς β τ₀ m B 𝔄 A' g₂} hB hς hB₂ ↦ ?_⟩
  obtain ⟨hς, hςD⟩ := le_min_iff.1 hς
  obtain ⟨F₃, hF₃, hreg, H⟩ := H h𝔓 hτ hH₃ (hB.mono (le_max_left _ _) (min_le_left _ _))
    (hς.trans (min_le_left _ _)) hB₂
  refine ⟨F₃, hF₃, hreg, fun {𝔣₁ H₂} h𝔣₁ hH₂ hreal₂ ↦ ?_⟩
  have hV : 𝔓.pairConfig = F.toConfig := by
    rw [h𝔓, PairOn.pairConfig_frame, hF]
  obtain ⟨F₂, hconf, Hthird⟩ := Hthird hS hSM hgF hδM h𝔫 h𝔱 hPa hdep hδ' hκ
    (hroom' (le_max_right _ _)) hE hEp hEA hEL hY hU haᵥ.2.2 hZ hq hρ₀ hρ₁ hF hV
      hτ.parameters₁ hτ.parameters₂ hH₃ (hB.mono (le_max_right _ _) (min_le_right _ _))
        (hς.trans (min_le_right _ _)) hB₂ hF₃ hreg h𝔣₁ hH₂ hreal₂
  refine ⟨F₂, hconf, fun {F₀} hF₀ hF₀X hoff {k 𝔣₂ ρ} h𝔣₂ hρ hρc hdec
    {𝔣} h𝔣 {H₁} hH₁ hreal₁ ↦ ?_⟩
  subst 𝔣
  have hthird := Hthird hF₀ hF₀X hoff h𝔣₂ hρ hρc hdec
  obtain ⟨hbody, H⟩ := H h𝔣₁ hthird
  specialize H hH₁ hH₂ hreal₂ hreal₁
  refine ⟨fun hrad hp ↦ ?_, H⟩
  have hα : D * (S.M * (2 * ς)) ≤ cD := by
    rw [le_div_iff₀ (by positivity)] at hςD
    linarith only [hςD]
  have hdef := Hd hS hSM hgD h𝔫 h𝔱 hPa hdep hδ' hY hU haᵥp hZ hrad
    (fun p h ↦ (hp p h).trans (mul_le_mul_of_nonneg_right hcD' (sq_nonneg _))) hq hρ₀ hρ₁ hF
      hE hbody hH₁ hH₂ hH₃ (F₃ := F₃) (F₂ := F₂) ⟨hconf.first, hconf.second⟩ hα hreal₁
  exact ⟨hdef, H hdef⟩

end MinimiserConstants

end CoreLean.WilsonLoop
