module

public import CoreLean.WilsonLoop.Core.ThirdLinkMove
public import CoreLean.WilsonLoop.Core.WilsonTailArgumentAtRealPair

/-!
# The third configuration at a real pair

## Main statements

* `MinimiserConstants.isBodyConfigDefined_of_areBodyConfigsReal` proves the definedness of
  `c₁` from the first two configurations, with a plaquette bound at the centre.

## Implementation notes

The label estimate and the averages of the pair control the inner bonds. For the outer bonds
`Label.AreSmallOld.exists_isMoveOn_bodyData` uses the plaquettes of `c₂` both at the pair
and at the centre. At the pair the bound follows from `AreBodyConfigsReal`. At the centre it
is the estimate of the opening paragraph of the proof of `lem:third-exists` on the part of the
last layer used here. The radius of the centre of `c₁` must accommodate the move. We use
`a_⋆ ≤ C_d ε_⋆`, as in `eq:a-star`.

## References

Core, `lem:third-exists`, `prop:third-configuration`, `prop:membership-operation`,
`lem:component-hypotheses`(ii).
-/

@[expose] public section

open Filter Finset

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Label SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The third configuration is defined for a move within the radius of its centre** (Core,
`lem:third-exists`, `thm:background-field`). The threshold on `B₃ aᵛ₁` is chosen before the
minimiser constants. -/
theorem exists_isBodyConfigDefined_of_isMoveOn (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ cd > (0 : ℝ), ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      K.B₃ * K.a₁v ≤ cd → ∀ {Kd : BackgroundFieldNumbers}, HasSupportMovedMinimiser K hr hG Kd →
    ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ {C : CubeSystem} {hL : 28 ≤ C.L}
      {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
      {c₉ B₈ ε εs : ℝ} {U₀ : GField G C.size},
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U₀ →
      0 ≤ εs → Kd.Cd' * εs ≤ K.a₁v → 𝒵.chain.radius ≤ cd →
      𝒵.chain.bound * 𝒵.chain.radius ≤ cd →
    ∀ {s η : ℝ} {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size}, 0 ≤ η → η ≤ 𝒵.chain.radius →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn
        ((ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).layerBonds i hi ∩
          C.bondsWithin i hi (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳))
        ((AreSmallOld.bodyCentre 𝒳 𝔫 X 𝒵 f).data.toComplex i) η
          (h𝒳.bodyData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ i)) →
      h𝒳.IsBodyConfigDefined hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ := by
  obtain ⟨cd, _, hcd, -, H⟩ := DomainSeq.exists_isMovedConfig_centredMinimiser (N := N) hG L
  refine ⟨cd, hcd, ?_⟩
  intro K hK hBa Kd hKd eMc hMc C hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 X hX R f 𝒵 c₉ B₈ ε εs U₀ hZ hε hεa hρ hBρ
    s η U H₁ H₂ H₃ hη hηρ hm
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hY := 𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi
    (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 0))
  obtain ⟨W, hW⟩ := h𝔟.exists_support_labelSeqOn_chainNewSupport h𝒳 hL hY
  have H₀ := hK.minimiserHyp (h𝔫.fits le_rfl (by norm_num) _) W
  rw [hW] at H₀
  have hreg := hZ.body_isRegularData
  have hz := hZ.body
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hz
  have hB : 0 ≤ 𝒵.chain.bound := Kd.B₆_nonneg.trans_eq hz.bound_eq.symm
  have hz' := hz
  rw [← hW] at hz'
  have hbase := hz'.isRegularCentre hKd hK (h𝔫.fits le_rfl (by norm_num) _) hMc le_rfl
    hε hεa (hW ▸ hreg)
  rw [hW] at hbase
  rw [AreSmallOld.IsBodyConfigDefined, h𝔫.a₀v_eq]
  have ha := Kd.le_of_Cd'_mul_le hε hεa
  exact (H (Z := AreSmallOld.bodyCentre 𝒳 𝔫 X 𝒵 f) rfl C.two_le_mT H₀.two_mul_L_le H₀.hasCollar
    hbase.isBase hB (mul_nonneg K.B₃_nonneg hε)
    ((mul_le_mul_of_nonneg_left ha K.B₃_nonneg).trans hBa)
    (by rw [hz.restrict_field]; exact H₀.axialMinimiser_mem_regularFields _ hε ha hreg) hη hηρ
      (hηρ.trans hρ) ((mul_le_mul_of_nonneg_left hηρ hB).trans hBρ) hm).1

/-- **The third configuration is defined at a real pair** (Core, `lem:third-exists`,
`prop:membership-operation`). Use the real fields of the chain and real representatives
of its first two configurations with constant at most `c₀`. On the part of the body outside
`X^{∼1}` assume the plaquette bound at order `n` with the same constant for the second
configuration of the centre. If the centre has radius at least `a_⋆` and `𝐇₁` is real on
these bonds, the third configuration is defined. -/
theorem MinimiserConstants.isBodyConfigDefined_of_areBodyConfigsReal
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ cd > (0 : ℝ), ∀ (W : LocalisationWalkConstants L) {K : MinimiserConstants G r L},
      K.IsMinimalOrbit hr hG → K.B₃ * K.a₁v ≤ cd → ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
    ∀ {Kd : BackgroundFieldNumbers} {ν : FlowNumbers} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ},
      HasSupportMovedMinimiser K hr hG Kd →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ →
      0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ → K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 ≤ ν.bound →
    ∃ a₀ > (0 : ℝ), ∀ {aStar : ℝ}, 0 < aStar → aStar ≤ a₀ → ∃ c₀ > (0 : ℝ),
    ∀ (aₛ : AdmissibleConstants) (M : ℕ), ∃ γ₀ > (0 : ℝ),
    ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible aₛ ĝ → S.M = M → ĝ S.k ≤ γ₀ →
    ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = aStar →
      P.depth = S.depth aₛ ĝ n → (∀ i ≤ n, P.δ' i = aₛ.opThreshold ĝ i) →
    ∀ {Y : Finset (Site S.size)} (hY : ℓ.bodyDomain X 3 ⊆ Y) {U₀ : GField G S.size}
      {U : SupportField G Y}, restrict Y U₀ = U →
    ∀ {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (S.pi n ℓ.ord_le).Idx → ComponentFields S.toCubeSystem n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {ϑ₁ aᵥ εs t tΛ : ℝ}
      {Zr Zr₂ : MinimiserCentre G S.toScales}, aᵥ ≤ cd →
      h𝒳.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ √(ĝ n) εs t tΛ Zr Zr₂ U₀ →
      aStar ≤ 𝒵.chain.radius →
      (∀ p ∈ plaquettesIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
        (plaqDev 𝒵.chain.field₂ p : ℝ) ≤ c₀ * (S.spacing 0 / S.spacing n) ^ 2) →
    ∀ {Ps : PairSpaceParams N S.toCubeSystem G} {Rρ : EvaluationRadii} {κ' : ConstructionKind}
      {q : PairOn N Y} {𝔄₀ : Form1 N S.size},
      HasScaledConditions Ps (h𝒳.chainNewSeq hL).Ω Rρ κ' n q U 𝔄₀ →
      (∀ i ≤ n, Rρ.ρ₀ i ≤ S.α₀ i) → (∀ i ≤ n, Rρ.ρ₁ i ≤ S.α₁ i) →
    ∀ {F : GField G S.size}, (q.restrict hY).toConfig = F.toConfig →
    ∀ {κ γ : ℝ} {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ}
      {𝔓 : PairFrame N S.size} {τ : ℓ.ChainParameters} {𝔣 : ChainFrames N S.size},
      E.IsSupplied W γ → h𝒳.AreRealBodyFields hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ 𝔣 F →
    ∀ {H₁ H₂ H₃ : Form1 N S.size} {F₃ F₂ : GField G S.size} {α : ℝ},
      H₁ = h𝒳.bodyThirdField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ 𝔣 →
      H₂ = h𝒳.bodySecondField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ 𝔣 →
      H₃ = h𝒳.bodyFirstField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 τ →
      h𝒳.AreBodyConfigsReal hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f F.toConfig H₁ H₂ H₃ F₃ F₂ α →
      α ≤ c₀ → ℓ.HasRealThirdForm G X H₁ →
      h𝒳.IsBodyConfigDefined hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f F.toConfig H₁ H₂ H₃ := by
  obtain ⟨cd, hcd, Hd⟩ := exists_isBodyConfigDefined_of_isMoveOn (G := G) hr hG L
  obtain ⟨cp, hcp, Hp⟩ := AreSmallOld.exists_isMoveOn_bodyData (G := G) hr hG L
  obtain ⟨cA, Cτ', hcA, -, HA⟩ := AreSmallOld.exists_averages_of_isLayerPairRep (G := G) hr hG L
  refine ⟨min cd cp, lt_min hcd hcp, ?_⟩
  intro W K hK hBa eMc hMc Kd ν c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hKd hc hb hc₁₀' hc₁₄ hC₂₄ hbox
    hν₀ hν₁ hBd
  obtain ⟨Kc, Cm, Cτ, a₀, hKc, hCm, hCτ, ha₀, H⟩ :=
    hKd.exists_hasWilsonMoves hK W.hL hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  refine ⟨a₀ / 2, by positivity, fun {aStar} ha ha' ↦ ?_⟩
  obtain ⟨c₁₀'', c, h₁₀, -, -, hc', H⟩ := H aStar ha (by linarith)
  obtain ⟨δ, hδ, Hp⟩ := Hp ha
  have hL₁ : 1 < L := by have := W.hL; omega
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast K.L_pos
  have ha₁ := K.a₁v_pos
  set c₀ := min δ (min cp (K.a₁v / 2) / (L : ℝ) ^ 2)
  have hc₀ : 0 < c₀ := by positivity
  refine ⟨c₀, hc₀, fun aₛ M ↦ ?_⟩
  have hCm₀ := one_pos.trans_le hCm
  have hC₂₄' := zero_le_one.trans hC₂₄
  obtain ⟨γ₁, hγ₁, Hsm⟩ := aₛ.exists_isWilsonPartMoveSmall hL₁ M h₁₀
    (show 0 < min c (min cA (δ / Cm)) by positivity) hKc hC₂₄' one_pos le_rfl 0 (max Cτ Cτ')
      aₛ.Cα₀ aₛ.q₀ aₛ.Cα₁ aₛ.q₁
  obtain ⟨γ₂, hγ₂, hsize⟩ := aₛ.exists_labelDataSize_sqrt_le hL₁ M one_pos hc' aStar
  obtain ⟨γ₃, hγ₃, hα, hdec⟩ := (eventually_mem_nhdsWithin.and
    (aₛ.eventually_α₀_le_and_α₁_le.and
      (aₛ.eventually_spacing_mul_norm_bodyThirdField_le (G := G) W hδ))).exists
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), ?_⟩
  intro S ĝ hS hSM hg hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa hdep hδ' Y hY U₀ U hU R f 𝒵 ϑ₁ aᵥ εs t tΛ Zr
    Zr₂ haᵥ hZ hrad hp Ps Rρ κ' q 𝔄₀ hq hρ₀ hρ₁ F hF κ γ E 𝔓 τ 𝔣 hE hfields H₁ H₂ H₃ F₃ F₂ α
    hH₁ hH₂ hH₃ hconf hαc hreal
  simp only [le_min_iff] at hg haᵥ
  have hn := ℓ.ord_le
  have hSL := h𝔫.L_eq
  have hsm := (Hsm hS hSL hSM hg.1 P.toOperationParams n hn hdep le_rfl le_rfl
    (S.α₀_pos n hn).le (hS.α₀_eq n hn).le (S.α₁_pos n hn).le (hS.α₁_eq n hn).le).toIsWilsonMoveSmall
  have hε := (le_mul_of_one_le_left hsm.rc_pos.le
    (one_le_mul_of_one_le_of_one_le hC₂₄ (one_le_pow₀ S.one_le_cast_M))).trans hsm.box_le
  have hεA := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεδ := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτ := (le_mul_of_one_le_left hsm.form_nonneg
    (hCτ.trans (le_max_left _ Cτ'))).trans hsm.form_le
  have hα' := le_mul_of_one_le_left hsm.plaq_nonneg
    (one_le_pow₀ (n := 2) (show (1 : ℝ) ≤ S.L by exact_mod_cast S.L_pos))
  have hδP := Label.le_of_labelDataSize_le hsm.rc_pos.le
    (hsize hS hSL hSM hg.2.1 P hPa n hn (h𝒳 X hX).oldOrder_lt hdep hδ')
  -- The two moves on the inner bonds.
  obtain ⟨A', Φ, hrep⟩ := (hq.restrict_moved hY hn).1
  have hle (i : ℕ) : Rρ.θ * layerFactor Ps.β n i ≤ 1 :=
    (mul_le_of_le_one_left (layerFactor_nonneg Ps.β_lt_one.le n i) Rρ.θ_lt_one.le).trans
      (layerFactor_le_one Ps.β_pos.le n i)
  specialize hα hS hg.2.2 n hn
  have h₀ := fun i (hi : i ≤ n) ↦ (mul_le_of_le_one_left (Rρ.ρ₀_pos i).le (hle i)).trans
    ((hρ₀ i hi).trans (hα i hi).1)
  have h₁ := fun i (hi : i ≤ n) ↦ (mul_le_of_le_one_left (Rρ.ρ₁_pos i).le (hle i)).trans
    ((hρ₁ i hi).trans (hα i hi).2)
  have hY₂ : ℓ.bodyDomain X 2 ⊆ ℓ.bodyDomain X 3 := bodyDomain_mono (by norm_num)
  have hU' : restrict (ℓ.bodyDomain X 3) U₀ = restrict (ℓ.bodyDomain X 3) (U.extend 1) := by
    rw [← hU, restrict_extend_restrict hY]
  have h𝒵 := hZ.isWilsonPartCentreAt
  have hrF := hZ.isRealFields
  have hfour := (H h𝔫 h𝔱.usesAxialOrMeanTransports hPa
    (hsm.mono (min_le_left _ _) (le_max_left _ _)) hY₂ hU' h𝒵.toIsWilsonCentreAt
    (fun i hi b hb ↦ ⟨(hrF.box i hi b hb).1, (hrF.box i hi b hb).2.trans hδP.2.1⟩)
    (fun m hm ↦ h𝒵.label.coord_eq ▸ (hrF.norm_coord_le m hm).trans
      (hδP.2.2 _ (Nat.le_add_right _ _) hm)) hrep h₀ h₁).2
  rw [hF] at hfour
  have hm := hsm.labelMoveSize_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀' hCm₀] at hm
  have hd := Hd (s := c₉ * (S.M : ℝ)⁻¹ ^ 10) (U := F.toConfig) (H₁ := H₁)
    (H₂ := H₂) (H₃ := H₃) (η := aStar) hK (hBa.trans (min_le_left _ _)) hKd hMc h𝔫 h𝒵
    hZ.star_nonneg hZ.star_le
    (hZ.hasSmallNumbers.radius_le.trans haᵥ.1) (hZ.hasSmallNumbers.bound_mul_radius_le.trans haᵥ.1)
  have hform (b) (hb : b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1)) :
      H₁ b.1 b.2 ∈ G.lie ∧ S.spacing n * ‖H₁ b.1 b.2‖ ≤ δ := by
    refine ⟨hreal b hb, ?_⟩
    rw [hH₁, hH₂, hH₃] at hconf
    rw [hH₁]
    exact hdec hS hSL hg.2.2 hX hE hfields hconf b hb
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨-, -, -, -, havg⟩ := HA rfl h𝔟 hK h𝒳 hL hX hY₂ hU' hrep hsm.plaq_nonneg
    (by linarith [hsm.plaq_le]) hsm.form_nonneg (hτ.trans hεA) h₀ h₁
  rw [hF] at havg
  have hz := hZ.isSecondCentre.isRegularCentre
  rw [hν₀, hν₁, ← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq] at hz
  have hpoly := hZ.hasSmallNumbers.toHasSmallPolydisc.mono haᵥ.2
  rw [hν₀, ← h𝔫.a₀v_eq] at hpoly
  have hnum : (S.L : ℝ) ^ 2 * c₀ ≤ min cp (K.a₁v / 2) :=
    (le_div_iff₀' (by positivity)).1 (min_le_right _ _)
  refine hd ha.le hrad (Hp rfl rfl h𝔟 hK (hX := hX)
    (AreSmallOld.inter_chainOuterRegion_inter_eq (P := P) (𝒳 := 𝒳)
      (h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (k := 1) (by norm_num)) ▸ hz)
    (hZ.isFirstCentre.bound_eq ▸ hBd) hpoly (hconf.second.mono hαc) hc₀.le (min_le_left _ _)
      (hnum.trans (min_le_left _ _)) (by rw [h𝔫.a₁v_eq]; linarith [hnum.trans (min_le_right _ _)])
        (fun p h ↦ (hp p h).trans (by gcongr; exact min_le_left _ _)) hform ?_ ?_)
  · intro i hi
    rw [h𝒵.chain_labelData]
    simpa only [AreSmallOld.pairArguments, dite_eq_left hX] using (hfour.mono hm).label_data i hi
  · intro i hi
    rw [h𝒵.chain_base]
    exact (havg i hi).mono (inter_subset_inter_left (Scales.bondsWithin_mono
      (bodyDomain_mono (Nat.zero_le 2))))
      (((mul_le_mul_of_nonneg_right (le_max_right _ _) hsm.form_nonneg).trans hsm.form_le).trans
        (hεδ.trans (div_le_self hδ.le hCm)))

end CoreLean.WilsonLoop
