module

public import CoreLean.WilsonLoop.Core.ThirdConfigChainPair
public import CoreLean.WilsonLoop.Proof.ChainBaseRunsPairs

/-!
# Common link maps at the evaluation pairs along the runs

## Main statements

* `MinimiserConstants.IsThirdChainConstants.eventually_hasThirdConfigChainTerms`
  retains the first frame and the box transformations on both bases.
* `ZeroCouplingSetting.exists_eventually_hasThirdConfigChainRuns` chooses
  the constants with the order of choices of `lem:third-exists`.

## Implementation notes

For a term choose the maps before applying the lemma over all bases.
The first two outputs at each pair are then given by
`Label.AreSmallOld.AreSecondConfigMaps.outputs_at_pair`. The two inequalities
in the choice of constants allow the use of the same test on `Mς` and of
`Label.AreSmallOld.HasThirdAtEvaluationPairs.third_link`.

## References

Core `lem:third-exists`, `def:evaluation-pairs`, `def:chain-base`,
`prop:second-configuration`, `prop:third-configuration`, `sec:constants`.
-/

@[expose] public section

open Filter Finset Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex SupportField Label Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The centres and functions on the runs at the pairs of
`lem:third-exists`. The first frame uses the same `M₃` and `h₀` as
the second configuration. The maps are common to the row polydisc
of the first representatives and the constant base at `U₀`. Keep the
third base on the cubes `X₁`, so when `Y₁` is their union the third
link can be chosen by `HasThirdAtEvaluationPairs.third_link`. -/
def ParameterConstants.TubeSetting.HasThirdConfigChainTerms {PC : ParameterConstants L}
    (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G) (Kd : BackgroundFieldNumbers)
    (B₃ Cϑ Cp Cα C₀ : ℝ) (𝒬 : ThirdExistsNumbers) (c₉ B₈ : ℝ) (ν : FlowNumbers)
    (ϑ₁ aᵥ CQ CQ' : ℝ) (BΛ : ℝ → ℝ) (ε₀ Kα : ℝ) : Prop :=
  ∀ (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x → ∀ {n : ℕ} (hn : n < S.k),
    1 ≤ (𝔇.op (n + 1)).oldOrder (n + 1) → (𝔇.op (n + 1)).oldOrder (n + 1) < n + 1 →
    ∀ t ∈ Set.range (S.historyFresh 𝔇 β x hn).term,
    ∀ {ρ : t.label.RChoice} (hρ : ρ.TreatsSmallOld (𝔇.op (n + 1)).toOperationParams)
      {R : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx → SignedPerm (Fin 4)}
      {T : Finset (Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx)} {y : t.Field},
    (t.rDecompositionTerm (𝔇.op (n + 1)) 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R
      𝔇.s T ρ.treated).integrand y ≠ 0 →
    ∃ (z : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx →
        BoxPairCentre S.cubeSystem (n + 1) G) (v : Site S.cubeSystem.size → G.carrier)
      (W₀ : Data G S.cubeSystem.toScales),
      Label.RChoice.IsChainRegularTerm (𝔇.c.stageNumbers (S.parameterSystem x).coupling)
        R 𝔇.s hρ 𝔇.hL B₃ (Cϑ * (S.parameterSystem x).ε (n + 1))
        (Cp * (S.parameterSystem x).ε (n + 1)) (Cα * (S.parameterSystem x).ε (n + 1))
        (B₃ * (Cp * (S.parameterSystem x).ε (n + 1)))
        (2 * (𝔇.op (n + 1)).aStar) z (t.toBlock y) (t.data y) 𝔇.c.minimiser Kd
        (C₀ * (𝔇.op (n + 1)).aStar) (C₀ * (𝔇.op (n + 1)).aStar) (fun _ ↦ t.outerVariables y) v
        W₀ ∧
      ∃ εs : ℝ, ε₀ ≤ εs ∧ Kd.Cd' * εs ≤ 𝔇.c.minimiser.a₁v ∧
      ∀ {Vn : GField G (S.cubeSystem.cellNum (n + 1))}, ρ.IsTestedOperationField 𝔇.c
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s (t.data y) Vn →
        ∀ {U₀ : GField G S.cubeSystem.size},
        restrict (t.label.chainNewSupport ρ.treated) U₀ = ρ.chainNewMember
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling).toBoundaryParams 𝔇.hL hρ
            (t.label.chainOldData (𝔇.op (n + 1)).toOperationParams ρ.treated
              (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hr (t.data y)) Vn →
      ∀ {Y₁ Y₄ : Finset (Site S.cubeSystem.size)}
        {X₁ Y₂ Y₃ : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx},
        t.label.IsChainDomains 𝔇.c.boundaryParams ρ.treated Y₁
          ((S.cubeSystem.pi (n + 1) t.label.ord_le).unionSites Y₂)
          ((S.cubeSystem.pi (n + 1) t.label.ord_le).unionSites Y₃) Y₄ →
        Y₄ ⊆ t.label.chainNewSupport ρ.treated →
        t.label.AreConfigDomains ρ.treated t.label.supportPlus Y₂ Y₃ →
        t.label.IsConfigDomain ρ.treated X₁ →
        (S.cubeSystem.pi (n + 1) t.label.ord_le).enlargeSites 1
          ((S.cubeSystem.pi (n + 1) t.label.ord_le).unionSites X₁) ⊆
            (S.cubeSystem.pi (n + 1) t.label.ord_le).unionSites Y₂ →
      ∀ {f : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx →
          ComponentFields S.cubeSystem (n + 1) (𝔇.op (n + 1)).toOperationParams G},
        (∀ X (hX : X ∈ t.label.componentsIn ρ.treated Y₁),
          f X = (hρ X (mem_componentsIn.1 hX).1).newBackgroundFields 𝔇.hL
            (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (R X)
            (c₉ * (S.cubeSystem.M : ℝ)⁻¹ ^ 10) (z X) ((t.data y).gauge v) U₀) →
      ∃ (Z : t.label.ChainCentre G)
        (𝒵 : t.label.BodyCentre (𝔇.op (n + 1)).toOperationParams G
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hG) (α tR tΛ : ℝ)
        (Zr : MinimiserCentre G S.cubeSystem.toScales),
        (α = Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref (n + 1) ∧
          tR = 2 * (L : ℝ) ^ 2 * CQ * α ∧
          tΛ = BΛ ((1 + ν.βd) / 2) * (S.cubeSystem.M * α) ∧
          Zr = ⟨Data.averages (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hr U₀, U₀,
            Kd.Cd * εs, Kd.B₆⟩ ∧ 𝒵.chain = Z) ∧
        hρ.IsChainCentreAt 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R Y₁ Y₂ Y₃ 𝒵 f
          𝔇.c.minimiser Kd ν c₉ B₈ ϑ₁ aᵥ √(S.ref (n + 1)) εs tR tΛ Zr Zr U₀ Z ∧
      ∃ (M₃ M₂ : LinkMaps N S.cubeSystem.toScales G)
        (h₀ : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx →
          GaugeTransform G.carrier (S.cubeSystem.cellNum (n + 1)))
        (w : Site S.cubeSystem.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (A₀ : Form1 N S.cubeSystem.size) (θ : Site S.cubeSystem.size → ℝ),
        hρ.AreSecondConfigMaps 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R
          (c₉ * (S.cubeSystem.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ 𝒵.box Zr Zr Z t.label.supportPlus 𝔇.c.hr
          c₉ B₈ (Kd.trivialRadius 𝔇.c.minimiser.a₁v) Kd.B₆ 𝒬.mapForm tR tΛ √(S.ref (n + 1))
          𝒬.mapRef (𝒬.boxMove * (S.cubeSystem.M : ℝ) ^ 7 * √(S.ref (n + 1)))
          (32000 * B₈ * (S.cubeSystem.M : ℝ) ^ 7 * √(S.ref (n + 1))) 𝒬.mapSize
          𝒬.flowConst 𝒬.linkConst (6400 * B₈ * (S.cubeSystem.M : ℝ) ^ 7 * √(S.ref (n + 1)))
          𝒬.mapConst 𝒬.flowSmall 𝒬.linkFlowSmall 𝒬.linkSmall 𝒬.diffConst 𝒬.holderConst
          M₃ M₂ h₀ w A₀ θ ∧
        hρ.IsFirstOutputMap 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R
          (c₉ * (S.cubeSystem.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ 𝒵.box Zr Zr Z t.label.supportPlus 𝔇.c.hr
          c₉ B₈ (Kd.trivialRadius 𝔇.c.minimiser.a₁v) Kd.B₆ 𝒬.mapForm tR tΛ √(S.ref (n + 1))
          𝒬.mapRef (𝒬.boxMove * (S.cubeSystem.M : ℝ) ^ 7 * √(S.ref (n + 1)))
          (32000 * B₈ * (S.cubeSystem.M : ℝ) ^ 7 * √(S.ref (n + 1))) 𝒬.mapSize
          𝒬.flowConst 𝒬.linkConst (6400 * B₈ * (S.cubeSystem.M : ℝ) ^ 7 * √(S.ref (n + 1)))
          𝒬.mapConst M₃ h₀ ∧
        (hρ.thirdSetting 𝔇.c.boundaryParams 𝔇.hL
          ((S.cubeSystem.pi (n + 1) t.label.ord_le).unionSites X₁)).IsChainBaseAt
          𝔇.c.hr 𝔇.c.hG ν
          (rowPolydiscC G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α))))
          (rowPolydisc G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α)))) U₀
          (((hρ.chainNewSeq 𝔇.hL).truncate (n + 1)).backgroundForm 𝔇.c.boundaryParams.hG
            (t.label.chainNewSupport ρ.treated) (Data.averages 𝔇.c.boundaryParams.hr U₀) U₀
            (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α))) Kd.B₆) tR (CQ' * (2 * ((L : ℝ) ^ 2 * α))) ∧
        (hρ.thirdSetting 𝔇.c.boundaryParams 𝔇.hL
          ((S.cubeSystem.pi (n + 1) t.label.ord_le).unionSites X₁)).IsChainBaseAt
          𝔇.c.hr 𝔇.c.hG ν
          (rowPolydiscC G (LBond ((hρ.chainNewSeq 𝔇.hL).truncate (n + 1)).toSeqDom)
            (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α))))
          (rowPolydisc G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α))))
          U₀ 0 tR (CQ' * (2 * ((L : ℝ) ^ 2 * α))) ∧
        hρ.HasThirdAtEvaluationPairs 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R
          𝔇.c.hr 𝔇.c.minimiser Kd ν 𝒬 c₉ B₈ √(S.ref (n + 1)) εs tR tΛ Y₁ Y₂ Y₃ 𝒵 f Zr Z U₀ M₃ M₂
          w A₀ θ (S.parameterSystem x).α₀ (S.parameterSystem x).α₁
          (rowPolydiscC G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α))))
          (rowPolydisc G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α))))
          (((hρ.chainNewSeq 𝔇.hL).truncate (n + 1)).backgroundForm 𝔇.c.boundaryParams.hG
            (t.label.chainNewSupport ρ.treated) (Data.averages 𝔇.c.boundaryParams.hr U₀) U₀
            (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α))) Kd.B₆) (CQ' * (2 * ((L : ℝ) ^ 2 * α))) ∧
        hρ.HasThirdAtEvaluationPairs 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R
          𝔇.c.hr 𝔇.c.minimiser Kd ν 𝒬 c₉ B₈ √(S.ref (n + 1)) εs tR tΛ Y₁ Y₂ Y₃ 𝒵 f Zr Z U₀ M₃ M₂
          w A₀ θ (S.parameterSystem x).α₀ (S.parameterSystem x).α₁
          (rowPolydiscC G (LBond ((hρ.chainNewSeq 𝔇.hL).truncate (n + 1)).toSeqDom)
            (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α))))
          (rowPolydisc G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α)))) 0 (CQ' * (2 * ((L : ℝ) ^ 2 * α)))

open ParameterConstants.TubeSetting in
/-- Apply `lem:third-exists` at the evaluation pairs without losing
the first output when passing to the two bases. -/
theorem MinimiserConstants.IsThirdChainConstants.eventually_hasThirdConfigChainTerms {r : ℝ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} {eMc : ℕ} {ν : FlowNumbers} {𝒬 : ThirdExistsNumbers}
    {c₉ B₈ ϑ₁ a aStar : ℝ} (h : K.IsThirdChainConstants hr hG Kd eMc ν 𝒬 c₉ B₈ ϑ₁ a aStar)
    (hQ : 𝒬.IsFor K hr hG eMc ν) (hL : 1 < L) (haS : 0 < aStar) {ε₀ aᵥ : ℝ}
    (hε₀ : 4 * (L : ℝ) ^ 2 * K.B₃ * aStar ≤ ε₀) (haᵥ : aᵥ ≤ a) (C : PreCouplingConstants L) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G) {O : OldTestsConstants}
      {Kc : CriticalExpansionNumbers} {M₀ B₃ Cϑ Cp Cα C₀ c₀ A c a' C₁ CQ CQ' Kα cQ KΛ Klr : ℝ}
      {BΛ : ℝ → ℝ},
      S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc O → 𝔇.c.HasOperationNumbers M₀ aStar →
      S.HasChainNumbers 𝔇 Kd Kc c₀ A c a' C₁ →
      S.HasChainCentreTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ c₉ B₈ ν ϑ₁ aᵥ (2 * (L : ℝ) ^ 2 * CQ) BΛ ε₀ Kα →
      S.HasLayerConstants 𝔇 Kd ν cQ CQ CQ' KΛ Klr (2 * ((L : ℝ) ^ 2 * Kα)) → 0 ≤ Kα →
      S.HasThirdAtNewBackgrounds 𝔇 Kd ν 𝒬 CQ CQ' Kα →
      𝔇.s = c₉ * (S.cubeSystem.M : ℝ)⁻¹ ^ 10 →
        S.HasThirdConfigChainTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ 𝒬 c₉ B₈ ν ϑ₁ aᵥ CQ CQ' BΛ ε₀ Kα := by
  have hsm := hQ.small_pos
  have hmove := zero_lt_one.trans_le hQ.one_le_boxMove
  -- The numbers of a scale at `ĝ_n^{1/2}` are uniform in the reference field.
  filter_upwards [C.eventually_isCentreSmall (G := G) hL hQ.boxSmall_pos (div_pos hsm hmove)
      one_pos one_pos one_pos haS one_pos one_pos le_rfl 0 0,
    (eventually_couplingThreshold_ref C.A₁ C.p₁ (eventually_le_nhds hsm)).atConstants C]
    with γ hnum hδ hγ S 𝔇 O Kc M₀ B₃ Cϑ Cp Cα C₀ c₀ A c a' C₁ CQ CQ' Kα cQ KΛ Klr BΛ
      hR hpre hop hN hterms hlay hKα hnew heq β x hx n hn h1 hhn t ht ρ hρ R T y hy
  obtain ⟨z, v, W₀, hreg, εs, hεs, hCd, hU, hcentre⟩ := hterms β x hx hn t ht hρ hy
  refine ⟨z, v, W₀, hreg, εs, hεs, hCd, ?_⟩
  intro Vn hVn U₀ hU₀ Y₁ Y₄ X₁ Y₂ Y₃ hY hYW hD hX₁ hXY f hf
  have hs := hnum hγ S 𝔇 hR (fun m ↦ (hop m).2) x hx (n + 1) hn
  have hstage := hN.isStageNumbers x hx (n + 1) hn
  have h7 := (Label.le_of_labelDataSize_le hs.pos.le (hs.labelDataSize_le hhn)).1
  rw [le_div_iff₀' hmove, ← mul_assoc] at h7
  have H' : 𝔇.c.minimiser.IsThirdChainConstants 𝔇.c.hr 𝔇.c.hG Kd 𝔇.c.eMc ν 𝒬 c₉ B₈ ϑ₁ a aStar :=
    @RunData.HasPreCouplingNumbers.transport _ _ _ _ _ _ _ _ _ _ hpre
      (fun _ hr K eMc _ ↦ K.IsThirdChainConstants hr hG Kd eMc ν 𝒬 c₉ B₈ ϑ₁ a aStar) hr @h
  have hinv := hreg.chainInvariantHyp Vn hVn.toIsOperationField
  obtain ⟨-, Z, 𝒵, tR, tΛ, Zr, ⟨rfl, htΛ, hZr, hZ⟩, -, hcen, M₃, M₂, h₀, w, A₀, θ, hm, hfr, hb⟩ :=
    H' hstage.minimiserSetting hstage.usesMeanTransports h1 hhn (hop _).2 hs.pos hs.pow_mul_le
      hs.pow_mul_R_le h7 (fun j _ ↦ by rw [hR.δ'_eq]; exact hδ hγ S j)
      (by rw [hpre.B₃_eq]; exact hε₀.trans hεs) haᵥ (hcentre h1 hhn)
      (heq ▸ hVn.toIsOperationField) hU₀ (hU hVn hU₀) hY hYW hD hf
  have hv := hinv.isRegularData_new.mono (Kd.le_of_Cd'_mul_le hinv.ε₁_pos.le
    (hinv.isOfMinimiser.Cd'_mul_le_of_le_εStar hinv.ε₁_le))
  have hbase := hlay.isChainBase_newBackground hKα hstage.usesMeanTransports h1 hhn hv hU₀
    (hU hVn hU₀) hX₁ hD.second hD.first.isConn
    ⟨.inl ⟨CubeGrid.isUnion_unionSites _, hXY⟩, hY.second, hY.third⟩ hYW
  have ht (e : ℝ) : CQ * (2 * ((L : ℝ) ^ 2 * e)) = 2 * (L : ℝ) ^ 2 * CQ * e := by ring
  rw [ht] at hbase
  exact ⟨Z, 𝒵, _, _, tΛ, Zr, ⟨rfl, rfl, htΛ, hZr, hZ⟩, hcen, M₃, M₂, h₀, w, A₀, θ, hm, hfr,
    hbase.1.third, hbase.2.third, hnew x hx hρ h1 hhn hv hU₀ (hU hVn hU₀) hY hYW hD hX₁ hXY hb⟩

open ParameterConstants.TubeSetting in
/-- The runs with the first frame and maps at the evaluation pairs.
The bound `ϑ₁` is chosen after the logarithm bound. The test
`Mς ≤ 𝒬.small` suffices for both outputs of `prop:second-configuration`. -/
def MinimiserConstants.BoxConstants.HasThirdConfigChainRuns {r : ℝ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} (b : K.BoxConstants hr hG eMc) (e eM₂ : ℕ)
    (Q : StepConstants) (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers)
    (c₀ A c a C₂₄ C₀ C₁ CQ : ℝ) (BΛ : ℝ → ℝ) (aᵥ Kα : ℝ) : Prop :=
  ∀ {ν : FlowNumbers} {ϑcol ϑf ϑl Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}, ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
    0 ≤ ν.rate → ν.bound = Kd.B₆ → 0 < ν.radius → ν.radius ≤ Kd.Cd * c → 0 ≤ ν.βd → ν.βd < 1 →
    K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
    K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑl Cl →
  ∃ CQ' > 0, ∃ aCirc > 0, PreCouplingConstants.ExistsChoice (L := L) G e eM₂ eMc Q fun C ↦
    ∀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
      b.HasWilsonTailRuns C Q.O Kd Kc c₀ A c a C₂₄ C₀ C₁ aStar ∧
      ∀ {η : ℝ}, 0 < η → η < Real.log 2 → ∃ 𝒬 : ThirdExistsNumbers, 𝒬.IsFor K hr hG eMc ν ∧
        𝒬.logBound = η ∧ 𝒬.small ≤ 𝒬.mapSize ∧ ∃ ϑ₁ > (0 : ℝ),
        ϑ₁ ≤ min 𝒬.linkSmall 𝒬.flowSmall ∧ ∀ M₀ : ℝ,
        C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
          {B₃ Cϑ Cp Cα : ℝ}, b.IsCentreRun S 𝔇 Q.O Kd Kc c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα →
            S.HasThirdConfigChainTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ 𝒬 b.c₉ b.B₈ ν ϑ₁ aᵥ CQ CQ' BΛ c Kα

open ParameterConstants.TubeSetting in
/-- The same runs, remembering the flow and link constants in
`lem:third-exists`. Fix the straightening constant before choosing `a_⋆`.
The lower bound for the form coefficient and the upper bound for the
reference test can be prescribed at the time of the logarithm test. -/
def MinimiserConstants.BoxConstants.HasThirdConfigChainRunsWithBounds
    {r : ℝ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} (b : K.BoxConstants hr hG eMc) (e eM₂ : ℕ)
    (Q : StepConstants) (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers)
    (c₀ A c a C₂₄ C₀ C₁ CQ : ℝ) (BΛ : ℝ → ℝ) (aᵥ Kα : ℝ) : Prop :=
  ∀ {ν : FlowNumbers} {ϑcol ϑf ϑl Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}, ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
    0 ≤ ν.rate → ν.bound = Kd.B₆ → 0 < ν.radius → ν.radius ≤ Kd.Cd * c → 0 ≤ ν.βd → ν.βd < 1 →
    K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
    K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑl Cl →
  ∃ Cs ≥ (1 : ℝ), ∃ CQ' > 0, ∃ aCirc > 0,
    PreCouplingConstants.ExistsChoice (L := L) G e eM₂ eMc Q fun C ↦
    ∀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
      b.HasWilsonTailRuns C Q.O Kd Kc c₀ A c a C₂₄ C₀ C₁ aStar ∧
      ∀ (D : ℝ) {u : ℝ}, 0 < u → ∀ {η : ℝ}, 0 < η → η < Real.log 2 →
        ∃ 𝒬 : ThirdExistsNumbers, 𝒬.IsFor K hr hG eMc ν ∧
        𝒬.Matches ϑcol Cfl cg Cβ ϑf ϑl Cl ∧ 𝒬.straight = Cs ∧ D ≤ 𝒬.mapForm ∧
        𝒬.logBound = η ∧ 𝒬.small ≤ 𝒬.mapSize ∧ ∃ ϑ₁ > (0 : ℝ),
        ϑ₁ ≤ u ∧ ϑ₁ ≤ min 𝒬.linkSmall 𝒬.flowSmall ∧ ∀ M₀ : ℝ,
        C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
          {B₃ Cϑ Cp Cα : ℝ}, b.IsCentreRun S 𝔇 Q.O Kd Kc c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα →
            S.HasThirdConfigChainTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ 𝒬 b.c₉ b.B₈ ν ϑ₁ aᵥ CQ CQ' BΛ c Kα

/-- Forget the additional numerical conclusions of `lem:third-exists`. -/
theorem MinimiserConstants.BoxConstants.HasThirdConfigChainRunsWithBounds.toHasThirdConfigChainRuns
    {r : ℝ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {eMc : ℕ} {b : K.BoxConstants hr hG eMc} {e eM₂ : ℕ} {Q : StepConstants}
    {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers}
    {c₀ A c a C₂₄ C₀ C₁ CQ aᵥ Kα : ℝ} {BΛ : ℝ → ℝ}
    (H : b.HasThirdConfigChainRunsWithBounds e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CQ BΛ aᵥ Kα) :
    b.HasThirdConfigChainRuns e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CQ BΛ aᵥ Kα := by
  intro ν ϑcol ϑf ϑl Cl Cfl cg Cβ hν₀ hν₁ hδ hbd hrad hrad' hβ₀ hβ₁ hfl hl
  obtain ⟨Cs, hCs, CQ', hCQ, aCirc, ha, hruns⟩ := H hν₀ hν₁ hδ hbd hrad hrad' hβ₀ hβ₁ hfl hl
  refine ⟨CQ', hCQ, aCirc, ha, hruns.mono fun C _ _ h aStar haS hle ↦ ?_⟩
  obtain ⟨ht, h⟩ := h aStar haS hle
  refine ⟨ht, fun {η} he he' ↦ ?_⟩
  obtain ⟨𝒬, hQ, -, -, -, hη, hs, ϑ₁, hp, -, h⟩ := h 1 one_pos he he'
  exact ⟨𝒬, hQ, hη, hs, ϑ₁, hp, h⟩

/-- At the scales of the runs with chain centres, the numbers of
`lem:third-exists` can be chosen with the first output for all the
evaluation pairs, using `lem:layer-base` for the two bases. -/
theorem MinimiserConstants.BoxConstants.HasChainCentreRuns.exists_hasThirdConfigChainRunsWithBounds
    {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∃ a₀ > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {b : K.BoxConstants hr hG eMc}
      {e eM₂ : ℕ} {Q : StepConstants} {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers}
      {c₀ A c a C₂₄ C₀ C₁ CQ : ℝ} {KΛ BΛ Bc : ℝ → ℝ} {aᵥ Kα : ℝ}, K.IsMinimalOrbit hr hG →
      L * K.R₂ * K.M₁ ≤ L ^ eMc → aᵥ ≤ a₀ →
      K.HasLayerConstants hr hG Kd c eMc CQ KΛ → 0 ≤ Kα →
      b.HasChainCentreRuns e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ (2 * (L : ℝ) ^ 2 * CQ) BΛ Bc aᵥ Kα →
        b.HasThirdConfigChainRunsWithBounds e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CQ Bc aᵥ Kα := by
  obtain ⟨d, hd, a₀, ha₀, Cs, hCs, H⟩ :=
    MinimiserConstants.exists_isThirdChainConstants_with_bounds (G := G) (L := L) hr hG (by omega)
  refine ⟨a₀, ha₀, ?_⟩
  intro K eMc b e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CQ KΛ BΛ Bc aᵥ Kα hK hMc haᵥ hlay hKα hruns
    ν ϑcol ϑf ϑl Cl Cfl cg Cβ hν₀ hν₁ hδ hbd hrad hrad' hβ₀ hβ₁ hfl hl
  obtain ⟨cQ, CQ', Klr, hlay⟩ := hlay hν₀ hν₁ hrad' hbd (by linarith) hβ₁
  refine ⟨Cs, hCs, CQ', hlay.CQ'_pos, ?_⟩
  obtain ⟨aCirc, haC, hruns⟩ := hruns
  have hS := hlay.hasSupportMovedMinimiser
  obtain ⟨c₁₀', c₁₄, C₂₄', hc₁₀, -, hc₁₄, hC₂₄, hbox⟩ := hS.exists_boxPairProperty hL hK hMc
    b.isFreeDataConstants b.isBoxGeneralConstants
  obtain ⟨d₀, hd₀, H⟩ := H hK hS hMc hν₀ hν₁ hδ (hbd ▸ Kd.B₆_nonneg) hrad hβ₀ hβ₁.le
    b.isFreeDataConstants hc₁₀ hc₁₄ hC₂₄ hbox hfl hl
  have hB₃ := K.B₃_pos
  refine ⟨min aCirc (min (d / (2 * K.B₃)) (d₀ / 2)), by positivity,
    hruns.mono fun C _ _ h aStar haS ha ↦ ?_⟩
  simp only [le_min_iff] at ha
  obtain ⟨ha, hd', hd₀'⟩ := ha
  rw [le_div_iff₀' (by positivity)] at hd' hd₀'
  obtain ⟨hWT, hc, hcentre⟩ := h aStar haS ha
  refine ⟨hWT, fun D {u} hu {η} hη hη₂ ↦ ?_⟩
  obtain ⟨𝒬, hQ, heq, hD, ⟨hCs', -, hQη⟩, ϑ₁, hϑ₁, hu', hsize, href, H⟩ :=
    H haS (by linarith) hd₀' D hu hη hη₂
  refine ⟨𝒬, hQ, heq, hCs', hD, hQη, hsize, ϑ₁, hϑ₁, hu', href, fun M₀ ↦ ?_⟩
  filter_upwards [hcentre M₀ hϑ₁ hν₀ hν₁ hrad' hbd (by linarith) hβ₁,
    H.eventually_hasThirdConfigChainTerms hQ (by omega) haS hc haᵥ C,
    C.eventually_hasLayerConstants hlay Q.O (2 * ((L : ℝ) ^ 2 * Kα)),
    hlay.eventually_hasThirdAtNewBackgrounds hQ (by omega) hKα C Q.O]
    with γ hcentre H hlayers hn hγ S 𝔇 B₃ Cϑ Cp Cα hrun
  exact H hγ S 𝔇 hrun.isRunData hrun.hasPreCouplingNumbers hrun.hasOperationNumbers
    hrun.hasChainNumbers (hcentre hγ S 𝔇 hrun).2
    (hlayers hγ S 𝔇 hrun.isRunData hrun.hasPreCouplingNumbers) hKα
    (hn hγ S 𝔇 hrun.isRunData hrun.hasPreCouplingNumbers hrun.hasChainNumbers) hrun.s_eq

/-- At the scales of the runs with chain centres, the numbers of
`lem:third-exists` can be chosen with the first output for all the
evaluation pairs, using `lem:layer-base` for the two bases. -/
theorem MinimiserConstants.BoxConstants.HasChainCentreRuns.exists_hasThirdConfigChainRuns {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∃ a₀ > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {b : K.BoxConstants hr hG eMc}
      {e eM₂ : ℕ} {Q : StepConstants} {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers}
      {c₀ A c a C₂₄ C₀ C₁ CQ : ℝ} {KΛ BΛ Bc : ℝ → ℝ} {aᵥ Kα : ℝ}, K.IsMinimalOrbit hr hG →
      L * K.R₂ * K.M₁ ≤ L ^ eMc → aᵥ ≤ a₀ →
      K.HasLayerConstants hr hG Kd c eMc CQ KΛ → 0 ≤ Kα →
      b.HasChainCentreRuns e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ (2 * (L : ℝ) ^ 2 * CQ) BΛ Bc aᵥ Kα →
        b.HasThirdConfigChainRuns e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CQ Bc aᵥ Kα := by
  obtain ⟨a₀, ha₀, H⟩ := exists_hasThirdConfigChainRunsWithBounds hr hG hL
  refine ⟨a₀, ha₀, ?_⟩
  intro K eMc b e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CQ KΛ BΛ Bc aᵥ Kα hK hMc haᵥ hl hKα h
  exact HasThirdConfigChainRunsWithBounds.toHasThirdConfigChainRuns (H hK hMc haᵥ hl hKα h)

/-- Common maps for the terms of the runs at small coupling.
The reference constant is that of `lem:local-reference` for the
bases of `lem:layer-base`. -/
theorem ZeroCouplingSetting.exists_eventually_hasThirdConfigChainRunsWithBounds
    (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ) :
    ∃ (aᵥ : ℝ → ℝ) (Bc : ℝ → ℝ → ℝ),
      (∀ r, ∀ hr : G.IsLogRadius r, 0 < aᵥ r ∧
        aᵥ r ≤ thirdAverageRadius hr G.lieInput_of_compactSpace L ∧
        aᵥ r ≤ (exists_fieldAverage_extend_eq_complexAverage hr L).choose ∧ ∀ β, 0 ≤ Bc r β) ∧
    ∀ {cMax : ℝ → ℝ}, (∀ r, G.IsLogRadius r → 0 < cMax r) → ∀ (Amin : ℝ → ℝ)
      (f₀ : (Σ r, MinimiserConstants G r L) → ℕ) {δ₀ : (Σ r, MinimiserConstants G r L) → ℝ},
    (∀ σ, 0 < δ₀ σ) → ∀ᶠ P in wlRegime G L, ∃ (eMc eM₂ : ℕ) (Q : StepConstants)
      (b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc)
      (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers)
      (c₀ A c a C₂₄ C₀ C₁ Kα CQ : ℝ) (KΛ : ℝ → ℝ),
      ((1 + Kd.B₆) * Amin P.r ≤ A ∧ c₀ ≤ cMax P.r ∧ f₀ ⟨P.r, P.K⟩ ≤ eMc ∧
        Q.O.δ₂ ≤ δ₀ ⟨P.r, P.K⟩) ∧
      P.K.IsStepConstants P.isLogRadius G.lieInput_of_compactSpace eMc Q ∧ 0 < c ∧
      15 * N ≤ Kd.Cd' ∧ 1 ≤ C₂₄ ∧ 2 * P.K.B₃ ≤ C₀ ∧ C₀ ≤ C₁ ∧ 0 ≤ Kα ∧ 0 < CQ ∧
      P.K.HasLayerConstants P.isLogRadius G.lieInput_of_compactSpace Kd c eMc CQ KΛ ∧
      b.HasThirdConfigChainRunsWithBounds P.e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁
        CQ (Bc P.r) (aᵥ P.r) Kα := by
  obtain ⟨BΛ, Bc, hB, Hrun⟩ := exists_eventually_hasChainCentreRuns G hsimple L
  let u (r : ℝ) (hr : G.IsLogRadius r) :=
    min (thirdAverageRadius hr G.lieInput_of_compactSpace L)
      (exists_fieldAverage_extend_eq_complexAverage hr L).choose
  have hu (r) (hr : G.IsLogRadius r) : 0 < u r hr :=
    lt_min (thirdAverageRadius_pos hr _ _)
      (exists_fieldAverage_extend_eq_complexAverage hr L).choose_spec.1
  choose! v hv hv' using fun r (hr : G.IsLogRadius r) ↦
    show ∃ v > (0 : ℝ), v ≤ u r hr from ⟨_, hu r hr, le_rfl⟩
  by_cases hL : 28 ≤ L
  swap
  · exact ⟨v, Bc, fun r hr ↦ ⟨hv r hr, (le_min_iff.mp (hv' r hr)).1,
      (le_min_iff.mp (hv' r hr)).2, fun β ↦ (hB r hr β).2⟩, fun _ _ _ _ _ ↦ .of_forall fun P ↦
      absurd P.twentyEight_le_L hL⟩
  choose! aᵥ haᵥ H using fun r (hr : G.IsLogRadius r) ↦
    MinimiserConstants.BoxConstants.HasChainCentreRuns.exists_hasThirdConfigChainRunsWithBounds
      (G := G) hr G.lieInput_of_compactSpace hL
  have hmin r hr := lt_min (haᵥ r hr) (hv r hr)
  refine ⟨fun r ↦ min (aᵥ r) (v r), Bc, fun r hr ↦ ⟨hmin r hr,
    (min_le_right _ _).trans (le_min_iff.mp (hv' r hr)).1,
    (min_le_right _ _).trans (le_min_iff.mp (hv' r hr)).2, fun β ↦ (hB r hr β).2⟩,
    fun {cMax} hcMax Amin f₀ {δ₀} hδ₀ ↦ ?_⟩
  filter_upwards [Hrun hmin hcMax Amin f₀ hδ₀] with P
    ⟨eMc, eM₂, Q, b, Kd, Kc, c₀, A, c, a, C₂₄, C₀, C₁, Kα, hnum, hQ, hc, hCd, hlay, hC₂₄, hC₀, hC₁,
      hKα, _, H'⟩
  have hMc := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))).trans
    hQ.L_mul_R₂_add_one_mul_M₁_le
  obtain ⟨CQ, KΛ, hlay⟩ := hlay
  obtain ⟨cQ, CQ', Klr, h⟩ := hlay (ν := ⟨P.K.a₀v, P.K.a₁v, 0, Kd.B₆, 0, 0⟩) rfl rfl
    (mul_nonneg Kd.Cd_nonneg hc.le) rfl (by norm_num) one_pos
  exact ⟨eMc, eM₂, Q, b, Kd, Kc, c₀, A, c, a, C₂₄, C₀, C₁, Kα, CQ, KΛ, hnum, hQ, hc, hCd, hC₂₄, hC₀,
    hC₁, hKα, h.CQ_pos, hlay, H _ P.isLogRadius hQ.isMinimalOrbit hMc (min_le_left _ _) hlay hKα
      (H' h.isLocalReferenceConstants_mul)⟩

/-- Common maps for the terms of the runs at small coupling.
The reference constant is that of `lem:local-reference` for the
bases of `lem:layer-base`. -/
theorem ZeroCouplingSetting.exists_eventually_hasThirdConfigChainRuns (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ) :
    ∃ (aᵥ : ℝ → ℝ) (Bc : ℝ → ℝ → ℝ),
      (∀ r, G.IsLogRadius r → 0 < aᵥ r ∧ ∀ β, 0 ≤ Bc r β) ∧
    ∀ {cMax : ℝ → ℝ}, (∀ r, G.IsLogRadius r → 0 < cMax r) → ∀ (Amin : ℝ → ℝ)
      (f₀ : (Σ r, MinimiserConstants G r L) → ℕ) {δ₀ : (Σ r, MinimiserConstants G r L) → ℝ},
    (∀ σ, 0 < δ₀ σ) → ∀ᶠ P in wlRegime G L, ∃ (eMc eM₂ : ℕ) (Q : StepConstants)
      (b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc)
      (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers)
      (c₀ A c a C₂₄ C₀ C₁ Kα CQ : ℝ) (KΛ : ℝ → ℝ),
      ((1 + Kd.B₆) * Amin P.r ≤ A ∧ c₀ ≤ cMax P.r ∧ f₀ ⟨P.r, P.K⟩ ≤ eMc ∧
        Q.O.δ₂ ≤ δ₀ ⟨P.r, P.K⟩) ∧
      P.K.IsStepConstants P.isLogRadius G.lieInput_of_compactSpace eMc Q ∧ 0 < c ∧
      15 * N ≤ Kd.Cd' ∧ 1 ≤ C₂₄ ∧ 2 * P.K.B₃ ≤ C₀ ∧ C₀ ≤ C₁ ∧ 0 ≤ Kα ∧ 0 < CQ ∧
      P.K.HasLayerConstants P.isLogRadius G.lieInput_of_compactSpace Kd c eMc CQ KΛ ∧
      b.HasThirdConfigChainRuns P.e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CQ (Bc P.r) (aᵥ P.r) Kα := by
  obtain ⟨aᵥ, Bc, h, H⟩ := exists_eventually_hasThirdConfigChainRunsWithBounds G hsimple L
  refine ⟨aᵥ, Bc, fun r hr ↦ ⟨(h r hr).1, (h r hr).2.2.2⟩, ?_⟩
  intro cMax hcMax Amin f₀ δ₀ hδ₀
  filter_upwards [H hcMax Amin f₀ hδ₀] with P
    ⟨eMc, eM₂, Q, b, Kd, Kc, c₀, A, c, a, C₂₄, C₀, C₁, Kα, CQ, KΛ, hn, hQ, hc, hd,
      hb, h₀, h₁, hk, hCQ, hl, hr⟩
  exact ⟨eMc, eM₂, Q, b, Kd, Kc, c₀, A, c, a, C₂₄, C₀, C₁, Kα, CQ, KΛ, hn, hQ, hc, hd,
    hb, h₀, h₁, hk, hCQ, hl, hr.toHasThirdConfigChainRuns⟩

end CoreLean.WilsonLoop
