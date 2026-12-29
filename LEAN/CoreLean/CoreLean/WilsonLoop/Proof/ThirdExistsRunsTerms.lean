module

public import CoreLean.WilsonLoop.Core.ThirdExistsRunsTerm
public import CoreLean.WilsonLoop.Proof.ThirdExistsRuns

/-!
# The third configuration exists along the runs

`lem:third-exists` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) at the terms of the runs
of the construction, for every domain `Y₁` of the chain and over every base for the chain.  The
centres of the chain at the new backgrounds of the operations exist along the runs
(`TubeSetting.HasChainCentreTerms`), and for small `γ` the numbers of the scales are small in terms
of the numbers of the lemma.  The numbers of `lem:collar-flow` and `lem:chain-link` are hypotheses
(`MinimiserConstants.IsCollarFlowConstants`, `MinimiserConstants.IsChainLinkConstants`).

## Main definitions

* `CoreLean.WilsonLoop.ParameterConstants.TubeSetting.HasThirdExistsTerms`: the lemma holds at the
  terms of a run.
* `CoreLean.WilsonLoop.MinimiserConstants.BoxConstants.HasThirdExistsRuns`: the choice of the
  constants with which it holds for all small `γ`.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsThirdExistsConstants.eventually_hasThirdExistsTerms`:
  the lemma along the runs with centres of the chain.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_eventually_hasThirdExistsRuns`: all the choices of
  the constants can be made together.

## References

* Core, `lem:third-exists`, `sec:constants`, `prop:second-configuration`, `def:chain-base`,
  `prop:chain-real`, `lem:label-data-real`; [WL] `app:constants`.
-/

@[expose] public section

open Filter Finset Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **`lem:third-exists` holds at the terms of a run** (Core), with the numbers `𝒬` of the lemma,
for the number `C₀` of the chain, `c₉`, `B₈` of `prop:free-data`, `ν` of the flows, `ϑ₁`, `aᵥ`,
`C_R`, `B_Λ` and `K_α`: at every history `x` of the tube and every order `n < k`, for every term `t`
of `F_{n+1} T ϱ^h_n`, every choice `ρ` of small and old components, all isometries `R` of the boxes
and every field at which the integrand of `τ_{t,𝒳}` does not vanish, there are centres `z` of the
boxes, a transformation `v` into the gauge of the boxes, reference data `W₀` and a constant `ε_⋆ ≥
ε₀` with `C'_dε_⋆ ≤ a^v_1`, with which

* `prop:chain-regular` holds, with `ε₁ = α₀ = C₀a_⋆`;
* the new background at every tested field after the operation lies in `𝔘(K_α ε̄_{n+1})`;
* if the scale `h` of the operation satisfies `1 ≤ h < n + 1`, the lemma holds at the new
  backgrounds in this space, on all domains of the chain and over every base for the chain
  (`Label.RChoice.IsThirdExistsTerm`), for the bound `ε = ĝ_{n+1}^{1/2}` of the plaquettes of the
  averages. -/
def ParameterConstants.TubeSetting.HasThirdExistsTerms {L : ℕ} {PC : ParameterConstants L}
    (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G) (Kd : BackgroundFieldNumbers)
    (B₃ Cϑ Cp Cα C₀ : ℝ) (𝒬 : ThirdExistsNumbers) (c₉ B₈ : ℝ) (ν : FlowNumbers) (ϑ₁ aᵥ CR : ℝ)
    (BΛ : ℝ → ℝ) (ε₀ Kα : ℝ) : Prop :=
  ∀ (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x → ∀ {n : ℕ} (hn : n < S.k),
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
        (∀ {Vn : GField G (S.cubeSystem.cellNum (n + 1))}, ρ.IsTestedOperationField 𝔇.c
            (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s (t.data y) Vn →
          ∀ {U : GField G S.cubeSystem.size},
          SupportField.restrict (t.label.chainNewSupport ρ.treated) U = ρ.chainNewMember
            (𝔇.c.stageNumbers (S.parameterSystem x).coupling).toBoundaryParams 𝔇.hL hρ
              (t.label.chainOldData (𝔇.op (n + 1)).toOperationParams ρ.treated
                (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hr (t.data y)) Vn →
          SupportField.restrict (t.label.chainNewSupport ρ.treated) U ∈ regularFields
            (hρ.chainNewSeq 𝔇.hL) (t.label.chainNewSupport ρ.treated)
            (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hG
            (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref (n + 1))) ∧
        (1 ≤ (𝔇.op (n + 1)).oldOrder (n + 1) → (𝔇.op (n + 1)).oldOrder (n + 1) < n + 1 →
          Label.RChoice.IsThirdExistsTerm hρ 𝔇.hL
            (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.c.hr 𝔇.c.minimiser Kd ν 𝒬 c₉ B₈ z
            (t.toBlock y) (t.data y) ϑ₁ aᵥ √(S.ref (n + 1)) εs
            (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref (n + 1)) CR BΛ v W₀)

open ParameterConstants.TubeSetting in
/-- **`lem:third-exists` along the runs with centres of the chain** (Core, `sec:constants`): for
numbers with which the lemma holds at the fields of a term
(`MinimiserConstants.IsThirdExistsConstants`), and a lower bound `ε₀ ≥ 4L²B₃a_⋆` of the constants of
the data, for all constants `C` chosen before `γ` and all small `γ`: at the terms of all run data
where there are centres of the chain on all domains (`TubeSetting.HasChainCentreTerms`), with `ϑ₁`
and `aᵥ ≤ a`, the lemma holds (`TubeSetting.HasThirdExistsTerms`). -/
theorem MinimiserConstants.IsThirdExistsConstants.eventually_hasThirdExistsTerms {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} {eMc : ℕ} {ν : FlowNumbers} {𝒬 : ThirdExistsNumbers}
    {c₉ B₈ ϑ₁ a aStar : ℝ} (h : K.IsThirdExistsConstants hr hG Kd eMc ν 𝒬 c₉ B₈ ϑ₁ a aStar)
    (hQ : 𝒬.IsFor K hr hG eMc ν) (hL : 1 < L) (haS : 0 < aStar) {ε₀ aᵥ : ℝ}
    (hε₀ : 4 * (L : ℝ) ^ 2 * K.B₃ * aStar ≤ ε₀) (haᵥ : aᵥ ≤ a) (C : PreCouplingConstants L) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G) {O : OldTestsConstants}
      {Kc : CriticalExpansionNumbers} {M₀ B₃ Cϑ Cp Cα C₀ c₀ A c a' C₁ CR Kα : ℝ} {BΛ : ℝ → ℝ},
      S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc O → 𝔇.c.HasOperationNumbers M₀ aStar →
      S.HasChainNumbers 𝔇 Kd Kc c₀ A c a' C₁ →
      S.HasChainCentreTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ c₉ B₈ ν ϑ₁ aᵥ CR BΛ ε₀ Kα →
        S.HasThirdExistsTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ 𝒬 c₉ B₈ ν ϑ₁ aᵥ CR BΛ ε₀ Kα := by
  have hsm := hQ.small_pos
  have hmove := zero_lt_one.trans_le hQ.one_le_boxMove
  -- the numbers of a scale at `ĝ_n^{1/2}`; the reference field does not enter
  filter_upwards [C.eventually_isCentreSmall (G := G) hL hQ.boxSmall_pos (div_pos hsm hmove)
      one_pos one_pos one_pos haS one_pos one_pos le_rfl 0 0,
    (eventually_couplingThreshold_ref C.A₁ C.p₁ (eventually_le_nhds hsm)).atConstants C]
    with γ hnum hδ hγ S 𝔇 O Kc M₀ B₃ Cϑ Cp Cα C₀ c₀ A c a' C₁ CR Kα BΛ hR hpre hop hN hterms β x hx
      n hn t ht ρ hρ R T y hy
  obtain ⟨z, v, W₀, hreg, εs, hεs, hCd, hU, hcentre⟩ := hterms β x hx hn t ht hρ hy
  refine ⟨z, v, W₀, hreg, εs, hεs, hCd, hU, fun h1 hhn ↦ ?_⟩
  have hs := hnum hγ S 𝔇 hR (fun m ↦ (hop m).2) x hx (n + 1) hn
  have hstage := hN.isStageNumbers x hx (n + 1) hn
  have h7 := (Label.le_of_labelDataSize_le hs.pos.le (hs.labelDataSize_le hhn)).1
  rw [le_div_iff₀' hmove, ← mul_assoc] at h7
  have H' : 𝔇.c.minimiser.IsThirdExistsConstants 𝔇.c.hr 𝔇.c.hG Kd 𝔇.c.eMc ν 𝒬 c₉ B₈ ϑ₁ a aStar :=
    @RunData.HasPreCouplingNumbers.transport _ _ _ _ _ _ _ _ _ _ hpre
      (fun _ hr K eMc _ ↦ K.IsThirdExistsConstants hr hG Kd eMc ν 𝒬 c₉ B₈ ϑ₁ a aStar) hr @h
  intro Vn
  exact H' hstage.minimiserSetting hstage.usesMeanTransports h1 hhn (hop _).2 hs.pos hs.pow_mul_le
    hs.pow_mul_R_le h7 (fun j _ ↦ by rw [hR.δ'_eq]; exact hδ hγ S j)
    (by rw [hpre.B₃_eq]; exact hε₀.trans hεs) haᵥ (hcentre h1 hhn)

/-! ### The choice of the constants -/

open ParameterConstants.TubeSetting in
/-- **The runs with `lem:third-exists` at their terms** (Core, `sec:constants`, `lem:third-exists`;
[WL] `app:constants`), for the exponents `e` and `eM₂` of the block sizes `M` and `M₂`, numbers `Q`
of a step, numbers of the box and of the chain, the constants `C_R`, `B_Λ` and `aᵥ` of the reference
field, and `K_α`.  Let `ν` be numbers of the flows with the numbers `a^v_0`, `a^v_1` of `K`, the
bound `B₆`, a radius of at most `C_dc` and `0 ≤ β_d < 1`, with which `lem:collar-flow` and
`lem:chain-link` hold.  Then there is `a_∘ > 0`, and then constants `C` chosen before `γ`
(`PreCouplingConstants.ExistsChoice`), such that for `0 < a_⋆ ≤ a_∘`

* there are run data of the construction with the hypotheses of `lem:wilson-tail` at their terms
  (`MinimiserConstants.BoxConstants.HasWilsonTailRuns`), for all small `γ`;
* for every bound `0 < η < log 2` of `‖B̂₁‖` there are numbers `𝒬` of the lemma, with those of the
  links, and `ϑ₁ > 0`, such that for every `M₀` and all small `γ` the lemma holds at the terms of
  all run data with these numbers (`IsCentreRun`), and so of the former
  (`TubeSetting.HasThirdExistsTerms`). -/
def MinimiserConstants.BoxConstants.HasThirdExistsRuns {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (b : K.BoxConstants hr hG eMc) (e eM₂ : ℕ) (Q : StepConstants) (Kd : BackgroundFieldNumbers)
    (Kc : CriticalExpansionNumbers) (c₀ A c a C₂₄ C₀ C₁ CR : ℝ) (BΛ : ℝ → ℝ) (aᵥ Kα : ℝ) : Prop :=
  ∀ {ν : FlowNumbers} {ϑcol ϑf ϑl Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}, ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
    0 ≤ ν.rate → ν.bound = Kd.B₆ → 0 < ν.radius → ν.radius ≤ Kd.Cd * c → 0 ≤ ν.βd → ν.βd < 1 →
    K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
    K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑl Cl →
  ∃ aCirc > 0, PreCouplingConstants.ExistsChoice (L := L) G e eM₂ eMc Q fun C ↦
    ∀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
      b.HasWilsonTailRuns C Q.O Kd Kc c₀ A c a C₂₄ C₀ C₁ aStar ∧
      ∀ {η : ℝ}, 0 < η → η < Real.log 2 → ∃ 𝒬 : ThirdExistsNumbers, 𝒬.IsFor K hr hG eMc ν ∧
        𝒬.logBound = η ∧ ∃ ϑ₁ > (0 : ℝ), ∀ M₀ : ℝ,
        C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
          {B₃ Cϑ Cp Cα : ℝ}, b.IsCentreRun S 𝔇 Q.O Kd Kc c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα →
            S.HasThirdExistsTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ 𝒬 b.c₉ b.B₈ ν ϑ₁ aᵥ CR BΛ c Kα

/-- **`lem:third-exists` along the runs with centres of the chain** (Core, `sec:constants`): there
is `a > 0`, depending on `G`, `r_G` and `L`, such that the runs with centres of the chain on all
domains (`MinimiserConstants.BoxConstants.HasChainCentreRuns`), with `aᵥ ≤ a`, have the lemma at
their terms (`MinimiserConstants.BoxConstants.HasThirdExistsRuns`).  The numbers of `prop:box-pair`
are those of `HasSupportMovedMinimiser.exists_boxPairProperty`. -/
theorem MinimiserConstants.BoxConstants.HasChainCentreRuns.exists_hasThirdExistsRuns {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∃ a₀ > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {b : K.BoxConstants hr hG eMc}
      {e eM₂ : ℕ} {Q : StepConstants} {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers}
      {c₀ A c a C₂₄ C₀ C₁ CR : ℝ} {BΛ Bc : ℝ → ℝ} {aᵥ Kα : ℝ}, K.IsMinimalOrbit hr hG →
      L * K.R₂ * K.M₁ ≤ L ^ eMc → aᵥ ≤ a₀ →
      b.HasChainCentreRuns e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CR BΛ Bc aᵥ Kα →
        b.HasThirdExistsRuns e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CR Bc aᵥ Kα := by
  obtain ⟨d, hd, a₀, ha₀, Cs, hCs, H⟩ :=
    MinimiserConstants.exists_isThirdExistsConstants (G := G) (L := L) hr hG (by omega)
  refine ⟨a₀, ha₀, ?_⟩
  intro K eMc b e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CR BΛ Bc aᵥ Kα hK hMc haᵥ hruns ν ϑcol ϑf ϑl Cl Cfl
    cg Cβ hν₀ hν₁ hδ hbd hrad hrad' hβ₀ hβ₁ hfl hl
  obtain ⟨aCirc, haC, hruns⟩ := hruns
  by_cases hS : HasSupportMovedMinimiser K hr hG Kd
  swap
  · -- the numbers of the chain contain `lem:support-moved-minimiser`, so that there are no runs
    refine ⟨aCirc, haC, hruns.mono fun C _ _ h aStar haS ha ↦ ⟨(h aStar haS ha).1, fun {η} hη hη₂ ↦
      ⟨⟨1, 1, ϑcol, Cfl, cg, Cβ, ϑf, ϑl, Cl, 1, 1, 1, 1, 1, 1, η, 1, 1⟩, ⟨hfl, hl, le_rfl, le_rfl,
        one_pos, one_pos, le_rfl, le_rfl, le_rfl, le_rfl, hη, hη₂, one_pos, one_pos⟩, rfl, 1,
        one_pos, fun M₀ ↦ .of_forall fun γ hγ S 𝔇 _ _ _ _ hrun ↦ (hS ?_).elim⟩⟩⟩
    obtain ⟨PN, hPN⟩ := hrun.hasChainNumbers.exists_isChainCentreNumbers
    exact MinimiserConstants.of_sigma_eq (p := fun _ hr K ↦ HasSupportMovedMinimiser K hr hG Kd)
      hrun.hasPreCouplingNumbers.minimiser_eq.symm hPN.hasSupportMovedMinimiser hr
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
  refine ⟨hWT, fun {η} hη hη₂ ↦ ?_⟩
  obtain ⟨𝒬, hQ, ⟨-, -, hQη⟩, ϑ₁, hϑ₁, H⟩ := H haS (by linarith) hd₀' hη hη₂
  refine ⟨𝒬, hQ, hQη, ϑ₁, hϑ₁, fun M₀ ↦ ?_⟩
  filter_upwards [hcentre M₀ hϑ₁ hν₀ hν₁ hrad' hbd (by linarith) hβ₁,
    H.eventually_hasThirdExistsTerms hQ (by omega) haS hc haᵥ C]
    with γ hcentre H hγ S 𝔇 B₃ Cϑ Cp Cα hrun
  exact H hγ S 𝔇 hrun.isRunData hrun.hasPreCouplingNumbers hrun.hasOperationNumbers
    hrun.hasChainNumbers (hcentre hγ S 𝔇 hrun).2

/-- **All the choices of the constants for `lem:third-exists` along the runs can be made together**
(Core, `sec:constants`, `lem:third-exists`; [WL] `app:constants`): the choices of
`ZeroCouplingSetting.exists_eventually_hasChainCentreRuns`, for numbers `aᵥ(r_G)` of the centres
which are small for the lemma.  For a simple group there are functions `aᵥ > 0` and `B_c ≥ 0`, and
at the settings `P` of the construction there are numbers with the properties stated there, for
which there are the runs with the lemma at their terms
(`MinimiserConstants.BoxConstants.HasThirdExistsRuns`)

* for some `C_R ≥ 0`, by `lem:local-reference`(i)
  (`MinimiserConstants.eventually_exists_isLocalReferenceConstants`);
* for the number `C_R` of any numbers with which `lem:local-reference`(i) holds. -/
theorem ZeroCouplingSetting.exists_eventually_hasThirdExistsRuns (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ) :
    ∃ (aᵥ : ℝ → ℝ) (Bc : ℝ → ℝ → ℝ),
      (∀ r, G.IsLogRadius r → 0 < aᵥ r ∧ ∀ β, 0 ≤ Bc r β) ∧
    ∀ {cMax : ℝ → ℝ}, (∀ r, G.IsLogRadius r → 0 < cMax r) → ∀ (Amin : ℝ → ℝ)
      (f₀ : (Σ r, MinimiserConstants G r L) → ℕ) {δ₀ : (Σ r, MinimiserConstants G r L) → ℝ},
    (∀ σ, 0 < δ₀ σ) → ∀ᶠ P in wlRegime G L, ∃ (eMc eM₂ : ℕ) (Q : StepConstants)
      (b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc)
      (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers)
      (c₀ A c a C₂₄ C₀ C₁ Kα : ℝ),
      ((1 + Kd.B₆) * Amin P.r ≤ A ∧ c₀ ≤ cMax P.r ∧ f₀ ⟨P.r, P.K⟩ ≤ eMc ∧
        Q.O.δ₂ ≤ δ₀ ⟨P.r, P.K⟩) ∧
      P.K.IsStepConstants P.isLogRadius G.lieInput_of_compactSpace eMc Q ∧ 0 < c ∧
      15 * N ≤ Kd.Cd' ∧
      (∃ (CQ : ℝ) (KΛ : ℝ → ℝ),
        P.K.HasLayerConstants P.isLogRadius G.lieInput_of_compactSpace Kd c eMc CQ KΛ) ∧
      1 ≤ C₂₄ ∧ 2 * P.K.B₃ ≤ C₀ ∧ C₀ ≤ C₁ ∧ 0 ≤ Kα ∧
      (∃ CR : ℝ, 0 ≤ CR ∧ b.HasThirdExistsRuns P.e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CR (Bc P.r)
        (aᵥ P.r) Kα) ∧
      ∀ {cR CR : ℝ}, P.K.IsLocalReferenceConstants G.lieInput_of_compactSpace eMc cR CR →
        b.HasThirdExistsRuns P.e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CR (Bc P.r) (aᵥ P.r) Kα := by
  obtain ⟨BΛ, Bc, hB, Hrun⟩ := exists_eventually_hasChainCentreRuns G hsimple L
  by_cases hL : 28 ≤ L
  swap
  · exact ⟨1, Bc, fun r hr ↦ ⟨one_pos, fun β ↦ (hB r hr β).2⟩, fun _ _ _ _ _ ↦ .of_forall fun P ↦
      absurd P.twentyEight_le_L hL⟩
  choose! aᵥ haᵥ H using fun r (hr : G.IsLogRadius r) ↦
    MinimiserConstants.BoxConstants.HasChainCentreRuns.exists_hasThirdExistsRuns (G := G) hr
      G.lieInput_of_compactSpace hL
  refine ⟨aᵥ, Bc, fun r hr ↦ ⟨haᵥ r hr, fun β ↦ (hB r hr β).2⟩,
    fun {cMax} hcMax Amin f₀ {δ₀} hδ₀ ↦ ?_⟩
  filter_upwards [Hrun haᵥ hcMax Amin f₀ hδ₀] with P
    ⟨eMc, eM₂, Q, b, Kd, Kc, c₀, A, c, a, C₂₄, C₀, C₁, Kα, hnum, hQ, hc, hCd, hlay, hC₂₄, hC₀, hC₁,
      hKα, ⟨CR, hCR, hruns⟩, H'⟩
  have hMc := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))).trans
    hQ.L_mul_R₂_add_one_mul_M₁_le
  exact ⟨eMc, eM₂, Q, b, Kd, Kc, c₀, A, c, a, C₂₄, C₀, C₁, Kα, hnum, hQ, hc, hCd, hlay, hC₂₄, hC₀,
    hC₁, hKα, ⟨CR, hCR, H _ P.isLogRadius hQ.isMinimalOrbit hMc le_rfl hruns⟩,
    fun hR ↦ H _ P.isLogRadius hQ.isMinimalOrbit hMc le_rfl (H' hR)⟩

end CoreLean.WilsonLoop
