module

public import CoreLean.WilsonLoop.Proof.ChainCentreDomainsRuns
public import CoreLean.WilsonLoop.Proof.WilsonTailCentreRuns

/-!
# The constants for the centres of the chain on all its domains, chosen together

`PreCouplingConstants.exists_eventually_hasChainCentreTerms` gives centres of the chain on all
domains of `def:chain-pair` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) at the terms of runs
with given numbers.  Here the numbers are those of the construction, chosen together in the order of
`sec:constants`, for the same runs as those with the centres of the Wilson tail.

## Main definitions

* `MinimiserConstants.BoxConstants.IsCentreRun`: the hypotheses on run data with which there are
  centres of the chain at their terms.
* `MinimiserConstants.BoxConstants.HasChainCentreRuns`: there are constants chosen before `γ` for
  which there are runs with these hypotheses, and at whose terms there are the centres of the Wilson
  tail and those of the chain on all its domains.

## Main statements

* `MinimiserConstants.BoxConstants.HasWilsonTailRuns.eventually_exists_isCentreRun`: the run data of
  the construction have the hypotheses `IsCentreRun`, on the tori which admit the step.
* `ZeroCouplingSetting.exists_eventually_hasChainCentreRuns`: there are such runs at the settings of
  the construction, with given bounds of the constants of the chain.

## Implementation notes

`a_⋆` is chosen after the number `c` of the chain, which is a lower bound of the radii `ε_⋆` of the
centres, so that `4L²B₃a_⋆ ≤ ε_⋆`, a hypothesis of `lem:third-exists` in the form
`MinimiserConstants.exists_hasThirdHypothesesOn_of_isChainCentreTerm`.

## References

* Core, `lem:third-exists`, `def:chain-pair`, `prop:chain-real`, `lem:component-hypotheses`(ii),
  `sec:constants`; [WL] `app:constants`.
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace MinimiserConstants.BoxConstants

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ}

/-- **The hypotheses on run data with which there are centres of the chain at their terms** (Core,
`sec:constants`, `prop:chain-real`), for the numbers `K` of `thm:minimiser`, `M_c = L^{eMc}`, `b` of
the box, `O` of `lem:old-tests`, `Kd`, `Kc`, `c₀`, `A`, `c`, `a`, `C₀`, `C₁` of the chain, `a_⋆` and
`M₀` of the operation, and the constants `B₃`, `C_ϑ`, `C_p`, `C_α` of `prop:chain-regular`.  The run
data of the construction have them
(`MinimiserConstants.BoxConstants.HasWilsonTailRuns.eventually_exists_isCentreRun`). -/
structure IsCentreRun (b : K.BoxConstants hr hG eMc) {PC : ParameterConstants L}
    (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G) (O : OldTestsConstants)
    (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers)
    (c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα : ℝ) : Prop where
  isRunData : S.IsRunData 𝔇
  hasPreCouplingNumbers : 𝔇.HasPreCouplingNumbers K eMc O
  hasOperationNumbers : 𝔇.c.HasOperationNumbers M₀ aStar
  isOperationNumbers : S.IsOperationNumbers 𝔇
  isStepNumbers : ∀ x, S.tube.IsHistory S.K S.k x → ∀ j < S.k,
    𝔇.IsStepNumbers (S.parameterSystem x).coupling j
  s_eq : 𝔇.s = b.smallness S.cubeSystem.M
  hasChainNumbers : S.HasChainNumbers 𝔇 Kd Kc c₀ A c a C₁
  hasThirdLinkBounds : S.HasThirdLinkBounds 𝔇 Kd B₃ Cϑ Cp Cα C₀ fun n ↦ C₁ * (𝔇.op n).aStar
  hasChainRegularTerms : S.HasChainRegularTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀

/-- **The run data of the construction have the hypotheses for the centres of the chain** ([WL]
`def:construction`; Core, `prop:chain-regular`), on the tori which admit the step `k`, at every
setting `P` with the numbers `K` of `thm:minimiser`. -/
theorem HasWilsonTailRuns.eventually_exists_isCentreRun {P : ZeroCouplingSetting G L}
    {hG : G.LieInput} {b : P.K.BoxConstants P.isLogRadius hG eMc} {C : PreCouplingConstants L}
    {O : OldTestsConstants} {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers}
    {c₀ A c a C₂₄ C₀ C₁ aStar : ℝ} (h : b.HasWilsonTailRuns C O Kd Kc c₀ A c a C₂₄ C₀ C₁ aStar) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (T : TermConstants)
      (R : (C.toParameterConstants γ hγ).TubeSetting → RunNumbers),
      ∃ 𝔇 : (C.toParameterConstants γ hγ).RunFamily G, 𝔇.IsWLRun P ∧ 𝔇.HasTermBounds T ∧
        ∀ S, (𝔇.runData S).HasRunNumbers (R S) ∧ (S.Admits →
          b.IsCentreRun S (𝔇.runData S) O Kd Kc c₀ A c a C₀ C₁ aStar
            (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)) P.K.B₃ (5 * C₂₄ * (S.cubeSystem.M : ℝ) ^ 7)
            (5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6) (b.C₁₄ * (S.cubeSystem.M : ℝ) ^ 7)) := by
  filter_upwards [h] with γ h hγ T R
  obtain ⟨𝔇, hWL, hT, hS⟩ := h hγ T R
  have hWL := hWL P rfl
  refine ⟨𝔇, hWL, hT, fun S ↦ ?_⟩
  obtain ⟨hnum, hrun, hop, hs, hch, hthird, hterms⟩ := hS S
  exact ⟨hrun, fun hAd ↦
    { isRunData := 𝔇.isRunData S
      hasPreCouplingNumbers := hnum
      hasOperationNumbers := hop
      isOperationNumbers := hWL.isOperationNumbers S hAd
      isStepNumbers := hWL.isStepNumbers S
      s_eq := hs
      hasChainNumbers := hch
      hasThirdLinkBounds := hthird
      hasChainRegularTerms := (hterms hAd).1.hasChainRegularTerms }⟩

/-- **The runs with the centres of the chain on all its domains** (Core, `sec:constants`,
`lem:third-exists`, `lem:component-hypotheses`(ii); [WL] `app:constants`), for the exponents `e` and
`eM₂` of the block sizes `M` and `M₂`, numbers `Q` of a step, numbers of the box and of the chain,
the constants `C_R`, `B_Λ`, `B_c` and `aᵥ` of the reference field, and `K_α`: there is `a_∘ > 0`,
and then constants `C` chosen before `γ` (`PreCouplingConstants.ExistsChoice`), such that for
`0 < a_⋆ ≤ a_∘`

* there are run data of the construction with the hypotheses of `lem:wilson-tail` at their terms
  (`MinimiserConstants.BoxConstants.HasWilsonTailRuns`), for all small `γ`;
* `4L²B₃a_⋆ ≤ c`, for the lower bound `c` of the radii of the centres;
* for every `M₀`, every `ϑ₁ > 0` and all numbers `ν` of the flows with the numbers `a^v_0`, `a^v_1`
  of `K`, the bound `B₆`, a radius of at most `C_dc` and `|β_d| < 1`, for all small `γ` there are at
  the terms of all run data with these numbers (`IsCentreRun`), and so of the former, the centres of
  the Wilson tail (`TubeSetting.HasWilsonTailCentreTerms`), with `B_Λ`, and those of the chain on
  all its domains (`TubeSetting.HasChainCentreTerms`), with `B_c`. -/
def HasChainCentreRuns (b : K.BoxConstants hr hG eMc) (e eM₂ : ℕ) (Q : StepConstants)
    (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers)
    (c₀ A c a C₂₄ C₀ C₁ CR : ℝ) (BΛ Bc : ℝ → ℝ) (aᵥ Kα : ℝ) : Prop :=
  ∃ aCirc > 0, PreCouplingConstants.ExistsChoice (L := L) G e eM₂ eMc Q fun C ↦
    ∀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
      b.HasWilsonTailRuns C Q.O Kd Kc c₀ A c a C₂₄ C₀ C₁ aStar ∧
      4 * (L : ℝ) ^ 2 * K.B₃ * aStar ≤ c ∧
      ∀ (M₀ : ℝ) {ϑ₁ : ℝ} {ν : FlowNumbers}, 0 < ϑ₁ → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      ν.radius ≤ Kd.Cd * c → ν.bound = Kd.B₆ → -1 < ν.βd → ν.βd < 1 →
      C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
        {B₃ Cϑ Cp Cα : ℝ}, b.IsCentreRun S 𝔇 Q.O Kd Kc c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα →
          S.HasWilsonTailCentreTerms 𝔇 Kd Kc B₃ Cϑ Cp Cα C₀ (fun n ↦ C₁ * (𝔇.op n).aStar) b.c₉
            b.B₈ ν ϑ₁ aᵥ CR BΛ c Kα ∧
          S.HasChainCentreTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ b.c₉ b.B₈ ν ϑ₁ aᵥ CR Bc c Kα

end MinimiserConstants.BoxConstants

/-- **All the choices of the constants for the centres of the chain on all its domains can be made
together** (Core, `sec:constants`, `lem:third-exists`, `prop:chain-real`; [WL] `app:constants`): the
choices of `ZeroCouplingSetting.exists_eventually_hasWilsonTailCentreRuns_of_le`, where `a_⋆` is
moreover small against the number `c` of the chain, and with the numbers of
`PreCouplingConstants.exists_eventually_hasChainCentreTerms`.  For a simple group there are
functions `B_Λ(r_G, β)`, `B_c(r_G, β)` such that for every function `aᵥ > 0` of the log radius, at
the settings `P` of the construction there is a number `K_α`, chosen before `a_⋆` and `γ`, for which
there are the runs with the centres of the Wilson tail and of the chain
(`MinimiserConstants.BoxConstants.HasChainCentreRuns`)

* for some `C_R ≥ 0`, by `lem:local-reference`(i)
  (`MinimiserConstants.eventually_exists_isLocalReferenceConstants`);
* for the number `C_R` of any numbers with which `lem:local-reference`(i) holds.

The number `c₀` of the chain and the rate of `lem:old-tests` are below any given positive bounds
`cMax` and `δ₀`, the factor `A` of the chain is at least `(1 + B₆)A_min`, and the block size `M_c`
is beyond any given bound `f₀`. -/
theorem ZeroCouplingSetting.exists_eventually_hasChainCentreRuns (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ) :
    ∃ BΛ Bc : ℝ → ℝ → ℝ, (∀ r, G.IsLogRadius r → ∀ β, 0 ≤ BΛ r β ∧ 0 ≤ Bc r β) ∧
    ∀ {aᵥ : ℝ → ℝ}, (∀ r, G.IsLogRadius r → 0 < aᵥ r) →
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
      (∃ CR : ℝ, 0 ≤ CR ∧ b.HasChainCentreRuns P.e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CR (BΛ P.r)
        (Bc P.r) (aᵥ P.r) Kα) ∧
      ∀ {cR CR : ℝ}, P.K.IsLocalReferenceConstants G.lieInput_of_compactSpace eMc cR CR →
        b.HasChainCentreRuns P.e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CR (BΛ P.r) (Bc P.r) (aᵥ P.r)
          Kα := by
  obtain ⟨BΛ, hBΛ, Hrun⟩ := exists_eventually_hasWilsonTailCentreRuns_of_le G hsimple L
  by_cases hL : 28 ≤ L
  swap
  · exact ⟨BΛ, 0, fun r hr β ↦ ⟨hBΛ r hr β, le_rfl⟩, fun _ _ _ _ _ _ _ ↦ .of_forall fun P ↦
      absurd P.twentyEight_le_L hL⟩
  choose! m₀ c₁ A₁ cΛ Bc hc₁ hA₁ hcΛ hBc Hterms using fun r (hr : G.IsLogRadius r) ↦
    PreCouplingConstants.exists_eventually_hasChainCentreTerms (G := G) hr
      G.lieInput_of_compactSpace hL
  -- the numbers of `lem:two-minimisers`
  obtain ⟨f', hf'⟩ := exists_eventually_of_orbitRegime (G := G) (L := L)
    (Q := fun r hr K eMc ↦ ∃ (Kd : BackgroundFieldNumbers) (Q : LocalisedBackgroundConstants),
      K.TwoMinimisersComparison hr G.lieInput_of_compactSpace eMc Kd Q) fun r hr ↦
    (MinimiserConstants.eventually_exists_twoMinimisersComparison hr
      G.lieInput_of_compactSpace).mono fun _ ⟨Kd, _, h⟩ ↦
        h.mono fun _ ⟨Q, _, _, _, hQ⟩ ↦ ⟨Kd, Q, hQ⟩
  refine ⟨BΛ, Bc, fun r hr β ↦ ⟨hBΛ r hr β, hBc r hr β⟩,
    fun {aᵥ} haᵥ {cMax} hcMax Amin f₀ {δ₀} hδ₀ ↦ ?_⟩
  filter_upwards [Hrun haᵥ (cMax := fun r ↦ min (c₁ r) (cMax r))
      (fun r hr ↦ lt_min (hc₁ r hr) (hcMax r hr)) (fun r ↦ max (A₁ r) (Amin r))
      (fun σ ↦ max (f' σ) (f₀ σ)) hδ₀, hf',
    eventually_hasBodyCentreNumbers (G := G) (L := L) m₀ hcΛ haᵥ,
    eventually_exists_isLocalReferenceConstants G L] with P
    ⟨eMc, eM₂, Q, b, Kd, Kc, c₀, A, c, a, C₂₄, C₀, C₁, Hc, ⟨hAmin, hc₀, hf, hδ, a₂, ha₂, hHc⟩, hQ,
      hc, hCd, hlay, hC₂₄, hC₀, hC₁, _, H⟩ hf' Hnum Href
  have hB₆ : 0 ≤ 1 + Kd.B₆ := by linarith [Kd.B₆_nonneg]
  have hA₁₀ := zero_le_one.trans (hA₁ _ P.isLogRadius)
  have hB₃ := P.K.B₃_pos
  have hL₀ : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  obtain ⟨Kd', Q', hQ'⟩ := hf' eMc ((le_max_left _ _).trans hf)
  obtain ⟨a₃, ha₃, Hterms⟩ := Hterms P.r P.isLogRadius b Kd hCd hQ.isMinimalOrbit
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))).trans
      hQ.L_mul_R₂_add_one_mul_M₁_le) hQ'
  have key {cR CR : ℝ} (hR : P.K.IsLocalReferenceConstants G.lieInput_of_compactSpace eMc cR CR) :
      b.HasChainCentreRuns P.e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CR (BΛ P.r) (Bc P.r) (aᵥ P.r)
        (P.K.B₃ * (2 * ((L : ℝ) ^ 2 * max (Hc.Kb P.K.B₃) 0))) := by
    obtain ⟨aCirc, ha, H⟩ := H hR
    obtain ⟨a₄, ha₄, Hnum⟩ := Hnum C₀ hR.pos
    refine ⟨min (min aCirc a₂) (min (min a₃ a₄) (c / (4 * (L : ℝ) ^ 2 * P.K.B₃))),
      by positivity, H.mono fun C hm hfit H aStar haS ha' ↦ ?_⟩
    simp only [le_min_iff] at ha'
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := ha'
    obtain ⟨Hruns, Hcentre⟩ := H aStar haS h₁
    refine ⟨Hruns, (le_div_iff₀' (by positivity)).1 h₅,
      fun M₀ {ϑ₁ ν} hϑ₁ hν₀ hν₁ hνr hνb hβ hβ₁ ↦ ?_⟩
    filter_upwards [Hcentre M₀ hϑ₁ hν₀ hν₁ hνr hνb hβ hβ₁, hHc C hfit M₀ aStar haS h₂,
      Hnum C hm (eMc := eMc) (O := Q.O) haS h₄,
      Hterms C Q.O Hc Kc c a (aᵥ P.r) (cR := cR) (CR := CR) haS h₃ (hc₀.trans (min_le_left _ _))
        hC₀ hC₁ hϑ₁ (le_max_right _ _) (le_max_left _ _) hν₀ hν₁ hνr hνb hβ hβ₁]
      with γ Hcentre hHc Hnum Hterms hγ S 𝔇 B₃ Cϑ Cp Cα h
    refine ⟨Hcentre hγ S 𝔇 h.isRunData h.hasPreCouplingNumbers h.hasOperationNumbers
      h.isOperationNumbers h.isStepNumbers h.s_eq h.hasChainNumbers h.hasThirdLinkBounds
      h.hasChainRegularTerms, ?_⟩
    exact Hterms hγ S 𝔇 h.isRunData h.hasPreCouplingNumbers h.hasOperationNumbers
      h.isOperationNumbers h.isStepNumbers
      (hHc hγ S 𝔇 h.isRunData h.hasPreCouplingNumbers h.hasOperationNumbers) h.s_eq
      (h.hasChainNumbers.mono le_rfl (mul_nonneg hB₆ hA₁₀)
        ((mul_le_mul_of_nonneg_left (le_max_left _ _) hB₆).trans hAmin))
      (Hnum hγ S 𝔇 h.hasPreCouplingNumbers h.hasOperationNumbers)
      (h.hasPreCouplingNumbers.transport
        (p := fun _ _ K eMc _ ↦ K.IsLocalReferenceConstants _ eMc cR CR) (hr := P.isLogRadius) hR)
      h.hasChainRegularTerms h.hasThirdLinkBounds
  obtain ⟨cR, CR, hR⟩ := Href eMc hQ.L_mul_R₂_add_one_mul_M₁_le
  exact ⟨eMc, eM₂, Q, b, Kd, Kc, c₀, A, c, a, C₂₄, C₀, C₁, _,
    ⟨(mul_le_mul_of_nonneg_left (le_max_right _ _) hB₆).trans hAmin, hc₀.trans (min_le_right _ _),
      (le_max_right _ _).trans hf, hδ⟩, hQ, hc, hCd, hlay, hC₂₄, hC₀, hC₁,
    mul_nonneg P.K.B₃_nonneg (by positivity), ⟨CR, hR.nonneg, key hR⟩, key⟩

end CoreLean.WilsonLoop
