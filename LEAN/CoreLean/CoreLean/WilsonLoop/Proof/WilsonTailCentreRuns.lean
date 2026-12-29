module

public import CoreLean.WilsonLoop.Core.WilsonTailCentreExists
public import CoreLean.WilsonLoop.Proof.WilsonTailCentreNumbers

/-!
# The centres of the Wilson tail along the runs

For small couplings, at the new background of the terms on which an operation of a run acts, there
are centres of the body with the conditions of `lem:component-hypotheses`(ii) (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) at `ε = ĝ_n^{1/2}`
(`Label.AreSmallOld.IsWilsonTailCentreAt`).  They have the chain of `lem:wilson-part`.

## Main definitions

* `Label.RChoice.IsWilsonTailCentreTerm`: there are such centres at the fields of a term.
* `ParameterConstants.TubeSetting.HasWilsonTailCentreTerms`: there are at the terms of a run, with
  one number `K_α` and one set `ν` of numbers of the flows for all terms.
* `MinimiserConstants.BoxConstants.HasWilsonTailCentreRuns`: there are the runs with the hypotheses
  of `lem:wilson-tail`, and these centres at their terms.

## Main statements

* `Label.RChoice.IsWilsonTailCentreTerm.exists_isWilsonTailCentreAt`: there is a centre at every
  tested field and every treated component, by `lem:wilson-part`.
* `PreCouplingConstants.exists_eventually_hasWilsonTailCentreTerms`: for small `a_⋆` and then small
  `γ`, at given numbers.
* `ZeroCouplingSetting.exists_eventually_hasWilsonTailCentreRuns_of_le`: at the settings of the
  construction, where `lem:local-reference`(i) is
  `MinimiserConstants.eventually_exists_isLocalReferenceConstants`, with given bounds of the
  constants of the chain, so that other results on the same runs can be used with them;
  `ZeroCouplingSetting.exists_eventually_hasWilsonTailCentreRuns` without these bounds.

## Implementation notes

**The constants of the reference field tend to zero with `γ`.**  `t = C_Rα` and `t_Λ = B_ΛMα` with
`α = K_α ε̄_n`, `K_α = 2L²B₃K_b`: along a run the plaquettes of the new background `U_n` in the
layer `j` of the new label are at most `K_b ε̄_j` (`prop:history-regular`(ii),
`eq:layer-plaquettes-all`), so that `U_n ∈ 𝔘(α)` (`lem:two-minimisers`(i)).  The increments of the
blocks are a part of this bound: they are absorbed by the third condition of `eq:join-room`
(`TubeSetting.IsHistoryPlaquetteNumbers.join_room_three`).  The number `K_b = 3B₃ + 5C₃₄ + 5` does
not depend on `γ`, and `ε̄_n` is `ĝ_n` times a power of `log ĝ_n⁻²`.

**The numbers `ν`** of `lem:collar-flow` and `lem:chain-link` are asked to have the radius at most
`C_dc`, with the number `c` of the chain, which is chosen before `γ`.  So one choice serves for all
terms of all runs.

## References

* Core, `lem:component-hypotheses`(ii), `lem:wilson-configurations`, `prop:first-configuration`,
  `prop:second-configuration`, `prop:history-regular`(ii), `eq:layer-plaquettes-all`,
  `eq:join-room`, `sec:constants`.
-/

@[expose] public section

open Filter Finset

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### At the fields of a term -/

/-- **There are centres of the Wilson tail at the new background, at the fields of a term** (Core,
`lem:component-hypotheses`(ii)), for the data `V` of the label, the block field `Vt`, centres `z` of
the boxes, a transformation `v` into the gauge of the boxes and reference data `W₀`, as in
`RChoice.IsWilsonPartTerm`; the numbers `ε`, `ε_⋆` of the centres, `ε'` of the background of the
chain, `ν` of the flows, `ϑ₁`, `aᵥ`, `C_R`, `B_Λ`, and `α`.

At every field `V_n` after the operation at which its tests pass, every treated component `X`, every
continuation `U` of the new background `U_n` and every centre `𝒵` of the body there, for the fields
`f` of the component at `U`, there is a centre `𝒵'` with the same chain which satisfies the
conditions `Label.AreSmallOld.IsWilsonTailCentreAt` at `U`, with the constants `t = C_Rα`,
`t_Λ = B_Λ((1 + β_d)/2) M α` and the centre `(M(U), U)` of the reference field.  There is such a
`𝒵` by `RChoice.IsWilsonPartTerm`. -/
def Label.RChoice.IsWilsonTailCentreTerm {r : ℝ} {L : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    (c : DensityConstants C G) {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld (c.op n).toOperationParams)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (c₉ B₈ : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Vt : GField G (C.cellNum n))
    (V : Data G C.toScales) (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers)
    (ν : FlowNumbers) (ϑ₁ aᵥ ε εs ε' α CR : ℝ) (BΛ : ℝ → ℝ) (v : Site C.size → G.carrier)
    (W₀ : Data G C.toScales) : Prop :=
  ∀ {Vn : GField G (C.cellNum n)},
  ρ.IsTestedOperationField c 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V Vn →
  ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {U : GField G C.size}
    {𝒵 : ℓ.BodyCentre (c.op n).toOperationParams G 𝔫.cubeTest.hG},
  IsNewBackgroundBodyCentre hρ hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Kd εs ε'
    ((ℓ.chainOldData (c.op n).toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
    (ρ.boxesBackground 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (c.op n) Vt) Vn U X 𝒵 →
  ∀ {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n (c.op n).toOperationParams G},
  f X = (hρ X hX).newBackgroundFields hL 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X) (V.gauge v) U →
  ∃ 𝒵' : ℓ.BodyCentre (c.op n).toOperationParams G 𝔫.cubeTest.hG, 𝒵'.chain = 𝒵.chain ∧
    hρ.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵' f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs (CR * α)
      (BΛ ((1 + ν.βd) / 2) * (C.M * α)) ⟨Data.averages 𝔫.cubeTest.hr U, U, Kd.Cd * εs, Kd.B₆⟩
      ⟨Data.averages 𝔫.cubeTest.hr U, U, Kd.Cd * εs, Kd.B₆⟩ U

/-- **The conditions of `lem:component-hypotheses`(ii) on the centre can be met at a term** (Core):
where `lem:wilson-part` holds at the new background (`RChoice.IsWilsonPartTerm`), which gives a
centre of the body, there is a centre of the Wilson tail at every tested field `V_n`, every treated
component and every continuation `U` of the new background. -/
theorem Label.RChoice.IsWilsonTailCentreTerm.exists_isWilsonTailCentreAt {r : ℝ} {L : ℕ}
    {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {c : DensityConstants C G} {ρ : ℓ.RChoice}
    {hρ : ρ.TreatsSmallOld (c.op n).toOperationParams} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {c₉ B₈ : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
    {V W₀ : Data G C.toScales} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
    {ν : FlowNumbers} {ϑ₁ aᵥ ε εs ε' α CR : ℝ} {BΛ : ℝ → ℝ} {v : Site C.size → G.carrier}
    (h : IsWilsonTailCentreTerm c hρ hL 𝔫 R c₉ B₈ z Vt V K Kd ν ϑ₁ aᵥ ε εs ε' α CR BΛ v W₀)
    {φ : ℕ → Site C.size → ℝ} {Kc : CriticalExpansionNumbers} {ε₁ α₁ : ℝ}
    (hpart : IsWilsonPartTerm hρ hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Vt V φ Kd Kc ε₁ α₁ εs ε' v W₀)
    {Vn : GField G (C.cellNum n)}
    (hVn : ρ.IsTestedOperationField c 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V Vn)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U =
      ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
        (ℓ.chainOldData (c.op n).toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn)
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n (c.op n).toOperationParams G}
    (hf : f X =
      (hρ X hX).newBackgroundFields hL 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X) (V.gauge v) U) :
    ∃ 𝒵 : ℓ.BodyCentre (c.op n).toOperationParams G 𝔫.cubeTest.hG,
      hρ.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs (CR * α)
        (BΛ ((1 + ν.βd) / 2) * (C.M * α)) ⟨Data.averages 𝔫.cubeTest.hr U, U, Kd.Cd * εs, Kd.B₆⟩
        ⟨Data.averages 𝔫.cubeTest.hr U, U, Kd.Cd * εs, Kd.B₆⟩ U :=
  let ⟨_, H𝒵, _⟩ := hpart hVn.toIsOperationField hX hU
  let ⟨𝒵', _, h𝒵'⟩ := h hVn hX H𝒵 hf
  ⟨𝒵', h𝒵'⟩

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

/-! ### Along a run -/

/-- **There are centres of the Wilson tail at the terms of a run** (Core,
`lem:component-hypotheses`(ii)), for the numbers of the chain as in `HasBodyCentreTerms`, `c₉`, `B₈`
of `prop:free-data`, `ν` of the flows, `ϑ₁`, `aᵥ`, `C_R`, `B_Λ` and `K_α`: at every history `x` of
the tube and every order `n < k`, for every term `t` of `F_{n+1} T ϱ^h_n`, every choice `ρ` of small
and old components, all isometries `R` of the boxes and every field at which the integrand of
`τ_{t,𝒳}` does not vanish, there are centres `z` of the boxes, a transformation `v` into the gauge
of the boxes, reference data `W₀` and radii `ε_⋆ ≥ ε₀`, `ε'` with `C'_dε_⋆, C'_dε' ≤ a^v_1`, with
which

* `prop:chain-regular` holds, with `ε₁ = α₀ = C₀a_⋆`;
* the Wilson part of every treated component has its value at the new background
  (`Label.RChoice.IsWilsonPartTerm`), so that there are centres of the body there;
* for every such centre there is one with the same chain which satisfies the conditions of
  `lem:component-hypotheses`(ii) with `ε = ĝ_{n+1}^{1/2}` and `α = K_α ε̄_{n+1}`
  (`Label.RChoice.IsWilsonTailCentreTerm`). -/
def HasWilsonTailCentreTerms (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers) (B₃ Cϑ Cp Cα C₀ : ℝ)
    (α₁ : ℕ → ℝ) (c₉ B₈ : ℝ) (ν : FlowNumbers) (ϑ₁ aᵥ CR : ℝ) (BΛ : ℝ → ℝ) (ε₀ Kα : ℝ) : Prop :=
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
      ∃ εs ε' : ℝ, ε₀ ≤ εs ∧ Kd.Cd' * εs ≤ 𝔇.c.minimiser.a₁v ∧
        Kd.Cd' * ε' ≤ 𝔇.c.minimiser.a₁v ∧
        (∀ φ : ℕ → Site S.cubeSystem.size → ℝ, Label.RChoice.IsWilsonPartTerm hρ 𝔇.hL
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s z (t.toBlock y) (t.data y) φ
          Kd Kc (C₀ * (𝔇.op (n + 1)).aStar) (α₁ (n + 1)) εs ε' v W₀) ∧
        Label.RChoice.IsWilsonTailCentreTerm 𝔇.c hρ 𝔇.hL
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R c₉ B₈ z (t.toBlock y) (t.data y)
          𝔇.c.minimiser Kd ν ϑ₁ aᵥ √(S.ref (n + 1)) εs ε'
          (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref (n + 1)) CR BΛ v W₀

end ParameterConstants.TubeSetting

namespace PreCouplingConstants

open ParameterConstants.TubeSetting

/-- **There are centres of the Wilson tail at the terms of the runs, for small couplings** (Core,
`lem:component-hypotheses`(ii), `lem:wilson-configurations`, `prop:history-regular`(ii),
`sec:constants`): there is `c₁ > 0`, depending on `G`, `r_G` and `L`, with the following property.
Let `K` be numbers of `thm:minimiser`, `M_c = L^{eMc}`, `b` numbers of the box and `Kd` numbers of
`thm:background-field`, and let `lem:two-minimisers`(ii) hold with some numbers.  Then there is
`a₁ > 0`, such that for `0 < a_⋆ ≤ a₁`, for all constants `C` chosen before `γ`, all numbers of the
chain with `c₀ ≤ c₁`, `ϑ₁ > 0`, and all numbers `ν` of the flows with the numbers `a^v_0`, `a^v_1`
of `K`, the bound `B₆` and a radius of at most `C_dc`, for all small `γ` there are such centres at
the terms of the runs with these numbers, with `K_α = 2L²B₃K_b` for a bound `K_b ≥ 0` of the number
`Hc.Kb` of `prop:history-regular`, if the hypotheses of the first two
configurations on the reference field hold there (`TubeSetting.HasBodyCentreTerms`) and those of
`prop:history-regular`(ii) (`TubeSetting.HasPlaquetteHistories`). -/
theorem exists_eventually_hasWilsonTailCentreTerms {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (hL28 : 28 ≤ L) :
    ∃ c₁ > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} (b : K.BoxConstants hr hG eMc)
      (Kd : BackgroundFieldNumbers) {Kd' : BackgroundFieldNumbers}
      {Q : LocalisedBackgroundConstants}, K.IsMinimalOrbit hr hG → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      ∃ a₁ > (0 : ℝ), ∀ (C : PreCouplingConstants L) (O : OldTestsConstants)
        (Hc : HistoryPlaquetteConstants) (Kc : CriticalExpansionNumbers)
        (A c a aᵥ CR : ℝ) {c₀ C₀ C₁ ϑ₁ Kb aStar : ℝ} {BΛ : ℝ → ℝ} {ν : FlowNumbers},
      0 < aStar → aStar ≤ a₁ → c₀ ≤ c₁ → 0 < C₀ → C₀ ≤ C₁ → 0 < ϑ₁ → 0 ≤ Kb →
      Hc.Kb K.B₃ ≤ Kb → (∀ β, 0 ≤ BΛ β) →
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → ν.radius ≤ Kd.Cd * c → ν.bound = Kd.B₆ → -1 < ν.βd →
      ν.βd < 1 →
      C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
        {M₀ B₃ Cϑ Cp Cα : ℝ}, S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc O →
        𝔇.c.HasOperationNumbers M₀ aStar →
        S.IsOperationNumbers 𝔇 → (∀ x, S.tube.IsHistory S.K S.k x → ∀ j < S.k,
          𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
        S.HasPlaquetteHistories 𝔇 Hc → 𝔇.s = b.smallness S.cubeSystem.M →
        S.HasChainNumbers 𝔇 Kd Kc c₀ A c a C₁ →
        S.HasBodyCentreTerms 𝔇 Kd Kc B₃ Cϑ Cp Cα C₀ (fun n ↦ C₁ * (𝔇.op n).aStar) CR BΛ aᵥ c →
          S.HasWilsonTailCentreTerms 𝔇 Kd Kc B₃ Cϑ Cp Cα C₀ (fun n ↦ C₁ * (𝔇.op n).aStar) b.c₉
            b.B₈ ν ϑ₁ aᵥ CR BΛ c (K.B₃ * (2 * ((L : ℝ) ^ 2 * Kb))) := by
  obtain ⟨c₁, hc₁, Havg⟩ :=
    Label.RChoice.IsChainRegularTerm.exists_averages_eq_field (G := G) hr L
  refine ⟨c₁, hc₁, fun {K eMc} b Kd {Kd' Q} hK hMc hQ ↦ ?_⟩
  by_cases hS : HasSupportMovedMinimiser K hr hG Kd
  swap
  · -- the numbers of the chain contain `lem:support-moved-minimiser`
    refine ⟨1, one_pos, ?_⟩
    intro C O Hc Kc A c a aᵥ CR c₀ C₀ C₁ ϑ₁ Kb aStar BΛ ν
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine .of_forall fun γ hγ S 𝔇 _ _ _ _ _ _ hnum _ _ _ _ _ hN _ ↦ (hS ?_).elim
    obtain ⟨PN, hPN⟩ := hN.exists_isChainCentreNumbers
    exact MinimiserConstants.of_sigma_eq (p := fun _ hr K ↦ HasSupportMovedMinimiser K hr hG Kd)
      hnum.minimiser_eq.symm hPN.hasSupportMovedMinimiser hr
  obtain ⟨a₁, δ, ha₁, hδ, H⟩ := hS.exists_isWilsonTailCentreConstants hL28 hK hMc
    b.isFreeDataConstants b.isBoxGeneralConstants hQ
  refine ⟨a₁, ha₁, ?_⟩
  intro C O Hc Kc A c a aᵥ CR c₀ C₀ C₁ ϑ₁ Kb aStar BΛ ν ha haa hc₀ hC₀ hC₁ hϑ₁ hKb
    hHKb hBΛ hν₀ hν₁ hνr hνb hβ hβ₁
  obtain ⟨c₁₀', cX, hc₁₀, -, hcX, H⟩ := H aStar ha haa
  have hL1 : 1 < L := by omega
  set Kα := K.B₃ * (2 * ((L : ℝ) ^ 2 * Kb)) with hKα
  have hKα₀ : 0 ≤ Kα := mul_nonneg K.B₃_nonneg (by positivity)
  filter_upwards [C.eventually_isCentreSmall (G := G) hL1 hc₁₀ hcX hδ hr.pos K.a₁v_pos ha hC₀ hϑ₁
    hKα₀ CR Kb] with γ hsmallC hγ S 𝔇 M₀ B₃ Cϑ Cp Cα hR hnum hopn hop hstep hP hs hN hterms
      β x hx n hn t ht ρ hρ R T y hy
  obtain ⟨z, v, W₀, h, ε, ε', hε₀, hε, hε', hpart, hlink, hcentre⟩ := hterms β x hx hn t ht hρ hy
  refine ⟨z, v, W₀, h, ε, ε', hε₀, hε, hε', hpart, ?_⟩
  intro Vn hVn₀ X hX U 𝒵 H𝒵₀ f hf
  -- the smallness of the box measures is `s = c₉M^{-10}`
  have hVn : ρ.IsTestedOperationField 𝔇.c (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s
      (t.data y) Vn := hs ▸ hVn₀
  have H𝒵 : Label.RChoice.IsNewBackgroundBodyCentre hρ 𝔇.hL
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s z Kd ε ε'
      ((t.label.chainOldData (𝔇.op (n + 1)).toOperationParams ρ.treated
        (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hr (t.data y)).gauge v) W₀
      ((t.data y).gauge v) (ρ.boxesBackground (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R
        𝔇.s (𝔇.op (n + 1)) (t.toBlock y)) Vn U X 𝒵 := hs ▸ H𝒵₀
  -- the numbers of the run
  obtain ⟨PN, hPN⟩ := hN.exists_isChainCentreNumbers
  have hstep' := fun j (hj : j ≤ n) ↦ hstep x hx j (hj.trans_lt hn)
  have haS : (𝔇.op (n + 1)).aStar = aStar := (hopn _).2
  have hB₃ : 𝔇.c.minimiser.B₃ = K.B₃ := hnum.B₃_eq
  have hK' : 𝔇.c.minimiser.IsMinimalOrbit 𝔇.c.hr 𝔇.c.hG :=
    hnum.transport (p := fun _ hr K _ _ ↦ K.IsMinimalOrbit hr hG) hK
  have hle := mul_le_mul_of_nonneg_right hC₁ (𝔇.op (n + 1)).aStar_pos.le
  have hnumS := hN.isStageNumbers x hx (n + 1) hn
  have hsmall := (hN.isChainDataNumbers (n + 1) hn hle hle le_rfl).isSmall
  have Hc' := h.chainHyp hsmall hVn.toIsOperationField
  have ha₁v : 𝔇.c.minimiser.a₁v = K.a₁v := hnum.a₁v_eq
  have hε₁ : C₀ * (𝔇.op (n + 1)).aStar ≤ K.a₁v :=
    Hc'.ε₁_le_a₁v.trans_eq (Hc'.isOfMinimiser.a₁v_eq.trans ha₁v)
  have ha₁' : (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.a₁v = K.a₁v :=
    Hc'.isOfMinimiser.a₁v_eq.trans ha₁v
  have hUv : SupportField.restrict (t.label.chainNewSupport ρ.treated) U =
      ρ.chainNewMember (𝔇.c.stageNumbers (S.parameterSystem x).coupling).toBoundaryParams 𝔇.hL hρ
        ((t.label.chainOldData (𝔇.op (n + 1)).toOperationParams ρ.treated (𝔇.c.stageNumbers
          (S.parameterSystem x).coupling).cubeTest.hr (t.data y)).gauge v) Vn := by
    rw [← H𝒵.chain.base_eq]
    exact H𝒵.chain.restrict_base
  have hU := hUv.trans h.chainNewMember_gauge
  -- the numbers at `ĝ_n^{1/2}`, and the regularity of the new background from its plaquettes
  set e := (C.toParameterConstants γ hγ).admissibleConstants.cascadeBackgroundThreshold L S.ref
    (n + 1) with he
  have he₀ : 0 < e := AdmissibleConstants.cascadeBackgroundThreshold_pos (by omega)
    (S.ref_pos _) (S.ref_lt_one _)
  have hsm := hsmallC hγ S 𝔇 hR (fun m ↦ (hopn m).2) x hx (n + 1) hn
  have he₁ : 2 * ((L : ℝ) ^ 2 * (Kb * e)) ≤ C₀ * (𝔇.op (n + 1)).aStar := haS.symm ▸ hsm.plaq_le
  have hα : 𝔇.c.minimiser.B₃ * (2 * ((L : ℝ) ^ 2 * (Kb * e))) = Kα * e := by
    rw [hB₃, hKα]
    ring
  have hKe : 0 ≤ Kα * e := mul_nonneg hKα₀ he₀.le
  have hreg := hα ▸ restrict_mem_regularFields_of_isTestedOperationField hR hop hP hx hn hstep' ht
    hρ hy hVn hU Hc' hUv hK' hKb (hB₃.symm ▸ hHKb) (he₁.trans (hε₁.trans_eq ha₁v.symm))
  have hplaq' := Hc'.plaqSmallOn_averages hK' hKe (by rw [ha₁']; exact hsm.averages_le_a₁v) hreg hX
  -- the fields of the term
  have havg := Havg rfl hnum.r_eq h hK' ((hPN.B₃_mul_a₁v_le).trans hc₀) hsmall
    hVn.toIsOperationField hU hX
  have hsys : StageNumbers.HasSystemNumbers (S := S.parameterSystem x)
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (n + 1) :=
    (hR.isSystemConstants x).hasSystemNumbers hn
  have hεt : (𝔇.c.stageNumbers (S.parameterSystem x).coupling).ε
      ((𝔇.op (n + 1)).oldOrder (n + 1)) ≠ ⊤ := by
    rw [hsys.ε_eq _ ((𝔇.op (n + 1)).oldOrder_le _)]
    exact ENNReal.ofReal_ne_top
  have hδr := (hsm.δ'_le (hρ X hX).oldOrder_lt).trans_eq hnum.r_eq.symm
  have hF := h.isRealFields_newBackgroundFields hX hnumS hεt hδr (fun b hb ↦ (havg b hb).2)
    (hplaq'.mono hsm.averages_le)
  rw [hs] at hF
  -- the two configurations
  have hchain : 𝒵.chainAt (f X) = 𝒵.chain :=
    H𝒵₀.chainAt_newBackgroundFields rfl (f := f X) (by rw [hf]; rfl)
  obtain ⟨-, hcentre⟩ := hcentre hVn.toIsOperationField hX H𝒵.box_eq
    H𝒵.chain.toIsNewBackgroundCentre
  obtain ⟨h₁₂, h₃⟩ := hcentre (f X) (ν := ν)
    (hν₀.trans (hnum.a₀v_eq.symm.trans Hc'.isOfMinimiser.a₀v_eq.symm)) (hν₁.trans ha₁'.symm)
    (hνr.trans (mul_le_mul_of_nonneg_left hε₀ Kd.Cd_nonneg)) hνb hβ hβ₁
  obtain ⟨h₁, h₂⟩ := h₁₂ hKe
    (hα ▸ mul_le_mul_of_nonneg_left he₁ 𝔇.c.minimiser.B₃_nonneg)
    (by rw [H𝒵.chain.base_eq]; exact hreg)
  rw [hchain, H𝒵.chain.base_eq, H𝒵.box_eq, hs] at h₁ h₂
  rw [hchain, H𝒵.chain.base_eq] at h₃
  have H' : 𝔇.c.minimiser.IsWilsonTailCentreConstants 𝔇.c.hr hG Kd 𝔇.c.eMc b.c₉ b.B₈ δ aStar
      c₁₀' cX := @RunData.HasPreCouplingNumbers.transport _ _ _ _ _ _ _ _ _ _ hnum
    (fun _ hr K eMc _ ↦ K.IsWilsonTailCentreConstants hr hG Kd eMc b.c₉ b.B₈ δ aStar c₁₀' cX) hr @H
  exact H' hnumS.minimiserSetting hnumS.usesMeanTransports hX haS hsm.pos hsm.pow_mul_le
    hsm.pow_mul_R_le (hsm.labelDataSize_le (hρ X hX).oldOrder_lt) H𝒵₀
    (hs ▸ h.isInGaugeOfBoxes.isBoxAt X hX) havg hf (by rw [hf]; exact hF)
    (hPN.c_pos.le.trans hε₀) hε (hlink hVn.toIsOperationField hX H𝒵) h₁ h₂ h₃ hsm.reference_le
    (mul_nonneg (hBΛ _) (mul_nonneg (Nat.cast_nonneg _) hKe))

end PreCouplingConstants

/-- **The runs with the centres of the Wilson tail** (Core, `sec:constants`,
`lem:component-hypotheses`(ii); [WL] `app:constants`), for the exponents `e` and `eM₂` of the block
sizes `M` and `M₂`, numbers `Q` of a step, numbers of the box and of the chain, the constants `C_R`,
`B_Λ` and `aᵥ` of the reference field, and `K_α`: there is `a_∘ > 0`, and then constants `C` chosen
before `γ` (`PreCouplingConstants.ExistsChoice`), such that for `0 < a_⋆ ≤ a_∘`

* there are run data of the construction with the hypotheses of `lem:wilson-tail` at their terms
  (`MinimiserConstants.BoxConstants.HasWilsonTailRuns`), for all small `γ`;
* for every `M₀`, every `ϑ₁ > 0` and all numbers `ν` of the flows with the numbers `a^v_0`, `a^v_1`
  of `K`, the bound `B₆`, a radius of at most `C_dc` and `|β_d| < 1`, for all small `γ` there are
  centres of the Wilson tail at the terms of all run data with these numbers, and so of the former
  (`TubeSetting.HasWilsonTailCentreTerms`), on the tori which admit the step `k`. -/
def MinimiserConstants.BoxConstants.HasWilsonTailCentreRuns {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (b : K.BoxConstants hr hG eMc) (e eM₂ : ℕ) (Q : StepConstants) (Kd : BackgroundFieldNumbers)
    (Kc : CriticalExpansionNumbers) (c₀ A c a C₂₄ C₀ C₁ CR : ℝ) (BΛ : ℝ → ℝ) (aᵥ Kα : ℝ) : Prop :=
  ∃ aCirc > 0, PreCouplingConstants.ExistsChoice (L := L) G e eM₂ eMc Q fun C ↦
    ∀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
      b.HasWilsonTailRuns C Q.O Kd Kc c₀ A c a C₂₄ C₀ C₁ aStar ∧
      ∀ (M₀ : ℝ) {ϑ₁ : ℝ} {ν : FlowNumbers}, 0 < ϑ₁ → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      ν.radius ≤ Kd.Cd * c → ν.bound = Kd.B₆ → -1 < ν.βd → ν.βd < 1 →
      C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
        {B₃ Cϑ Cp Cα : ℝ}, S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc Q.O →
        𝔇.c.HasOperationNumbers M₀ aStar → S.IsOperationNumbers 𝔇 →
        (∀ x, S.tube.IsHistory S.K S.k x → ∀ j < S.k,
          𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
        𝔇.s = b.smallness S.cubeSystem.M → S.HasChainNumbers 𝔇 Kd Kc c₀ A c a C₁ →
        S.HasThirdLinkBounds 𝔇 Kd B₃ Cϑ Cp Cα C₀ (fun n ↦ C₁ * (𝔇.op n).aStar) →
        S.HasChainRegularTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ →
          S.HasWilsonTailCentreTerms 𝔇 Kd Kc B₃ Cϑ Cp Cα C₀ (fun n ↦ C₁ * (𝔇.op n).aStar) b.c₉
            b.B₈ ν ϑ₁ aᵥ CR BΛ c Kα

/-- **`Hc` are numbers of `prop:history-regular`(ii) for the runs with `a_⋆ ≤ a_∘`** (Core,
`sec:constants`): for the numbers `K` of `thm:minimiser`, the block size `M_c = L^{eMc}` and the
numbers `Q` of a step, at all constants `C` chosen before `γ` which fit `Q`, for small `γ` the run
data with `a_⋆ ≤ a_∘` satisfy the hypotheses of that proposition with `Hc`
(`MinimiserConstants.HasPlaquetteHistoryNumbers` gives such numbers). -/
def MinimiserConstants.HasPlaquetteHistoriesBelow {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (eMc : ℕ) (Q : StepConstants) (Hc : HistoryPlaquetteConstants) (aCirc : ℝ) : Prop :=
  ∀ C : PreCouplingConstants L, C.FitsStepConstants eMc Q →
    ∀ M₀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
      C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G,
        S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc Q.O →
          𝔇.c.HasOperationNumbers M₀ aStar → S.HasPlaquetteHistories 𝔇 Hc

/-- **All the choices of the constants for the centres of the Wilson tail can be made together**
(Core, `sec:constants`, `lem:component-hypotheses`(ii); [WL] `app:constants`): the choices of
`ZeroCouplingSetting.exists_eventually_hasBodyCentreRuns_of_le`, with the numbers of
`prop:history-regular`(ii) and of `lem:two-minimisers`.  For a simple group there is a function
`B_Λ(r_G, β)` such that for every function `aᵥ > 0` of the log radius, at the settings `P` of the
construction there are numbers `Hc` of `prop:history-regular`(ii), chosen before `a_⋆` and `γ`, for
which there are the runs with the centres of the Wilson tail
(`MinimiserConstants.BoxConstants.HasWilsonTailCentreRuns`) with `K_α = 2L²B₃ max {K_b, 0}`

* for some `C_R ≥ 0`, by `lem:local-reference`(i)
  (`MinimiserConstants.eventually_exists_isLocalReferenceConstants`);
* for the number `C_R` of any numbers with which `lem:local-reference`(i) holds.

The bounds `cMax`, `A_min`, `f₀` and `δ₀` are as in that theorem.  With them other results on the
same runs can be used, such as the centres of the chain on all its domains
(`ZeroCouplingSetting.exists_eventually_hasChainCentreRuns`). -/
theorem ZeroCouplingSetting.exists_eventually_hasWilsonTailCentreRuns_of_le (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ) :
    ∃ BΛ : ℝ → ℝ → ℝ, (∀ r, G.IsLogRadius r → ∀ β, 0 ≤ BΛ r β) ∧
    ∀ {aᵥ : ℝ → ℝ}, (∀ r, G.IsLogRadius r → 0 < aᵥ r) →
    ∀ {cMax : ℝ → ℝ}, (∀ r, G.IsLogRadius r → 0 < cMax r) → ∀ (Amin : ℝ → ℝ)
      (f₀ : (Σ r, MinimiserConstants G r L) → ℕ) {δ₀ : (Σ r, MinimiserConstants G r L) → ℝ},
    (∀ σ, 0 < δ₀ σ) → ∀ᶠ P in wlRegime G L, ∃ (eMc eM₂ : ℕ) (Q : StepConstants)
      (b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc)
      (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers) (c₀ A c a C₂₄ C₀ C₁ : ℝ)
      (Hc : HistoryPlaquetteConstants),
      ((1 + Kd.B₆) * Amin P.r ≤ A ∧ c₀ ≤ cMax P.r ∧ f₀ ⟨P.r, P.K⟩ ≤ eMc ∧
        Q.O.δ₂ ≤ δ₀ ⟨P.r, P.K⟩ ∧ ∃ aCirc > 0, P.K.HasPlaquetteHistoriesBelow eMc Q Hc aCirc) ∧
      P.K.IsStepConstants P.isLogRadius G.lieInput_of_compactSpace eMc Q ∧ 0 < c ∧
      15 * N ≤ Kd.Cd' ∧
      (∃ (CQ : ℝ) (KΛ : ℝ → ℝ),
        P.K.HasLayerConstants P.isLogRadius G.lieInput_of_compactSpace Kd c eMc CQ KΛ) ∧
      1 ≤ C₂₄ ∧ 2 * P.K.B₃ ≤ C₀ ∧ C₀ ≤ C₁ ∧
      (∃ CR : ℝ, 0 ≤ CR ∧ b.HasWilsonTailCentreRuns P.e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CR (BΛ P.r)
        (aᵥ P.r) (P.K.B₃ * (2 * ((L : ℝ) ^ 2 * max (Hc.Kb P.K.B₃) 0)))) ∧
      ∀ {cR CR : ℝ}, P.K.IsLocalReferenceConstants G.lieInput_of_compactSpace eMc cR CR →
        b.HasWilsonTailCentreRuns P.e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CR (BΛ P.r) (aᵥ P.r)
          (P.K.B₃ * (2 * ((L : ℝ) ^ 2 * max (Hc.Kb P.K.B₃) 0))) := by
  obtain ⟨BΛ, hBΛ, Hrun⟩ := exists_eventually_hasBodyCentreRuns_of_le G hsimple L
  refine ⟨BΛ, hBΛ, fun {aᵥ} haᵥ {cMax₀} hcMax₀ Amin f₀ {δ₀} hδ₀ ↦ ?_⟩
  by_cases hL : 28 ≤ L
  swap
  · exact .of_forall fun P ↦ absurd P.twentyEight_le_L hL
  choose! cMax hcMax Hterms using fun r (hr : G.IsLogRadius r) ↦
    PreCouplingConstants.exists_eventually_hasWilsonTailCentreTerms (G := G) hr
      G.lieInput_of_compactSpace hL
  -- the numbers of `prop:history-regular`(ii) and of `lem:two-minimisers`
  obtain ⟨f, δ, hδ, hHc⟩ := exists_eventually_hasPlaquetteHistoryNumbers G hL
  obtain ⟨f', hf'⟩ := exists_eventually_of_orbitRegime (G := G) (L := L)
    (Q := fun r hr K eMc ↦ ∃ (Kd : BackgroundFieldNumbers) (Q : LocalisedBackgroundConstants),
      K.TwoMinimisersComparison hr G.lieInput_of_compactSpace eMc Kd Q) fun r hr ↦
    (MinimiserConstants.eventually_exists_twoMinimisersComparison hr
      G.lieInput_of_compactSpace).mono fun _ ⟨Kd, _, h⟩ ↦
        h.mono fun _ ⟨Q, _, _, _, hQ⟩ ↦ ⟨Kd, Q, hQ⟩
  filter_upwards [Hrun haᵥ (cMax := fun r ↦ min (cMax r) (cMax₀ r))
      (fun r hr ↦ lt_min (hcMax r hr) (hcMax₀ r hr)) Amin
      (fun σ ↦ max (max (f σ) (f' σ)) (f₀ σ)) (δ₀ := fun σ ↦ min (δ σ) (δ₀ σ))
      (fun σ ↦ lt_min (hδ σ) (hδ₀ σ)), hHc, hf'] with P
    ⟨eMc, eM₂, Q, b, Kd, Kc, c₀, A, c, a, C₂₄, C₀, C₁, hAmin, hc₀, hf, hQδ, hQ, hc, hCd, hlay, hC₂₄,
      hC₀, hC₁, ⟨CR₀, hCR₀, H₀⟩, H⟩ hHc hf'
  obtain ⟨a₂, ha₂, hHc⟩ := hHc eMc ((le_max_left _ _).trans ((le_max_left _ _).trans hf))
  obtain ⟨Hc, -, hHc⟩ := hHc Q hQ (hQδ.trans (min_le_left _ _))
  obtain ⟨Kd', Q', hQ'⟩ := hf' eMc ((le_max_right _ _).trans ((le_max_left _ _).trans hf))
  obtain ⟨a₃, ha₃, Hterms⟩ := Hterms P.r P.isLogRadius b Kd hQ.isMinimalOrbit
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))).trans
      hQ.L_mul_R₂_add_one_mul_M₁_le) hQ'
  have key {CR : ℝ} (H : b.HasBodyCentreRuns P.e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CR (BΛ P.r)
      (aᵥ P.r)) : b.HasWilsonTailCentreRuns P.e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CR (BΛ P.r)
        (aᵥ P.r) (P.K.B₃ * (2 * ((L : ℝ) ^ 2 * max (Hc.Kb P.K.B₃) 0))) := by
    obtain ⟨aCirc, ha, H⟩ := H
    refine ⟨min (min aCirc a₂) a₃, by positivity, H.mono fun C _ hfit H aStar haS ha' ↦ ?_⟩
    simp only [le_min_iff] at ha'
    obtain ⟨Hruns, Hcentre⟩ := H aStar haS ha'.1.1
    refine ⟨Hruns, fun M₀ {ϑ₁ ν} hϑ₁ hν₀ hν₁ hνr hνb hβ hβ₁ ↦ ?_⟩
    filter_upwards [Hcentre, hHc C hfit M₀ aStar haS ha'.1.2,
      Hterms C Q.O Hc Kc A c a (aᵥ P.r) CR haS ha'.2 (hc₀.trans (min_le_left _ _))
        ((mul_pos two_pos P.K.B₃_pos).trans_le hC₀) hC₁ hϑ₁ (le_max_right _ _) (le_max_left _ _)
        (hBΛ _ P.isLogRadius) hν₀ hν₁ hνr hνb hβ hβ₁] with γ Hcentre hHc Hterms
    intro hγ S 𝔇 B₃ Cϑ Cp Cα hRd hnum hop hopn hstep hs hN hthird hreg
    exact Hterms hγ S 𝔇 hRd hnum hop hopn hstep (hHc hγ S 𝔇 hRd hnum hop) hs hN
      (Hcentre hγ S 𝔇 hnum hop hN hthird hreg)
  exact ⟨eMc, eM₂, Q, b, Kd, Kc, c₀, A, c, a, C₂₄, C₀, C₁, Hc,
    ⟨hAmin, hc₀.trans (min_le_right _ _), (le_max_right _ _).trans hf,
      hQδ.trans (min_le_right _ _), a₂, ha₂, hHc⟩, hQ, hc, hCd, hlay, hC₂₄, hC₀, hC₁,
    ⟨CR₀, hCR₀, key H₀⟩, fun hR ↦ key (H hR)⟩

/-- **All the choices of the constants for the centres of the Wilson tail can be made together**
(Core, `sec:constants`, `lem:component-hypotheses`(ii); [WL] `app:constants`):
`ZeroCouplingSetting.exists_eventually_hasWilsonTailCentreRuns_of_le` without given bounds of the
constants, for a number `K_α` chosen before `a_⋆` and `γ`. -/
theorem ZeroCouplingSetting.exists_eventually_hasWilsonTailCentreRuns (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ) :
    ∃ BΛ : ℝ → ℝ → ℝ, (∀ r, G.IsLogRadius r → ∀ β, 0 ≤ BΛ r β) ∧
    ∀ {aᵥ : ℝ → ℝ}, (∀ r, G.IsLogRadius r → 0 < aᵥ r) →
    ∀ᶠ P in wlRegime G L, ∃ (eMc eM₂ : ℕ) (Q : StepConstants)
      (b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc)
      (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers) (c₀ A c a C₂₄ C₀ C₁ Kα : ℝ),
      P.K.IsStepConstants P.isLogRadius G.lieInput_of_compactSpace eMc Q ∧ 0 < c ∧
      15 * N ≤ Kd.Cd' ∧
      (∃ (CQ : ℝ) (KΛ : ℝ → ℝ),
        P.K.HasLayerConstants P.isLogRadius G.lieInput_of_compactSpace Kd c eMc CQ KΛ) ∧
      1 ≤ C₂₄ ∧ 2 * P.K.B₃ ≤ C₀ ∧ C₀ ≤ C₁ ∧ 0 ≤ Kα ∧
      (∃ CR : ℝ, 0 ≤ CR ∧ b.HasWilsonTailCentreRuns P.e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CR (BΛ P.r)
        (aᵥ P.r) Kα) ∧
      ∀ {cR CR : ℝ}, P.K.IsLocalReferenceConstants G.lieInput_of_compactSpace eMc cR CR →
        b.HasWilsonTailCentreRuns P.e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CR (BΛ P.r) (aᵥ P.r) Kα :=
  let ⟨BΛ, hBΛ, H⟩ := exists_eventually_hasWilsonTailCentreRuns_of_le G hsimple L
  ⟨BΛ, hBΛ, fun haᵥ ↦ (H haᵥ (cMax := 1) (fun _ _ ↦ one_pos) 0 0 (δ₀ := 1) fun _ ↦ one_pos).mono
    fun P ⟨eMc, eM₂, Q, b, Kd, Kc, c₀, A, c, a, C₂₄, C₀, C₁, _, _, hQ, hc, hCd, hlay, hC₂₄, hC₀,
        hC₁, h⟩ ↦
      ⟨eMc, eM₂, Q, b, Kd, Kc, c₀, A, c, a, C₂₄, C₀, C₁, _, hQ, hc, hCd, hlay, hC₂₄, hC₀, hC₁,
        mul_nonneg P.K.B₃_nonneg (by positivity), h⟩⟩

end CoreLean.WilsonLoop
