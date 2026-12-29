module

public import CoreLean.WilsonLoop.Core.ChainBaseRunsPairs
public import CoreLean.WilsonLoop.Proof.ChainBaseRuns
public import CoreLean.WilsonLoop.Proof.ChainBaseRunsRadii
public import CoreLean.WilsonLoop.Proof.ThirdExistsRunsTerms

/-!
# The third configuration exists at the evaluation pairs along the runs

`lem:third-exists` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) holds at the terms of the runs
over every base for the chain, and for pairs with small bounds (`TubeSetting.HasThirdExistsTerms`).
Along the runs there are bases, at the new background and its first representatives
(`TubeSetting.HasLayerConstants.isChainBase_newBackground`), and the bounds of the evaluation pairs
are small (`PreCouplingConstants.eventually_isWilsonMoveSmall`).  So the lemma holds at the
evaluation pairs with no hypothesis on the base or on the radii other than `ρ_{0,m} ≤ α_{0,m}` and
`ρ_{1,m} ≤ α_{1,m}`.  The hypotheses which are left are those of the first two configurations on the
argument, and `eq:third-exists`.

## Main definitions

* `ParameterConstants.TubeSetting.HasThirdAtNewBackgrounds`: at the new backgrounds of a run, the
  lemma over all bases gives the lemma at the evaluation pairs.
* `ParameterConstants.TubeSetting.HasThirdPairTerms`: the lemma at the evaluation pairs at the terms
  of a run.
* `MinimiserConstants.BoxConstants.HasThirdPairRuns`: the runs where this holds.

## Main statements

* `MinimiserConstants.IsLayerConstants.eventually_hasThirdAtNewBackgrounds`: this holds for all
  small couplings.
* `ParameterConstants.TubeSetting.HasThirdExistsTerms.hasThirdPairTerms`: the lemma at the
  evaluation pairs at the terms of a run.
* `ZeroCouplingSetting.exists_eventually_hasThirdPairRuns`: the choice of the constants.

## References

* Core, `lem:third-exists`, `eq:third-exists`, `def:chain-base`, `def:evaluation-pairs`,
  `lem:layer-base`, `lem:local-reference`, `sec:constants`; [WL] `app:constants`.
-/

@[expose] public section

open Filter Finset Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex SupportField Label Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **`lem:third-exists` at the evaluation pairs at the new backgrounds of a run** (Core), for the
numbers `𝒬` of the lemma, `ν` of the flows, `C_Q` and `C'_Q` of the bases, and `K_α`: at every
history `x` and every order `n`, for an operation with a scale `1 ≤ h < n`, a label with treated
components, data `V` and a field `V_n` with regular `𝖵^n`, and a continuation `U₀` of the new
background, which lies in `𝔘(K_α ε̄_n)`, on all domains `Y₁ ⊂ Y₂ ⊂ Y₃ ⊂ Y₄ ⊆ W⁺ ∪ 𝒵` of the chain
for which `Y₂` contains a domain `X₁` with `X₁^∼ ⊂ Y₂`, as `X₁ = Y₁` if `Y₁` is a union of cubes of
`π_n`: wherever the lemma holds over all bases (`Label.AreSmallOld.HasThirdOverBases`), with
`ε = ĝ_n^{1/2}` and `t = 2L²C_Q K_α ε̄_n`, it holds at the evaluation pairs with radii at most those
of the parameter system (`Label.AreSmallOld.HasThirdAtEvaluationPairs`)

* over the first representatives `e^{ia₀𝓗(𝔟_B)}U₀`, for the rows `B` in `𝔤^c` with
  `‖B(c)‖ ≤ C_d(2L²K_α ε̄_n)`;
* over `U₀` itself.

The constant of both bases is `τ₀ = C'_Q(2L²K_α ε̄_n)`. -/
def ParameterConstants.TubeSetting.HasThirdAtNewBackgrounds {PC : ParameterConstants L}
    (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G) (Kd : BackgroundFieldNumbers)
    (ν : FlowNumbers) (𝒬 : ThirdExistsNumbers) (CQ CQ' Kα : ℝ) : Prop :=
  ∀ x, S.tube.IsHistory S.K S.k x → ∀ {n : ℕ} {ℓ : Label S.cubeSystem n} {ρ : ℓ.RChoice}
    (hρ : ρ.TreatsSmallOld (𝔇.op n).toOperationParams),
    1 ≤ (𝔇.op n).oldOrder n → (𝔇.op n).oldOrder n < n →
  ∀ {V : Data G S.cubeSystem.toScales} {Vn : GField G (S.cubeSystem.cellNum n)}
    {U₀ : GField G S.cubeSystem.size},
    IsRegularData 𝔇.c.boundaryParams.hr (hρ.chainNewSeq 𝔇.hL) (ℓ.chainNewSupport ρ.treated)
      (ρ.newData V Vn) 𝔇.c.boundaryParams.a₁v →
    restrict (ℓ.chainNewSupport ρ.treated) U₀ =
      ρ.chainNewMember 𝔇.c.boundaryParams 𝔇.hL hρ V Vn →
    restrict (ℓ.chainNewSupport ρ.treated) U₀ ∈ regularFields (hρ.chainNewSeq 𝔇.hL)
      (ℓ.chainNewSupport ρ.treated) 𝔇.c.boundaryParams.hG
      (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n) →
  ∀ {Y₁ Y₄ : Finset (Site S.cubeSystem.size)}
    {X₁ Y₂ Y₃ : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx},
    ℓ.IsChainDomains 𝔇.c.boundaryParams ρ.treated Y₁ ((S.cubeSystem.pi n ℓ.ord_le).unionSites Y₂)
      ((S.cubeSystem.pi n ℓ.ord_le).unionSites Y₃) Y₄ →
    Y₄ ⊆ ℓ.chainNewSupport ρ.treated → ℓ.AreConfigDomains ρ.treated ℓ.supportPlus Y₂ Y₃ →
    ℓ.IsConfigDomain ρ.treated X₁ → (S.cubeSystem.pi n ℓ.ord_le).enlargeSites 1
      ((S.cubeSystem.pi n ℓ.ord_le).unionSites X₁) ⊆ (S.cubeSystem.pi n ℓ.ord_le).unionSites Y₂ →
  ∀ {R : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {c₉ B₈ εs tΛ : ℝ}
    {𝒵 : ℓ.BodyCentre (𝔇.op n).toOperationParams G
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hG}
    {f : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx →
      ComponentFields S.cubeSystem n (𝔇.op n).toOperationParams G}
    {Zr : MinimiserCentre G S.cubeSystem.toScales} {Z : ℓ.ChainCentre G}
    {M₃ M₂ : LinkMaps N S.cubeSystem.toScales G}
    {w : Site S.cubeSystem.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A₀ : Form1 N S.cubeSystem.size}
    {θ : Site S.cubeSystem.size → ℝ},
    hρ.HasThirdOverBases 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.c.hr
      𝔇.c.minimiser Kd ν 𝒬 c₉ B₈ √(S.ref n) εs (2 * (L : ℝ) ^ 2 * CQ *
        (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n)) tΛ Y₁ Y₄ Y₂ Y₃ 𝒵 f Zr Z
      U₀ M₃ M₂ w A₀ θ →
    hρ.HasThirdAtEvaluationPairs 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.c.hr
        𝔇.c.minimiser Kd ν 𝒬 c₉ B₈ √(S.ref n) εs (2 * (L : ℝ) ^ 2 * CQ *
          (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n)) tΛ Y₁ Y₂ Y₃ 𝒵 f Zr Z
        U₀ M₃ M₂ w A₀ θ (S.parameterSystem x).α₀ (S.parameterSystem x).α₁
        (rowPolydiscC G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 *
          (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n)))))
        (rowPolydisc G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 *
          (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n)))))
        (((hρ.chainNewSeq 𝔇.hL).truncate n).backgroundForm 𝔇.c.boundaryParams.hG
          (ℓ.chainNewSupport ρ.treated) (Data.averages 𝔇.c.boundaryParams.hr U₀) U₀
          (Kd.Cd * (2 * ((L : ℝ) ^ 2 *
            (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n)))) Kd.B₆)
        (CQ' * (2 * ((L : ℝ) ^ 2 *
          (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n)))) ∧
      hρ.HasThirdAtEvaluationPairs 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.c.hr
        𝔇.c.minimiser Kd ν 𝒬 c₉ B₈ √(S.ref n) εs (2 * (L : ℝ) ^ 2 * CQ *
          (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n)) tΛ Y₁ Y₂ Y₃ 𝒵 f Zr Z
        U₀ M₃ M₂ w A₀ θ (S.parameterSystem x).α₀ (S.parameterSystem x).α₁
        (rowPolydiscC G (LBond ((hρ.chainNewSeq 𝔇.hL).truncate n).toSeqDom)
          (Kd.Cd * (2 * ((L : ℝ) ^ 2 *
            (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n)))))
        (rowPolydisc G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 *
          (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n))))) 0
        (CQ' * (2 * ((L : ℝ) ^ 2 *
          (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n))))

open ParameterConstants.TubeSetting in
/-- **`lem:third-exists` at the evaluation pairs at the new backgrounds along the runs** (Core,
`sec:constants`): for numbers of the bases and numbers `𝒬` of the lemma, every `K_α ≥ 0` and all
constants `C` chosen before `γ`, for all small `γ` all run data with the numbers of the chain have
the property `TubeSetting.HasThirdAtNewBackgrounds`. -/
theorem MinimiserConstants.IsLayerConstants.eventually_hasThirdAtNewBackgrounds {r : ℝ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} {ν : FlowNumbers} {eMc : ℕ} {cQ CQ CQ' KΛ Klr : ℝ}
    (h : K.IsLayerConstants hr hG Kd ν eMc cQ CQ CQ' KΛ Klr) {𝒬 : ThirdExistsNumbers}
    (hQ : 𝒬.IsFor K hr hG eMc ν) (hL : 1 < L) {Kα : ℝ} (hKα : 0 ≤ Kα) (C : PreCouplingConstants L)
    (O : OldTestsConstants) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
      {Kc : CriticalExpansionNumbers} {c₀ A c a C₁ : ℝ}, S.IsRunData 𝔇 →
      𝔇.HasPreCouplingNumbers K eMc O → S.HasChainNumbers 𝔇 Kd Kc c₀ A c a C₁ →
        S.HasThirdAtNewBackgrounds 𝔇 Kd ν 𝒬 CQ CQ' Kα := by
  have hτ : ∀ᶠ e in 𝓝 (0 : ℝ), CQ' * (2 * ((L : ℝ) ^ 2 * (Kα * e))) ≤ 𝒬.small :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const hQ.small_pos
  filter_upwards [C.eventually_hasLayerConstants h O (2 * ((L : ℝ) ^ 2 * Kα)),
    C.eventually_isWilsonMoveSmall (G := G) hL hQ.boxSmall_pos hQ.small_pos hQ.one_le_moveConst
      (zero_le_one.trans hQ.one_le_boxMove) 𝒬.pairConst,
    C.eventually_cascadeBackgroundThreshold_ref hτ] with γ hlay hsm hτ hγ S 𝔇 Kc c₀ A c a C₁ hR hnum
      hN x hx n ℓ ρ hρ h1 hhn V Vn U₀ hV hU hreg Y₁ Y₄ X₁ Y₂ Y₃ hY hYW hD hX₁ hXY R c₉ B₈ εs tΛ 𝒵 f
      Zr Z M₃ M₂ w A₀ θ H
  have hlay := hlay hγ S 𝔇 hR hnum
  obtain ⟨hsm, hα⟩ := hsm hγ S 𝔇 hR x hx n ℓ.ord_le
  have hpos := mul_nonneg hKα (AdmissibleConstants.cascadeBackgroundThreshold_pos
    (by omega) (S.ref_pos n) (S.ref_lt_one n)
      (a := (C.toParameterConstants γ hγ).admissibleConstants) (L := L)).le
  have hr₀ := mul_nonneg Kd.Cd_nonneg (mul_nonneg zero_le_two (mul_nonneg (sq_nonneg (L : ℝ)) hpos))
  have hbase := hlay.isChainBase_newBackground hKα
    (hN.isStageNumbers x hx n ℓ.ord_le).usesMeanTransports h1 hhn hV hU hreg hX₁ hD.second
    hD.first.isConn
    ⟨.inl ⟨CubeGrid.isUnion_unionSites _, hXY⟩, hY.second, hY.third⟩ hYW
  have ht (e : ℝ) : CQ * (2 * ((L : ℝ) ^ 2 * e)) = 2 * (L : ℝ) ^ 2 * CQ * e := by ring
  rw [ht] at hbase
  have hτ₀ := mul_nonneg h.CQ'_pos.le (mul_nonneg zero_le_two (mul_nonneg (sq_nonneg (L : ℝ)) hpos))
  exact ⟨H.hasThirdAtEvaluationPairs hsm hα hbase.1 hτ₀ (hτ hγ S n)
      ⟨0, zero_mem_rowPolydiscC hr₀, zero_mem_rowPolydisc hr₀⟩,
    H.hasThirdAtEvaluationPairs hsm hα hbase.2 hτ₀ (hτ hγ S n)
      ⟨0, zero_mem_rowPolydiscC hr₀, zero_mem_rowPolydisc hr₀⟩⟩

/-- **`lem:third-exists` holds at the evaluation pairs at the terms of a run** (Core), with the
numbers of `TubeSetting.HasThirdExistsTerms`, `C_R = 2L²C_Q`, and the constant `C'_Q` of the bases:
at every history `x` of the tube and every order `n < k` for which the scale `h` of the operation
satisfies `1 ≤ h < n + 1`, for every term `t` of `F_{n+1} T ϱ^h_n`, every choice `ρ` of small and
old components, all isometries `R` of the boxes and every field at which the integrand of `τ_{t,𝒳}`
does not vanish, there are centres `z` of the boxes, `v`, `W₀` and `ε_⋆ ≥ ε₀` with which
`prop:chain-regular` holds, such that the following holds for every tested field `V_{n+1}` after the
operation, every continuation `U₀` of the new background, all domains `Y₁ ⊂ Y₂ ⊂ Y₃ ⊂ Y₄` of the
chain, where `Y₂` contains a domain `X₁` with `X₁^∼ ⊂ Y₂`, and the fields `f` of the term in the
components.  There is a centre `Z` of the chain at `U₀` with the centre `𝒵` of the body, and there
are functions of `prop:second-configuration`, such that the lemma holds at the evaluation pairs with
radii at most those of the parameter system (`Label.AreSmallOld.HasThirdAtEvaluationPairs`)

* over the first representatives `e^{ia₀𝓗(𝔟_B)}U₀`, `‖B(c)‖ ≤ C_d(2L²K_α ε̄_{n+1})`;
* over `U₀` itself.

There is no hypothesis on the base or on the smallness of the radii. -/
def ParameterConstants.TubeSetting.HasThirdPairTerms {PC : ParameterConstants L}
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
        (w : Site S.cubeSystem.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (A₀ : Form1 N S.cubeSystem.size) (θ : Site S.cubeSystem.size → ℝ),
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

/-- **`lem:third-exists` at the evaluation pairs at the terms of a run** (Core): from the lemma at
the terms over all bases, with `C_R = 2L²C_Q`, and the bases at the new backgrounds.  Here
`𝖵^{n+1}` is regular with `C₀a_⋆ ≤ a^v_1` by `prop:chain-regular`. -/
theorem ParameterConstants.TubeSetting.HasThirdExistsTerms.hasThirdPairTerms
    {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
    {Kd : BackgroundFieldNumbers} {B₃ Cϑ Cp Cα C₀ : ℝ} {𝒬 : ThirdExistsNumbers} {c₉ B₈ : ℝ}
    {ν : FlowNumbers} {ϑ₁ aᵥ CQ CQ' : ℝ} {BΛ : ℝ → ℝ} {ε₀ Kα : ℝ}
    (h : S.HasThirdExistsTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ 𝒬 c₉ B₈ ν ϑ₁ aᵥ (2 * (L : ℝ) ^ 2 * CQ) BΛ ε₀ Kα)
    (h' : S.HasThirdAtNewBackgrounds 𝔇 Kd ν 𝒬 CQ CQ' Kα)
    (hs : 𝔇.s = c₉ * (S.cubeSystem.M : ℝ)⁻¹ ^ 10) :
    S.HasThirdPairTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ 𝒬 c₉ B₈ ν ϑ₁ aᵥ CQ CQ' BΛ ε₀ Kα := by
  intro β x hx n hn h1 hhn t ht ρ hρ R T y hy
  obtain ⟨z, v, W₀, hreg, εs, hεs, hCd, hU, H⟩ := h β x hx hn t ht hρ hy
  refine ⟨z, v, W₀, hreg, εs, hεs, hCd, fun {Vn} hVn {U₀} hU₀ {Y₁ Y₄ X₁ Y₂ Y₃} hY hYW hD hX₁ hXY {f}
    hf ↦ ?_⟩
  have hinv := hreg.chainInvariantHyp Vn hVn.toIsOperationField
  obtain ⟨-, Z, 𝒵, tR, tΛ, Zr, ⟨rfl, htΛ, hZr, hZ⟩, -, hcentre, M₃, M₂, -, w, A₀, θ, -, Hb⟩ :=
    H h1 hhn (hs ▸ hVn.toIsOperationField) hU₀ (hU hVn hU₀) hY hYW hD hf
  exact ⟨Z, 𝒵, _, _, tΛ, Zr, ⟨rfl, rfl, htΛ, hZr, hZ⟩, hcentre, M₃, M₂, w, A₀, θ,
    h' x hx hρ h1 hhn (hinv.isRegularData_new.mono (Kd.le_of_Cd'_mul_le hinv.ε₁_pos.le
      (hinv.isOfMinimiser.Cd'_mul_le_of_le_εStar hinv.ε₁_le))) hU₀ (hU hVn hU₀) hY hYW hD hX₁ hXY
      Hb⟩

/-! ### The choice of the constants -/

open ParameterConstants.TubeSetting in
/-- **The runs with `lem:third-exists` at the evaluation pairs at their terms** (Core,
`sec:constants`, `lem:third-exists`; [WL] `app:constants`): as in
`MinimiserConstants.BoxConstants.HasThirdExistsRuns`, with the constant `C_Q` of the bases in the
place of `C_R`.  For the numbers `ν` of the flows there is also a constant `C'_Q > 0` of the bases,
chosen before `a_⋆`, and for every `M₀` and all small `γ` the lemma holds at the evaluation pairs at
the terms of all run data with these numbers (`TubeSetting.HasThirdPairTerms`). -/
def MinimiserConstants.BoxConstants.HasThirdPairRuns {r : ℝ} {K : MinimiserConstants G r L}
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
        𝒬.logBound = η ∧ ∃ ϑ₁ > (0 : ℝ), ∀ M₀ : ℝ,
        C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
          {B₃ Cϑ Cp Cα : ℝ}, b.IsCentreRun S 𝔇 Q.O Kd Kc c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα →
            S.HasThirdPairTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ 𝒬 b.c₉ b.B₈ ν ϑ₁ aᵥ CQ CQ' BΛ c Kα

/-- **From the lemma over all bases to the evaluation pairs along the runs** (Core,
`sec:constants`): for numbers of the bases for all flows of the chain
(`MinimiserConstants.HasLayerConstants`), the runs with `lem:third-exists` at their terms for
`C_R = 2L²C_Q` have it at the evaluation pairs. -/
theorem MinimiserConstants.BoxConstants.HasThirdExistsRuns.hasThirdPairRuns {r : ℝ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {b : K.BoxConstants hr hG eMc} {e eM₂ : ℕ} {Q : StepConstants} {Kd : BackgroundFieldNumbers}
    {Kc : CriticalExpansionNumbers} {c₀ A c a C₂₄ C₀ C₁ CQ : ℝ} {KΛ BΛ : ℝ → ℝ} {aᵥ Kα : ℝ}
    (h : b.HasThirdExistsRuns e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ (2 * (L : ℝ) ^ 2 * CQ) BΛ aᵥ Kα)
    (hlay : K.HasLayerConstants hr hG Kd c eMc CQ KΛ) (hL : 1 < L) (hKα : 0 ≤ Kα) :
    b.HasThirdPairRuns e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CQ BΛ aᵥ Kα := by
  intro ν ϑcol ϑf ϑl Cl Cfl cg Cβ hν₀ hν₁ hδ hbd hrad hrad' hβ₀ hβ₁ hfl hl
  obtain ⟨cQ, CQ', Klr, hlay⟩ := hlay hν₀ hν₁ hrad' hbd (by linarith) hβ₁
  obtain ⟨aCirc, haC, hruns⟩ := h hν₀ hν₁ hδ hbd hrad hrad' hβ₀ hβ₁ hfl hl
  refine ⟨CQ', hlay.CQ'_pos, aCirc, haC, hruns.mono fun C _ _ h aStar haS ha ↦
    ⟨(h aStar haS ha).1, fun {η} hη hη₂ ↦ ?_⟩⟩
  obtain ⟨𝒬, hQ, hQη, ϑ₁, hϑ₁, H⟩ := (h aStar haS ha).2 hη hη₂
  refine ⟨𝒬, hQ, hQη, ϑ₁, hϑ₁, fun M₀ ↦ ?_⟩
  filter_upwards [H M₀, hlay.eventually_hasThirdAtNewBackgrounds hQ hL hKα C Q.O]
    with γ H H' hγ S 𝔇 B₃ Cϑ Cp Cα hrun
  exact (H hγ S 𝔇 hrun).hasThirdPairTerms (H' hγ S 𝔇 hrun.isRunData hrun.hasPreCouplingNumbers
    hrun.hasChainNumbers) hrun.s_eq

/-- **All the choices of the constants for `lem:third-exists` at the evaluation pairs along the runs
can be made together** (Core, `sec:constants`, `lem:third-exists`, `def:evaluation-pairs`; [WL]
`app:constants`): the choices of `ZeroCouplingSetting.exists_eventually_hasThirdExistsRuns`, with a
constant `C_Q` of the bases for all flows of the chain.  At the numbers there are the runs with the
lemma at the evaluation pairs at their terms (`MinimiserConstants.BoxConstants.HasThirdPairRuns`),
with no hypothesis on the base or on the smallness of the radii. -/
theorem ZeroCouplingSetting.exists_eventually_hasThirdPairRuns (G : GaugeGroup N)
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
      b.HasThirdPairRuns P.e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CQ (Bc P.r) (aᵥ P.r) Kα := by
  obtain ⟨aᵥ, Bc, hB, Hrun⟩ := exists_eventually_hasThirdExistsRuns G hsimple L
  refine ⟨aᵥ, Bc, hB, fun {cMax} hcMax Amin f₀ {δ₀} hδ₀ ↦ ?_⟩
  filter_upwards [Hrun hcMax Amin f₀ hδ₀] with P ⟨eMc, eM₂, Q, b, Kd, Kc, c₀, A, c, a, C₂₄, C₀, C₁,
    Kα, hnum, hQ, hc, hCd, ⟨CQ, KΛ, hlay⟩, hC₂₄, hC₀, hC₁, hKα, _, H⟩
  -- the constant `C_Q` is the same for all flows, and there is one
  obtain ⟨cQ, CQ', Klr, h⟩ := hlay (ν := ⟨P.K.a₀v, P.K.a₁v, 0, Kd.B₆, 0, 0⟩) rfl rfl
    (mul_nonneg Kd.Cd_nonneg hc.le) rfl (by norm_num) one_pos
  exact ⟨eMc, eM₂, Q, b, Kd, Kc, c₀, A, c, a, C₂₄, C₀, C₁, Kα, CQ, KΛ, hnum, hQ, hc, hCd, hC₂₄, hC₀,
    hC₁, hKα, h.CQ_pos, hlay, MinimiserConstants.BoxConstants.HasThirdExistsRuns.hasThirdPairRuns
      (H h.isLocalReferenceConstants_mul) hlay (by linarith [P.twentyEight_le_L]) hKα⟩

end CoreLean.WilsonLoop
