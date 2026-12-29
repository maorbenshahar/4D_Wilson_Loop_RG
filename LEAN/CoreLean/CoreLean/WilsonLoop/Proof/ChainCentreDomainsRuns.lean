module

public import CoreLean.WilsonLoop.Core.ChainCentreDomainsTerm
public import CoreLean.WilsonLoop.Proof.WilsonTailCentreNumbers

/-!
# The centres of the chain on its domains, along the runs

For small couplings, at the new background of the terms on which an operation of a run acts, there
are centres of the chain on all domains of `def:chain-pair` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`), with the condition of `lem:third-exists` on the centre
(`Label.RChoice.IsChainCentreTerm`).

## Main definitions

* `ParameterConstants.TubeSetting.HasChainCentreTerms`: there are such centres at the terms of a
  run, with one number `K_α` and one set `ν` of numbers of the flows for all terms.

## Main statements

* `PreCouplingConstants.exists_eventually_hasChainCentreTerms`: for small `a_⋆` and then small `γ`,
  at given numbers.

## Implementation notes

The constants of the reference field, `t = C_Rα` and `t_Λ = B_Λ M α`, are formed at the regularity
`α = K_α ε̄_n` of the new background, and tend to zero with `γ`, as those of the centres of the
Wilson tail (`PreCouplingConstants.exists_eventually_hasWilsonTailCentreTerms`).

## References

* Core, `lem:third-exists`, `def:chain-pair`, `prop:chain-real`, `prop:first-configuration`,
  `prop:second-configuration`, `prop:history-regular`(ii), `sec:constants`.
-/

@[expose] public section

open Filter Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

/-- **There are centres of the chain on all its domains at the terms of a run** (Core,
`lem:third-exists`, `def:chain-pair`), for the number `C₀` of the chain, `c₉`, `B₈` of
`prop:free-data`, `ν` of the flows, `ϑ₁`, `aᵥ`, `C_R`, `B_Λ` and `K_α`: at every history `x` of the
tube and every order `n < k`, for every term `t` of `F_{n+1} T ϱ^h_n`, every choice `ρ` of small and
old components, all isometries `R` of the boxes and every field at which the integrand of
`τ_{t,𝒳}` does not vanish, there are centres `z` of the boxes, a transformation `v` into the gauge
of the boxes, reference data `W₀` and a radius `ε ≥ ε₀` with `C'_dε ≤ a^v_1`, with which

* `prop:chain-regular` holds, with `ε₁ = α₀ = C₀a_⋆`;
* the new background at every tested field after the operation lies in `𝔘(K_α ε̄_{n+1})`;
* if the scale `h` of the operation satisfies `1 ≤ h < n + 1`, as it does where there is a treated
  component, there are centres of the chain on all its domains at the new backgrounds in this space
  (`Label.RChoice.IsChainCentreTerm`), for the bound `ĝ_{n+1}^{1/2}` of the plaquettes of the
  averages. -/
def HasChainCentreTerms (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (Kd : BackgroundFieldNumbers) (B₃ Cϑ Cp Cα C₀ c₉ B₈ : ℝ) (ν : FlowNumbers)
    (ϑ₁ aᵥ CR : ℝ) (BΛ : ℝ → ℝ) (ε₀ Kα : ℝ) : Prop :=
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
      ∃ ε : ℝ, ε₀ ≤ ε ∧ Kd.Cd' * ε ≤ 𝔇.c.minimiser.a₁v ∧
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
          Label.RChoice.IsChainCentreTerm hρ 𝔇.hL
            (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R c₉ B₈ z (t.toBlock y) (t.data y)
            𝔇.c.minimiser Kd ν ϑ₁ aᵥ √(S.ref (n + 1)) ε
            (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref (n + 1)) CR BΛ v W₀)

end ParameterConstants.TubeSetting

namespace PreCouplingConstants

open ParameterConstants.TubeSetting

/-- **There are centres of the chain on all its domains at the terms of the runs, for small
couplings** (Core, `lem:third-exists`, `prop:chain-real`, `prop:history-regular`(ii),
`sec:constants`): there are `m₀`, `c₁ > 0`, `A ≥ 1`, `c_Λ > 0` and `B_Λ`, depending on `G`, `r_G`
and `L`, with the following property.  Let `K` be numbers of `thm:minimiser`, `M_c = L^{eMc}`, `b`
numbers of the box and `Kd` numbers of `thm:background-field` with `C'_d ≥ 15N`, and let
`lem:two-minimisers`(ii) hold with some numbers.  Then there is `a₁ > 0`, such that for
`0 < a_⋆ ≤ a₁`, for all constants `C` chosen before `γ`, all numbers of the chain with `c₀ ≤ c₁`,
the factor `(1 + B₆)A` and `C₁ ≥ C₀ ≥ 2B₃`, `ϑ₁ > 0`, and all numbers `ν` of the flows with the
numbers `a^v_0`, `a^v_1` of `K`, the bound `B₆` and a radius of at most `C_dc`, for all small `γ`
there are such centres at the terms of the runs with these numbers, with `K_α = 2L²B₃K_b` for a
bound `K_b ≥ 0` of the number `Hc.Kb` of `prop:history-regular`, if there

* `prop:chain-regular` holds, with the bound `C₁a_⋆` of the third link
  (`TubeSetting.HasChainRegularTerms`, `TubeSetting.HasThirdLinkBounds`);
* the numbers of the centres hold with `c_R`, `C_R` of `lem:local-reference`(i)
  (`TubeSetting.HasBodyCentreNumbers`);
* `prop:history-regular`(ii) holds (`TubeSetting.HasPlaquetteHistories`). -/
theorem exists_eventually_hasChainCentreTerms [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL28 : 28 ≤ L) :
    ∃ (m₀ : ℕ) (c₁ A cΛ : ℝ) (BΛ : ℝ → ℝ), 0 < c₁ ∧ 1 ≤ A ∧ 0 < cΛ ∧ (∀ β, 0 ≤ BΛ β) ∧
      ∀ {K : MinimiserConstants G r L} {eMc : ℕ} (b : K.BoxConstants hr hG eMc)
      (Kd : BackgroundFieldNumbers) {Kd' : BackgroundFieldNumbers}
      {Q : LocalisedBackgroundConstants}, 15 * N ≤ Kd.Cd' → K.IsMinimalOrbit hr hG →
      L * K.R₂ * K.M₁ ≤ L ^ eMc → K.TwoMinimisersComparison hr hG eMc Kd' Q →
      ∃ a₁ > (0 : ℝ), ∀ (C : PreCouplingConstants L) (O : OldTestsConstants)
        (Hc : HistoryPlaquetteConstants) (Kc : CriticalExpansionNumbers)
        (c a aᵥ : ℝ) {cR CR c₀ C₀ C₁ ϑ₁ Kb aStar : ℝ} {ν : FlowNumbers},
      0 < aStar → aStar ≤ a₁ → c₀ ≤ c₁ → 2 * K.B₃ ≤ C₀ → C₀ ≤ C₁ → 0 < ϑ₁ → 0 ≤ Kb →
      Hc.Kb K.B₃ ≤ Kb →
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → ν.radius ≤ Kd.Cd * c → ν.bound = Kd.B₆ → -1 < ν.βd →
      ν.βd < 1 →
      C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
        {M₀ B₃ Cϑ Cp Cα : ℝ}, S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc O →
        𝔇.c.HasOperationNumbers M₀ aStar →
        S.IsOperationNumbers 𝔇 → (∀ x, S.tube.IsHistory S.K S.k x → ∀ j < S.k,
          𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
        S.HasPlaquetteHistories 𝔇 Hc → 𝔇.s = b.smallness S.cubeSystem.M →
        S.HasChainNumbers 𝔇 Kd Kc c₀ ((1 + Kd.B₆) * A) c a C₁ →
        S.HasBodyCentreNumbers 𝔇 m₀ cΛ cR aᵥ C₀ →
        𝔇.c.minimiser.IsLocalReferenceConstants 𝔇.c.hG 𝔇.c.eMc cR CR →
        S.HasChainRegularTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ →
        S.HasThirdLinkBounds 𝔇 Kd B₃ Cϑ Cp Cα C₀ (fun n ↦ C₁ * (𝔇.op n).aStar) →
          S.HasChainCentreTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ b.c₉ b.B₈ ν ϑ₁ aᵥ CR BΛ c
            (K.B₃ * (2 * ((L : ℝ) ^ 2 * Kb))) := by
  obtain ⟨m₀, c₁, A, cΛ, BΛ, hc₁, hA, hcΛ, hBΛ, Hterm⟩ :=
    Label.RChoice.exists_isChainCentreTerm (G := G) hr hG (L := L) (by omega)
  refine ⟨m₀, c₁, A, cΛ, BΛ, hc₁, hA, hcΛ, hBΛ, fun {K eMc} b Kd {Kd' Q} hCd hK hMc hQ ↦ ?_⟩
  by_cases hS : HasSupportMovedMinimiser K hr hG Kd
  swap
  · -- the numbers of the chain contain `lem:support-moved-minimiser`
    refine ⟨1, one_pos, ?_⟩
    intro C O Hc Kc c a aᵥ cR CR c₀ C₀ C₁ ϑ₁ Kb aStar ν _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine .of_forall fun γ hγ S 𝔇 _ _ _ _ _ _ hnum _ _ _ _ _ hN _ _ _ _ ↦ (hS ?_).elim
    obtain ⟨PN, hPN⟩ := hN.exists_isChainCentreNumbers
    exact MinimiserConstants.of_sigma_eq (p := fun _ hr K ↦ HasSupportMovedMinimiser K hr hG Kd)
      hnum.minimiser_eq.symm hPN.hasSupportMovedMinimiser hr
  obtain ⟨a₁, δ, ha₁, hδ, H⟩ := hS.exists_isChainCentreConstants hL28 hK hMc
    b.isFreeDataConstants b.isBoxGeneralConstants hQ
  refine ⟨a₁, ha₁, ?_⟩
  intro C O Hc Kc c a aᵥ cR CR c₀ C₀ C₁ ϑ₁ Kb aStar ν ha haa hc₀ hC₀ hC₁ hϑ₁ hKb hHKb hν₀ hν₁ hνr
    hνb hβ hβ₁
  obtain ⟨c₁₀', cX, hc₁₀, -, hcX, H⟩ := H aStar ha haa
  have hC₀₀ : 0 < C₀ := (mul_pos two_pos K.B₃_pos).trans_le hC₀
  obtain ⟨Kα, hKα⟩ : ∃ Kα, Kα = K.B₃ * (2 * ((L : ℝ) ^ 2 * Kb)) := ⟨_, rfl⟩
  have hKα₀ : 0 ≤ Kα := by
    rw [hKα]
    exact mul_nonneg K.B₃_nonneg (by positivity)
  rw [← hKα]
  filter_upwards [C.eventually_isCentreSmall (G := G) (by omega) hc₁₀ hcX hδ hr.pos K.a₁v_pos ha
    hC₀₀ hϑ₁ hKα₀ CR Kb] with γ hsmallC hγ S 𝔇 M₀ B₃ Cϑ Cp Cα hR hnum hopn hop hstep hP hs hN hS'
      hRf hterms hthird β x hx n hn t ht ρ hρ R T y hy
  obtain ⟨z, v, W₀, h⟩ := hterms β x hx hn t ht hρ hy
  -- the numbers of the run
  obtain ⟨PN, hPN⟩ := hN.exists_isChainCentreNumbers
  have haS : (𝔇.op (n + 1)).aStar = aStar := (hopn _).2
  have ha' := (𝔇.op (n + 1)).aStar_pos
  have hB₃ : 𝔇.c.minimiser.B₃ = K.B₃ := hnum.B₃_eq
  have hC₀' : 2 * 𝔇.c.minimiser.B₃ ≤ C₀ := hB₃ ▸ hC₀
  have hB₃₁ := 𝔇.c.minimiser.one_le_B₃
  have ha₁v : 𝔇.c.minimiser.a₁v = K.a₁v := hnum.a₁v_eq
  have hK' : 𝔇.c.minimiser.IsMinimalOrbit 𝔇.c.hr 𝔇.c.hG :=
    hnum.transport (p := fun _ hr K _ _ ↦ K.IsMinimalOrbit hr hG) hK
  have hle := mul_le_mul_of_nonneg_right hC₁ ha'.le
  have hnumS := hN.isStageNumbers x hx (n + 1) hn
  have hdata := hN.isChainDataNumbers (n + 1) hn hle hle le_rfl
  obtain ⟨ε, hAε, hε, hε₁, hε₂⟩ := hdata.exists_ε_le hS'.a₀v_le
  -- the radius is at least the number `c` of the chain
  have hε₀ : c ≤ ε := by
    have hc := hPN.c_pos
    have hB₆ := Kd.B₆_nonneg
    have hCd₀ := Kd.Cd_nonneg
    have hB₂ := hPN.isPos.B₂_nonneg
    have hCpf := hPN.isPos.Cpf_nonneg
    have hC₁₀ := hC₀₀.trans_le hC₁
    have h₁ : 0 ≤ (𝔇.c.minimiser.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) *
        (C₀ * (𝔇.op (n + 1)).aStar) + C₀ * (𝔇.op (n + 1)).aStar +
        Kc.B₂ * (Kc.Cpf * (C₀ * (𝔇.op (n + 1)).aStar) + C₁ * (𝔇.op (n + 1)).aStar) := by
      positivity
    refine (le_mul_of_one_le_left hc.le hA).trans
      ((mul_le_mul_of_nonneg_left ?_ (by linarith)).trans hAε)
    nlinarith
  -- the numbers at `ĝ_{n+1}^{1/2}`
  have hsm := hsmallC hγ S 𝔇 hR (fun m ↦ (hopn m).2) x hx (n + 1) hn
  set e := (C.toParameterConstants γ hγ).admissibleConstants.cascadeBackgroundThreshold L S.ref
    (n + 1) with he
  have he₀ : 0 < e := AdmissibleConstants.cascadeBackgroundThreshold_pos (by omega)
    (S.ref_pos _) (S.ref_lt_one _)
  have he₁ : 2 * ((L : ℝ) ^ 2 * (Kb * e)) ≤ C₀ * (𝔇.op (n + 1)).aStar := haS.symm ▸ hsm.plaq_le
  have hα : 𝔇.c.minimiser.B₃ * (2 * ((L : ℝ) ^ 2 * (Kb * e))) = Kα * e := by
    rw [hB₃, hKα]
    ring
  have hKe : 0 ≤ Kα * e := mul_nonneg hKα₀ he₀.le
  have hKe' : Kα * e ≤ 𝔇.c.minimiser.B₃ * (C₀ * (𝔇.op (n + 1)).aStar) :=
    hα ▸ mul_le_mul_of_nonneg_left he₁ 𝔇.c.minimiser.B₃_nonneg
  refine ⟨z, v, W₀, h, ε, hε₀, hε, fun {Vn} hVn {U} hU ↦ ?_, fun h1 hhn ↦ ?_⟩
  · have Hc' := h.chainHyp hdata.isSmall hVn.toIsOperationField
    exact hα ▸ restrict_mem_regularFields_of_isTestedOperationField hR hop hP hx hn
      (fun j hj ↦ hstep x hx j (hj.trans_lt hn)) ht hρ hy hVn hU Hc'
      (hU.trans h.chainNewMember_gauge.symm) hK' hKb (hB₃.symm ▸ hHKb)
      (he₁.trans (Hc'.ε₁_le_a₁v.trans_eq Hc'.isOfMinimiser.a₁v_eq))
  have hsys : StageNumbers.HasSystemNumbers (S := S.parameterSystem x)
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (n + 1) :=
    (hR.isSystemConstants x).hasSystemNumbers hn
  have hεt : (𝔇.c.stageNumbers (S.parameterSystem x).coupling).ε
      ((𝔇.op (n + 1)).oldOrder (n + 1)) ≠ ⊤ := by
    rw [hsys.ε_eq _ ((𝔇.op (n + 1)).oldOrder_le _)]
    exact ENNReal.ofReal_ne_top
  have H' : 𝔇.c.minimiser.IsChainCentreConstants 𝔇.c.hr hG Kd 𝔇.c.eMc b.c₉ b.B₈ δ aStar
      c₁₀' cX := @RunData.HasPreCouplingNumbers.transport _ _ _ _ _ _ _ _ _ _ hnum
    (fun _ hr K eMc _ ↦ K.IsChainCentreConstants hr hG Kd eMc b.c₉ b.B₈ δ aStar c₁₀' cX) hr @H
  have hthird' := hthird β x hx hn t ht hρ hy h
  rw [hs] at h
  exact fun _ hVn ↦ Hterm rfl hS'.le_eM (hS'.L_le_R _ hn) hnum.r_eq (mul_pos two_pos ha')
    (mul_le_mul_of_nonneg_right (by linarith) ha'.le)
    (by rw [← mul_assoc, mul_comm _ (2 : ℝ)]; exact mul_le_mul_of_nonneg_right hC₀' ha'.le)
    (mul_nonneg (hC₀₀.le.trans hC₁) ha'.le) h hthird'
    (hPN.toIsChainNumbers.of_B₃_mul_a₁v_le (hPN.B₃_mul_a₁v_le.trans hc₀)) hCd hnumS hdata.isSmall
    hεt ((hsm.δ'_le hhn).trans_eq hnum.r_eq.symm) h1 hhn hAε hε (hν₀.trans hnum.a₀v_eq.symm)
    (hν₁.trans ha₁v.symm) (hνr.trans (mul_le_mul_of_nonneg_left hε₀ Kd.Cd_nonneg)) hνb hβ hβ₁
    hS'.a₀v_le hε₁ hε₂ (haS.symm ▸ H') hsm.pos hsm.pow_mul_le hsm.pow_mul_R_le
    (hsm.labelDataSize_le hhn) hRf hKe (hKe'.trans (hS'.B₃_mul_le _ hn))
    ((mul_le_mul_of_nonneg_left hKe' (Nat.cast_nonneg _)).trans (hS'.M_mul_le _ hn))
    hsm.reference_le hsm.averages_le (hsm.averages_le_a₁v.trans_eq ha₁v.symm) hVn

end PreCouplingConstants

end CoreLean.WilsonLoop
