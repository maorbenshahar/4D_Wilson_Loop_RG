module

public import CoreLean.WilsonLoop.Core.WilsonCentreNewBackground
public import CoreLean.WilsonLoop.Proof.BodyCentreRuns
public import CoreLean.WilsonLoop.Proof.CascadeSmallness

/-!
# The regularity of the new backgrounds along the runs, and the numbers of the centres

At the tested fields of the terms on which an operation of a run acts, the new background `U_n` lies
in `𝔘(K_α ε̄_n)`, with `K_α = 2L²B₃K_b` for a bound `K_b` of the number of
`prop:history-regular`(ii) (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`).  For small couplings
this number, and `ĝ_n^{1/2}` as the bound of the plaquettes of the averages, satisfy the conditions
for the centres at the new background: those of the body of a component
(`PreCouplingConstants.exists_eventually_hasWilsonTailCentreTerms`) and those of the chain on all
its domains (`PreCouplingConstants.exists_eventually_hasChainCentreTerms`).

## Main definitions

* `CubeSystem.IsCentreSmall`: these conditions, at one order.

## Main statements

* `ParameterConstants.TubeSetting.restrict_mem_regularFields_of_isTestedOperationField`: the
  regularity of the new background.
* `PreCouplingConstants.eventually_isCentreSmall`: the conditions hold for all small `γ`.

## References

* Core, `prop:history-regular`(ii), `eq:layer-plaquettes-all`, `lem:two-minimisers`(i),
  `lem:label-data-real`, `sec:constants`.
-/

@[expose] public section

open Filter Finset

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The conditions of smallness for the centres at a new background** (Core,
`lem:label-data-real`, `lem:third-exists`, `sec:constants`), at an order `n` with the operation `P`:
for the bound `e` of the plaquettes of the averages, the number `ē` with which the plaquettes of the
new background are at most `K_b ē`, and its regularity `K_α ē`.  The other numbers are `c₁₀'`, `c_X`
and `δ` of the data of the label, the radius `r`, `a^v_1`, the bound `d` of the data of the chain,
and `C_R`, `ϑ₁` of the reference field. -/
structure CubeSystem.IsCentreSmall (C : CubeSystem) (n : ℕ) (P : ROperationParams)
    (c₁₀' cX δ r a₁v d CR ϑ₁ Kb Kα e ē : ℝ) : Prop where
  /-- The bound of the plaquettes of the averages is positive. -/
  pos : 0 < e
  /-- `M^{16} e ≤ 5c₁₀'`. -/
  pow_mul_le : (C.M : ℝ) ^ 16 * e ≤ 5 * c₁₀'
  /-- `M^5 R_n e ≤ 5c₁₀'`. -/
  pow_mul_R_le : (C.M : ℝ) ^ 5 * C.R n * e ≤ 5 * c₁₀'
  /-- The size of the data of the label is at most `c_X`, if the scale `h` of `P` is below `n`. -/
  labelDataSize_le : P.oldOrder n < n → Label.labelDataSize C P n δ e ≤ cX
  /-- `δ'_n ≤ r`, if the scale `h` of `P` is below `n`. -/
  δ'_le : P.oldOrder n < n → P.δ' n ≤ r
  /-- `2L²K_b ē ≤ d`. -/
  plaq_le : 2 * ((C.L : ℝ) ^ 2 * (Kb * ē)) ≤ d
  /-- `C_R K_α ē ≤ ϑ₁`. -/
  reference_le : CR * (Kα * ē) ≤ ϑ₁
  /-- `2L²K_α ē ≤ a^v_1`. -/
  averages_le_a₁v : 2 * ((C.L : ℝ) ^ 2 * (Kα * ē)) ≤ a₁v
  /-- `2L²K_α ē ≤ e`. -/
  averages_le : 2 * ((C.L : ℝ) ^ 2 * (Kα * ē)) ≤ e

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

/-- **The new background is regular along a run** (Core, `prop:history-regular`(ii),
`eq:layer-plaquettes-all`, `lem:two-minimisers`(i)): at a tested field `V_n` after the operation on
a term, where the integrand of the term does not vanish and the hypotheses `RChoice.ChainHyp` hold,
one has `U_n ∈ 𝔘(2L²B₃K_b ε̄_n)` for every bound `K_b ≥ 0` of the number of
`prop:history-regular`, if `2L²K_b ε̄_n ≤ a^v_1`. -/
theorem restrict_mem_regularFields_of_isTestedOperationField {S : PC.TubeSetting}
    {𝔇 : RunData S.cubeSystem G} {Hc : HistoryPlaquetteConstants} (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hP : S.HasPlaquetteHistories 𝔇 Hc) {β : ℕ → (ℕ → ℝ) → ℝ}
    {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    {t : CoreTerm S.cubeSystem G (n + 1)} (ht : t ∈ Set.range (S.historyFresh 𝔇 β x hn).term)
    {R : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {ρ : t.label.RChoice} (hρ : ρ.TreatsSmallOld (𝔇.op (n + 1)).toOperationParams)
    {T : Finset (Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx)} {y : t.Field}
    (hy : (t.rDecompositionTerm (𝔇.op (n + 1)) 𝔇.hL
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s T ρ.treated).integrand y ≠ 0)
    {Vn : GField G (S.cubeSystem.cellNum (n + 1))}
    (hVn : ρ.IsTestedOperationField 𝔇.c (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R s
      (t.data y) Vn) {U : GField G S.cubeSystem.size}
    (hU : SupportField.restrict (t.label.chainNewSupport ρ.treated) U =
      ρ.chainNewMember (𝔇.c.stageNumbers (S.parameterSystem x).coupling).toBoundaryParams 𝔇.hL hρ
        (t.label.chainOldData (𝔇.op (n + 1)).toOperationParams ρ.treated
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hr (t.data y)) Vn)
    {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ}
    {V W₀ : Data G S.cubeSystem.toScales} {VΛ : GField G (S.cubeSystem.cellNum (n + 1))}
    (H : ρ.ChainHyp (𝔇.c.stageNumbers (S.parameterSystem x).coupling).toBoundaryParams 𝔇.hL hρ
      𝔇.c.minimiser Kd Kc ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hUv : SupportField.restrict (t.label.chainNewSupport ρ.treated) U =
      ρ.chainNewMember (𝔇.c.stageNumbers (S.parameterSystem x).coupling).toBoundaryParams 𝔇.hL hρ
        V Vn)
    (hK : 𝔇.c.minimiser.IsMinimalOrbit 𝔇.c.hr 𝔇.c.hG) {Kb : ℝ} (hKb : 0 ≤ Kb)
    (hle : Hc.Kb 𝔇.c.minimiser.B₃ ≤ Kb)
    (ha : 2 * ((L : ℝ) ^ 2 * (Kb * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref
      (n + 1))) ≤ 𝔇.c.minimiser.a₁v) :
    SupportField.restrict (t.label.chainNewSupport ρ.treated) U ∈ regularFields
      (hρ.chainNewSeq 𝔇.hL) (t.label.chainNewSupport ρ.treated)
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hG
      (𝔇.c.minimiser.B₃ * (2 * ((L : ℝ) ^ 2 * (Kb *
        PC.admissibleConstants.cascadeBackgroundThreshold L S.ref (n + 1))))) := by
  have hL : 0 < L := by have h : 28 ≤ L := 𝔇.hL; omega
  have hpos (j : ℕ) : 0 < PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j :=
    AdmissibleConstants.cascadeBackgroundThreshold_pos hL (S.ref_pos _) (S.ref_lt_one _)
  exact H.restrict_mem_regularFields_of_layerPlaquettesLE hK hUv
    (mul_nonneg hKb (hpos _).le) (ha.trans_eq H.isOfMinimiser.a₁v_eq.symm)
    (fun j hj ↦ mul_le_mul hle (hP.2.cascadeBackgroundThreshold_le hj) (hpos j).le hKb)
    (layerPlaquettesLE_of_isTestedOperationField hR hop hP hx hn hnum ht hρ hy hVn hU)

end ParameterConstants.TubeSetting

namespace PreCouplingConstants

open ParameterConstants.TubeSetting

/-- **The numbers of the centres are small for small couplings** (Core, `sec:constants`): for
constants chosen before `γ`, and all numbers of the centres chosen before `γ`, for all small `γ` the
conditions `CubeSystem.IsCentreSmall` hold at every order `n ≤ k` of a run, with `ĝ_n^{1/2}` for the
bound of the plaquettes of the averages and `ε̄_n` for the number of the new background. -/
theorem eventually_isCentreSmall {L : ℕ} (hL : 1 < L) (C : PreCouplingConstants L)
    {c₁₀' cX δ r a₁v aStar C₀ ϑ₁ Kα : ℝ} (hc₁₀ : 0 < c₁₀') (hcX : 0 < cX) (hδ : 0 < δ) (hr : 0 < r)
    (ha₁v : 0 < a₁v) (haS : 0 < aStar) (hC₀ : 0 < C₀) (hϑ₁ : 0 < ϑ₁) (hKα : 0 ≤ Kα) (CR Kb : ℝ) :
    C.EventuallyForallTubeSettings fun PC S ↦ ∀ (𝔇 : RunData S.cubeSystem G), S.IsRunData 𝔇 →
      (∀ n, (𝔇.op n).aStar = aStar) → ∀ x, S.tube.IsHistory S.K S.k x → ∀ n ≤ S.k,
        S.cubeSystem.IsCentreSmall n (𝔇.op n) c₁₀' cX δ r a₁v (C₀ * aStar) CR ϑ₁ Kb Kα √(S.ref n)
          (PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n) := by
  by_cases hex : ∃ γ₁, C.IsSmallCoupling γ₁
  swap
  · exact .of_forall fun γ hγ ↦ (hex ⟨γ, hγ⟩).elim
  obtain ⟨γ₁, hγ₁⟩ := hex
  -- the bounds in `ĝ_n^{1/2}`, for the constants at one `γ₁`, which serves for the smaller ones
  let aγ := (C.toParameterConstants γ₁ hγ₁).admissibleConstants
  obtain ⟨γ₂, hγ₂, hsm⟩ := aγ.exists_isWilsonPartMoveSmall hL (L ^ C.m) hc₁₀ one_pos le_rfl
    (le_refl (0 : ℝ)) one_pos (le_refl (0 : ℝ)) 0 0
    (Kα * (C.cascadeCoeff * C.A₀)) (C.p₀ + C.cascadeExponent + 1) 0 0
  obtain ⟨γ₃, hγ₃, hsize⟩ := aγ.exists_labelDataSize_sqrt_le hL (L ^ C.m) hδ hcX aStar
  obtain ⟨γ₄, hγ₄, hδ'⟩ := aγ.exists_labelDataSize_le hL (L ^ C.m) one_pos hr aStar 0
  -- the bounds of the plaquettes
  have hbg : ∀ᶠ e in 𝓝 (0 : ℝ), 2 * ((L : ℝ) ^ 2 * (Kb * e)) ≤ C₀ * aStar ∧
      CR * (Kα * e) ≤ ϑ₁ ∧ 2 * ((L : ℝ) ^ 2 * (Kα * e)) ≤ a₁v :=
    ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const (by positivity)).and
      (((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const hϑ₁).and
        ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const ha₁v))
  filter_upwards [C.eventually_cascadeBackgroundThreshold_ref hbg,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (lt_min (lt_min hγ₂ hγ₃)
      (lt_min hγ₄ hγ₁.γ_pos)))]
    with γ hbg hγle hγ S 𝔇 hR haS' x hx n hn
  simp only [le_min_iff] at hγle
  have hadm : (S.parameterSystem x).IsAdmissible aγ S.ref :=
    { S.isAdmissible_parameterSystem hx with
      ref_k_le_gamma := (S.isAdmissible_parameterSystem hx).ref_k_le_gamma.trans hγle.2.2 }
  have href (m : ℕ) : S.ref m ≤ γ := S.tube.ref_le_gamma _
  have hdep := hR.depth_eq n
  have hδeq := fun i (_ : i ≤ n) ↦ congrFun (hR.δ'_eq n) i
  have he₀ : 0 < (C.toParameterConstants γ hγ).admissibleConstants.cascadeBackgroundThreshold L
      S.ref n := AdmissibleConstants.cascadeBackgroundThreshold_pos (by omega)
    (S.ref_pos _) (S.ref_lt_one _)
  obtain ⟨he₁, he₂, he₃⟩ := hbg hγ S n
  have hsm := hsm hadm rfl rfl ((href _).trans hγle.1.1) (𝔇.op n).toOperationParams n
    hn hdep le_rfl le_rfl (mul_nonneg hKα he₀.le)
    (by
      rw [AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold (S.ref_pos _)
        (S.ref_lt_one _), couplingThreshold, couplingThreshold]
      exact le_of_eq (by ring!)) (le_refl (0 : ℝ)) (by simp [couplingThreshold])
  exact
    { pos := hsm.rc_pos
      pow_mul_le := hsm.pow_mul_le
      pow_mul_R_le := hsm.pow_mul_R_le
      labelDataSize_le := fun hold ↦ hsize hadm rfl rfl ((href _).trans hγle.1.2) (𝔇.op n) (haS' n)
        n hn hold hdep hδeq
      δ'_le := fun hold ↦ (hδ' hadm rfl rfl ((href _).trans hγle.2.1) (𝔇.op n) (haS' n) n hn hold
        hdep hδeq).1 n le_rfl
      plaq_le := he₁
      reference_le := he₂
      averages_le_a₁v := he₃
      averages_le := hsm.plaq_le }

end PreCouplingConstants

end CoreLean.WilsonLoop
