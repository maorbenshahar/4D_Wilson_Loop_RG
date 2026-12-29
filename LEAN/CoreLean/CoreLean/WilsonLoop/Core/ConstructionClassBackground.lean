module

public import CoreLean.WilsonLoop.Core.AdmissibleStepNumbers
public import CoreLean.WilsonLoop.Core.ConstructionClassRoots
public import CoreLean.WilsonLoop.Core.LabelBackgroundCritical
public import CoreLean.WilsonLoop.Core.WilsonTailAtBody
public import CoreLean.WilsonLoop.Proof.RunBackgroundConditions

/-!
# The backgrounds of the densities are minimiser roots

Core `def:evaluation-pairs`(i) and `prop:chain-membership`(i). Use the sequence
of the label with support `W⁺`, the actual continuation of the axial background,
and zero rows. The lowest layer of a corner controls each plaquette in a domain.
For the averages we use the uniform bound at the order of the term.
-/

@[expose] public section

open Finset Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The layer estimates for a stationary axial background give a root on every
subset of the support of the label (Core `def:evaluation-pairs`(i)). The factor
`2L²` in the regularity of the averages is from `lem:two-minimisers`(i). -/
theorem ConstructionNumbers.mem_minimisers_of_layerPlaquettesLE {C : CubeSystem}
    (A : ConstructionNumbers C G) (ho : A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG)
    {n : ℕ} {ℓ : Label C n} (hn : 1 ≤ n) {F : GField G C.size}
    (hr : restrict ℓ.supportPlus F ∈ regularFields ℓ.toDomainSeq ℓ.supportPlus
      A.boundary.hG A.K.a₀v)
    (hs : IsStationary ℓ.toDomainSeq ℓ.supportPlus A.boundary.hG (restrict ℓ.supportPlus F))
    (ha : ℓ.toDomainSeq.IsAxialGauge
      (TransportRule.mean C.toScales A.boundary.hr A.boundary.hG) A.boundary.hr F)
    {α : ℕ → ℝ} (hp : ℓ.LayerPlaquettesLE F α)
    (hmono : MonotoneOn α (Set.Iic C.k)) (hg : ∀ i < n, α (i + 1) ≤ (C.L : ℝ) ^ 2 * α i)
    (hα : ∀ i ≤ C.k, α i ≤ A.Kb * A.steps.εbar A.exponents C.L i)
    (hε : 2 * ((C.L : ℝ) ^ 2 * α n) ∈ Set.Icc 0 A.ϑf)
    (hc : A.Kd.Cd' * (2 * ((C.L : ℝ) ^ 2 * α n)) ≤ A.K.a₁v)
    (j : ℕ) {X : Finset (Site C.size)} (hx : X ⊆ ℓ.support) :
    (PairOn.ofCurrent (C.spacing 0) A.boundary.hG X F.toConfig, restrict X F) ∈
      A.minimisers ℓ.Ω j X := by
  let ε := 2 * ((C.L : ℝ) ^ 2 * α n)
  have hpos : 0 ≤ α n := by
    have hL : 0 < (C.L : ℝ) := by exact_mod_cast C.L_pos
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hε.1 two_pos) (by positivity)
  have hv := A.Kd.le_of_Cd'_mul_le hε.1 hc
  have hav := A.compatible.isRegularData_averages (A.compatible.minimiserHyp_supportPlus ho ℓ)
    (F := F) hpos (fun _ _ _ _ _ ↦ hp.plaqDev_le hpos
      (fun _ hi ↦ hmono (hi.trans ℓ.ord_le) ℓ.ord_le hi)) le_rfl
    (A.compatible.a₁v_eq.symm ▸ hv)
  have hnb {Y : Finset (Site C.size)} (hy : Y ⊆ ℓ.support) :
      siteNbhd Y (C.M * C.L) ⊆ ℓ.supportPlus := by
    intro x hx
    obtain ⟨_, hz, hd⟩ := mem_siteNbhd.1 hx
    exact ℓ.mem_supportPlus_of_mem_support (hy hz) hd
  obtain ⟨W, hW⟩ := A.compatible.exists_support_toDomainSeq_eq_supportPlus ℓ
  let d : MinimiserRoot A 27 := ⟨C.eM, C.eM_le_mT, ℓ.toDomainSeq, W, F, ε, ε, α, 0, 0⟩
  have hd : d.IsAdmissible ℓ j X := by
    refine {
      support := (hx.trans ℓ.support_subset_supportPlus).trans hW.ge
      layers := fun _ _ ↦ min_le_right _ _
      separation := le_rfl
      block := A.boundary.eMc_le_eM
      large := fun _ ↦ le_rfl
      collar := fun _ ↦ (hnb (ℓ.Ω_one_subset_support hn)).trans hW.ge
      reading := fun _ ↦ (hnb inter_subset_right).trans hW.ge
      domains := fun _ _ _ ↦ inter_subset_left
      regular := hW.symm ▸ hr
      critical := hW.symm ▸ hs
      axial := ha
      averages := by simpa only [d, hW, ε] using hav
      threshold := hε
      plaquettes := ?_
      α_mono := hmono
      α_le := hα
      le_εB := le_rfl
      small := hc
      rows := ⟨fun _ ↦ (G.lieCSubmodule A.boundary.hG).zero_mem,
        norm_zero.le.trans (mul_nonneg A.Kd.Cd_nonneg hε.1)⟩
      weighted := ?_
      β_mono := fun _ _ _ _ _ ↦ le_rfl
      β_le := fun i _ ↦ mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans A.one_le))
        (A.radii.ρ₁_pos i).le }
    · intro i _ p h
      obtain ⟨hne, hsub⟩ := mem_plaquettesIn.1 h
      exact hp.plaqDev_le_of_subset hg hne.ne
        (hsub.trans (inter_subset_inter_right hW.le))
    · intro _ _
      have := A.Klr_pos
      exact ⟨weightedSup_zero.le.trans (by positivity), fun _ _ ↦
        ((congrArg (_ * ·) weightedSup_zero).trans (mul_zero _)).le⟩
  exact hd.mem_minimisers_of_zero rfl


/-- The analytic numbers left free when instantiating `def:evaluation-pairs`
along a run. The threshold and the comparison constants are fixed before
choosing the coupling. -/
structure ConstructionBounds where
  /-- The numbers of `thm:background-field`. -/
  Kd : BackgroundFieldNumbers
  /-- The constant of `lem:layer-representative`. -/
  Klr : ℝ
  Klr_pos : 0 < Klr
  /-- The threshold for regular averages. -/
  ϑf : ℝ
  ϑf_pos : 0 < ϑf
  /-- The number of `prop:relative-average-order`. -/
  C₃' : ℝ
  one_le : 1 ≤ C₃'

variable {L : ℕ} {PC : ParameterConstants L} {f CJ cE : ℝ}

/-- The cascade envelope of the step numbers is exactly the background
threshold at the reference coupling (Core `eq:cascade-factor`). -/
theorem ParameterConstants.TubeSetting.εbar_stepNumbers (S : PC.TubeSetting)
    (x : ℕ → ℝ) (i : ℕ) :
    ((S.parameterSystem x).stepNumbers S.ref).εbar PC.admissibleConstants.thresholdData L i =
      PC.admissibleConstants.cascadeBackgroundThreshold L S.ref i := by
  rw [StepNumbers.εbar, StepNumbers.δbar, logInv_eq_log_zpow]
  rfl

namespace ParameterConstants.ChainRunSetting

variable {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
  {Hc : HistoryPlaquetteConstants}

/-- The numbers of Core `def:evaluation-pairs` on a run. As for the explicit
conditions we may increase the history constant to at least one. -/
def constructionNumbers (Z : PC.ChainRunSetting G P eMc O Hc)
    (R : EvaluationRadii) (b : ConstructionBounds) :
    ConstructionNumbers Z.setting.cubeSystem G where
  boundary := Z.runData.c.boundaryParams
  K := Z.runData.c.minimiser
  compatible := Z.runData.c.isOfMinimiser_boundaryParams
  Kd := b.Kd
  radii := R
  exponents := PC.admissibleConstants.thresholdData
  steps := (Z.setting.parameterSystem Z.run.x).stepNumbers Z.setting.ref
  Kb := max (Hc.Kb P.K.B₃) 1
  Klr := b.Klr
  ϑf := b.ϑf
  C₃' := b.C₃'
  one_le := b.one_le
  Klr_pos := b.Klr_pos
  ϑf_nonneg := b.ϑf_pos.le
  envelope_nonneg i _ := by
    rw [show Z.setting.cubeSystem.L = L from rfl, Z.setting.εbar_stepNumbers]
    exact mul_nonneg (zero_le_one.trans (le_max_right _ _))
      (AdmissibleConstants.cascadeBackgroundThreshold_pos PC.odd_L.pos (Z.setting.ref_pos i)
        (Z.setting.ref_lt_one i)).le

/-- The two smallness tests on the averages at every order and the condition on
the data of the history (Core `prop:chain-membership`(i)). -/
private theorem eventually_small (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L)
    (B : ℝ) (b : ConstructionBounds) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ),
      2 * ((L : ℝ) ^ 2 *
        (B * couplingThreshold (C.cascadeCoeff * C.A₀) (C.p₀ + C.cascadeExponent + 1) g)) ≤ b.ϑf ∧
      b.Kd.Cd' * (2 * ((L : ℝ) ^ 2 *
        (B * couplingThreshold (C.cascadeCoeff * C.A₀) (C.p₀ + C.cascadeExponent + 1) g))) ≤
          P.K.a₁v ∧
      couplingThreshold (C.cascadeCoeff * C.A₀) (C.p₀ + C.cascadeExponent) g ≤ P.K.a₁v := by
  have h := (((tendsto_couplingThreshold (C.cascadeCoeff * C.A₀)
    (C.p₀ + C.cascadeExponent + 1)).const_mul B).const_mul ((L : ℝ) ^ 2)).const_mul 2
  simp only [mul_zero] at h
  have h' := h.const_mul b.Kd.Cd'
  rw [mul_zero] at h'
  exact (h.eventually (ge_mem_nhds b.ϑf_pos)).and
    ((h'.eventually (ge_mem_nhds P.K.a₁v_pos)).and
      ((tendsto_couplingThreshold (C.cascadeCoeff * C.A₀) (C.p₀ + C.cascadeExponent)).eventually
        (ge_mem_nhds P.K.a₁v_pos)))



/-- The fields of both densities have histories and axial backgrounds.
This is the common input of the two estimates of `prop:chain-membership`(i). -/
private theorem history_and_axial (Z : PC.ChainRunSetting G P eMc O Hc)
    {n : ℕ} (hn : n < Z.k) {t : CoreTerm Z.setting.cubeSystem G (n + 1)}
    (ht : t ∈ Set.range (Z.density (n + 1) hn).term ∪
      Set.range (Z.setting.historyFresh Z.runData Z.run.β Z.run.x hn).term) :
    ∃ F : t.ComponentForm, F.StateLocal ∧ t.HasHistories Z.runData.c ∧
      t.HasAxialBackground Z.runData.c Z.runData.c.𝔱 := by
  rcases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨_, Z.setting.stateLocal_historyForm Z.runData Z.run.β Z.run.x _ hn i,
      Z.setting.hasHistories_historyDensity Z.runData Z.run.β Z.run.x hn i,
      Z.runData.hasAxialBackground_term_run _ _ _ hn i⟩
  · exact ⟨_, Z.runData.stateLocal_freshForm
        (Z.setting.stateLocal_historyForm Z.runData Z.run.β Z.run.x n hn.le) hn _ i,
      Z.runData.hasHistories_fresh
        (Z.setting.stateLocal_historyForm Z.runData Z.run.β Z.run.x n hn.le)
        (Z.setting.hasHistories_historyDensity Z.runData Z.run.β Z.run.x hn.le) _ i,
      Z.runData.hasAxialBackground_term_fresh _ hn _ i⟩

/-- **Membership of backgrounds in the concrete minimiser class** (Core
`def:evaluation-pairs`(i), `prop:history-regular`(ii)). This holds for every
subset of the support at every field of the history with nonvanishing test.
The radii enter only in the bounds for the zero rows. -/
theorem eventually_background_mem_minimisers (C : PreCouplingConstants L)
    (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) (b : ConstructionBounds) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
      (n : ℕ) (hn : n < Z.k), ∀ t ∈ Set.range (Z.density (n + 1) hn).term ∪
        Set.range (Z.setting.historyFresh Z.runData Z.run.β Z.run.x hn).term,
      ∀ y ∈ t.history, t.testFunction Z.runData.c y ≠ 0 →
      ∀ (R : EvaluationRadii) (j : ℕ) (X : Finset (Site Z.scales.size)), X ⊆ t.label.support →
        (PairOn.ofCurrent (Z.scales.spacing 0) Z.runData.c.hG X (t.backgroundConfig y),
          restrict X (t.backgroundField y)) ∈
            (Z.constructionNumbers R b).minimisers t.label.Ω j X := by
  set B := max (Hc.Kb P.K.B₃) 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [C.eventually_forall_chainRunSetting_ref P eMc O Hc
    (eventually_small C P B b)] with γ hsmall hγ Z n hn t ht y hy hχ R j X hx
  obtain ⟨F, hF, hh, hax⟩ := history_and_axial Z hn ht
  have hd := CoreTerm.dataRegular_of_hasHistory hF hh
    (Z.hasRegularHistories.historyRegular Z.isRunData) n.succ_pos
    (fun _ hi ↦ Z.hasRegularHistories.δ_le Z.isRunData hi)
  have hδ : Z.runData.δ (n + 1) ≤ Z.runData.c.a₁v := by
    rw [Z.isRunData.δ_eq, AdmissibleConstants.cascadeThreshold_eq_couplingThreshold
      (Z.setting.ref_pos _) (Z.setting.ref_lt_one _), Z.a₁v_eq]
    exact (hsmall hγ Z _).2.2
  have hcrit := hax.isCritical_background Z.isMinimalOrbit n.succ_pos hδ hd hy hχ
  set ε := (C.toParameterConstants γ hγ).admissibleConstants.cascadeBackgroundThreshold L
    Z.setting.ref
  have hpos (i : ℕ) : 0 < ε i :=
    AdmissibleConstants.cascadeBackgroundThreshold_pos C.odd_L.pos (Z.setting.ref_pos i)
      (Z.setting.ref_lt_one i)
  have heq (i : ℕ) : ε i = couplingThreshold (C.cascadeCoeff * C.A₀)
      (C.p₀ + C.cascadeExponent + 1) (Z.setting.ref i) :=
    AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold (Z.setting.ref_pos i)
      (Z.setting.ref_lt_one i)
  have hnum : Z.runData.HasPreCouplingNumbers P.K eMc O := Z.hasPreCouplingNumbers
  have hp : t.label.LayerPlaquettesLE (t.backgroundField y) (fun i ↦ B * ε i) := by
    refine (t.layerPlaquettesLE_backgroundField hF hh hax
      (Z.hasPlaquetteHistories.historyLayerPlaquettes Z.isRunData) n.succ_pos hy hχ).mono ?_
    intro i _
    rw [hnum.B₃_eq]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos i).le
  refine (Z.constructionNumbers R b).mem_minimisers_of_layerPlaquettesLE Z.isMinimalOrbit
    n.succ_pos ?_ ?_ ?_ hp ?_ ?_ ?_ ?_ ?_ j hx
  · rw [t.backgroundField_eq, restrict_extend]
    exact hcrit.1.1
  · rw [t.backgroundField_eq, restrict_extend]
    exact hcrit.isStationary
  · have ha := Z.runData.c.isOfMinimiser_boundaryParams.isAxialGauge_backgroundField
      Z.isMinimalOrbit n.succ_ne_zero Z.runData.c.𝔱 ((hd y hy hχ).mono hδ)
    have he : Z.runData.c.𝔱 = TransportRule.mean Z.scales Z.runData.c.hr Z.runData.c.hG :=
      hnum.usesMeanTransports
    change t.label.toDomainSeq.IsAxialGauge
      (TransportRule.mean Z.scales Z.runData.c.hr Z.runData.c.hG) Z.runData.c.hr _
    rw [← he, t.backgroundField_eq, hax n.succ_pos y]
    exact ha
  · exact fun _ _ _ _ hil ↦ mul_le_mul_of_nonneg_left
      (Z.hasPlaquetteHistories.2.cascadeBackgroundThreshold_le hil) hB.le
  · intro i hi
    have hL : (2 : ℝ) ≤ (L : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ L := by exact_mod_cast C.three_le_L
      nlinarith
    have hnext : ε (i + 1) ≤ 2 * ε i := by
      rw [heq, heq]
      exact Z.setting.couplingThreshold_ref_succ_le_two_mul
        (mul_nonneg (zero_le_one.trans C.one_le_cascadeCoeff) C.A₀_pos.le)
        (by linarith [C.p₀_nonneg, C.cascadeExponent_pos]) (hi.trans_le hn)
    change B * ε (i + 1) ≤ (L : ℝ) ^ 2 * (B * ε i)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (hnext.trans (mul_le_mul_of_nonneg_right hL (hpos i).le)) hB.le
  · intro i _
    exact (congrArg (B * ·) (Z.setting.εbar_stepNumbers Z.run.x i)).ge
  · have := hpos (n + 1)
    rw [heq]
    exact ⟨by have := Z.setting.cubeSystem.L_pos; rw [← heq]; positivity, (hsmall hγ Z _).1⟩
  · rw [heq]
    exact (hsmall hγ Z _).2.1.trans_eq Z.a₁v_eq.symm



/-- **Core `prop:chain-membership`(i) for the concrete classes**. For small
coupling the background belongs at the smaller radii, on `X ∩ W` for every
domain `X` and at every permitted scale, before and after the operation.
The analytic input for the explicit conditions is `lem:layer-gauge-condition`. -/
theorem eventually_isConstructionPair_background_concrete (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants)
    (hf : 1 ≤ f) (hJ : 1 ≤ CJ) (hc : 0 < cE) (b : ConstructionBounds) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
      (Q : PairSpaceParams N Z.setting.cubeSystem G), Q.β ≤ 1 / 4 →
      P.K.LayerGaugeCondition Q b.Kd eMc →
      ∀ (n : ℕ) (hn : n < Z.k), ∀ t ∈ Set.range (Z.density (n + 1) hn).term ∪
        Set.range (Z.setting.historyFresh Z.runData Z.run.β Z.run.x hn).term,
      ∀ y ∈ t.history, t.testFunction Z.runData.c y ≠ 0 →
      ∀ j ≤ n + 1, ∀ X ∈ Z.setting.cubeSystem.domainSites j,
        IsConstructionPair Q t.label.supportDomains (Z.setting.backgroundRadii hf hJ hc)
          (Z.constructionNumbers (Z.setting.backgroundRadii hf hJ hc) b).classes
          ⊤ .minimiser t.label.Ω j (X ∩ t.label.support)
          (PairOn.ofCurrent (Z.scales.spacing 0) Q.setting.hG _ (t.backgroundConfig y))
          (restrict _ (t.backgroundField y)) 0 ∧
        HasScaledConditions Q t.label.Ω (Z.setting.backgroundRadii hf hJ hc) .minimiser j
          (PairOn.ofCurrent (Z.scales.spacing 0) Q.setting.hG (X ∩ t.label.support)
            (t.backgroundConfig y)) (restrict _ (t.backgroundField y)) 0 := by
  filter_upwards [eventually_background_mem_minimisers C P eMc O Hc b,
    eventually_isConstructionPair_background C hC P eMc O Hc hf hJ hc b.Kd]
    with γ hm he hγ Z Q hβ hG n hn t ht y hy hχ j hj X hX
  exact he hγ Z Q hβ hG n hn t ht y hy hχ j hj X hX _
    (hm hγ Z n hn t ht y hy hχ _ j _ inter_subset_right)

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
