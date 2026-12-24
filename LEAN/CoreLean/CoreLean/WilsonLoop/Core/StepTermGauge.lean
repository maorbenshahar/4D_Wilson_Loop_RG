import CoreLean.WilsonLoop.Core.StepChangeGauge
import CoreLean.WilsonLoop.Core.StepTermDensity

/-!
# The integrand of the new term of a step is gauge covariant

The function under the operation of the new term of a step (`StepIdentitySetting.stepTermIntegrand`;
Core, `lem:step-term`) is a function of the data `V` of the label, the fixed field `F`, the fields
`W` and `V^{out}_n` and the outer variable `A'^{out}`.  A gauge transformation `w` of `T^{(0)}` acts
on them by its values at the points of the lattices, and on `A'^{out}` by `Ad_w`.  If `w` belongs to
the group of the label of the step, the function is invariant, for an integrand `Φ` of the old term
which is: this puts together the covariance of the reference field
(`Core/StepGaugeCovariance.lean`), of the weights (`Core/StepWeightCovariance.lean`) and of the
change of variables (`Core/StepChangeGauge.lean`).

It is the step of an induction by which the terms of a run are invariant under the groups of their
labels (Core, the proofs of `lem:step-term` and `lem:stage-invariance`); the induction needs in
addition the component forms of the terms of the run.

## Main statements

* `HistoryTests.StepIdentitySetting.gauge`: the setting at the transformed data.
* `HistoryTests.StepIdentitySetting.fibreField_gauge`, `.fibreStep_gauge`: the reference field and
  the step of a fibre.
* `HistoryTests.StepIdentitySetting.stepTermIntegrand_gauge`: the integrand of the new term.

## Implementation notes

* The setting at the transformed data takes the reference families there as a hypothesis, as
  `StepIdentitySetting.withData` does; for the settings of a density it is `HasReferenceFamilies`.
* No hypothesis on the plaquette tests is needed: where the tests of `def:step-regions`(i) vanish at
  the reference field of the fibre, so does the integrand.

## References

* Core, `def:step-operation`, `lem:step-term`, `lem:problem-covariance`, `lem:stage-invariance`.
-/

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-! ### The integrand of the new term -/

/-- **The plaquette tests of the cubes of `S_{n+1}` are finite** where the tests of
`def:step-regions`(i) do not vanish.  (The proofs of `lem:old-tests` and of `prop:boundary-change`
contain the same argument; they can use this lemma when their files are next edited.) -/
theorem HistoryTests.test_ne_top_of_plaquetteTestProduct_ne_zero {G : GaugeGroup N}
    [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G) {n : ℕ} {ℓ : Label C n}
    {hk : n < C.k} (σ : ℓ.StepChoice hk) (hε : H.ε (n + 1) ≠ ⊤) {Vn : GField G (C.cellNum n)}
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0)
    {c : (C.s (n + 1) hk).Idx} (hc : c ∈ (C.s (n + 1) hk).inner σ.newS) :
    H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn) ≠ ⊤ := by
  intro htop
  refine H.plaquetteTestProduct_ne_zero_iff.1 hP c
    (ℓ.inner_newS_subset_inner_stepTestRegion σ hc) ?_
  rw [htop, ENNReal.top_div_of_ne_top hε, softChi_top]

namespace HistoryTests.StepIdentitySetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {O : OldTestsConstants} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  (T : H.StepIdentitySetting O K hr hG eMc ℓ hk) {w : Site C.size → G.carrier}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hℓ : ℓ.Separated) (hw : w ∈ ℓ.stepGaugeGroup hk G) {Ω : ℓ.newRegions hk}
  {W : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} {Vout : ℓ.stepOutBonds Ω → G.carrier}

include T in
/-- `ε' ≤ a^v_1` in the setting of a step (`IsC₈Choice.newDataConstant_le_a₁v`). -/
theorem newDataConstant_le_a₁v : H.newDataConstant T.ε ≤ H.cubeTest.a₁v :=
  (T.isOldTestsConstants.isC₈Choice.newDataConstant_le_a₁v T.minimiserSetting.L_eq
    T.hyp.numbers (T.oldTestsParams default)).trans_eq T.minimiserSetting.a₁v_eq.symm

/-- **The hypotheses on the background of the step of a fibre** hold for `W ∈ 𝒲`, on a support
which contains the boundary hull (`oldTestsNewRegular_fibreField`). -/
theorem localisedBackgroundHyp_fibreStep (σ : ℓ.StepChoice hk)
    {W : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    {Vout : ℓ.stepOutBonds σ.region → G.carrier} (hΛ : T.ContainsBoundaryHull σ.region)
    (hW : W ∈ T.regularSet σ.region Vout) :
    (T.fibreStep σ W Vout).LocalisedBackgroundHyp O :=
  { T.oldTestsNewRegular_fibreField σ hW with
    numbers := T.hyp.numbers
    boundaryHull_subset := hΛ }

section Gauge

variable (h : ∀ (Ω : ℓ.newRegions hk) (Vout : ℓ.stepOutBonds Ω → G.carrier),
  H.IsStepReferenceFamily ℓ T.hLR Ω (T.W Ω).sites (T.V.gauge w) T.ε
    (GField.glue (ℓ.stepOutBonds Ω) Vout (C.gaugeAt n hk.le w • T.F)))

/-- **The setting at the transformed data**: the setting `T` with the data `V^w` and the fixed field
`F^w`, for reference families at them. -/
abbrev gauge : H.StepIdentitySetting O K hr hG eMc ℓ hk :=
  T.withData (T.V.gauge w) (C.gaugeAt n hk.le w • T.F) h

/-- The field `V^{out}_n ∪ F` is covariant. -/
theorem outField_gauge :
    (T.gauge h).outField Ω (C.gaugeAt n hk.le w • Vout) =
      C.gaugeAt n hk.le w • T.outField Ω Vout :=
  GField.glue_smul_smul ..

/-- The set `𝒲` is covariant. -/
theorem smul_mem_regularSet_gauge_iff :
    C.gaugeAt (n + 1) hk w • W ∈ (T.gauge h).regularSet Ω (C.gaugeAt n hk.le w • Vout) ↔
      W ∈ T.regularSet Ω Vout := by
  rw [regularSet, outField_gauge]
  exact H.smul_mem_stepRegularSet_iff ℓ T.hLR Ω (T.W Ω).sites T.V w

include hℓ hw

/-- **The reference field of the fibre is covariant**, for `W ∈ 𝒲`. -/
theorem fibreField_gauge (hW : W ∈ T.regularSet Ω Vout) :
    (T.gauge h).fibreField Ω (C.gaugeAt (n + 1) hk w • W)
        ((T.gauge h).outField Ω (C.gaugeAt n hk.le w • Vout)) =
      C.gaugeAt n hk.le w • T.fibreField Ω W (T.outField Ω Vout) := by
  have h0 := H.stepField_gauge
    (T.minimiserSetting.minimiserHyp T.minimiserSetting.eMc_le_eM _
      (T.W Ω)).toMinimiserUniquenessHyp T.newDataConstant_le_a₁v hℓ hw hW T.g 0
  rw [map_zero] at h0
  rw [outField_gauge]
  exact h0

/-- **The step of the fibre at the transformed data** is the step with the transformed data and
the transformed reference field. -/
theorem fibreStep_gauge (σ : ℓ.StepChoice hk)
    {W : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    {Vout : ℓ.stepOutBonds σ.region → G.carrier} (hW : W ∈ T.regularSet σ.region Vout) :
    (T.gauge h).fibreStep σ (C.gaugeAt (n + 1) hk w • W) (C.gaugeAt n hk.le w • Vout) =
      (T.fibreStep σ W Vout).withData (T.V.gauge w)
        (C.gaugeAt n hk.le w • T.fibreField σ.region W (T.outField σ.region Vout)) :=
  congrArg ((T.gauge h).toBoundaryChangeStep σ) (T.fibreField_gauge hℓ hw h hW)

section FibreStep

variable (σ : ℓ.StepChoice hk) {Λ : Finset (C.r (n + 1) hk).Idx}
  {W : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
  {Vout : ℓ.stepOutBonds σ.region → G.carrier} (hΛ : T.ContainsBoundaryHull σ.region)
  (hW : W ∈ T.regularSet σ.region Vout) (Aout : σ.outerBonds Λ → LieSpace H.cubeTest.hG)
include hΛ hW

/-- The set `𝒜'_out` of the step of the fibre is covariant. -/
theorem lieAd_mem_outerPreDomain_fibreStep_iff :
    (C.unitGaugeAt n hk w).lieAd _ _ Aout ∈
        ((T.gauge h).fibreStep σ (C.gaugeAt (n + 1) hk w • W)
          (C.gaugeAt n hk.le w • Vout)).outerPreDomain Λ ↔
      Aout ∈ (T.fibreStep σ W Vout).outerPreDomain Λ := by
  rw [T.fibreStep_gauge hℓ hw h σ hW]
  exact (T.fibreStep σ W Vout).lieAd_mem_outerPreDomain_iff T.minimiserSetting
    T.isOldTestsConstants (T.localisedBackgroundHyp_fibreStep σ hΛ hW) hℓ hw

/-- The outer factor of a region at the step of the fibre is invariant. -/
theorem regionOuterFactor_fibreStep_gauge
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region)
      (T.fibreField σ.region W (T.outField σ.region Vout)) ≠ 0)
    (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx) (ρ : ℝ) :
    ((T.gauge h).fibreStep σ (C.gaugeAt (n + 1) hk w • W)
        (C.gaugeAt n hk.le w • Vout)).regionOuterFactor Λ t t' X R ρ
          ((C.unitGaugeAt n hk w).lieAd _ _ Aout) =
      (T.fibreStep σ W Vout).regionOuterFactor Λ t t' X R ρ Aout := by
  rw [T.fibreStep_gauge hℓ hw h σ hW]
  exact (T.fibreStep σ W Vout).regionOuterFactor_gauge T.minimiserSetting T.isOldTestsConstants
    (T.localisedBackgroundHyp_fibreStep σ hΛ hW) hℓ hw
    (fun _ hc ↦ H.test_ne_top_of_plaquetteTestProduct_ne_zero σ T.hyp.numbers.ε_succ_ne_top hP hc)
    t t' X R ρ Aout

/-- The integral over the inner variable at the step of the fibre is invariant. -/
theorem regionInnerIntegral_fibreStep_gauge (t : ℝ≥0∞)
    {f f' : (ℓ.stepUnitBonds σ → LieSpace H.cubeTest.hG) → E}
    (hf : ∀ A, f' ((C.unitGaugeAt n hk w).lieAd _ _ A) = f A) :
    ((T.gauge h).fibreStep σ (C.gaugeAt (n + 1) hk w • W)
        (C.gaugeAt n hk.le w • Vout)).regionInnerIntegral Λ t f'
          ((C.unitGaugeAt n hk w).lieAd _ _ Aout) =
      (T.fibreStep σ W Vout).regionInnerIntegral Λ t f Aout := by
  rw [T.fibreStep_gauge hℓ hw h σ hW]
  exact (T.fibreStep σ W Vout).regionInnerIntegral_gauge T.minimiserSetting T.isOldTestsConstants
    (T.localisedBackgroundHyp_fibreStep σ hΛ hW) hℓ hw t hf Aout

end FibreStep

/-- The integrand over the inner variable is covariant, for `W ∈ 𝒲`. -/
theorem indicator_fluctFactor_gauge (hW : W ∈ T.regularSet Ω Vout)
    {Φ Φ' : GField G (C.cellNum n) → E}
    (hΦ : ∀ F : GField G (C.cellNum n), Φ' (C.gaugeAt n hk.le w • F) = Φ F) (a : ℝ)
    (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) :
    (fluctDomain H.cubeTest.hG T.g a).indicator (fun A ↦ (T.gauge h).fluctFactor Ω Φ' A
        (C.gaugeAt (n + 1) hk w • W) ((T.gauge h).outField Ω (C.gaugeAt n hk.le w • Vout)))
          ((C.unitGaugeAt n hk w).lieAd _ _ A) =
      (fluctDomain H.cubeTest.hG T.g a).indicator
        (fun A ↦ T.fluctFactor Ω Φ A W (T.outField Ω Vout)) A := by
  classical
  have h1 := H.stepFluctFactor_gauge
    (T.minimiserSetting.minimiserHyp T.minimiserSetting.eMc_le_eM _
      (T.W Ω)).toMinimiserUniquenessHyp
    (fun c ↦ (T.minimiserSetting.minimiserHyp_cubeSeq c).toMinimiserUniquenessHyp)
    T.newDataConstant_le_a₁v hℓ hw hW T.g hΦ A
  rw [outField_gauge, Set.indicator_apply, Set.indicator_apply]
  simp only [GaugeTransform.lieAd_mem_fluctDomain_iff]
  exact ite_congr rfl (fun _ ↦ h1) fun _ ↦ rfl

/-- **The function under the operation of the new term is gauge covariant** (Core, `lem:step-term`
and its proof, `lem:stage-invariance`, `lem:problem-covariance`): for a gauge transformation `w` of
`T^{(0)}` in the group of the label of the step, transforming the data `V` of the label, the fixed
field, the field `V^{out}_n`, the field `W` and the outer variable, the last by `Ad_w`, does not
change it, for an old integrand `Φ` which is transformed with them. -/
theorem stepTermIntegrand_gauge (hΛ : T.ContainsBoundaryHull Ω)
    (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx)
    {Φ Φ' : GField G (C.cellNum n) → E}
    (hΦ : ∀ F : GField G (C.cellNum n), Φ' (C.gaugeAt n hk.le w • F) = Φ F)
    (Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) :
    (T.gauge h).stepTermIntegrand Ω R t' Λ Φ' (C.gaugeAt (n + 1) hk w • W)
        (C.gaugeAt n hk.le w • Vout) ((C.unitGaugeAt n hk w).lieAd _ _ Aout) =
      T.stepTermIntegrand Ω R t' Λ Φ W Vout Aout := by
  by_cases hW : W ∈ T.regularSet Ω Vout
  swap
  · rw [stepTermIntegrand_of_notMem_regularSet hW, stepTermIntegrand_of_notMem_regularSet
      (mt (T.smul_mem_regularSet_gauge_iff h).1 hW)]
  by_cases hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω)
      (T.fibreField Ω W (T.outField Ω Vout)) = 0
  · rw [stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero hP,
      stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero]
    rw [T.fibreField_gauge hℓ hw h hW]
    exact (H.plaquetteTestProduct_gauge ..).trans hP
  have hpre := T.lieAd_mem_outerPreDomain_fibreStep_iff hℓ hw h (.ofCascade Ω R Λ) hΛ hW Aout
  by_cases hA : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) W Vout).outerPreDomain Λ
  swap
  · exact (stepTermIntegrand_of_notMem_outerPreDomain (mt hpre.1 hA)).trans
      (stepTermIntegrand_of_notMem_outerPreDomain hA).symm
  refine (stepTermIntegrand_of_mem ((T.smul_mem_regularSet_gauge_iff h).2 hW)
    (hpre.2 hA)).trans ((?_ : _ = _).trans (stepTermIntegrand_of_mem hW hA).symm)
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · rw [outField_gauge]
    exact H.stepOuterWeight_gauge (T.minimiserSetting.minimiserHyp T.minimiserSetting.eMc_le_eM _
      (T.W Ω)).toMinimiserUniquenessHyp T.newDataConstant_le_a₁v hℓ hw hW T.g
  · exact T.regionOuterFactor_fibreStep_gauge hℓ hw h (.ofCascade Ω R Λ) hΛ hW Aout hP ..
  · exact T.regionInnerIntegral_fibreStep_gauge hℓ hw h (.ofCascade Ω R Λ) hΛ hW Aout _
      (T.indicator_fluctFactor_gauge hℓ hw h hW hΦ _)

end Gauge

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean
