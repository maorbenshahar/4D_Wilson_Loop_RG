import CoreLean.WilsonLoop.Core.StepInnerOuterIntegral
import CoreLean.WilsonLoop.Core.StepBoundaryChange
import CoreLean.WilsonLoop.Core.LocalisedBackgroundStep
import CoreLean.WilsonLoop.Core.LabelBoundaryCovariance
import CoreLean.WilsonLoop.Core.StepChangeMeasurability
import CoreLean.WilsonLoop.Core.StepGaugeCovariance
import CoreLean.WilsonLoop.Core.BoundaryChangeGauge
import CoreLean.WilsonLoop.Core.StepWeightCovariance
import CoreLean.WilsonLoop.Core.FluctuationAd
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.DetConj

/-!
# The change of variables of a step is gauge covariant

The change of variables `Ψ_{n+1}` of a step (Core, `prop:boundary-change`) reads the data `V` of the
label and the field `V_n` through the background `U_{n+1}`: by the boundary field `𝐇^{(n)}` and the
localised field `V^{(n)}_𝖸`.  A gauge transformation `w` in the group of the label of the step
(`Label.stepGaugeGroup`) preserves the axial gauges, so that the three fields are covariant.  Hence
`Ψ_{n+1}` at the transformed data commutes with `Ad_w`, its domain `𝒜'` is transformed by `Ad_w`,
its Jacobian and the local deviation tests are invariant, and so are the two factors of the term of
a region: the outer factor and the integral over the inner variable, the latter as `Ad_w` preserves
the Lebesgue measure.

The step at the transformed data is `BoundaryChangeStep.withData` at `V^w` and `V_n^w`.

## Main statements

* `HistoryTests.BoundaryChangeStep.background_gauge`, `.boundaryField_gauge`,
  `.localisedField_gauge`: the fields of the step.
* `HistoryTests.BoundaryChangeStep.change_gauge`, `.lieAd_mem_stepPreDomain_iff`,
  `.det_fderiv_change_gauge`: the change of variables, its domain and its Jacobian.
* `HistoryTests.BoundaryChangeStep.localDeviationProduct_gauge`, `.regionChangeWeight_gauge`: the
  local tests and the weight of a region.
* `HistoryTests.BoundaryChangeStep.regionOuterFactor_gauge`, `.regionInnerIntegral_gauge`: the two
  factors of the term of a region.

## References

* Core, `def:boundary-field`, `lem:boundary-covariance`, `prop:boundary-change`,
  `def:step-operation`, `lem:step-term`, `lem:stage-invariance`.
-/

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-- **The data after a step are covariant**: the average `M(V_n)` is. -/
theorem Data.afterStep_gauge {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k) (V : Data G S)
    (Vn : GField G (S.cellNum n)) (w : Site S.size → G.carrier) :
    Data.afterStep hr n hn (V.gauge w) (S.gaugeAt n (by omega) w • Vn) =
      (Data.afterStep hr n hn V Vn).gauge w := by
  rw [Data.afterStep, stepAverage_gaugeAt_smul, Data.withStep_gauge, Data.afterStep]

namespace HistoryTests.BoundaryChangeStep

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {O : OldTestsConstants} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) {w : Site C.size → G.carrier}

/-- The data of the localised minimiser of a step are regular, at the numbers of the boundary field
(`isRegularData_mixedData`). -/
theorem isRegularData_boundaryData (hS : H.MinimiserSetting K hr hG eMc)
    (hO : K.IsOldTestsConstants hr hG eMc O) (hB : S.LocalisedBackgroundHyp O) :
    IsRegularData S.P.hr ((ℓ.step σ S.hLR).boundarySeq S.P n hk)
      ((ℓ.step σ S.hLR).boundaryRegion n) ((ℓ.step σ S.hLR).boundaryData S.P n hk S.background)
      S.P.a₁v := by
  have key : ∀ Q : CubeTestParams C G, Q = H.cubeTest →
      IsRegularData Q.hr ((ℓ.step σ S.hLR).boundarySeq S.P n hk)
        ((ℓ.step σ S.hLR).boundaryRegion n)
        (mixedData C.toScales Q.hr ((ℓ.step σ S.hLR).Ω (n + 1)) n hk
          (fieldAverage C.toScales Q.hr (n + 1) hk S.background)
          (fieldAverage C.toScales Q.hr n hk.le S.background)) Q.a₁v := by
    rintro Q rfl
    exact S.isRegularData_mixedData hS hO hB
  exact key _ S.toCubeTestParams_eq

section Fields

variable (hS : H.MinimiserSetting K hr hG eMc) (hO : K.IsOldTestsConstants hr hG eMc O)
  (hB : S.LocalisedBackgroundHyp O) (hℓ : ℓ.Separated) (hw : w ∈ ℓ.stepGaugeGroup hk G)
include hS hO hB hℓ hw

/-- **The background `U_{n+1}` of the step is covariant.** -/
theorem background_gauge :
    H.stepMinimiser ℓ σ S.hLR S.W.sites (S.V.gauge w) (C.gaugeAt n hk.le w • S.Vn) =
      S.background.gauge w := by
  have hU := (hS.minimiserHyp hS.eMc_le_eM _ S.W).toMinimiserUniquenessHyp
  rw [stepMinimiser, Data.afterStep_gauge]
  refine DomainSeq.stepBackgroundField_gauge hU.two_mul_L_le hU.containsLayerBlocks
    hU.containsΩOneBonds hU.minimalOrbit hU.a₁v_nonneg
    (IsRegularData.mono hB.isRegularData (hS.newDataConstant_le_a₁v hO hB)) w
    fun _ hF ↦ Label.isAxialGauge_gauge (Label.step_separated σ S.hLR hℓ)
      (by rwa [Label.gaugeGroup_step]) hF

/-- **The boundary field of the step is covariant** (Core, `lem:boundary-covariance`(i)). -/
theorem boundaryField_gauge (b : Fin 4 × Site (C.cellNum n)) :
    H.stepBoundaryChangeField S.P ℓ σ S.hLR S.W.sites (S.V.gauge w) (C.gaugeAt n hk.le w • S.Vn) b =
      adIsometry S.P.hG (C.gaugeAt n hk.le w b.2).2 (S.boundaryField b) := by
  rw [stepBoundaryChangeField, S.background_gauge hS hO hB hℓ hw]
  by_cases hb : b ∈ S.boundaryBonds
  · have hM := hS.minimiserHyp_boundarySeq (ℓ.step σ S.hLR) le_rfl (hnk := hk) S.toCubeTestParams_eq
    rw [Label.stepBoundaryFieldLie, Label.stepBoundaryField_fineBond hb,
      Label.covariantBoundaryField_gauge hM.two_mul_L_le hM.containsLayerBlocks
        hM.containsΩOneBonds hM.minimalOrbit hM.a₁v_nonneg hM.a₀v_nonneg hM.a₀v_le
        (S.isRegularData_boundaryData hS hO hB) w b, BoundaryChangeStep.boundaryField,
      stepBoundaryChangeField, Label.stepBoundaryFieldLie, Label.stepBoundaryField_fineBond hb]
    exact LieSpace.proj_Ad _ _
  · rw [Label.stepBoundaryFieldLie_of_notMem hb, BoundaryChangeStep.boundaryField,
      stepBoundaryChangeField, Label.stepBoundaryFieldLie_of_notMem hb, map_zero]

/-- **The localised field `V^{(n)}_𝖸` of the step is covariant.** -/
theorem localisedField_gauge :
    H.stepLocalisedField S.P ℓ σ S.hLR S.W.sites (S.V.gauge w) (C.gaugeAt n hk.le w • S.Vn) =
      C.gaugeAt n hk.le w • S.localisedField := by
  have hM := hS.minimiserHyp_boundarySeq (ℓ.step σ S.hLR) le_rfl (hnk := hk) S.toCubeTestParams_eq
  have hw' : w ∈ (ℓ.step σ S.hLR).gaugeGroup G := by rwa [Label.gaugeGroup_step]
  rw [stepLocalisedField, S.background_gauge hS hO hB hℓ hw]
  refine (DomainSeq.localisedField_gauge
    (fun z ↦ w ((ℓ.step σ S.hLR).toDomainSeq.stepCentre n hk z))
    (Label.localisedMinimiser_gauge hM.two_mul_L_le hM.containsLayerBlocks
      hM.containsΩOneBonds hM.minimalOrbit hM.a₁v_nonneg hM.a₀v_nonneg hM.a₀v_le
      (S.isRegularData_boundaryData hS hO hB) w) fun _ hb ↦
        Label.background_boundaryData_gauge_of_notMem S.background w hb).trans ?_
  -- `w` is constant on the blocks of the scale `n + 1` in `Ω_{n+1}`
  refine congrArg (fun u ↦ S.localisedField.gauge u) (funext fun y ↦ ?_)
  by_cases hy : (C.cells n hk.le).centre y ∈ (ℓ.step σ S.hLR).toDomainSeq.Ω (n + 1)
  · rw [DomainSeq.stepCentre_of_mem hy]
    exact Label.gaugeGroup_apply_centre_of_Ω (Label.step_separated σ S.hLR hℓ) hw'
      n.lt_succ_self hy
  · rw [DomainSeq.stepCentre_of_notMem hy]
    exact congrArg (fun z ↦ w ((C.cells n hk.le).centre z)) (cubeOf_centre (g := C.cells n hk.le) y)

/-- **The change of variables `Ψ_{n+1}` of the step commutes with `Ad_w`** (Core,
`def:boundary-field`(iv)), as its boundary field is covariant. -/
theorem change_gauge (A : S.unitBonds → LieSpace S.P.hG) :
    H.stepChange S.P ℓ σ S.hLR S.W.sites (S.V.gauge w) (C.gaugeAt n hk.le w • S.Vn) S.g
        ((C.unitGaugeAt n hk w).lieAd _ _ A) =
      (C.unitGaugeAt n hk w).lieAd _ _ (S.change A) := by
  funext t
  have hb : H.stepBoundaryChangeField S.P ℓ σ S.hLR S.W.sites (S.V.gauge w)
      (C.gaugeAt n hk.le w • S.Vn) (C.bondOfUnitBond n hk S.unitBonds t) =
      adIsometry S.P.hG (C.unitGaugeAt n hk w t.1.2).2
        (S.boundaryField (C.bondOfUnitBond n hk S.unitBonds t)) :=
    S.boundaryField_gauge hS hO hB hℓ hw (C.bondOfUnitBond n hk S.unitBonds t)
  rw [stepChange, Scales.stepBoundaryChange, boundaryChange_apply, GaugeTransform.lieAd_apply,
    GaugeTransform.lieAd_apply, BoundaryChangeStep.change, stepChange, Scales.stepBoundaryChange,
    boundaryChange_apply]
  exact boundaryBondMap_adIsometry (C.unitGaugeAt n hk w t.1.2).2 S.g (H.ϑ n).toReal
    (C.bondOfUnitBond n hk S.unitBonds ⁻¹' S.boundaryBonds)
    (C.bondOfUnitBond n hk S.unitBonds ⁻¹' ↑(C.fluctTestBonds hk σ.region)) t
    (H := fun t ↦ S.boundaryField (C.bondOfUnitBond n hk S.unitBonds t))
    (H' := fun t ↦ H.stepBoundaryChangeField S.P ℓ σ S.hLR S.W.sites (S.V.gauge w)
      (C.gaugeAt n hk.le w • S.Vn) (C.bondOfUnitBond n hk S.unitBonds t)) (fun _ ↦ hb) (A t)

variable {Λ : Finset (C.r (n + 1) hk).Idx}

/-- **The set `𝒜'` is covariant.** -/
theorem lieAd_mem_stepPreDomain_iff {A : S.unitBonds → LieSpace S.P.hG} :
    (C.unitGaugeAt n hk w).lieAd _ _ A ∈
        H.stepPreDomain S.P ℓ σ S.hLR S.W.sites (S.V.gauge w) (C.gaugeAt n hk.le w • S.Vn) S.g ↔
      A ∈ S.preDomain := by
  rw [stepPreDomain_eq, preDomain, stepPreDomain_eq]
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, GaugeTransform.norm_val_lieAd,
    S.change_gauge hS hO hB hℓ hw, GaugeTransform.lieAd_mem_boundaryDomain_iff]

/-- **The set `𝒜'_out` is covariant.** -/
theorem lieAd_mem_outerPreDomain_iff {Aout : σ.outerBonds Λ → LieSpace S.P.hG} :
    (C.unitGaugeAt n hk w).lieAd _ _ Aout ∈
        (S.withData (S.V.gauge w) (C.gaugeAt n hk.le w • S.Vn)).outerPreDomain Λ ↔
      Aout ∈ S.outerPreDomain Λ := by
  have h := S.lieAd_mem_stepPreDomain_iff hS hO hB hℓ hw
    (A := extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout)
  rwa [← extendFluct_lieAd] at h

/-- **The outer field is covariant.** -/
theorem outerField_gauge (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    (S.withData (S.V.gauge w) (C.gaugeAt n hk.le w • S.Vn)).outerField Λ
        ((C.unitGaugeAt n hk w).lieAd _ _ Aout) =
      (C.unitGaugeAt n hk w).lieAd _ _ (S.outerField Λ Aout) := by
  have h := S.change_gauge hS hO hB hℓ hw
    (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout)
  rw [← extendFluct_lieAd] at h
  exact funext fun u ↦ congrFun h _

/-- **The Jacobian `|det DΨ_{n+1}|` is invariant.** -/
theorem det_fderiv_change_gauge (A : S.unitBonds → LieSpace S.P.hG) :
    (fderiv ℝ (H.stepChange S.P ℓ σ S.hLR S.W.sites (S.V.gauge w) (C.gaugeAt n hk.le w • S.Vn) S.g)
        ((C.unitGaugeAt n hk w).lieAd _ _ A)).det = (fderiv ℝ S.change A).det :=
  ((C.unitGaugeAt n hk w).lieAd S.P.hG S.unitBonds).toContinuousLinearEquiv
    |>.det_fderiv_of_comp_eventuallyEq_comp (.of_forall (S.change_gauge hS hO hB hℓ hw))

variable (hT : ∀ c ∈ S.testCubes,
  H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk S.Vn) ≠ ⊤)
include hT

/-- **The local tests of the deviation are invariant** (Core, `eq:local-deviation-test`). -/
theorem localDeviationProduct_gauge {A A' : Fin 4 × Site (C.cellNum n) → LieSpace S.P.hG}
    (hA : ∀ b, A' b = adIsometry S.P.hG (C.gaugeAt n hk.le w b.2).2 (A b)) :
    localDeviationProduct hk H.κs (H.ϑ n) S.g A'
        (H.stepLocalisedField S.P ℓ σ S.hLR S.W.sites (S.V.gauge w) (C.gaugeAt n hk.le w • S.Vn))
        (fun c ↦ H.stepReferenceField n hk c (C.gaugeAt n hk.le w • S.Vn)) S.testCubes =
      localDeviationProduct hk H.κs (H.ϑ n) S.g A S.localisedField S.referenceField
        S.testCubes := by
  rw [S.localisedField_gauge hS hO hB hℓ hw]
  refine prod_congr rfl fun c hc ↦ congrArg (fun t ↦ softChi H.κs (t / (2 * H.ϑ n))) ?_
  obtain ⟨P, hP⟩ := Label.exists_subset_D₃ σ.region
  have hc' : c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P) := by
    have := σ.newS_subset_region (mem_inner.1 hc ((C.s (n + 1) hk).centre_mem_sites c))
    rw [mem_unionSites, cubeOf_centre_eq_parent (C.s_side_dvd_r hk)] at this
    exact mem_refine.2 (hP this)
  rw [localDeviationTest, fluctuatedField_smul _ _ hA, stepReferenceField,
    CubeTestParams.cubeReferenceField_stepAverage_smul
      (hS.minimiserHyp_cubeSeq c).toMinimiserUniquenessHyp (hT c hc)]
  exact cubeDeviation_smul _ _ fun b hb z hz ↦ Label.isStepConstant_gaugeAt hw z
    (Label.centre_mem_gaugeRegion_of_mem_deviationBonds hc' hb hz)

/-- **The weight of a region is invariant** (Core, `def:step-operation`). -/
theorem regionChangeWeight_gauge (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx)
    {A A' : Fin 4 × Site (C.cellNum n) → LieSpace S.P.hG}
    (hA : ∀ b, A' b = adIsometry S.P.hG (C.gaugeAt n hk.le w b.2).2 (A b)) :
    (S.withData (S.V.gauge w) (C.gaugeAt n hk.le w • S.Vn)).regionChangeWeight t t' X R Λ A' =
      S.regionChangeWeight t t' X R Λ A := by
  rw [regionChangeWeight_withData, S.localDeviationProduct_gauge hS hO hB hℓ hw hT hA,
    fluctMagnitude_congr_adIsometry S.g _ hA]
  rfl

/-- **The factor of the term of a region which reads only the outer variable is invariant** (Core,
`def:step-operation`, `eq:step-operation`). -/
theorem regionOuterFactor_gauge (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx) (ρ : ℝ)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    (S.withData (S.V.gauge w) (C.gaugeAt n hk.le w • S.Vn)).regionOuterFactor Λ t t' X R ρ
        ((C.unitGaugeAt n hk w).lieAd _ _ Aout) = S.regionOuterFactor Λ t t' X R ρ Aout := by
  have h1 := S.regionChangeWeight_gauge hS hO hB hℓ hw hT (Λ := Λ) t t'
    (X \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) R
    (Scales.fluctOnBonds_lieAd (hn := hk) w Aout)
  have h2 := S.det_fderiv_change_gauge hS hO hB hℓ hw
    (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout)
  have h3 := S.change_gauge hS hO hB hℓ hw
    (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout)
  rw [regionOuterFactor_withData, extendFluct_lieAd, h1, h2, h3, regionOuterFactor]
  classical
  refine congrArg _ ?_
  have h4 : (fun u ↦ (C.unitGaugeAt n hk w).lieAd _ _
      (S.change (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout))
        (bondInclusion (σ.outerBonds_subset_stepUnitBonds Λ) u)) =
      (C.unitGaugeAt n hk w).lieAd _ _ (S.outerField Λ Aout) := rfl
  rw [h4, Set.indicator_apply, Set.indicator_apply]
  simp only [GaugeTransform.lieAd_mem_fluctDomain_iff, Pi.one_apply]

omit hT in
/-- **The integral over the inner variable is invariant** (Core, `def:step-operation`), for
functions `f`, `f'` of the fluctuation with `f' (Ad_w A) = f A`: `Ad` preserves the Lebesgue
measure (`measurePreserving_lieAd`). -/
theorem regionInnerIntegral_gauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℝ≥0∞)
    {f f' : (S.unitBonds → LieSpace S.P.hG) → E}
    (hf : ∀ A, f' ((C.unitGaugeAt n hk w).lieAd _ _ A) = f A)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    (S.withData (S.V.gauge w) (C.gaugeAt n hk.le w • S.Vn)).regionInnerIntegral Λ t f'
        ((C.unitGaugeAt n hk w).lieAd _ _ Aout) = S.regionInnerIntegral Λ t f Aout := by
  rw [regionInnerIntegral, regionInnerIntegral, S.outerField_gauge hS hO hB hℓ hw,
    ← ((C.unitGaugeAt n hk w).measurePreserving_lieAd (hG := S.P.hG)
      (T := σ.innerBonds Λ)).integral_comp (GaugeTransform.measurableEmbedding_lieAd _)]
  refine integral_congr_ae (ae_of_all _ fun Ain ↦ ?_)
  dsimp only
  rw [Label.StepChoice.innerOuterFluct_lieAd, Label.StepChoice.innerOuterFluct_lieAd, hf]
  exact congrArg (fun a ↦ fluctPassProduct hk t a _ • _)
    (Scales.fluctMagnitude_fluctOnBonds_lieAd (hn := hk) S.g w _)

end Fields

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean
