import CoreLean.WilsonLoop.Core.AxialMinimiserCovariance
import CoreLean.WilsonLoop.Core.BoundaryChangeRegion
import CoreLean.WilsonLoop.Core.StepIdentity

/-!
# The step identity and the change of variables at the boundary

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:step-term`, "The change of
variables") follows `eq:step-identity` (`thm:step-identity`) by `eq:boundary-change-identity`
(`prop:boundary-change`) at each region `Ω_{n+1}`, set `𝖱`, field `V^{out}_n` and field `W`: the
integral over the fluctuation `A` becomes an integral over the variable `A'` of the change of
variables `Ψ_{n+1}`.  This file makes that composition.

* The field `eq:step-field` (`HistoryTests.stepField`) has the properties which the proposition
  reads (`HistoryTests.IsStepField`): its average is `(W, M(V^{out}_n))`
  (`thm:fluctuation-coordinates`(i)), it is `e^{i g_n A(b)} V^{(n)}(b)` on `𝖲`, and `V^{out}_n` off
  `𝖻(Ω_{n+1})`.
* The step of the proposition (`HistoryTests.BoundaryChangeStep`) is built from the setting of the
  theorem, at the reference field `V_n` of the fibre (the field `eq:step-field` at `A = 0`).

## Main definitions

* `CoreLean.WilsonLoop.HistoryTests.MinimiserSetting.boundaryParams`: the numbers of the boundary
  field in the setting of `thm:minimiser`, which are those of the tests.
* `CoreLean.WilsonLoop.HistoryTests.StepIdentitySetting.toBoundaryChangeStep`: the data of the
  step of `prop:boundary-change` at a choice and a field `V_n`.
* `HistoryTests.StepIdentitySetting.fibreField`: the field `eq:step-field` at `A = 0`, the
  reference field of the fibre of `(V^{out}_n, W)`.
* `HistoryTests.StepIdentitySetting.fluctFactor`: the factor `stepFluctFactor` (`StepIdentity.lean`)
  in the setting: the function `F` of `eq:boundary-change-identity`.
* `HistoryTests.StepIdentitySetting.changeTerm`: a term of `eq:step-identity` after the change of
  variables, the right side of `eq:boundary-change-identity` at the reference field of the fibre.

## Main statements

* `HistoryTests.stepAverage_stepField`: `M(V_n) = (W, M(V^{out}_n))` at the field `eq:step-field`.
* `HistoryTests.isRegularData_stepNewData_iff`, `HistoryTests.stepNewData_eqOnProblem`: the
  regularity of the data `stepNewData` and the data where the problem of the new sequence reads them
  do not change with `V^{out}_n` on `𝖻(Ω_{n+1})`.
* `HistoryTests.stepEvaluationFieldAt_congr`: `V^{(n)}_W` reads `V^{out}_n` only.
* `HistoryTests.afterStep_stepField`, `HistoryTests.isRegularData_afterStep_stepField`: at the
  field `eq:step-field` the data of the new sequence are `stepNewData` at `W`, regular for `W ∈ 𝒲`;
  `StepIdentitySetting.oldTestsNewRegular_fibreField`: the regularity of `prop:boundary-change` at
  the reference field of the fibre.
* `HistoryTests.stepEvaluationField_stepField`: the field `V^{(n)}` of the step at the field
  `eq:step-field` is `V^{(n)}_W`.
* `HistoryTests.stepField_isStepField`: the field `eq:step-field` has the properties of
  `HistoryTests.IsStepField` at the reference field of the fibre.
* `HistoryTests.StepIdentitySetting.changeIntegral_setFail`,
  `StepIdentitySetting.regionChangeIntegral_setFail`: the right side of
  `eq:boundary-change-identity` and the integral of a region `Λ` (`Core/BoundaryChangeRegion.lean`)
  at the step of a choice read its failing bonds only through `Λ_{n+1}`.
* `HistoryTests.StepIdentitySetting.boundaryChangeParams`,
  `StepIdentitySetting.hyp_toBoundaryChangeStep`: the hypotheses of `prop:boundary-change` on the
  parameters in the setting, and at the step of a term and the reference field of its fibre.
* `HistoryTests.StepIdentitySetting.integral_fluctIntegrand_eq`: the integral over `A` of a term
  of `eq:step-identity` is the right side of `eq:boundary-change-identity` (`changeTerm`);
  `StepIdentitySetting.integrand_eq_changeTerm` is the same under the outer factors.

## Implementation notes

* **The reference field.**  `prop:boundary-change` is stated at a field `V_n`, through the minimal
  configuration `U_{n+1}` of the data of `lem:old-tests`(ii) at `V_n`.  In the fibre of
  `(V^{out}_n, W)` these data do not depend on the field (`stepEvaluationFieldAt_congr`), and the
  composition takes the field `eq:step-field` at `A = 0`, whose `V^{(n)}` is `V^{(n)}_W`
  (`stepEvaluationField_stepField`).
* **The regularity at the reference field.**  The hypotheses of the proposition
  (`BoundaryChangeHyp`) include the regularity of the data of the new sequence at this field
  (`OldTestsNewRegular`), the regularity which the Core's proofs of `lem:old-tests`(iii) and of the
  proposition use (the Core says so in the proof of `lem:step-term`).  In the fibre of
  `(V^{out}_n, W)` the new data at the reference field are those of `W`
  (`afterStep_stepField`), and their regularity is `W ∈ 𝒲`
  (`StepIdentitySetting.oldTestsNewRegular_fibreField`); the hypotheses of the lemma on the
  support and the numbers (`OldTestsParams`) do not read the field, and the setting takes them at
  every choice (`StepIdentitySetting.oldTestsParams`, `StepIdentitySetting.boundaryChangeParams`).

## References

* Core, `thm:step-identity`, `prop:boundary-change`, `lem:step-term` and its proof,
  `thm:fluctuation-coordinates`(i), `def:step-operation`.
-/

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)

/-! ### The numbers of the boundary field in the setting of `thm:minimiser` -/

namespace MinimiserSetting

variable {H} [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ}

/-- **The numbers of the boundary field in the setting of `thm:minimiser`** (Core,
`def:boundary-field`): those of the tests, with their transport rule; `M ≥ L² M_c`
(`MinimiserSetting.eMc_add_two_le`), and `M₁ ≤ M_c` by `R₂ M₁ ≤ M_c`. -/
@[simps toCubeTestParams 𝔱]
def boundaryParams (hS : H.MinimiserSetting K hr hG eMc) : BoundaryParams C G where
  toCubeTestParams := H.cubeTest
  𝔱 := H.𝔱
  eMc_add_two_le := hS.cubeTest_eq ▸ hS.eMc_add_two_le
  M₁_le := hS.cubeTest_eq ▸ (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hS.R₂_mul_M₁_le

end MinimiserSetting

/-! ### The average of the field `eq:step-field` -/

section StepField

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {Ω : ℓ.newRegions hk} {W : Finset (Site C.size)} {V : Data G C.toScales} {ε a g : ℝ}
  {Vo : GField G (C.cellNum n)} {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier}
  {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}

/-- **The average `M(V_n)` off `𝖼(Ω_{n+1})` reads `V_n` off `𝖻(Ω_{n+1})` only** (Core,
`lem:average`(ii)): the region `Ω_{n+1}` is a union of cubes of `T^{(n+1)}`
(`stepAverage_apply_congr_of_notMem_bondsMeeting`). -/
theorem stepAverage_apply_congr_of_notMem_coarse {Vo' : GField G (C.cellNum n)}
    (h : ∀ b ∉ C.bondsMeeting n hk.le ((C.r (n + 1) hk).unionSites Ω), Vo b.1 b.2 = Vo' b.1 b.2)
    {μ : Fin 4} {y : Site (C.cellNum (n + 1))}
    (hy : (μ, y) ∉ (ℓ.stepCoordinateSets hLR Ω).coarse) :
    stepAverage C.toScales H.cubeTest.hr n hk Vo μ y =
      stepAverage C.toScales H.cubeTest.hr n hk Vo' μ y := by
  have hU := (ℓ.stepSeq hLR Ω).isUnion_cells (j := n + 1) hk
  rw [Label.stepSeq_Ω_succ] at hU
  rw [Label.stepCoordinateSets, DomainSeq.coarse_stepCoordinateSets, Label.stepSeq_Ω_succ] at hy
  exact stepAverage_apply_congr_of_notMem_bondsMeeting H.cubeTest.hr hk hU h hy

/-- **`thm:fluctuation-coordinates`(i) on the torus** (Core, `thm:step-identity`): the average
`M(V_n)` of the field `eq:step-field` is `(W, M(V^{out}_n))`, for `W ∈ 𝒲` and
`‖g_n A‖_∞ ≤ a` under the hypothesis of the theorem on `a`.  On `𝖼(Ω_{n+1})` it is
`coarseAverage_glue_fluctCoord`; off it the average reads bonds with no end in `Ω_{n+1}`
(`stepAverage_apply_congr`), where the field is `V^{out}_n`. -/
theorem stepAverage_stepField (hfam : H.IsStepReferenceFamily ℓ hLR Ω W V ε Vo)
    (ha : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a ≤ unitFixedRadius H.cubeTest.r C.L)
    (hw : w ∈ H.stepRegularSet ℓ hLR Ω W V ε Vo)
    (hA : ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ hLR Ω g A)‖ ≤ a) :
    stepAverage C.toScales H.cubeTest.hr n hk (H.stepField ℓ hLR Ω W V g A w Vo) =
      H.stepNewField ℓ hLR Ω w Vo := by
  have hc := coarseAverage_glue_fluctCoord C.odd_L (C.three_le_cellNum_succ hk) hfam ha hw hA
  funext μ y
  rw [stepNewField]
  by_cases hμy : (μ, y) ∈ (ℓ.stepCoordinateSets hLR Ω).coarse
  · rw [GField.glue_of_mem hμy, ← congrFun hc ⟨(μ, y), hμy⟩]
    simp only [stepAverage, stepField, GField.cast_cast, GField.cast_rfl, coarseAverage]
  · rw [GField.glue_of_notMem hμy]
    exact H.stepAverage_apply_congr_of_notMem_coarse (fun b hb ↦ H.stepField_apply_of_notMem hb)
      hμy

/-! ### The data of the new sequence read `V^{out}_n` off `𝖻(Ω_{n+1})` only -/

section Congr

variable {Vo' : GField G (C.cellNum n)}
  (h : ∀ b ∉ C.bondsMeeting n hk.le ((C.r (n + 1) hk).unionSites Ω), Vo b.1 b.2 = Vo' b.1 b.2)
include h

/-- **The field of `T^{(n+1)}` of the step reads `V^{out}_n` off `𝖻(Ω_{n+1})` only**: it is `W` on
`𝖼(Ω_{n+1})` and `M(V^{out}_n)` off it (`stepAverage_apply_congr_of_notMem_coarse`). -/
theorem stepNewField_congr : H.stepNewField ℓ hLR Ω w Vo = H.stepNewField ℓ hLR Ω w Vo' := by
  funext μ y
  by_cases hy : (μ, y) ∈ (ℓ.stepCoordinateSets hLR Ω).coarse
  · rw [stepNewField, stepNewField, GField.glue_of_mem hy, GField.glue_of_mem hy]
  · rw [stepNewField, stepNewField, GField.glue_of_notMem hy, GField.glue_of_notMem hy]
    exact H.stepAverage_apply_congr_of_notMem_coarse h hy

/-- **The data of the layer `n + 1` of the new sequence on its plaquettes read `V^{out}_n` off
`𝖻(Ω_{n+1})` only**: on `𝖼(Ω_{n+1})` they are `W`, and on the other bonds the average of the data
`V^{out}_n` of the layer `n` (`stepAverage_apply_congr_of_notMem_coarse`). -/
theorem dataPlaqField_stepNewData_succ :
    dataPlaqField H.cubeTest.hr (ℓ.stepSeq hLR Ω) (H.stepNewData ℓ hLR Ω V w Vo) (n + 1) hk =
      dataPlaqField H.cubeTest.hr (ℓ.stepSeq hLR Ω) (H.stepNewData ℓ hLR Ω V w Vo') (n + 1) hk := by
  funext μ y
  have hc : (μ, y) ∈ (ℓ.stepCoordinateSets hLR Ω).coarse ↔
      (C.cells (n + 1) hk).centre y ∈ (ℓ.stepSeq hLR Ω).Ω (n + 1) ∨
        (C.cells (n + 1) hk).centre (y + unit _ μ) ∈ (ℓ.stepSeq hLR Ω).Ω (n + 1) := by
    rw [Label.stepCoordinateSets, DomainSeq.coarse_stepCoordinateSets, Scales.mem_bondsMeeting]
  simp only [dataPlaqField, stepNewData, Data.withStep_self, Data.withStep_succ, stepNewField]
  split_ifs with hy
  · rw [GField.glue_of_mem (hc.2 hy), GField.glue_of_mem (hc.2 hy)]
  · exact H.stepAverage_apply_congr_of_notMem_coarse h (mt hc.1 hy)

/-- **The regularity of the new data reads `V^{out}_n` off `𝖻(Ω_{n+1})` only** (Core, the proof
of `thm:step-identity`): the plaquettes of the data of the layers up to `n` have no corner in
`Ω_{n+1}`, those of the layer `n + 1` read `W` and `M(V^{out}_n)` off `𝖼(Ω_{n+1})`
(`dataPlaqField_stepNewData_succ`), and the layers above have no plaquettes. -/
theorem isRegularData_stepNewData_iff {ε₁ : ℝ} :
    IsRegularData H.cubeTest.hr (ℓ.stepSeq hLR Ω) W (H.stepNewData ℓ hLR Ω V w Vo) ε₁ ↔
      IsRegularData H.cubeTest.hr (ℓ.stepSeq hLR Ω) W (H.stepNewData ℓ hLR Ω V w Vo') ε₁ := by
  refine isRegularData_congr fun j hj p hp b hb ↦ ?_
  rcases lt_trichotomy j (n + 1) with hjn | rfl | hjn
  · refine dataPlaqField_apply_congr hj (fun i hi ↦ ?_) ?_
    · rw [stepNewData, stepNewData, Data.withStep_of_lt (by omega), Data.withStep_of_lt (by omega)]
    rcases (Nat.lt_succ_iff.1 hjn).lt_or_eq with hjn | rfl
    · rw [stepNewData, stepNewData, Data.withStep_of_lt hjn, Data.withStep_of_lt hjn]
    rw [stepNewData, stepNewData, Data.withStep_self, Data.withStep_self]
    have hp' := ((ℓ.stepSeq hLR Ω).mem_layerPlaquettes.1 hp).2.2
    rw [Label.stepSeq_Ω_succ] at hp'
    rw [mem_bondsIn] at hb
    exact h b (Scales.mem_bondsMeeting.not.2 (not_or.2
      ⟨hp' _ (DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb.1),
        hp' _ (DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb.2)⟩))
  · rw [H.dataPlaqField_stepNewData_succ h]
  · obtain ⟨-, ⟨x, -, hx⟩, -⟩ := (ℓ.stepSeq hLR Ω).mem_layerPlaquettes.1 hp
    rw [Label.stepSeq_Ω_of_ne Ω hjn.ne', ℓ.Ω_of_lt j (by omega)] at hx
    exact absurd hx (notMem_empty x)

/-- **The new data agree where the problem of the new sequence reads them** (Core, the proof of
`thm:step-identity`; `Data.EqOnProblem`), on a support which contains the bonds with an end in
`Ω₁`: the layer `n` has no bond with an end in `Ω_{n+1}` (`DomainSeq.layerBonds_eq_sdiff`), the
layer `n + 1` has its bonds in `𝖼(Ω_{n+1})`, where the data are `W`, and for `n = 0` the datum `V₀`
off the bonds of the support has no end in `Ω₁`. -/
theorem stepNewData_eqOnProblem (hW : (ℓ.stepSeq hLR Ω).ContainsΩOneBonds W) :
    (H.stepNewData ℓ hLR Ω V w Vo).EqOnProblem (ℓ.stepSeq hLR Ω) W
      (H.stepNewData ℓ hLR Ω V w Vo') where
  layer j hj b hb _ _ := by
    rw [DomainSeq.layerBonds_eq_sdiff, mem_sdiff] at hb
    rcases lt_trichotomy j n with hjn | rfl | hjn
    · rw [stepNewData, stepNewData, Data.withStep_of_lt hjn, Data.withStep_of_lt hjn]
    · rw [stepNewData, stepNewData, Data.withStep_self, Data.withStep_self]
      exact h b (by rw [← Label.stepSeq_Ω_succ (hLR := hLR)]; exact hb.2)
    rcases (Nat.succ_le_of_lt hjn).lt_or_eq with hjn | rfl
    · rw [stepNewData, stepNewData, Data.withStep_of_succ_lt hjn, Data.withStep_of_succ_lt hjn]
    have hc : (b.1, b.2) ∈ (ℓ.stepCoordinateSets hLR Ω).coarse := hb.1
    rw [stepNewData, stepNewData, Data.withStep_succ, Data.withStep_succ, stepNewField,
      stepNewField, GField.glue_of_mem hc, GField.glue_of_mem hc]
  background b hb := by
    rw [Data.background_apply, Data.background_apply]
    obtain rfl | hn := eq_or_ne n 0
    · rw [stepNewData, stepNewData, Data.withStep_self, Data.withStep_self]
      refine h (b.1, b.2.cast C.cellNum_zero.symm) fun hb' ↦ hb (hW b ?_)
      rw [show (ℓ.stepSeq hLR Ω).Ω 1 = (C.r (0 + 1) hk).unionSites Ω from Label.stepSeq_Ω_succ Ω]
      exact Scales.mem_bondsMeeting_zero_cast_iff.1 hb'
    · rw [stepNewData, stepNewData, Data.withStep_of_lt (Nat.pos_of_ne_zero hn),
        Data.withStep_of_lt (Nat.pos_of_ne_zero hn)]

end Congr

/-- **The data after the step at the field `eq:step-field` are the new data at `W`** (Core, the
proof of `thm:step-identity`): `M(V_n) = (W, M(V^{out}_n))` (`stepAverage_stepField`), and the field
`V_n` is `V^{out}_n` off `𝖻(Ω_{n+1})` (`stepNewField_congr`). -/
theorem afterStep_stepField (hfam : H.IsStepReferenceFamily ℓ hLR Ω W V ε Vo)
    (ha : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a ≤ unitFixedRadius H.cubeTest.r C.L)
    (hw : w ∈ H.stepRegularSet ℓ hLR Ω W V ε Vo)
    (hA : ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ hLR Ω g A)‖ ≤ a) :
    Data.afterStep H.cubeTest.hr n hk V (H.stepField ℓ hLR Ω W V g A w Vo) =
      H.stepNewData ℓ hLR Ω V w (H.stepField ℓ hLR Ω W V g A w Vo) := by
  rw [Data.afterStep, H.stepAverage_stepField hfam ha hw hA, stepNewData,
    H.stepNewField_congr (Vo := H.stepField ℓ hLR Ω W V g A w Vo) (Vo' := Vo) fun b hb ↦
      H.stepField_apply_of_notMem hb]

/-- **At the field `eq:step-field` the data of the new sequence are regular** (Core, the proofs of
`lem:old-tests`(iii) and of `lem:step-term`: the regularity which (iii) uses, "which `1_reg`
gives"): they are the data `stepNewData` at `W` (`afterStep_stepField`), whose regularity does
not read the field on `𝖻(Ω_{n+1})` (`isRegularData_stepNewData_iff`) and is `W ∈ 𝒲` at
`V^{out}_n`.  Here it comes from `W ∈ 𝒲`, not from `1_reg`, which reads only the layers up to
`n`. -/
theorem isRegularData_afterStep_stepField (hfam : H.IsStepReferenceFamily ℓ hLR Ω W V ε Vo)
    (ha : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a ≤ unitFixedRadius H.cubeTest.r C.L)
    (hw : w ∈ H.stepRegularSet ℓ hLR Ω W V ε Vo)
    (hA : ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ hLR Ω g A)‖ ≤ a) :
    IsRegularData H.cubeTest.hr (ℓ.stepSeq hLR Ω) W
      (Data.afterStep H.cubeTest.hr n hk V (H.stepField ℓ hLR Ω W V g A w Vo))
      (H.newDataConstant ε) := by
  rw [H.afterStep_stepField hfam ha hw hA,
    H.isRegularData_stepNewData_iff fun b hb ↦ H.stepField_apply_of_notMem hb]
  exact hw

/-! ### The field `V^{(n)}_W` reads `V^{out}_n` only -/

/-- **`V^{(n)}_W` is a function of `(W, V^{out}_n)`** (Core, `thm:step-identity`): two fields of
`T^{(n)}` which agree off `𝖻(Ω_{n+1})` give the same field `V^{(n)}_W`, on a support of the new
sequence.  The data `stepNewData` of the two fields agree where the variational problem of the new
sequence reads them (`Data.EqOnProblem`): on its layer `n`, which has no bond with an end in
`Ω_{n+1}` (`DomainSeq.layerBonds_eq_sdiff`), on its layer `n + 1`, which reads the averages off
`𝖼(Ω_{n+1})` (`stepAverage_apply_congr`), and for `n = 0` in the datum `V₀` off the bonds of the
support, which contains the bonds of `𝖻(Ω_1)`; their regularity on the support reads the same
plaquettes.  So the minimisers agree (`axialMinimiser_congr`), and so do their averages. -/
theorem stepEvaluationFieldAt_congr {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
    (W : (ℓ.stepSeq hLR Ω).Support eM₁ heM₁ R₂) (hR₂ : 0 < R₂) {Vo Vo' : GField G (C.cellNum n)}
    (h : ∀ b ∉ C.bondsMeeting n hk.le ((C.r (n + 1) hk).unionSites Ω), Vo b.1 b.2 = Vo' b.1 b.2) :
    H.stepEvaluationFieldAt ℓ hLR Ω W.sites V w Vo =
      H.stepEvaluationFieldAt ℓ hLR Ω W.sites V w Vo' := by
  have hP := H.stepNewData_eqOnProblem (w := w) (V := V) h (W.containsΩOneBonds hR₂)
  rw [stepEvaluationFieldAt, stepEvaluationFieldAt, evaluationField, evaluationField,
    stepBackgroundField, stepBackgroundField,
    axialMinimiser_congr (H.isRegularData_stepNewData_iff h) hP,
    SupportField.extend_congr_background hP.background]

/-- **At the field `eq:step-field` the field `V^{(n)}` of a choice is `V^{(n)}_W`**: the data of
`lem:old-tests`(ii) at the field are `stepNewData` at its average `W` and the field itself
(`stepEvaluationFieldAt_restrict_stepAverage`, `stepAverage_stepField`), and the field is
`V^{out}_n` off `𝖻(Ω_{n+1})` (`stepEvaluationFieldAt_congr`). -/
theorem stepEvaluationField_stepField (σ : ℓ.StepChoice hk) {eM₁ : ℕ}
    {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ} (W : (ℓ.stepSeq hLR σ.region).Support eM₁ heM₁ R₂)
    (hR₂ : 0 < R₂) {w : (ℓ.stepCoordinateSets hLR σ.region).coarse → G.carrier}
    {A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (hfam : H.IsStepReferenceFamily ℓ hLR σ.region W.sites V ε Vo)
    (ha : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a ≤ unitFixedRadius H.cubeTest.r C.L)
    (hw : w ∈ H.stepRegularSet ℓ hLR σ.region W.sites V ε Vo)
    (hA : ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ hLR σ.region g A)‖ ≤ a) :
    H.stepEvaluationField ℓ σ hLR W.sites V (H.stepField ℓ hLR σ.region W.sites V g A w Vo) =
      H.stepEvaluationFieldAt ℓ hLR σ.region W.sites V w Vo := by
  have h₁ := H.stepAverage_stepField (Ω := σ.region) (W := W.sites) (A := A) (w := w) hfam ha hw hA
  rw [← H.stepEvaluationFieldAt_restrict_stepAverage ℓ hLR W.sites V σ, h₁, stepNewField,
    GField.restrict_glue]
  exact H.stepEvaluationFieldAt_congr (Ω := σ.region) (w := w) W hR₂ fun b hb ↦
    H.stepField_apply_of_notMem (Ω := σ.region) (W := W.sites) (A := A) (w := w) hb

/-- **The field `eq:step-field` has the properties which `prop:boundary-change` reads** (Core,
`thm:step-identity`, the proof of `prop:boundary-change`(iii); `HistoryTests.IsStepField`), at the
field `V_n` of `eq:step-field` at a fluctuation `A₀` of the fibre (in the composition, `A₀ = 0`):
the averages agree (`stepAverage_stepField`); on `𝖲 ⊆ 𝖻^*(Ω_{n+1})`
(`Label.unitBond_mem_stepUnitBonds`) the field is `e^{i g_n A(b)} V^{(n)}_W(b)`
(`stepField_apply_of_mem_regionUnitBonds`), and `V^{(n)}_W` is the field `V^{(n)}` of `V_n`
(`stepEvaluationField_stepField`); off `𝖻(Ω_{n+1})` both are `V^{out}_n`. -/
theorem stepField_isStepField (σ : ℓ.StepChoice hk) {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k}
    {R₂ : ℕ} (W : (ℓ.stepSeq hLR σ.region).Support eM₁ heM₁ R₂) (hR₂ : 0 < R₂)
    {w : (ℓ.stepCoordinateSets hLR σ.region).coarse → G.carrier}
    (hfam : H.IsStepReferenceFamily ℓ hLR σ.region W.sites V ε Vo)
    (ha : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a ≤ unitFixedRadius H.cubeTest.r C.L)
    (hw : w ∈ H.stepRegularSet ℓ hLR σ.region W.sites V ε Vo)
    {A₀ A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (hA₀ : ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ hLR σ.region g A₀)‖ ≤ a)
    (hA : ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ hLR σ.region g A)‖ ≤ a) :
    H.IsStepField ℓ σ hLR W.sites V (H.stepField ℓ hLR σ.region W.sites V g A₀ w Vo) g
      (ℓ.regionFluct σ.region A) (H.stepField ℓ hLR σ.region W.sites V g A w Vo) where
  stepAverage_eq := by
    rw [H.stepAverage_stepField hfam ha hw hA, H.stepAverage_stepField hfam ha hw hA₀]
  apply_of_mem b hb := by
    have hb' := ℓ.unitBond_mem_stepUnitBonds σ hLR hb
    rw [H.stepField_apply_of_mem_regionUnitBonds hb',
      H.stepEvaluationField_stepField σ W hR₂ hfam ha hw hA₀, Label.regionFluct_apply,
      Scales.fluctOnBonds_of_mem _ hb']
  apply_of_notMem b hb := by
    rw [H.stepField_apply_of_notMem (Ω := σ.region) (A := A) hb,
      H.stepField_apply_of_notMem (Ω := σ.region) (A := A₀) hb]

end StepField

/-! ### The step of `prop:boundary-change` in the setting of the step identity -/

namespace StepIdentitySetting

variable {H} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **The reference field of the fibre of `(V^{out}_n, W)`**: the field `eq:step-field` at
`A = 0`, which is `V^{(n)}_W` on `𝖻^*(Ω_{n+1})` (`stepField_zero_apply`); the field `V_n` at which
`prop:boundary-change` is applied in the integral over `A`. -/
abbrev fibreField (Ω : ℓ.newRegions hk) (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier)
    (Vo : GField G (C.cellNum n)) : GField G (C.cellNum n) :=
  H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g 0 w Vo

/-- **The step of `prop:boundary-change`** at a choice `σ` and a field `V_n` (Core,
`lem:step-term`, "The change of variables"): the numbers of the boundary field of the setting
(`MinimiserSetting.boundaryParams`), the label, the support of the choice (`support`), and the
numbers `ε̂`, `g_n`, `a_8` of the setting.  The order, the label, the choice and the support are
dependent fields, whose rewriting lemmas would not be type correct; a goal with them is reduced by
`dsimp only [toBoundaryChangeStep]`. -/
@[simps -fullyApplied Vn V ε g a₈]
def toBoundaryChangeStep (σ : ℓ.StepChoice hk) (Vn : GField G (C.cellNum n)) :
    H.BoundaryChangeStep K.eM₁ K.R₂ where
  P := T.minimiserSetting.boundaryParams
  toCubeTestParams_eq := rfl
  𝔱_eq := rfl
  n := n
  hk := hk
  ℓ := ℓ
  σ := σ
  hLR := T.hLR
  Vn := Vn
  V := T.V
  heM₁ := T.minimiserSetting.eM₁_le
  W := T.support σ
  ε := T.ε
  g := T.g
  a₈ := T.a₈

section toBoundaryChangeStep

variable (σ : ℓ.StepChoice hk) (Vn : GField G (C.cellNum n))

@[simp]
theorem toBoundaryChangeStep_fluct (A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG) :
    (T.toBoundaryChangeStep σ Vn).fluct A = ℓ.regionFluct σ.region A :=
  rfl

@[simp]
theorem toBoundaryChangeStep_newS : (T.toBoundaryChangeStep σ Vn).σ.newS = σ.newS :=
  rfl

@[simp]
theorem toBoundaryChangeStep_testCubes :
    (T.toBoundaryChangeStep σ Vn).testCubes = (C.s (n + 1) hk).inner σ.newS :=
  rfl

@[simp]
theorem toBoundaryChangeStep_innerCubes :
    (T.toBoundaryChangeStep σ Vn).innerCubes = ℓ.stepInnerCubes σ :=
  rfl

@[simp]
theorem toBoundaryChangeStep_preDomain :
    (T.toBoundaryChangeStep σ Vn).preDomain =
      H.stepPreDomain T.minimiserSetting.boundaryParams ℓ σ T.hLR (T.W σ.region).sites T.V Vn
        T.g :=
  rfl

@[simp]
theorem toBoundaryChangeStep_change :
    (T.toBoundaryChangeStep σ Vn).change =
      H.stepChange T.minimiserSetting.boundaryParams ℓ σ T.hLR (T.W σ.region).sites T.V Vn T.g :=
  rfl

@[simp]
theorem toBoundaryChangeStep_localisedField :
    (T.toBoundaryChangeStep σ Vn).localisedField =
      H.stepLocalisedField T.minimiserSetting.boundaryParams ℓ σ T.hLR (T.W σ.region).sites T.V
        Vn :=
  rfl

@[simp]
theorem toBoundaryChangeStep_referenceField (c : (C.s (n + 1) hk).Idx) :
    (T.toBoundaryChangeStep σ Vn).referenceField c = H.stepReferenceField n hk c Vn :=
  rfl

end toBoundaryChangeStep

/-! ### The integrals of the step at choices with the same `Λ_{n+1}` -/

section setFail

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {σ : ℓ.StepChoice hk} {F : Finset (Fin 4 × Site (C.cellNum n))}
  (h : (σ.setFail F).newΛ = σ.newΛ) (Vn : GField G (C.cellNum n))
include h

/-- **The right side of `eq:boundary-change-identity` at choices with the same `Λ_{n+1}`**
(`stepChange_setFail`, `stepPreDomain_setFail`, `stepLocalisedField_setFail`). -/
theorem changeIntegral_setFail (t : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx)
    (Φ : (ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG) → E) :
    (T.toBoundaryChangeStep (σ.setFail F) Vn).changeIntegral t X R Φ =
      (T.toBoundaryChangeStep σ Vn).changeIntegral t X R Φ := by
  dsimp only [BoundaryChangeStep.changeIntegral, toBoundaryChangeStep_preDomain,
    toBoundaryChangeStep_change, toBoundaryChangeStep_localisedField]
  rw [stepPreDomain_setFail h, stepChange_setFail h, stepLocalisedField_setFail h]
  rfl

/-- **The integral of a region at choices with the same `Λ_{n+1}`**: the term of
`(Ω_{n+1}, 𝖱, Λ)` does not depend on the failing bonds of the choice which gives `Λ`. -/
theorem regionChangeIntegral_setFail (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx)
    (Φ : (ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG) → E) :
    (T.toBoundaryChangeStep (σ.setFail F) Vn).regionChangeIntegral t t' X R Λ Φ =
      (T.toBoundaryChangeStep σ Vn).regionChangeIntegral t t' X R Λ Φ := by
  dsimp only [BoundaryChangeStep.regionChangeIntegral, toBoundaryChangeStep_preDomain,
    toBoundaryChangeStep_change, toBoundaryChangeStep_localisedField]
  rw [stepPreDomain_setFail h, stepChange_setFail h, stepLocalisedField_setFail h]
  rfl

end setFail

/-- The fluctuations of the domain of the integral over `A` have `‖g_n A‖_∞ ≤ (π/2) C₁₂ ε_n` on
the star bonds of the coordinates. -/
theorem norm_lieForm_stepScaledFluct_le (Ω : ℓ.newRegions hk)
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ T.hLR Ω T.g A)‖ ≤ H.stepRadius O n :=
  H.norm_lieForm_stepScaledFluct_le ℓ T.hLR Ω T.hyp.g_pos.le (H.stepRadius_nonneg O n) hA

/-- The fluctuation `A = 0` of the reference field of the fibre lies in the domain. -/
theorem norm_lieForm_stepScaledFluct_zero_le (Ω : ℓ.newRegions hk) :
    ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ T.hLR Ω T.g 0)‖ ≤ H.stepRadius O n :=
  T.norm_lieForm_stepScaledFluct_le Ω (zero_mem_fluctDomain (H.stepRadius_nonneg O n))

/-- **The field `eq:step-field` has the properties which `prop:boundary-change` reads in the
setting** (`HistoryTests.stepField_isStepField`), at the reference field of the fibre of
`(V^{out}_n, W)`, `W ∈ 𝒲`, and a fluctuation with `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`. -/
theorem stepField_isStepField (σ : ℓ.StepChoice hk) {Vout : ℓ.stepOutBonds σ.region → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    (hw : w ∈ T.regularSet σ.region Vout) {A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    H.IsStepField ℓ σ T.hLR (T.W σ.region).sites T.V
      (T.fibreField σ.region w (T.outField σ.region Vout)) T.g (ℓ.regionFluct σ.region A)
      (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w (T.outField σ.region Vout)) :=
  H.stepField_isStepField σ (T.W σ.region) K.R₂_pos (T.isStepReferenceFamily σ.region Vout)
    T.hyp.mul_stepRadius_le hw (T.norm_lieForm_stepScaledFluct_zero_le σ.region)
    (T.norm_lieForm_stepScaledFluct_le σ.region hA)

/-- **The regularity of `prop:boundary-change` at the reference field of the fibre** (Core, the
proofs of `lem:old-tests`(iii) and of `lem:step-term`: the regularity which (iii) uses, "which
`1_reg` gives"): for `W ∈ 𝒲` at `V^{out}_n` the data of the new sequence at `fibreField` are
regular (`isRegularData_afterStep_stepField`), so the hypotheses of the lemma on the parameters,
which the setting takes (`oldTestsParams`), give `OldTestsNewRegular` there.  The regularity
comes from `W ∈ 𝒲` (`hw`), not from `1_reg`, which reads only the layers up to `n`. -/
theorem oldTestsNewRegular_fibreField (σ : ℓ.StepChoice hk)
    {Vout : ℓ.stepOutBonds σ.region → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    (hw : w ∈ T.regularSet σ.region Vout) :
    H.OldTestsNewRegular O ℓ σ T.hLR (T.fibreField σ.region w (T.outField σ.region Vout)) T.V
      (T.support σ) T.ε where
  toOldTestsParams := T.oldTestsParams σ
  isRegularData := by
    rw [support_sites, Label.toDomainSeq_step]
    exact H.isRegularData_afterStep_stepField (T.isStepReferenceFamily σ.region Vout)
      T.hyp.mul_stepRadius_le hw (T.norm_lieForm_stepScaledFluct_zero_le σ.region)

/-- **The hypotheses of `prop:boundary-change` on the parameters in the setting** (Core,
`lem:step-term`: "Proposition `prop:boundary-change`, whose hypotheses on the parameters are among
ours"): at a choice `σ`, those of the setting (`StepIdentityHyp`, `oldTestsParams`) with the
hypotheses of the proposition on the numbers (`BoundaryChangeNumbers`), which read no choice, and
`Λ_n ⊆ W(Ω_{n+1})`. -/
theorem boundaryChangeParams {B : BoundaryChangeConstants} (hN : H.BoundaryChangeNumbers B O n T.ε)
    (σ : ℓ.StepChoice hk) (hΛ : ℓ.Λ n ⊆ (T.W σ.region).sites) :
    H.BoundaryChangeParams B O ℓ σ T.hLR (T.support σ) T.ε T.g T.a₈ :=
  { T.hyp.toFluctuationScaleHyp, T.oldTestsParams σ, hN with Λ_subset := hΛ }

/-- **The hypotheses of `prop:boundary-change` at the step of a term** (Core, `lem:step-term`,
"The change of variables": "Proposition `prop:boundary-change`, whose hypotheses on the parameters
are among ours, applies"): at a choice `σ`, a field `V^{out}_n` and a field `W ∈ 𝒲`, the
hypotheses on the parameters (`BoundaryChangeParams`), the regularity of the new data, which is
`W ∈ 𝒲` (`oldTestsNewRegular_fibreField`), and the plaquette tests of `def:step-regions`(i) on
`Ω^{∼2}_{n+1}` at the reference field of the fibre give the hypotheses of the proposition at the
step of `σ` and the reference field. -/
theorem hyp_toBoundaryChangeStep {B : BoundaryChangeConstants} (σ : ℓ.StepChoice hk)
    (hs : H.BoundaryChangeParams B O ℓ σ T.hLR (T.support σ) T.ε T.g T.a₈)
    {Vout : ℓ.stepOutBonds σ.region → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    (hw : w ∈ T.regularSet σ.region Vout)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ)
      (T.fibreField σ.region w (T.outField σ.region Vout)) ≠ 0) :
    (T.toBoundaryChangeStep σ (T.fibreField σ.region w (T.outField σ.region Vout))).Hyp B O :=
  { hs, T.oldTestsNewRegular_fibreField σ hw with
    plaquetteTestProduct_ne_zero := hP }

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The factors of the integrand over `A` other than the tests (`stepFluctFactor`) in the
setting. -/
abbrev fluctFactor (Ω : ℓ.newRegions hk) (Φ : GField G (C.cellNum n) → E)
    (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)
    (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) (Vo : GField G (C.cellNum n)) : E :=
  H.stepFluctFactor ℓ T.hLR Ω (T.W Ω).sites T.V T.g Φ A w Vo

/-- **A term of `eq:step-identity` after the change of variables** (Core, `lem:step-term`, "The
change of variables"): at a choice `σ` with the region `Ω_{n+1}`, a set `𝖱` of cubes of
`Ω^{∼-1}_{n+1}`, a function `Φ`, a field `W` and a field `V^{out}_n`, the right side of
`eq:boundary-change-identity` (`BoundaryChangeStep.changeIntegral`) at the step of the choice with
the set `𝖱` (`StepChoice.setR`) and the reference field of the fibre (`fibreField`), with the
threshold `ϑ_n`, the sets `Ω^{∼-1}_{n+1} \ 𝖱` and `𝖱`, and the other factors of the integrand
(`fluctFactor`) on the fluctuations with `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` in the place of `F`. -/
def changeTerm (σ : ℓ.StepChoice hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Φ : GField G (C.cellNum n) → E) (w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier)
    (Vout : ℓ.stepOutBonds σ.region → G.carrier) : E :=
  (T.toBoundaryChangeStep (σ.setR R)
      (T.fibreField σ.region w (T.outField σ.region Vout))).changeIntegral (H.ϑ n)
    (ℓ.stepInnerCubes σ \ R) R
    ((fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator fun A ↦
      T.fluctFactor σ.region Φ A w (T.outField σ.region Vout))

/-- **The integral over `A` of a term of `eq:step-identity` after the change of variables**
(Core, `lem:step-term`, "The change of variables"): at a choice `σ` with the region `Ω_{n+1}`, a
set `𝖱` of cubes of `Ω^{∼-1}_{n+1}`, a field `V^{out}_n` and a field `W ∈ 𝒲`, under the
hypotheses of `prop:boundary-change` at the choice with the set `𝖱` (`StepChoice.setR`) and the
reference field of the fibre (`fibreField`), the integral over the fluctuations with
`g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` of the integrand of `eq:step-identity` is the right side of
`eq:boundary-change-identity` (`changeTerm`).  The field `eq:step-field` has the properties which
the proposition reads (`stepField_isStepField`). -/
theorem integral_fluctIntegrand_eq {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (σ : ℓ.StepChoice hk)
    {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.stepInnerCubes σ)
    (Φ : GField G (C.cellNum n) → E) (Vout : ℓ.stepOutBonds σ.region → G.carrier)
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    (hw : w ∈ T.regularSet σ.region Vout)
    (h : (T.toBoundaryChangeStep (σ.setR R)
      (T.fibreField σ.region w (T.outField σ.region Vout))).Hyp B O) :
    ∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        T.fluctIntegrand σ.region R Φ A w (T.outField σ.region Vout) =
      T.changeTerm σ R Φ w Vout := by
  have hh := hB C H T.minimiserSetting.L_eq T.minimiserSetting.eMc_le_mT
    T.minimiserSetting.cubeTest_eq
  rw [← integral_indicator (measurableSet_fluctDomain _ _), changeTerm]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_))
    (hh.integral_eq h le_rfl sdiff_subset hR _ (fun A hA ↦ Set.mem_of_indicator_ne_zero hA)
      (fun A ↦ H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w
        (T.outField σ.region Vout))
      fun A hA ↦ T.stepField_isStepField (σ.setR R) hw (Set.mem_of_indicator_ne_zero hA))
  dsimp only [toBoundaryChangeStep, HistoryTests.BoundaryChangeStep.fluct]
  by_cases hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)
  · rw [Set.indicator_of_mem hA, fluctIntegrand, stepFluctIntegrand]
    refine congr_arg₂ (· • ·) ?_ (Set.indicator_of_mem hA fun A ↦
      T.fluctFactor σ.region Φ A w (T.outField σ.region Vout)).symm
    simp only [stepFluctWeight, Label.StepChoice.newS_setR σ hR]
    rfl
  · rw [Set.indicator_of_notMem hA]
    exact (smul_eq_zero_of_right _ (Set.indicator_of_notMem hA fun A ↦
      T.fluctFactor σ.region Φ A w (T.outField σ.region Vout))).symm

/-- **The integrand of a term of `eq:step-identity` after the change of variables** (Core,
`lem:step-term`, "The change of variables"): `integral_fluctIntegrand_eq` under the factors
`f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}`; the form in which the integrals over `W` and `V^{out}_n` of
the term `StepIdentitySetting.term` take it. -/
theorem integrand_eq_changeTerm {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (σ : ℓ.StepChoice hk)
    {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.stepInnerCubes σ)
    (f : GField G (C.cellNum (n + 1)) → ℝ) (Φ : GField G (C.cellNum n) → E)
    (Vout : ℓ.stepOutBonds σ.region → G.carrier)
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    (hw : w ∈ T.regularSet σ.region Vout)
    (h : (T.toBoundaryChangeStep (σ.setR R)
      (T.fibreField σ.region w (T.outField σ.region Vout))).Hyp B O) :
    T.integrand σ.region R f Φ w (T.outField σ.region Vout) =
      (f (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) *
          H.stepOuterWeight ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g w
            (T.outField σ.region Vout)) •
        T.changeTerm σ R Φ w Vout := by
  rw [integrand, stepIntegrand, T.integral_fluctIntegrand_eq hB σ hR Φ Vout hw h]

end StepIdentitySetting

end HistoryTests

end WilsonLoop

end CoreLean
