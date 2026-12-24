import CoreLean.WilsonLoop.Core.StepFieldLocality
import CoreLean.WilsonLoop.Core.StageLocality
import CoreLean.WilsonLoop.Core.TorusMinimiserCellGauge
import CoreLean.WilsonLoop.Core.StepGaugeCovariance

/-!
# The invariance of the deviation tests and of the weights of a step

The weights of the right side of `eq:step-identity` (Core, `def:step-weights`) are invariant under
the gauge transformations of the group of the new label.

The deviation test `f'_{□'}(V_n)` compares `V_n` with the reference field `V^{(n)}_{□'}`, a function
of `M(V_n)`.  Under a gauge transformation `u` of `T^{(n)}` the reference field is transformed by
the function which has on each block `B¹(y)` the value `u(y)`, so the test is invariant if `u` is
constant on the blocks of the ends of its bonds.  The transports of the gauge fixing are conjugated
under the same condition.  In a step both are formed in the region `D₂`, which lies in
`𝕋 \ Z'^{∼5}_n`, where the group of the new label is constant on the blocks
(`Label.stepGaugeGroup`).

## Main statements

* `CubeTestParams.cubeReferenceField_smul`: the reference field of a cube is covariant.
* `CubeTestParams.deviationTest_smul`: the deviation test is invariant under the gauge
  transformations which are constant on the blocks of the ends of its bonds.
* `Label.IsStepConstant`: the gauge transformations of `T^{(n)}` constant on the blocks in
  `𝕋 \ Z'^{∼5}_n`; `Label.isStepConstant_gaugeAt`: those which the group of the new label induces.
* `HistoryTests.deviation_smul`: the deviation test of a cube in `D₃` is invariant under them.
* `HistoryTests.stepZeta_smul`, `HistoryTests.stepFieldWeight_smul`: `ζ(Ω^c_{n+1})` and
  `ζ χ_n e^{-g_n^{-2} 𝐆}` are invariant.
* `HistoryTests.stepFluctFactor_gauge`: the factor `ζ χ_n e^{-g_n^{-2} 𝐆} (𝒥 / 𝒥|_{A=0}) Φ` of the
  integrand over `A` is invariant, for an invariant `Φ`.

## References

* Core, `def:step-regions`(iii), `eq:deviation-test`, `def:step-weights`, `thm:step-identity`,
  `lem:problem-covariance`, `lem:step-term`, `lem:stage-invariance`.
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ}

/-! ### The deviation tests -/

/-- **The deviation of a cube is invariant** under gauge transformations of the two fields which
agree at the ends of its bonds (`bondsDeviation_gauge`). -/
theorem cubeDeviation_smul {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {hk : n < C.k}
    {c : (C.s (n + 1) hk).Idx} (V W : GField G (C.cellNum n))
    {u u' : GaugeTransform G.carrier (C.cellNum n)}
    (hu : ∀ b ∈ deviationBonds n hk c, ∀ z ∈ bondEnds b, u' z = u z) :
    cubeDeviation n hk c (u • V) (u' • W) = cubeDeviation n hk c V W := by
  refine (bondsDeviation_congr (fun _ _ ↦ rfl) fun b hb ↦ ?_).trans (bondsDeviation_gauge _ V W u)
  rw [GaugeTransform.smul_apply, hu b hb _ (by simp [bondEnds]), hu b hb _ (by simp [bondEnds])]
  rfl

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {P : CubeTestParams C G}
  {𝔱 : TransportRule G C.toScales} {n : ℕ} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx}

variable [NeZero N] {B₃ : ℝ}
  (hU : (cubeSeq C P.eMc P.M₁ P.heMc (n + 1) hk c).MinimiserUniquenessHyp P.hr
    (cubeSupport C (n + 1) hk c 4) P.hG P.a₀v P.a₁v B₃)
include hU

/-- **The reference field `V^{(n)}_{□'}` of a cube is covariant** (Core, `def:step-regions`(iii),
`lem:problem-covariance`): a gauge transformation `u` of `T^{(n+1)}` transforms it by the function
which has the value `u(y)` on the block of `y`. -/
theorem cubeReferenceField_smul {V : GField G (C.cellNum (n + 1))}
    (hV : P.test (n + 1) hk c V ≠ ⊤) (u : GaugeTransform G.carrier (C.cellNum (n + 1))) :
    P.cubeReferenceField 𝔱 n hk c (u • V) =
      C.gaugeAt n hk.le ((C.cells (n + 1) hk).blockConst u) • P.cubeReferenceField 𝔱 n hk c V := by
  exact (congrArg (evaluationField P.hr _ _ P.hG 𝔱 P.a₀v P.a₁v n hk)
    (cubeData_gauge C P.hr (n + 1) hk V u)).trans
    (hU.evaluationField_gauge hk (isRegularCubeData_of_cubeTest_ne_top hV).1 _
      fun _ hF ↦ hF.gauge_cubeOf hk (cubeSeq_Ω_succ C _ _ _ _ _ c) u)

/-- **The reference field of a cube at the average `M(V_n)` is covariant**: a gauge transformation
`u` of `T^{(n)}` transforms it by the function which has the value `u(y)` on the block of the point
`y` of `T^{(n+1)}`. -/
theorem cubeReferenceField_stepAverage_smul {V : GField G (C.cellNum n)}
    (hV : P.test (n + 1) hk c (stepAverage C.toScales P.hr n hk V) ≠ ⊤)
    (u : GaugeTransform G.carrier (C.cellNum n)) :
    P.cubeReferenceField 𝔱 n hk c (stepAverage C.toScales P.hr n hk (u • V)) =
      GaugeTransform.ofFun (fun z ↦ u (C.blockCentre n hk z)) •
        P.cubeReferenceField 𝔱 n hk c (stepAverage C.toScales P.hr n hk V) := by
  set u' : GaugeTransform G.carrier (C.cellNum (n + 1)) :=
    .ofFun fun y ↦ u ((scaleSite C.L y).cast (C.L_mul_cellNum_succ (by omega)))
  have hM : stepAverage C.toScales P.hr n hk (u • V) = u' • stepAverage C.toScales P.hr n hk V :=
    stepAverage_gauge_scaleSite P.hr C.toScales n hk V u
  have hu (z) : C.gaugeAt n hk.le ((C.cells (n + 1) hk).blockConst u') z =
      u (C.blockCentre n hk z) := by
    have h : (C.cells (n + 1) hk).cubeOf ((C.cells n hk.le).centre z) =
        parent (C.cells n hk.le) (C.cells (n + 1) hk) z :=
      cubeOf_centre_eq_parent (Scales.cells_side_dvd_cells _ _ n.le_succ) z
    exact (congrArg u' h).trans (congrArg u (Scales.centreChild_eq_cast_scaleSite ..).symm)
  rw [hM, cubeReferenceField_smul hU hV]
  exact congrArg (· • _) (funext hu)

/-- **The deviation test `f'_{□'}(V_n)` is invariant** (Core, `eq:deviation-test`) under the gauge
transformations of `T^{(n)}` which are constant on the blocks `B¹(y)` of the ends of the bonds of
`(□'^{∼2})^*`. -/
theorem deviationTest_smul (V : GField G (C.cellNum n)) {u : GaugeTransform G.carrier (C.cellNum n)}
    (hu : ∀ b ∈ deviationBonds n hk c, ∀ z ∈ bondEnds b, u (C.blockCentre n hk z) = u z) :
    P.deviationTest 𝔱 n hk c (u • V) = P.deviationTest 𝔱 n hk c V := by
  have ht : P.test (n + 1) hk c (stepAverage C.toScales P.hr n hk (u • V)) =
      P.test (n + 1) hk c (stepAverage C.toScales P.hr n hk V) :=
    (congrArg _ (stepAverage_gauge_scaleSite P.hr C.toScales n hk V u)).trans (P.test_gauge ..)
  unfold deviationTest
  rw [ht]
  split_ifs with h
  · rfl
  rw [cubeReferenceField_stepAverage_smul hU h]
  exact cubeDeviation_smul _ _ hu

end CubeTestParams

/-- **The hypotheses of the uniqueness of the minimiser hold for the problems of the cubes of the
tests** in the setting of `thm:minimiser` (`IsMinimalOrbit.minimiserHyp_cubeSeq`, at the numbers of
the tests). -/
theorem HistoryTests.MinimiserSetting.minimiserHyp_cubeSeq {G : GaugeGroup N}
    [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {H : HistoryTests C G} {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (hS : H.MinimiserSetting K hr hG eMc) {j : ℕ} {hj : j ≤ C.k} (c : (C.s j hj).Idx) :
    (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc j hj c).MinimiserHyp H.cubeTest.hr
      (cubeSupport C j hj c 4) H.cubeTest.hG H.cubeTest.a₀v H.cubeTest.a₁v K.B₃ := by
  rw [hS.cubeTest_eq]
  exact hS.isMinimalOrbit.minimiserHyp_cubeSeq (heMc := hS.eMc_le_mT) hS.L_eq hS.R₂_mul_M₁_le
    hS.eMc_le_eM₂ c

/-! ### The gauge transformations of a step -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (hk : n < C.k)

/-- **The functions on `T^{(n)}` which are constant on the blocks `B¹(y)` in `𝕋 \ Z'^{∼5}_n`**, the
region in which a step can fix the gauge and form its deviation tests. -/
def IsStepConstant {K : Type*} (u : Site (C.cellNum n) → K) : Prop :=
  ∀ z, (C.cells n hk.le).centre z ∈ ℓ.gaugeRegion n hk → u (C.blockCentre n hk z) = u z

variable {ℓ hk}

/-- The group of the label of a step induces on `T^{(n)}` transformations which are constant on the
blocks in `𝕋 \ Z'^{∼5}_n`. -/
theorem isStepConstant_gaugeAt {G : GaugeGroup N} {w : Site C.size → G.carrier}
    (hw : w ∈ ℓ.stepGaugeGroup hk G) : ℓ.IsStepConstant hk (C.gaugeAt n hk.le w) := fun z hz ↦ by
  have h := (mem_stepGaugeGroup.1 hw).2 _ hz
  rw [← Scales.centre_blockCentre_cubeOf hk, cubeOf_centre] at h
  exact h

/-- `D₂` lies in `𝕋 \ Z'^{∼5}_n`. -/
theorem unionSites_D₂_subset_gaugeRegion (P : Finset (C.s (n + 1) hk).Idx) :
    (C.r (n + 1) hk).unionSites (ℓ.D₂ hk P) ⊆ ℓ.gaugeRegion n hk :=
  unionSites_mono (compl_subset_compl.2 subset_union_right)

/-- **The ends of the bonds of the deviation test of a cube in `D₃` lie in `D₂`**: `□'^{∼4}` lies in
the cubes of `𝗋_{n+1}` which touch that of `□'`, and `D₃ = D₂^{∼-1}`. -/
theorem centre_mem_gaugeRegion_of_mem_deviationBonds {P : Finset (C.s (n + 1) hk).Idx}
    {c : (C.s (n + 1) hk).Idx} (hc : c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P))
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c) {z : Site (C.cellNum n)}
    (hz : z ∈ bondEnds b) : (C.cells n hk.le).centre z ∈ ℓ.gaugeRegion n hk := by
  have hsub : cubeSupport C (n + 1) hk c 4 ⊆ ℓ.gaugeRegion n hk := by
    refine (cubeSupport_subset_unionSites_enlarge C (n + 1) hk c ?_).trans
      ((unionSites_mono ?_).trans (unionSites_D₂_subset_gaugeRegion P))
    · have := C.three_le_L
      nlinarith
    · exact (enlargeIter_subset_iff (k := 1)).2 (singleton_subset_iff.2 (mem_refine.1 hc))
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (deviationBonds_subset_bondsWithin c hb)
  rcases mem_bondEnds.1 hz with rfl | rfl
  exacts [hsub h₁, hsub h₂]

/-- A region `Ω_{n+1}` of a step lies in the set `D₃` of some `𝖯`. -/
theorem exists_subset_D₃ (Ω : ℓ.newRegions hk) :
    ∃ P, (Ω : Finset (C.r (n + 1) hk).Idx) ⊆ ℓ.D₃ hk P := by
  obtain ⟨P, -, Q, -, h⟩ := mem_newRegions.1 Ω.2
  exact ⟨P, h ▸ ℓ.newΩ_subset_D₃ hk⟩

end Label

/-! ### The weights -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} [NeZero N] {B₃ : ℝ}
  (hU : ∀ c : (C.s (n + 1) hk).Idx, (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc (n + 1)
    hk c).MinimiserUniquenessHyp H.cubeTest.hr (cubeSupport C (n + 1) hk c 4) H.cubeTest.hG
      H.cubeTest.a₀v H.cubeTest.a₁v B₃)
  {u : GaugeTransform G.carrier (C.cellNum n)} (hu : ℓ.IsStepConstant hk u)
include hU hu

/-- **The deviation test of a cube in `D₃` is invariant.** -/
theorem deviation_smul {P : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)) (V : GField G (C.cellNum n)) :
    H.deviation n hk c (u • V) = H.deviation n hk c V :=
  CubeTestParams.deviationTest_smul (hU c) V fun _ hb _ hz ↦
    hu _ (Label.centre_mem_gaugeRegion_of_mem_deviationBonds hc hb hz)

/-- **A term of `ζ(Ω^c_{n+1})` is invariant** (Core, `def:step-weights`(i)): its plaquette tests at
`V_{n+1}` under every gauge transformation, its deviation tests and its gauge fixing under those
constant on the blocks in `𝕋 \ Z'^{∼5}_n`. -/
theorem zetaTerm_smul (g : ℝ) (Ω : Finset (C.r (n + 1) hk).Idx) {P Q : Finset (C.s (n + 1) hk).Idx}
    (hQ : Q ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) (u' : GaugeTransform G.carrier (C.cellNum (n + 1))) :
    H.zetaTerm ℓ hk g Ω P Q (u • V) (u' • W) = H.zetaTerm ℓ hk g Ω P Q V W := by
  have h1 (c) : H.cubeTest.test (n + 1) hk c (u' • W) = H.cubeTest.test (n + 1) hk c W :=
    H.cubeTest.test_gauge ..
  have h2 (z) (hz : z ∈ C.offCentrePoints n hk (ℓ.gaugePointsOff hk P Ω)) :
      u (C.blockCentre n hk z) = u z := by
    refine hu z (Label.unionSites_D₂_subset_gaugeRegion P
      (ℓ.centre_mem_unionSites_D₂_of_mem_offCentrePoints (Scales.mem_offCentrePoints.2 ?_)))
    exact (Scales.mem_offCentrePoints.1 hz).imp_left fun h ↦ (mem_filter.1 h).1
  have h3 := H.𝔱.gaugeFixingWeight_gauge_of_blockCentre g (H.ε n).toReal
    (ℓ.gaugePointsOff hk P Ω) V h2
  have h4 (c) (hc : c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P) \
      refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω ∪ Q \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω) :
      H.deviation n hk c (u • V) = H.deviation n hk c V :=
    deviation_smul hU hu ((union_subset sdiff_subset (sdiff_subset.trans hQ)) hc) V
  rw [zetaTerm_eq, zetaTerm_eq, softTerm_congr h4, softTerm_congr fun c _ ↦ h1 c]
  exact congrArg _ h3

/-- **`ζ(Ω^c_{n+1})` is invariant** (Core, `def:step-weights`(i)). -/
theorem stepZeta_smul (g : ℝ) (Ω : Finset (C.r (n + 1) hk).Idx) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) (u' : GaugeTransform G.carrier (C.cellNum (n + 1))) :
    H.stepZeta ℓ hk g Ω (u • V) (u' • W) = H.stepZeta ℓ hk g Ω V W :=
  sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ hQ ↦
    zetaTerm_smul hU hu g Ω (mem_powerset.1 (mem_filter.1 hQ).1) V W u'

/-- **The factors `ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)}` are invariant**
(Core, `def:step-weights`(i), `eq:gauge-fixing-function`). -/
theorem stepFieldWeight_smul (Ω : ℓ.newRegions hk) (g : ℝ) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) (u' : GaugeTransform G.carrier (C.cellNum (n + 1))) :
    H.stepFieldWeight ℓ Ω g (u • V) (u' • W) = H.stepFieldWeight ℓ Ω g V W := by
  have h1 (X) : H.regionTest n hk.le X (u • V) = H.regionTest n hk.le X V := H.regionTest_gauge ..
  have h2 : H.𝔱.gaugeFixingFunction n hk
      ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites Ω)) (u • V) =
      H.𝔱.gaugeFixingFunction n hk
        ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites Ω)) V := by
    obtain ⟨P, hP⟩ := Label.exists_subset_D₃ Ω
    refine H.𝔱.gaugeFixingFunction_gauge_of_blockCentre _ _ fun z hz ↦
      hu z (Label.unionSites_D₂_subset_gaugeRegion P
        (ℓ.centre_mem_unionSites_D₂_of_mem_offCentrePoints (Scales.mem_offCentrePoints.2 ?_)))
    exact (Scales.mem_offCentrePoints.1 hz).imp_left fun h ↦
      mem_pointsIn.2 (unionSites_mono (hP.trans (ℓ.D₃_subset_D₂ hk)) (mem_pointsIn.1 h))
  rw [stepFieldWeight, stepZeta_smul hU hu, h1, h2, stepFieldWeight]

end HistoryTests

/-! ### The integrand of the step identity -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {Ω : ℓ.newRegions hk} {W : Finset (Site C.size)} {V : Data G C.toScales}
  {w : Site C.size → G.carrier} [NeZero N] {B₃ B₃' ε : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hU : (ℓ.stepSeq hLR Ω).MinimiserUniquenessHyp H.cubeTest.hr W H.cubeTest.hG H.cubeTest.a₀v
    H.cubeTest.a₁v B₃)
  (hUc : ∀ c : (C.s (n + 1) hk).Idx, (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc (n + 1)
    hk c).MinimiserUniquenessHyp H.cubeTest.hr (cubeSupport C (n + 1) hk c 4) H.cubeTest.hG
      H.cubeTest.a₀v H.cubeTest.a₁v B₃')
  (hε : H.newDataConstant ε ≤ H.cubeTest.a₁v) (hℓ : ℓ.Separated) (hw : w ∈ ℓ.stepGaugeGroup hk G)
  {Wc : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier} {Vo : GField G (C.cellNum n)}
  (hWc : Wc ∈ H.stepRegularSet ℓ hLR Ω W V ε Vo) (g : ℝ)
  {Φ Φ' : GField G (C.cellNum n) → E}
  (hΦ : ∀ F : GField G (C.cellNum n), Φ' (C.gaugeAt n hk.le w • F) = Φ F)
include hU hUc hε hℓ hw hWc hΦ

/-- **The factor `ζ χ_n e^{-g_n^{-2} 𝐆} (𝒥 / 𝒥|_{A=0}) Φ` of the integrand over `A` is invariant**
(Core, `thm:step-identity`, `lem:problem-covariance`), for `W ∈ 𝒲` and a function `Φ` which is
transformed with the field. -/
theorem stepFluctFactor_gauge (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) :
    H.stepFluctFactor ℓ hLR Ω W (V.gauge w) g Φ' ((C.unitGaugeAt n hk w).lieAd _ _ A)
        (C.gaugeAt (n + 1) hk w • Wc) (C.gaugeAt n hk.le w • Vo) =
      H.stepFluctFactor ℓ hLR Ω W V g Φ A Wc Vo := by
  rw [stepFluctFactor, H.stepField_gauge hU hε hℓ hw hWc, stepNewField_smul,
    stepFieldWeight_smul hUc (Label.isStepConstant_gaugeAt hw),
    H.stepJacobianRatio_gauge hU hε hℓ hw hWc, hΦ, stepFluctFactor]

end HistoryTests

end WilsonLoop

end CoreLean
