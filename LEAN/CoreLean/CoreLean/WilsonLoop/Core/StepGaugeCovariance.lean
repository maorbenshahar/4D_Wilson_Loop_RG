import CoreLean.WilsonLoop.Core.FluctuationCoordinateGauge
import CoreLean.WilsonLoop.Core.LabelGaugeGroup
import CoreLean.WilsonLoop.Core.StepBackgroundCovariance
import CoreLean.WilsonLoop.Core.StepIdentity
import CoreLean.WilsonLoop.Lattice.GaugeTransformCast

/-!
# The covariance of the reference field of a step

A gauge transformation `w` of `T^{(0)}` acts on the data of a label (`Data.gauge`) and on the fields
of each lattice `T^{(j)}` through its values at the points of `T^{(j)}` (`Scales.gaugeAt`).  This
file transforms with it the variables of the right side of `eq:step-identity` (Core,
`thm:step-identity`): the field `W` on `𝖼(Ω_{n+1})`, the field `V^{out}_n` and the fluctuation `A`,
the last by `Ad_w` (`lieAd`).

The data of the new sequence are covariant and the set `𝒲` is invariant for every `w`.  The
background `U_{n+1}(W, V^{out}_n)` is the minimiser in the axial gauge, so it is covariant if `w`
preserves this gauge: if `w` is constant on the blocks of the points of the determining set, as the
transformations of the group of the new label are (`Label.stepGaugeGroup`).  So are then the fields
read off it, the reference field `V^{ref}_W` and the field `V_n` of `eq:step-field`; and the factors
of the integrand which read these fields only through covariant objects are invariant:
`χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` and `𝒥 / 𝒥|_{A=0}`.  This is a part of the invariance of the new
terms of a density under the group of the label (Core, the proof of `lem:step-term`,
`lem:stage-invariance`).

## Main definitions

* `Scales.gaugeAt`: the gauge transformation of `T^{(j)}` induced by one of `T^{(0)}`;
  `Scales.unitGaugeAt`: the same on the unit lattice of `T^{(j+1)}`.
* `GaugeTransform.lieAd`: the action `Ad_u` on the functions on bonds with values in `𝔤`.
* `Label.stepGaugeGroup`: the group of the label of a step, which does not depend on the choice
  (`Label.gaugeGroup_step`).

## Main statements

* `DomainSeq.MinimiserUniquenessHyp.evaluationField_gauge`: the field `V^{(n)}` read off the
  minimiser in the axial gauge is covariant under the transformations which preserve this gauge.
* `Label.isAxialGauge_gauge`: the group of a separated label preserves the axial gauge of its
  sequence of domains.
* `HistoryTests.stepNewData_gauge`, `HistoryTests.smul_mem_stepRegularSet_iff`: the data of the new
  sequence and the set `𝒲`, for every `w`.
* `HistoryTests.stepMinimiserAt_gauge`, `HistoryTests.stepEvaluationFieldAt_gauge`,
  `HistoryTests.stepReference_gauge`, `HistoryTests.stepField_gauge`: the background, `V^{(n)}_W`,
  `V^{ref}_W` and the field `eq:step-field`, for `W ∈ 𝒲` and `w` in the group of the new label.
* `HistoryTests.stepOuterWeight_gauge`, `HistoryTests.stepJacobianRatio_gauge`: the two factors.

## Implementation notes

* **Off `𝒲`** the minimiser is a chosen junk value and nothing is claimed; the integrals of
  `eq:step-identity` are over `𝒲`, which is invariant.
* **The hypotheses** are those of `thm:minimiser` on the support of the new sequence
  (`DomainSeq.MinimiserUniquenessHyp`, given by `MinimiserSetting.minimiserHyp`) and
  `ε' ≤ a^v_1` (`MinimiserSetting.newDataConstant_le_a₁v`).

## References

* Core, `thm:step-identity`, `def:step-weights`, `eq:step-constant`, `lem:problem-covariance`,
  `lem:axial-representative`, `lem:step-term`, `lem:stage-invariance`.
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ}

/-! ### The gauge transformations of the lattices of a run -/

namespace Scales

variable {K : Type*} (S : Scales)

/-- **The gauge transformation of `T^{(j)}` induced by one of `T^{(0)}`**: its values at the points
of `T^{(j)}`, the centres of the cells.  `Data.gauge` acts by it on the datum of the scale `j`
(`Data.gauge_apply_eq_smul`). -/
def gaugeAt (j : ℕ) (hj : j ≤ S.k) (w : Site S.size → K) : GaugeTransform K (S.cellNum j) :=
  .ofFun fun y ↦ w ((S.cells j hj).centre y)

@[simp]
theorem gaugeAt_apply (j : ℕ) (hj : j ≤ S.k) (w : Site S.size → K) (y : Site (S.cellNum j)) :
    S.gaugeAt j hj w y = w ((S.cells j hj).centre y) :=
  rfl

/-- The gauge transformation of `T^{(j)}` induced by one of `T^{(0)}`, on the unit lattice of
`T^{(j+1)}`, on which the coordinates of the fluctuation of a step are formed. -/
def unitGaugeAt (j : ℕ) (hj : j < S.k) (w : Site S.size → K) :
    GaugeTransform K (S.L * S.cellNum (j + 1)) :=
  (S.gaugeAt j hj.le w).cast (S.L_mul_cellNum_succ (by omega)).symm

end Scales

/-- **The action `Ad_u` of a gauge transformation with values in `G`** on the functions on a set of
bonds with values in `𝔤` (`lieAd`): `(Ad_u A)(b) = Ad_{u(b_-)} A(b)`. -/
def GaugeTransform.lieAd {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} (T : Finset (Fin 4 × Site m))
    (u : GaugeTransform G.carrier m) : (T → LieSpace hG) ≃ₗ[ℝ] (T → LieSpace hG) :=
  WilsonLoop.lieAd hG T (v := fun x ↦ (u x).1) fun x ↦ (u x).2

@[simp]
theorem GaugeTransform.lieAd_apply {G : GaugeGroup N} {hG : G.LieInput} {m : ℕ}
    {T : Finset (Fin 4 × Site m)} (u : GaugeTransform G.carrier m) (A : T → LieSpace hG) (b : T) :
    u.lieAd hG T A b = LieSpace.adIsometry hG (u b.1.2).2 (A b) :=
  rfl

namespace Data

variable {G : GaugeGroup N} {S : Scales} (V : Data G S) (w : Site S.size → G.carrier)

/-- A gauge transformation of `T^{(0)}` acts on the datum of the scale `j` through its values at the
points of `T^{(j)}`. -/
theorem gauge_apply_eq_smul {j : ℕ} (hj : j ≤ S.k) : V.gauge w j = S.gaugeAt j hj w • V j :=
  V.gauge_apply_of_le w hj

/-- The transform of the data with given fields on the layers `n` and `n + 1`. -/
theorem withStep_gauge {n : ℕ} (hn : n + 1 ≤ S.k) (Vn : GField G (S.cellNum n))
    (Vn' : GField G (S.cellNum (n + 1))) :
    (V.gauge w).withStep n (S.gaugeAt n (by omega) w • Vn) (S.gaugeAt (n + 1) hn w • Vn') =
      (V.withStep n Vn Vn').gauge w := by
  funext j
  rcases eq_or_ne j (n + 1) with rfl | h1
  · rw [withStep_succ, gauge_apply_eq_smul _ _ hn, withStep_succ]
  rcases eq_or_ne j n with rfl | h2
  · rw [withStep_self, gauge_apply_eq_smul _ _ (by omega), withStep_self]
  · have h (V : Data G S) (Vn Vn') : V.withStep n Vn Vn' j = V j := by
      rw [withStep_of_ne_succ h1, Function.update_of_ne h2]
    rw [h]
    by_cases hj : j ≤ S.k
    · rw [gauge_apply_eq_smul _ _ hj, gauge_apply_eq_smul _ _ hj, h]
    · rw [gauge_apply_of_not_le _ _ hj, gauge_apply_of_not_le _ _ hj, h]

end Data

/-- The unit average is covariant (`stepAverage_gauge`). -/
theorem stepAverage_gaugeAt_smul {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (S : Scales) (j : ℕ) (hj : j + 1 ≤ S.k) (V : GField G (S.cellNum j))
    (w : Site S.size → G.carrier) :
    stepAverage S hr j hj (S.gaugeAt j (by omega) w • V) =
      S.gaugeAt (j + 1) hj w • stepAverage S hr j hj V :=
  stepAverage_gauge hr S j hj V w

/-- **The field `V^{(n)} = M^n(U_{n+1})` of a sequence of domains is covariant** (Core,
`eq:evaluation-field`, `lem:problem-covariance`), at regular data, for the gauge transformations
which preserve the axial gauge: it is an average of the background
(`DomainSeq.stepBackgroundField_gauge`, `fieldAverage_gauge`). -/
theorem DomainSeq.MinimiserUniquenessHyp.evaluationField_gauge {G : GaugeGroup N}
    [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)}
    {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v B₃ : ℝ}
    (hU : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) (w : Site S.size → G.carrier)
    (hw : ∀ F : GField G S.size, D.IsAxialGauge 𝔱 hr F → D.IsAxialGauge 𝔱 hr (F.gauge w)) :
    evaluationField hr D W hG 𝔱 a₀v a₁v n hn (V.gauge w) =
      S.gaugeAt n (by omega) w • evaluationField hr D W hG 𝔱 a₀v a₁v n hn V := by
  rw [evaluationField_eq_fieldAverage, DomainSeq.stepBackgroundField_gauge hU.two_mul_L_le
    hU.containsLayerBlocks hU.containsΩOneBonds hU.minimalOrbit hU.a₁v_nonneg hV w hw,
    fieldAverage_gauge]
  rfl

/-! ### The group of a label and the axial gauge -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- **The group of the label of a step from `ℓ`** (`gaugeGroup_step`): the `w` in the group `𝒢(ℓ)`
which are constant on the blocks of the points of `T^{(n+1)}` in `𝕋 \ Z'^{∼5}_n`.  It depends on
`ℓ` only, not on the choice of the step. -/
def stepGaugeGroup (hk : n < C.k) (G : GaugeGroup N) : Subgroup (Site C.size → G.carrier) :=
  ℓ.gaugeGroup G ⊓
    { carrier := {w | ∀ x ∈ ℓ.gaugeRegion n hk,
        w ((C.cells (n + 1) hk).centre ((C.cells (n + 1) hk).cubeOf x)) = w x}
      mul_mem' := fun hv hw x hx ↦ by simp only [Pi.mul_apply, hv x hx, hw x hx]
      one_mem' := fun _ _ ↦ rfl
      inv_mem' := fun hw x hx ↦ by simp only [Pi.inv_apply, hw x hx] }

variable {ℓ} {hk : n < C.k} {G : GaugeGroup N} {w : Site C.size → G.carrier}

theorem mem_stepGaugeGroup : w ∈ ℓ.stepGaugeGroup hk G ↔ w ∈ ℓ.gaugeGroup G ∧
    ∀ x ∈ ℓ.gaugeRegion n hk,
      w ((C.cells (n + 1) hk).centre ((C.cells (n + 1) hk).cubeOf x)) = w x :=
  Iff.rfl

/-- **The group of the label of a step** is `stepGaugeGroup`, at every choice of the step. -/
theorem gaugeGroup_step (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    (ℓ.step σ hLR).gaugeGroup G = ℓ.stepGaugeGroup hk G :=
  Subgroup.ext fun _ ↦ mem_gaugeGroup_step_iff σ hLR

/-- **The group of a separated label preserves the axial gauge of its sequence of domains** (Core,
the proof of `lem:step-term`: `ũ` "is constant on the blocks of the points of the determining
set"). -/
theorem isAxialGauge_gauge [CompactSpace G.carrier] (h : ℓ.Separated) (hw : w ∈ ℓ.gaugeGroup G)
    {𝔱 : TransportRule G C.toScales} {r : ℝ} {hr : G.IsLogRadius r} {F : GField G C.size}
    (hF : ℓ.toDomainSeq.IsAxialGauge 𝔱 hr F) : ℓ.toDomainSeq.IsAxialGauge 𝔱 hr (F.gauge w) := by
  have key (x : Site C.size) (i : ℕ) (hi : i ≤ C.k) (hx : i ≤ ℓ.toDomainSeq.toDomSeq.sc x) :
      w ((C.cells i hi).centre ((C.cells i hi).cubeOf x)) = w x := by
    rcases i with _ | i
    · rw [C.centre_cubeOf_cells_of_eq_zero hi rfl]
    · have hxΩ : x ∈ ℓ.Ω (i + 1) := (ℓ.toDomainSeq.toDomSeq.mem_iff x (i + 1)).2 hx
      have hin : i < n := by
        by_contra! hlt
        rw [ℓ.Ω_of_lt _ (by omega)] at hxΩ
        exact notMem_empty _ hxΩ
      exact gaugeGroup_apply_centre_of_Ω h hw hin hxΩ
  exact hF.gauge fun x i hi ↦ (key x _ _ hi).trans (key x _ _ hi.le).symm

/-- **The group of the label of a step preserves the axial gauge of the sequence of the step.** -/
theorem isAxialGauge_stepSeq_gauge [CompactSpace G.carrier] (h : ℓ.Separated)
    (hw : w ∈ ℓ.stepGaugeGroup hk G)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Ω : ℓ.newRegions hk) {𝔱 : TransportRule G C.toScales}
    {r : ℝ} {hr : G.IsLogRadius r} {F : GField G C.size}
    (hF : (ℓ.stepSeq hLR Ω).IsAxialGauge 𝔱 hr F) :
    (ℓ.stepSeq hLR Ω).IsAxialGauge 𝔱 hr (F.gauge w) := by
  let σ : ℓ.StepChoice hk := ⟨Ω, ∅, empty_subset _, ∅⟩
  rw [← toDomainSeq_step (hLR := hLR) σ] at hF ⊢
  exact isAxialGauge_gauge (step_separated σ hLR h) (by rwa [gaugeGroup_step]) hF

end Label

/-! ### The fields of the right side of the step identity -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (hLR : 27 < 8 * C.L * C.R (n + 1))
  (Ω : ℓ.newRegions hk) (W : Finset (Site C.size)) (V : Data G C.toScales)
  (w : Site C.size → G.carrier)

/-- The field `(W, M(V^{out}_n))` is covariant, for every gauge transformation. -/
theorem stepNewField_smul (Wc : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)
    (Vo : GField G (C.cellNum n)) :
    H.stepNewField ℓ hLR Ω (C.gaugeAt (n + 1) hk w • Wc) (C.gaugeAt n hk.le w • Vo) =
      C.gaugeAt (n + 1) hk w • H.stepNewField ℓ hLR Ω Wc Vo := by
  rw [stepNewField, stepAverage_gaugeAt_smul, GField.glue_smul_smul, stepNewField]

/-- **The data of the new sequence are covariant**, for every gauge transformation. -/
theorem stepNewData_gauge (Wc : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)
    (Vo : GField G (C.cellNum n)) :
    H.stepNewData ℓ hLR Ω (V.gauge w) (C.gaugeAt (n + 1) hk w • Wc) (C.gaugeAt n hk.le w • Vo) =
      (H.stepNewData ℓ hLR Ω V Wc Vo).gauge w := by
  rw [stepNewData, stepNewField_smul, Data.withStep_gauge _ _ hk, stepNewData]

/-- **The set `𝒲` is invariant** (Core, `lem:problem-covariance`), for every gauge
transformation. -/
theorem smul_mem_stepRegularSet_iff {ε : ℝ} {Wc : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier}
    {Vo : GField G (C.cellNum n)} :
    C.gaugeAt (n + 1) hk w • Wc ∈
        H.stepRegularSet ℓ hLR Ω W (V.gauge w) ε (C.gaugeAt n hk.le w • Vo) ↔
      Wc ∈ H.stepRegularSet ℓ hLR Ω W V ε Vo := by
  simp only [stepRegularSet, Set.mem_ofPred_eq, stepNewData_gauge, isRegularData_gauge_iff]

variable {ℓ hLR Ω W V w} [NeZero N] {B₃ ε : ℝ}
  (hU : (ℓ.stepSeq hLR Ω).MinimiserUniquenessHyp H.cubeTest.hr W H.cubeTest.hG H.cubeTest.a₀v
    H.cubeTest.a₁v B₃)
  (hε : H.newDataConstant ε ≤ H.cubeTest.a₁v) (hℓ : ℓ.Separated) (hw : w ∈ ℓ.stepGaugeGroup hk G)
  {Wc : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier} {Vo : GField G (C.cellNum n)}
  (hWc : Wc ∈ H.stepRegularSet ℓ hLR Ω W V ε Vo)
include hU hε hℓ hw hWc

/-- **The background `U_{n+1}(W, V^{out}_n)` is covariant** (Core, `lem:problem-covariance` with the
uniqueness of `thm:minimiser`(ii)), for `W ∈ 𝒲` and `w` in the group of the new label. -/
theorem stepMinimiserAt_gauge :
    H.stepMinimiserAt ℓ hLR Ω W (V.gauge w) (C.gaugeAt (n + 1) hk w • Wc)
        (C.gaugeAt n hk.le w • Vo) =
      (H.stepMinimiserAt ℓ hLR Ω W V Wc Vo).gauge w := by
  rw [stepMinimiserAt, stepNewData_gauge, stepMinimiserAt]
  exact DomainSeq.stepBackgroundField_gauge hU.two_mul_L_le hU.containsLayerBlocks
    hU.containsΩOneBonds hU.minimalOrbit hU.a₁v_nonneg (IsRegularData.mono hWc hε) w
    fun _ ↦ Label.isAxialGauge_stepSeq_gauge hℓ hw hLR Ω

/-- **The field `V^{(n)}_W` is covariant**: it is an average of the background. -/
theorem stepEvaluationFieldAt_gauge :
    H.stepEvaluationFieldAt ℓ hLR Ω W (V.gauge w) (C.gaugeAt (n + 1) hk w • Wc)
        (C.gaugeAt n hk.le w • Vo) =
      C.gaugeAt n hk.le w • H.stepEvaluationFieldAt ℓ hLR Ω W V Wc Vo := by
  rw [stepEvaluationFieldAt, stepNewData_gauge, stepEvaluationFieldAt]
  exact hU.evaluationField_gauge hk (IsRegularData.mono hWc hε) w
    fun _ ↦ Label.isAxialGauge_stepSeq_gauge hℓ hw hLR Ω

/-- **The reference field `V^{ref}_W` is covariant**, on the unit lattice of `T^{(n+1)}`. -/
theorem stepReference_gauge :
    H.stepReference ℓ hLR Ω W (V.gauge w) (C.gaugeAt (n + 1) hk w • Wc)
        (C.gaugeAt n hk.le w • Vo) =
      C.unitGaugeAt n hk w • H.stepReference ℓ hLR Ω W V Wc Vo := by
  have h := H.stepEvaluationFieldAt_gauge hU hε hℓ hw hWc
  rw [stepEvaluationFieldAt, stepEvaluationFieldAt] at h
  rw [stepReference, evaluationReference, h, GField.cast_smul, GField.cast_smul,
    GField.restrict_smul, GField.glue_smul_smul, stepReference, evaluationReference]
  rfl

omit hU hε hℓ hw hWc [NeZero N] [CompactSpace G.carrier] in
/-- The variable `B̃ = g_n A` is covariant. -/
theorem stepScaledFluct_lieAd (g : ℝ) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) :
    H.stepScaledFluct ℓ hLR Ω g ((C.unitGaugeAt n hk w).lieAd _ _ A) =
      (C.unitGaugeAt n hk w).lieAd _ _ (H.stepScaledFluct ℓ hLR Ω g A) := by
  funext b
  rw [stepScaledFluct_apply, GaugeTransform.lieAd_apply, GaugeTransform.lieAd_apply,
    stepScaledFluct_apply, map_smul]

/-- **The field `eq:step-field` is covariant** (Core, `thm:step-identity`,
`thm:fluctuation-coordinates`; `fluctCoord_gauge`): at the fields `V^w`, `W^w`, `(V^{out}_n)^w` and
the fluctuation `Ad_w A` it is the transform of the field at `V`, `W`, `V^{out}_n` and `A`. -/
theorem stepField_gauge (g : ℝ) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) :
    H.stepField ℓ hLR Ω W (V.gauge w) g ((C.unitGaugeAt n hk w).lieAd _ _ A)
        (C.gaugeAt (n + 1) hk w • Wc) (C.gaugeAt n hk.le w • Vo) =
      C.gaugeAt n hk.le w • H.stepField ℓ hLR Ω W V g A Wc Vo := by
  have h : fluctCoord H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets hLR Ω)
        (C.unitGaugeAt n hk w • H.stepReference ℓ hLR Ω W V Wc Vo)
        ((C.unitGaugeAt n hk w).lieAd _ _ (H.stepScaledFluct ℓ hLR Ω g A)) =
      C.unitGaugeAt n hk w • fluctCoord H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets hLR Ω)
        (H.stepReference ℓ hLR Ω W V Wc Vo) (H.stepScaledFluct ℓ hLR Ω g A) :=
    funext fun b ↦ fluctCoord_gauge _ (C.unitGaugeAt n hk w) _ b
  rw [stepField, H.stepReference_gauge hU hε hℓ hw hWc, stepScaledFluct_lieAd, h, GField.cast_smul,
    ← Scales.unitGaugeAt, GField.glue_smul_smul, GField.cast_smul, Scales.unitGaugeAt,
    GaugeTransform.cast_cast, GaugeTransform.cast_rfl, stepField]
  exact hk

/-- **The factors `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` are invariant** (Core, `def:step-weights`(iii),
`eq:step-constant`): the test function of the plaquettes and the factor of the central bonds are
gauge invariant (`regionTest_gauge`, `centralFactor_gauge`). -/
theorem stepOuterWeight_gauge (g : ℝ) :
    H.stepOuterWeight ℓ hLR Ω W (V.gauge w) g (C.gaugeAt (n + 1) hk w • Wc)
        (C.gaugeAt n hk.le w • Vo) =
      H.stepOuterWeight ℓ hLR Ω W V g Wc Vo := by
  rw [stepOuterWeight, H.stepReference_gauge hU hε hℓ hw hWc, stepNewField_smul]
  exact congrArg₂ _ (congrArg (· * _) (H.regionTest_gauge _ hk _ _ _))
    (centralFactor_gauge (fun x ↦ (C.unitGaugeAt n hk w x).2) _ _)

/-- **The factor `𝒥 / 𝒥|_{A=0}` is invariant** (Core, `eq:jacobian`; `fluctJacobian_gauge`). -/
theorem stepJacobianRatio_gauge (g : ℝ) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) :
    H.stepJacobianRatio ℓ hLR Ω W (V.gauge w) g ((C.unitGaugeAt n hk w).lieAd _ _ A)
        (C.gaugeAt (n + 1) hk w • Wc) (C.gaugeAt n hk.le w • Vo) =
      H.stepJacobianRatio ℓ hLR Ω W V g A Wc Vo := by
  rw [stepJacobianRatio, H.stepReference_gauge hU hε hℓ hw hWc, stepScaledFluct_lieAd]
  have h (B) := fluctJacobian_gauge (hG := H.cubeTest.hG) (r := H.cubeTest.r)
    (S := ℓ.stepCoordinateSets hLR Ω) (fun x ↦ (C.unitGaugeAt n hk w x).2)
    (H.stepReference ℓ hLR Ω W V Wc Vo).toConfig B
  have h0 := h 0
  rw [map_zero] at h0
  exact congrArg₂ _ (h _) h0

end HistoryTests

end WilsonLoop

end CoreLean
