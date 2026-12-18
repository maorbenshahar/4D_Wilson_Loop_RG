import CoreLean.WilsonLoop.Core.BoxStageInvariance
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Group.Conj

/-!
# The groups of the stages: their normalisation, and the invariance of `θ̄_j` and `P_X`

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:r-density`) replaces,
in a small and old component `X`, the gauge fixings `𝗀_j ψ_j` of the stages by their averages
`θ̄_j` over the groups `𝒢_j` of `lem:stage-invariance`.  The first assertion of
`lem:r-decomposition` is that `θ̄_j` and `P_X` are invariant under the groups `𝒢_i`, `h ≤ i < n`.
This file proves it from `lem:stage-invariance`(iii), with the relation between two groups `𝒢_i`
and `𝒢_j` which the proof needs.  The bounds which make the factors of the operation integrable
(`Label.stageGaugeFixingBound`, `Label.IsSmallOld.operationGaugeProduct_le`) are in
`Core/OperationFactors.lean`.

## Main definitions

* `CoreLean.WilsonLoop.Label.stageGaugeConjFactor`, `.stageGaugeConj`: the conjugation of `𝒢_i` by
  `v ∈ 𝒢_j`, `i < j`, `u ↦ u'`, `u'(y) = ṽ(c_y) u(y) ṽ(c_y)⁻¹`, `c_y` the centre of the cell `y` of
  `T^{(i)}`: the conjugation `MulAut.conj` by the values `ṽ(c_y)`.

## Main statements

* `CoreLean.WilsonLoop.Label.stageGaugeTransform_stageGaugeTransform_of_lt`: `𝒢_i` and `𝒢_j`,
  `i < j`, normalise each other, `ṽ ũ = ũ' ṽ`; `measurePreserving_stageGaugeConj`,
  `integral_stageGaugeConj`: the conjugation preserves the Haar measure of `𝒢_i`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_stageGaugeAverage`: `θ̄_i` is invariant
  under every `𝒢_j` (`lem:r-decomposition`, first assertion), from `lem:stage-invariance`(iii).
* `CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_boxFluctuationFactor`,
  `.isStageInvariant_boxFactor`: `χ' χ_{h,1/2}` and `φ_Λ` are invariant
  (`lem:stage-invariance`(iii)), by locality (`Core/BoxStageInvariance.lean`).
* `CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_operationProduct`,
  `.isStageInvariant_operationAverageProduct`: `P_X` is invariant (`lem:r-decomposition`, first
  assertion), under the hypotheses of `thm:minimiser` on the stages (`IsSmallOld.StagesMinimal`).
* `CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_operationGaugeProduct_of_ne`,
  `.isStageInvariant_operationAverageProduct_of_ne`: `Π^Θ_Y` and `P_Y` of another component `Y`
  are invariant under the groups `𝒢_j` of `X`, for every `j < n`, since they read the data on the
  bonds `B_Y` only (`Label.readBonds`), which the groups of `X` fix.

## Implementation notes

* **Normalisation in place of commutation.**  The proof of `lem:r-decomposition` says that the
  transformations of two groups `𝒢_i`, `𝒢_j` act on different bonds and commute.  With the action
  by `ũ` on all scales (`Label.stageGaugeTransform`, where the reason is given) they do not commute
  for `i < j`: `ũ_j` is constant on the cells of `T^{(i)}`, so that `ṽ ũ = ũ' ṽ` with `u'` the
  coordinatewise conjugate of `u` by the values of `ṽ` at the centres of these cells.  The
  conjugation preserves the Haar measure of `𝒢_i` (`MeasureTheory.integral_mul_mul_inv_eq_self`),
  which is what the invariance of `θ̄_i` under `𝒢_j` needs; for `i > j` no conjugation of the
  measure is needed.
* **The box.**  The tests `χ'` and `χ_{h,1/2}` read the data in the gauge of
  `def:box-fluctuation`(iv), which is unique only if `Λ_X` does not wrap around the torus
  (`IsSmallOld.existsUnique_isBoxTreeGauge`).  Their invariance needs no such hypothesis: `𝒢_j`
  fixes the data on the tree `T^r_0`, so that the gauge is the same transformation, unique or not,
  and the tests read no data which `𝒢_j` moves (`Core/BoxStageInvariance.lean`).
* **The other components.**  The invariance of `Π^Θ_Y` and `P_Y` under the groups of `X ≠ Y` is
  locality (`Core/StageLocality.lean`, `Core/OperationLocality.lean`): it needs neither the freeness
  `def:treated-components`(v) nor a commutation of the groups of `X` and `Y`, only that distinct
  components are disjoint, and no hypothesis that `Λ_Y` does not wrap around the torus.
* **The range of `j`.**  All the invariances are stated for every `j < n` (the Core states
  `h ≤ j < n`); for `j < h` the group `𝒢_j` acts trivially.

## References

* Core, `lem:r-decomposition` and its proof, `lem:stage-invariance`, `def:r-operation`(i),
  `eq:operation-factors`, `eq:preparatory-gauge`, `lem:gauge-fixing`, `def:box-fluctuation`(v),
  `def:treated-components`(v).
-/

open MeasureTheory Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-! ### The normalisation of `𝒢_i` by `𝒢_j`, `i < j` -/

/-- `ũ` of `u⁻¹` is `ũ⁻¹`. -/
@[simp]
theorem stageBlockGauge_inv {j : ℕ} {hj : j < n} (v : ℓ.stageGaugeSites P X j hj → G.carrier) :
    ℓ.stageBlockGauge P X j hj v⁻¹ = (ℓ.stageBlockGauge P X j hj v)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← stageBlockGauge_mul, inv_mul_cancel, stageBlockGauge_one]

/-- **The conjugating element of `𝒢_i` of `v ∈ 𝒢_j`** (for `i < j`; the proof of
`lem:r-decomposition`): `y ↦ ṽ(c_y)` on the points `y` of `𝖯'_i`, with `c_y` the centre of the cell
`y` of `T^{(i)}` and `ṽ` the transformation `stageBlockGauge` of `v`. -/
def stageGaugeConjFactor {i j : ℕ} (hi : i < n) (hj : j < n)
    (v : ℓ.stageGaugeSites P X j hj → G.carrier) : ℓ.stageGaugeSites P X i hi → G.carrier :=
  fun y ↦ ℓ.stageBlockGauge P X j hj v ((C.cells i (hi.trans_le ℓ.ord_le).le).centre y.1)

@[simp]
theorem stageGaugeConjFactor_apply {i j : ℕ} (hi : i < n) (hj : j < n)
    (v : ℓ.stageGaugeSites P X j hj → G.carrier) (y : ℓ.stageGaugeSites P X i hi) :
    stageGaugeConjFactor hi hj v y =
      ℓ.stageBlockGauge P X j hj v ((C.cells i (hi.trans_le ℓ.ord_le).le).centre y.1) :=
  rfl

@[simp]
theorem stageGaugeConjFactor_inv {i j : ℕ} (hi : i < n) (hj : j < n)
    (v : ℓ.stageGaugeSites P X j hj → G.carrier) :
    stageGaugeConjFactor hi hj v⁻¹ = (stageGaugeConjFactor (P := P) (X := X) hi hj v)⁻¹ := by
  funext y
  simp

/-- **The conjugation of `𝒢_i` by `v ∈ 𝒢_j`** (for `i < j`; the proof of `lem:r-decomposition`):
`u ↦ u'`, `u'(y) = ṽ(c_y) u(y) ṽ(c_y)⁻¹`, the conjugation `MulAut.conj` by the element
`stageGaugeConjFactor` of the group `𝖯'_i → G`.  It preserves the Haar measure of `𝒢_i`
(`measurePreserving_stageGaugeConj`). -/
def stageGaugeConj {i j : ℕ} (hi : i < n) (hj : j < n)
    (v : ℓ.stageGaugeSites P X j hj → G.carrier) :
    MulAut (ℓ.stageGaugeSites P X i hi → G.carrier) :=
  MulAut.conj (stageGaugeConjFactor hi hj v)

@[simp]
theorem stageGaugeConj_apply {i j : ℕ} (hi : i < n) (hj : j < n)
    (v : ℓ.stageGaugeSites P X j hj → G.carrier) (u : ℓ.stageGaugeSites P X i hi → G.carrier)
    (y : ℓ.stageGaugeSites P X i hi) :
    stageGaugeConj hi hj v u y =
      ℓ.stageBlockGauge P X j hj v ((C.cells i (hi.trans_le ℓ.ord_le).le).centre y.1) * u y *
        (ℓ.stageBlockGauge P X j hj v ((C.cells i (hi.trans_le ℓ.ord_le).le).centre y.1))⁻¹ :=
  rfl

/-- The conjugation by `v⁻¹` undoes the conjugation by `v`. -/
theorem stageGaugeConj_stageGaugeConj_inv {i j : ℕ} (hi : i < n) (hj : j < n)
    (v : ℓ.stageGaugeSites P X j hj → G.carrier) (u : ℓ.stageGaugeSites P X i hi → G.carrier) :
    stageGaugeConj hi hj v (stageGaugeConj hi hj v⁻¹ u) = u := by
  funext y
  simp only [stageGaugeConj_apply, stageBlockGauge_inv, Pi.inv_apply]
  group

/-- The conjugation by `v` undoes the conjugation by `v⁻¹`. -/
theorem stageGaugeConj_inv_stageGaugeConj {i j : ℕ} (hi : i < n) (hj : j < n)
    (v : ℓ.stageGaugeSites P X j hj → G.carrier) (u : ℓ.stageGaugeSites P X i hi → G.carrier) :
    stageGaugeConj hi hj v⁻¹ (stageGaugeConj hi hj v u) = u := by
  simpa only [inv_inv] using stageGaugeConj_stageGaugeConj_inv hi hj v⁻¹ u

/-- **`𝒢_i` and `𝒢_j`, `i < j`, normalise each other**: `ṽ ũ = ũ' ṽ` for `u ∈ 𝒢_i`, `v ∈ 𝒢_j`,
with `u'` the conjugate `stageGaugeConj` of `u` by `v`, since `ṽ` is constant on the cells of
`T^{(i)}` (`stageBlockGauge_centre_cubeOf`). -/
theorem stageBlockGauge_mul_stageBlockGauge_of_lt {i j : ℕ} {hi : i < n} {hj : j < n}
    (hij : i < j) (u : ℓ.stageGaugeSites P X i hi → G.carrier)
    (v : ℓ.stageGaugeSites P X j hj → G.carrier) :
    ℓ.stageBlockGauge P X j hj v * ℓ.stageBlockGauge P X i hi u =
      ℓ.stageBlockGauge P X i hi (stageGaugeConj hi hj v u) * ℓ.stageBlockGauge P X j hj v := by
  funext x
  have hi' : i ≤ C.k := (hi.trans_le ℓ.ord_le).le
  have hc := stageBlockGauge_centre_cubeOf (ℓ := ℓ) (P := P) (X := X) hi' hij.le v x
  have hu : ∀ w : ℓ.stageGaugeSites P X i hi → G.carrier, ℓ.stageBlockGauge P X i hi w x =
      C.extendOne i (hi.trans_le ℓ.ord_le) (ℓ.stageGaugePoints P X i hi) w
        ((C.cells i hi').cubeOf x) := fun _ ↦ rfl
  simp only [Pi.mul_apply]
  rw [hu, hu]
  by_cases hy : ∃ a : ℓ.stageGaugeSites P X i hi, a.1 = (C.cells i hi').cubeOf x
  · obtain ⟨a, ha⟩ := hy
    have e : ∀ w : ℓ.stageGaugeSites P X i hi → G.carrier,
        C.extendOne i (hi.trans_le ℓ.ord_le) (ℓ.stageGaugePoints P X i hi) w
          ((C.cells i hi').cubeOf x) = w a :=
      fun w ↦ (congrArg (C.extendOne i _ _ w) ha.symm).trans (Scales.extendOne_apply_coe w a)
    rw [e, e, stageGaugeConj_apply, ha, hc]
    group
  · have e : ∀ w : ℓ.stageGaugeSites P X i hi → G.carrier,
        C.extendOne i (hi.trans_le ℓ.ord_le) (ℓ.stageGaugePoints P X i hi) w
          ((C.cells i hi').cubeOf x) = 1 :=
      fun w ↦ Function.extend_apply' _ _ _ hy
    rw [e, e, mul_one, one_mul]

/-- **`𝒢_i` and `𝒢_j`, `i < j`, normalise each other on the data**: `(W^{ũ})^{ṽ} = (W^{ṽ})^{ũ'}`,
with `u'` the conjugate `stageGaugeConj` of `u` by `v`.

The proof of `lem:r-decomposition` says that the transformations of `𝒢_i` and `𝒢_j` act on
different bonds and commute.  With the action by `ũ` on all scales they do not commute; they
normalise each other, and the conjugation preserves the Haar measure of `𝒢_i`
(`integral_stageGaugeConj`), which is what the invariance of `θ̄_i` under `𝒢_j` needs
(`IsSmallOld.isStageInvariant_stageGaugeAverage_of_ne`; recorded in the deviation ledger). -/
theorem stageGaugeTransform_stageGaugeTransform_of_lt {i j : ℕ} {hi : i < n} {hj : j < n}
    (hij : i < j) (u : ℓ.stageGaugeSites P X i hi → G.carrier)
    (v : ℓ.stageGaugeSites P X j hj → G.carrier) (W : Data G C.toScales) :
    ℓ.stageGaugeTransform P X j hj v (ℓ.stageGaugeTransform P X i hi u W) =
      ℓ.stageGaugeTransform P X i hi (stageGaugeConj hi hj v u)
        (ℓ.stageGaugeTransform P X j hj v W) := by
  simp only [stageGaugeTransform, Data.gauge_gauge,
    stageBlockGauge_mul_stageBlockGauge_of_lt hij u v]

/-- **The conjugation by `v ∈ 𝒢_j` preserves the Haar measure of `𝒢_i`**: the product of the Haar
measures is left and right invariant (`MeasureTheory.measurePreserving_mul_mul_inv`). -/
theorem measurePreserving_stageGaugeConj [CompactSpace G.carrier] {i j : ℕ} (hi : i < n)
    (hj : j < n) (v : ℓ.stageGaugeSites P X j hj → G.carrier) :
    MeasurePreserving (stageGaugeConj hi hj v) (Measure.pi fun _ ↦ haar G)
      (Measure.pi fun _ ↦ haar G) :=
  measurePreserving_mul_mul_inv _ _

/-- **The conjugation by `v ∈ 𝒢_j` preserves the Haar measure of `𝒢_i`**, in integrals
(`MeasureTheory.integral_mul_mul_inv_eq_self`). -/
theorem integral_stageGaugeConj [CompactSpace G.carrier] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {i j : ℕ} (hi : i < n) (hj : j < n)
    (v : ℓ.stageGaugeSites P X j hj → G.carrier)
    (f : (ℓ.stageGaugeSites P X i hi → G.carrier) → E) :
    ∫ u, f (stageGaugeConj hi hj v u) ∂(Measure.pi fun _ ↦ haar G) =
      ∫ u, f u ∂(Measure.pi fun _ ↦ haar G) :=
  integral_mul_mul_inv_eq_self _ f _

namespace IsSmallOld

variable [CompactSpace G.carrier] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-! ### The invariance of `θ̄_j` -/

/-- **`θ̄_j` is invariant under its own group `𝒢_j`** at the level of the data `W = V^{(m)}`:
`θ̄_j(W^v) = ∫ (𝗀_j ψ_j)(W^{uv}) du = θ̄_j(W)` by the right invariance of the Haar measure. -/
theorem stageGaugeAverage_stageGaugeTransform (m : ℕ) (hm : P.oldOrder n + m < n)
    (v : ℓ.stageGaugeSites P.toOperationParams X (P.oldOrder n + m) hm → G.carrier)
    (W : Data G C.toScales) (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    hX.stageGaugeAverage hL 𝔫 m hm (ℓ.stageGaugeTransform P.toOperationParams X _ hm v W) A =
      hX.stageGaugeAverage hL 𝔫 m hm W A := by
  simp only [stageGaugeAverage, stageGaugeTransform_stageGaugeTransform]
  exact integral_mul_right_eq_self
    (fun u ↦ hX.stageWeight hL 𝔫 m hm (ℓ.stageGaugeTransform P.toOperationParams X _ hm u W) A) v

/-- **`θ̄_j` is invariant under its own group `𝒢_j`** (Core, `lem:r-decomposition`, proof: "by the
invariance of the Haar measure of `𝒢_i`"), as a function of the data of the label. -/
theorem isStageInvariant_stageGaugeAverage_self (m : ℕ) (hm : P.oldOrder n + m < n)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    ℓ.IsStageInvariant P.toOperationParams X (P.oldOrder n + m) hm fun V ↦
      hX.stageGaugeAverage hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) A :=
  fun v V ↦ by
    dsimp only
    rw [stageData_stageGaugeTransform, hX.stageGaugeAverage_stageGaugeTransform]

/-- **`θ̄_i` is invariant under `𝒢_j`, `i ≠ j`, if `𝗀_i ψ_i` is** (Core, `lem:r-decomposition`,
proof), as functions of the data of the label.  For `j < i`, `ũ_i ṽ_j = ṽ'_j ũ_i`
(`stageGaugeTransform_stageGaugeTransform_of_lt`), and `𝗀_i ψ_i` absorbs `ṽ'`.  For `i < j`,
`ṽ_j ũ_i = ũ'_i ṽ_j`: the transformation `ṽ` is absorbed by `𝗀_i ψ_i` after the change of
variables `u ↦ u'` of `𝒢_i`, which preserves its Haar measure (`integral_stageGaugeConj`); the
Core's commutation of `𝒢_i` and `𝒢_j` is replaced by this normalisation. -/
theorem isStageInvariant_stageGaugeAverage_of_ne {l j : ℕ} {hj : j < n}
    (hl : P.oldOrder n + l < n) (hlj : P.oldOrder n + l ≠ j)
    (A : Form1 N (C.cellNum (P.oldOrder n + l)))
    (hw : ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.stageWeight hL 𝔫 l hl (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) A) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.stageGaugeAverage hL 𝔫 l hl (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) A := by
  intro v V
  dsimp only
  simp only [stageGaugeAverage, stageData_stageGaugeTransform]
  rcases lt_or_gt_of_ne hlj with hlj | hjl
  · -- `i < j`: the change of variables `u ↦ u'` of `𝒢_i`, which preserves its Haar measure
    rw [← integral_stageGaugeConj hl hj v]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [← stageGaugeTransform_stageGaugeTransform_of_lt hlj, ← stageData_stageGaugeTransform,
      ← stageData_stageGaugeTransform]
    exact hw _ _
  · -- `j < i`: `ṽ'` is absorbed pointwise
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [stageGaugeTransform_stageGaugeTransform_of_lt hjl v u, ← stageData_stageGaugeTransform,
      ← stageData_stageGaugeTransform]
    exact hw _ _

/-- **`θ̄_i` is invariant under `𝒢_j`, `j < i`**, with no hypothesis: `𝗀_i ψ_i` is
(`isStageInvariant_stageWeight_of_lt`). -/
theorem isStageInvariant_stageGaugeAverage_of_lt {l j : ℕ} {hj : j < n}
    (hl : P.oldOrder n + l < n) (hjl : j < P.oldOrder n + l)
    (A : Form1 N (C.cellNum (P.oldOrder n + l))) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.stageGaugeAverage hL 𝔫 l hl (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) A :=
  hX.isStageInvariant_stageGaugeAverage_of_ne hL 𝔫 hl hjl.ne' A
    (hX.isStageInvariant_stageWeight_of_lt hL 𝔫 hl hjl A)

/-- **`θ̄_i` is invariant under every group `𝒢_j`, `j < n`** (Core, `lem:r-decomposition`, the first
assertion): under its own group by `isStageInvariant_stageGaugeAverage_self`, under the others by
`isStageInvariant_stageGaugeAverage_of_ne` with `lem:stage-invariance`(iii) for `𝗀_i ψ_i`
(`isStageInvariant_stageWeight`, which takes the hypotheses of `thm:minimiser` on the sequence
`l + 1`). -/
theorem isStageInvariant_stageGaugeAverage [NeZero N] {l : ℕ} {B₃ : ℝ}
    (H' : (hX.stageLocalSeq hL 𝔫 (l + 1)).MinimiserHyp 𝔫.cubeTest.hr
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (j : ℕ) (hj : j < n) (hl : P.oldOrder n + l < n)
    (A : Form1 N (C.cellNum (P.oldOrder n + l))) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.stageGaugeAverage hL 𝔫 l hl (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) A := by
  by_cases hlj : P.oldOrder n + l = j
  · subst hlj
    exact hX.isStageInvariant_stageGaugeAverage_self hL 𝔫 l hl A
  · exact hX.isStageInvariant_stageGaugeAverage_of_ne hL 𝔫 hl hlj A
      (isStageInvariant_stageWeight H' j hj hl hlj A)

/-! ### The invariance of `φ_Λ` -/

/-- **`lem:stage-invariance`(iii), the factor `χ' χ_{h,1/2}` of `φ_Λ`** (Core): for every
`j < n`, `χ' χ_{h,1/2}`, as a function of the data of the label (through `V^{(N)}`), is invariant
under `𝒢_j`.

* **The argument.**  `𝒢_j` commutes with the passage to `V^{(N)}`
  (`stageData_stageGaugeTransform`), and fixes the data on every bond which `χ' χ_{h,1/2}` reads
  (`boxFluctuationFactor_stageGaugeTransform`, `Core/BoxStageInvariance.lean`): the field `V_n`,
  the bonds of `𝐁₀`, which are bonds of the layers of the last sequence, the bonds of `T^r_0`, and
  the bonds within `W_h^{∼2}`.  The Core's argument ("formed from the plaquettes of the
  configurations and from the regularity of the data, which are invariant by (i)") is not needed.
* **Stronger than (iii).**  (iii) states the invariance of the product `χ_{n,Λ} χ' χ_{h,1/2}` for
  `h ≤ j < n`; this states it for `χ' χ_{h,1/2}` alone and for every `j < n`, with no hypothesis
  that `Λ_X` does not wrap around the torus and no hypothesis of `thm:minimiser` on the sequence
  localised to `Y_h`: the data on `T^r_0` are fixed, so that the gauge of `def:box-fluctuation`(iv),
  unique or not, does not change.  The case `n₀ < j < n` needs no separate argument. -/
theorem isStageInvariant_boxFluctuationFactor {j : ℕ} {hj : j < n} (R : SignedPerm (Fin 4))
    (s : ℝ) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.boxFluctuationFactor hL 𝔫 R s
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth) := fun u V ↦ by
  dsimp only
  rw [stageData_stageGaugeTransform]
  exact hX.boxFluctuationFactor_stageGaugeTransform hL 𝔫 R s u _

/-- **`lem:stage-invariance`(iii), the factor of the box `φ_Λ = χ_{n,Λ} χ' χ_{h,1/2}`** (Core): for
every `j < n`, `φ_Λ`, as a function of the data of the label (through `V^{(N)}`), is invariant under
`𝒢_j`.  `χ_{n,Λ}` is a function of `V_n` (`isStageInvariant_stageData_apply_of_lt`);
`χ' χ_{h,1/2}` is `isStageInvariant_boxFluctuationFactor`.  The Core states it for `h ≤ j < n`. -/
theorem isStageInvariant_boxFactor {j : ℕ} {hj : j < n} (R : SignedPerm (Fin 4)) (s : ℝ) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.boxFactor hL 𝔫 R s (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth) :=
  (isStageInvariant_stageData_apply_of_lt 𝔫.cubeTest.hr hj P.depth
    (ℓ.boxTestFactorAt P X 𝔫)).mul
    (hX.isStageInvariant_boxFluctuationFactor hL 𝔫 R s)

/-! ### The invariance of `P_X` -/

/-- **The products of the operation are invariant under `𝒢_j`, `j < n`, if their functions of the
stages are** (Core, `lem:r-decomposition`, proof): `χ^{(0)}_X`, `φ_m` and `φ_Λ` are, by
`lem:stage-invariance`(iii), under the hypotheses of `thm:minimiser` on the localised sequences of
the stages. -/
theorem isStageInvariant_operationProduct [NeZero N] {B₃ : ℝ} (H : hX.StagesMinimal hL 𝔫 B₃)
    {j : ℕ} {hj : j < n}
    {F : (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
      Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ}
    (R : SignedPerm (Fin 4)) (s : ℝ) (A : (j : ℕ) → Form1 N (C.cellNum j))
    (hF : ∀ m (hm : P.oldOrder n + m < n), ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      F m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (A (P.oldOrder n + m))) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.operationProduct hL 𝔫 F R s V A :=
  ((isStageInvariant_cascadeFunction (H 0) j hj).mul
    (IsStageInvariant.finset_prod (univ : Finset (Fin P.depth)) fun m _ ↦
      (isStageInvariant_stageFactor (H (m + 1)) j hj (hX.isActive.oldOrder_add_lt m.2)).mul
        (hF m (hX.isActive.oldOrder_add_lt m.2)))).mul
    (hX.isStageInvariant_boxFactor hL 𝔫 R s)

/-- **`P_X` is invariant under the groups `𝒢_j`, `j < n`** (Core, `lem:r-decomposition`, the first
assertion, for `h ≤ j < n`): its factors `χ^{(0)}_X`, `φ_m`, `φ_Λ` (`lem:stage-invariance`(iii))
and `θ̄_{h+m}` (`isStageInvariant_stageGaugeAverage`) are, under the hypotheses of `thm:minimiser`
on the localised sequences of the stages. -/
theorem isStageInvariant_operationAverageProduct [NeZero N] {B₃ : ℝ}
    (H : hX.StagesMinimal hL 𝔫 B₃) {j : ℕ} {hj : j < n} (R : SignedPerm (Fin 4)) (s : ℝ)
    (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.operationAverageProduct hL 𝔫 R s V A :=
  hX.isStageInvariant_operationProduct hL 𝔫 H R s A fun m hm ↦
    hX.isStageInvariant_stageGaugeAverage hL 𝔫 (H (m + 1)) j hj hm _

/-! ### The groups of the other components -/

variable {Y : Finset (C.pi n ℓ.ord_le).Idx}

omit [CompactSpace G.carrier] in
include hX in
/-- **A function which reads the bonds `B_Y` of a second small and old component `Y` only is
invariant under the groups `𝒢_j` of `X`**, for every `j < n` (Core, the proof of
`lem:r-decomposition`: "the groups of different components acting on different bonds";
`IsSmallOld.apply_stageGaugeTransform_eq_of_dependsOnBonds`). -/
theorem isStageInvariant_of_dependsOnBonds {α : Type*} {F : Data G C.toScales → α}
    (hY : ℓ.IsSmallOld P.toOperationParams Y) (hXY : X ≠ Y) {j : ℕ} {hj : j < n}
    (hF : Data.DependsOnBonds F (ℓ.readBonds Y)) :
    ℓ.IsStageInvariant P.toOperationParams X j hj F :=
  hX.apply_stageGaugeTransform_eq_of_dependsOnBonds hF hY hXY

include hX in
/-- **`Π^Θ_Y` of a small and old component `Y ≠ X` is invariant under the groups `𝒢_j` of the small
and old component `X`**, for every `j < n` (Core, `lem:r-decomposition`, proof: "the groups of
different components acting on different bonds").  The transformations `ũ` of `𝒢_j` of `X` are
`1` off `X`, and distinct components are disjoint (`IsSmallOld.disjoint_unionSites`), so they fix
the data on the bonds `B_Y` (`IsSmallOld.eqOn_stageGaugeTransform_readBonds`); `Π^Θ_Y` reads the
data there only (`dependsOnBonds_operationProduct`, `dependsOnBonds_stageWeight_readBonds`),
whether or not `Λ_Y` wraps around the torus.  The freeness `def:treated-components`(v) is not
used, and the Core's range `h ≤ j` is not needed. -/
theorem isStageInvariant_operationGaugeProduct_of_ne (hY : ℓ.IsSmallOld P.toOperationParams Y)
    (hXY : X ≠ Y) {j : ℕ} {hj : j < n} (R : SignedPerm (Fin 4)) (s : ℝ)
    (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hY.operationGaugeProduct hL 𝔫 R s V A :=
  hX.isStageInvariant_of_dependsOnBonds hY hXY <|
    hY.dependsOnBonds_operationProduct hL 𝔫 (hY.dependsOnBonds_stageWeight_readBonds hL 𝔫) R s A

include hX in
/-- **`P_Y` of a small and old component `Y ≠ X` is invariant under the groups `𝒢_j` of the small
and old component `X`**, for every `j < n` (Core, `lem:r-decomposition`, proof: "the groups of
different components acting on different bonds"), as
`isStageInvariant_operationGaugeProduct_of_ne`: the averages `θ̄^Y_i` read the data on `B_Y` only,
since `𝗀_iψ_i` does and agreement on a set of bonds survives a common gauge transformation
(`dependsOnBonds_stageGaugeAverage_readBonds`); no commutation of the groups of `X` and `Y` is
needed. -/
theorem isStageInvariant_operationAverageProduct_of_ne (hY : ℓ.IsSmallOld P.toOperationParams Y)
    (hXY : X ≠ Y) {j : ℕ} {hj : j < n} (R : SignedPerm (Fin 4)) (s : ℝ)
    (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hY.operationAverageProduct hL 𝔫 R s V A :=
  hX.isStageInvariant_of_dependsOnBonds hY hXY <| hY.dependsOnBonds_operationProduct hL 𝔫
    (hY.dependsOnBonds_stageGaugeAverage_readBonds hL 𝔫) R s A

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
