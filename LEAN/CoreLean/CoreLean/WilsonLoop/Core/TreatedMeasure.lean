module

public import CoreLean.WilsonLoop.Core.BoxWeight
public import CoreLean.WilsonLoop.Core.ComponentIntegral
public import CoreLean.WilsonLoop.Core.RegionIndicatorComponents
public import CoreLean.WilsonLoop.Core.StepComponentForm
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiWithDensity
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.MeasurableSpace.Sigma
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensityIntegral

/-!
# The measure of a treated component

The integral `𝐓'_n(X)` over the old fields of a small and old component `X` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:r-operation`(v)) is formed with a positive measure
`μ_X` on the variables `f = (B', (B_j), (A'_j), F)` (`def:component-measure`), which does not read
the new field.  This file defines the measure clause by clause and relates its variables to the
component forms of the terms.

## The definition of the Core

For the signed permutation `r` of the axes, `dμ^r_X(f)` is the product of
* `χ'(B') ∏_{b ∈ 𝐁₀ \ T^r_0} σ(B'(b)) dB'(b)`, the fluctuation field of the box;
* `χ'^{(j)}(B_j) g_j^{𝖽 #D*_j} dB_j` for `h ≤ j < n`, the coordinates of the stages;
* `χ^{(j)}_cpl(A'_j) ν^{(j)}_X(dA'_j)` for `h ≤ j < n`, the outer variables of the steps `j + 1`:
  `ν^{(j)}_X` is the Lebesgue measure on the bonds `𝖡^out_{Z_{j+1} ∩ X}` times `𝟏_{Λ_{j+1}}` and the
  factors of `χ^{(j)}` of the cubes in `X`;
* `χ_{h,1/2}(F) λ_h(dF)`, the fields of the old region: `λ_h` is the product of `τ⁰_{Z_h ∩ X}` and
  of the Haar measure of the field at scale `h` on the bonds with an end in `Ω_h ∩ W_h^{∼1}`.

The integral over the component is over the disjoint union of the spaces for the `384` signed
permutations, with the measure `dμ^r_X/384` on each.

## Main definitions

* `Label.IsSmallOld.boxVariableMeasure`, `Label.stageVariableMeasure`, `Label.outerVariableMeasure`
  (`ν^{(j)}_X`), `Label.cplVariableMeasure`, `Label.OldRegionFields.measure`: the factors.
* `Label.OldRegionFields`: the fields `F` of the old region with the measure `τ⁰`, and
  `Label.OldRegionFields.ofComponentForm`: those of a term of the order `h`.
* `Label.IsSmallOld.treatedMeasure`: **the measure `μ^r_X`**;
  `Label.IsSmallOld.treatedMeasureMean`: the measure on the disjoint union over `r`.
* `DensityTerm.ComponentForm.ComponentIntegral.ofTreatedMeasure`: the integrals over the old fields
  of a component (`ComponentIntegral`) formed with `μ_X`.

## Main results

* The measures are σ-finite.  `boxVariableMeasure_univ_le_one`, `stageVariableMeasure_univ`,
  `cplVariableMeasure_le`, `OldRegionFields.measure_le`: the masses of the factors, whose densities
  are measurable (`measurable_outerVariableWeight` and the lemmas after it);
  `ae_treatedMeasure`: the bounds on `B'` and `B_j` in the support of `μ^r_X`.
* `Label.IsSmallOld.lintegral_treatedMeasureMean`: the integral over the disjoint union is the mean
  over `r`.
* `Label.AreSmallOld.regionIndicator_eq_mul_prod_outerVariableAt`: the indicator `𝟏_{Λ_{j+1}}` is
  the product of the condition on the label, of the factor of `Z_{j+1}` off the treated components,
  and of the factors in the measures of the treated components.
* `Label.mem_componentOuterBonds_step`,
  `CoreTerm.stepVarComponent_outer_eq_iff_mem_componentOuterBonds`:
  the outer variables of the last step in `X` are those which the component form of the new term
  (`CoreTerm.stepTermComponentForm`) assigns to `X`.

## Implementation notes

* **The masses.**  The Core does not normalise `μ_X`.  The outer variables have the Lebesgue
  measure and only the bonds of the tests are bounded, so `μ_X` is σ-finite and not finite in
  general; the weights of `def:left-behind`(K5) make the integrals converge.
* **`𝟏_{Λ_{j+1}}` in `X`.**  The indicator is a function of the outer variable on all the components
  of `Z_{j+1}`.  By `lem:region-components` it is the product of a condition on the label and of one
  function for each component (`CubeSystem.regionIndicator_eq_mul_prod`).  The factor of
  `Z_{j+1} ∩ X` is the one here, with `𝖱 = ∅`: by `eq:old-component` the set `𝖱` of the step `j + 1`
  is empty in `X`.  `Label.AreSmallOld.regionIndicator_eq_mul_prod_outerVariableAt` proves that the
  indicator is the product of these factors and of that of the rest of `Z_{j+1}`.
* **The threshold `ϑ_j/K_m`** of the cascade is the argument `t`, as in
  `CubeSystem.regionIndicator`.
* **The outer variables are extended by zero** (`outerVariableAt`) off `𝖡^out_{Z_{j+1} ∩ X}` in the
  factors which read them, as `def:step-operation` says: the factors of the cubes outside
  `Λ_{j+1}` are read at the bonds which are not in `𝖻^*(Λ_{j+1})`.
* **The old region is data** (`OldRegionFields`).  The label of the order `h` of the Core is a label
  of an earlier density, whose term carries `τ⁰`; a label of the order `n` does not contain it.
  `ofComponentForm` takes it from the component form of a term of the order `h`, in which the
  measures `τ_Z` are free of the relic terms already (`Core/ComponentForm.lean`).  It takes the
  product over the components of `Z_h` in `X`; for a small and old `X` this is one component, since
  `Z_h ∩ X` is a box (`def:treated-components`(ii)).
* **The gauge of `F`.**  `F` is the field in the gauge of `def:box-fluctuation`(iv).  The test
  `χ_{h,1/2}` is therefore read at `F` itself (`boxHalfFactorAt`), not at its gauge transform.

## References

* Core, `def:component-measure`, `def:box-fluctuation`, `def:preparatory-tests`,
  `def:step-operation`, `lem:region-components`, `def:density`(iv), `thm:r-operation`(v).
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N}

/-! ### The bonds of the variables -/

namespace Label

variable (ℓ : Label C n)

/-- The order `h = n - N` is at most the number of scales. -/
theorem oldOrder_le_k (ℓ : Label C n) (P : OperationParams) : P.oldOrder n ≤ C.k :=
  (Nat.sub_le _ _).trans ℓ.ord_le

variable (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (j : ℕ) (hj : j < n)

/-- **The bonds `𝖡^out_{Z_{j+1} ∩ X}` of the outer variable `A'_j` of the step `j + 1` in `X`**
(Core, `def:step-operation`, `def:component-weight`): the bonds of `𝖻^*(Ω_{j+1})` with an end in
`Z_{j+1} ∩ X`.  They are not bonds of `𝖻^*(Λ_{j+1})`, since `Z_{j+1}` is the complement of `Λ_{j+1}`
(`disjoint_componentOuterBonds_bondsWithin`). -/
def componentOuterBonds : Finset (Fin 4 × Site (C.cellNum j)) :=
  C.stepStarBonds j (hj.trans_le ℓ.ord_le) (ℓ.Ω (j + 1)) ∩
    C.bondsMeeting j (hj.trans_le ℓ.ord_le).le (ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X)

theorem disjoint_componentOuterBonds_bondsWithin :
    Disjoint (ℓ.componentOuterBonds X j hj)
      (C.bondsWithin j (hj.trans_le ℓ.ord_le).le (ℓ.Λ (j + 1))) := by
  refine disjoint_left.2 fun b hb hb' ↦ ?_
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb'
  rcases Scales.mem_bondsMeeting.1 (mem_inter.1 hb).2 with h | h
  · exact mem_compl.1 (mem_inter.1 h).1 h₁
  · exact mem_compl.1 (mem_inter.1 h).1 h₂

/-- **The bonds of `T^{(h)}` on which the field `F` of `λ_h` is Haar distributed** (Core,
`def:component-measure`): those with an end in `Ω_h ∩ W_h^{∼1}` (operations of `𝗋_{h+1}`) which meet
no relic region of the scale `h`.  As in `Label.haarBonds`, the field on the bonds of a relic region
`(Y, h)` belongs to the fields of the component of `Z_h`. -/
def oldHaarBonds : Finset (Fin 4 × Site (C.cellNum (P.oldOrder n))) :=
  C.bondsMeeting _ (ℓ.oldOrder_le_k P) (ℓ.Ω (P.oldOrder n) ∩ ℓ.oldNbhd X (P.oldOrder n) 1) \
    (ℓ.relicsAt (P.oldOrder n)).biUnion fun r ↦ C.bondsMeeting _ (ℓ.oldOrder_le_k P) r.2

variable {ℓ P X} in
/-- **The bonds of `𝐁₀ \ T^r_0`** (Core, `def:box-fluctuation`(i), (iii)), with their scales: the
bonds of the variable `B'` of the box of `X`. -/
def IsSmallOld.boxVariableBonds (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (R : SignedPerm (Fin 4)) :
    Finset (Σ i : Fin (C.k + 1), Fin 4 × Site (C.cellNum i)) :=
  univ.sigma fun i ↦ hX.boxBonds hL i (Nat.lt_succ_iff.1 i.2) \
    ℓ.boxTree P X R i (Nat.lt_succ_iff.1 i.2)

end Label

/-! ### The factors of the measure -/

section Factors

/-- The fields with `c ‖B(b)‖ < δ` at every bond form a measurable set. -/
theorem measurableSet_forall_norm_val_lt (hG : G.LieInput) (ι : Type*) [Countable ι] (c δ : ℝ) :
    MeasurableSet {B : ι → LieSpace hG | ∀ b, c * ‖LieSpace.val (B b)‖ < δ} := by
  rw [Set.ofPred_forall]
  exact .iInter fun b ↦ measurableSet_lt (measurable_const.mul
    (LieSpace.continuous_val.measurable.comp (measurable_pi_apply b)).norm) measurable_const

/-- The volume of the fields with `g ‖B(b)‖ < δ` at every bond. -/
theorem volume_forall_mul_norm_val_lt {hG : G.LieInput} {ι : Type*} [Fintype ι] {g : ℝ} (hg : 0 < g)
    (δ : ℝ) : volume {B : ι → LieSpace hG | ∀ b, g * ‖LieSpace.val (B b)‖ < δ} =
      ENNReal.ofReal (g ^ (Module.finrank ℝ (LieSpace hG) * Fintype.card ι))⁻¹ *
        volume {Y : LieSpace hG | ‖LieSpace.val Y‖ < δ} ^ Fintype.card ι := by
  have h : {B : ι → LieSpace hG | ∀ b, g * ‖LieSpace.val (B b)‖ < δ} =
      Set.univ.pi fun _ ↦ g⁻¹ • {Y : LieSpace hG | ‖LieSpace.val Y‖ < δ} := by
    ext B
    rw [Set.mem_univ_pi]
    refine forall_congr' fun b ↦ ?_
    rw [Set.mem_inv_smul_set_iff₀ hg.ne', Set.mem_ofPred_eq, map_smul, norm_smul,
      Real.norm_of_nonneg hg.le]
  rw [h, volume_pi_pi, prod_const, card_univ, Measure.addHaar_smul, mul_pow,
    abs_of_pos (by positivity),
    ← ENNReal.ofReal_pow (by positivity), inv_pow, inv_pow, pow_mul]

variable [CompactSpace G.carrier]

/-- The density `∏_b σ(B'(b))` of the Haar measure in the exponential coordinates: the product
measure `∏_b σ(B'(b)) dB'(b)` is the product of the measures `chartHaar`. -/
theorem withDensity_prod_haarDensity (hG : G.LieInput) (ι : Type*) [Fintype ι] :
    ((volume : Measure (ι → LieSpace hG)).withDensity
      fun B ↦ ∏ b, ENNReal.ofReal (haarDensity hG (B b))) = Measure.pi fun _ ↦ chartHaar hG := by
  have h : (volume : Measure (LieSpace hG)).withDensity
      (fun x ↦ ENNReal.ofReal (haarDensity hG x)) = chartHaar hG := by
    rw [chartHaar_eq_withDensity, ← withDensity_indicator (measurableSet_chartBall hG)]
    congr 1
    funext x
    by_cases hx : x ∈ chartBall hG
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, haarDensity_eq_zero_of_notMem hG hx, ENNReal.ofReal_zero]
  rw [← h, Measure.pi_withDensity fun _ ↦ (measurable_haarDensity hG).ennreal_ofReal]
  rfl

theorem chartHaar_univ_le_one (hG : G.LieInput) : chartHaar hG Set.univ ≤ 1 := by
  rw [chartHaar_apply hG MeasurableSet.univ]
  exact prob_le_one

instance (hG : G.LieInput) : IsFiniteMeasure (chartHaar hG) :=
  ⟨(chartHaar_univ_le_one hG).trans_lt ENNReal.one_lt_top⟩

namespace Label

variable (ℓ : Label C n)

section Box

variable {ℓ} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hG : G.LieInput)
  (R : SignedPerm (Fin 4))

/-- **The measure of the fluctuation field of the box** (Core, `def:component-measure`):
`χ'(B') ∏_{b ∈ 𝐁₀ \ T^r_0} σ(B'(b)) dB'(b)`, with the characteristic function `χ'` of
`‖B'(b)‖ < δ'_n` (`def:box-fluctuation`(iv); `B' = 0` on `T^r_0`) and the density `σ` of the Haar
measure in exponential coordinates (`haarDensity`, zero off the ball `‖X‖ < log 2`). -/
def IsSmallOld.boxVariableMeasure : Measure (hX.boxVariableBonds hL R → LieSpace hG) :=
  (volume.withDensity fun B ↦ ∏ b, ENNReal.ofReal (haarDensity hG (B b))).restrict
    {B | ∀ b, ‖LieSpace.val (B b)‖ < P.δ' n}

/-- **The mass of the fluctuation field of the box is at most one.** -/
theorem IsSmallOld.boxVariableMeasure_univ_le_one :
    hX.boxVariableMeasure hL hG R Set.univ ≤ 1 := by
  rw [boxVariableMeasure, withDensity_prod_haarDensity]
  refine (Measure.restrict_apply_le _ _).trans ?_
  rw [Measure.pi_univ]
  exact prod_le_one₀ (fun _ _ ↦ zero_le) fun _ _ ↦ chartHaar_univ_le_one hG

instance : IsFiniteMeasure (hX.boxVariableMeasure hL hG R) :=
  ⟨(hX.boxVariableMeasure_univ_le_one hL hG R).trans_lt ENNReal.one_lt_top⟩

end Box

section Stage

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)
  (j : ℕ) (hj : j < n)

/-- **The measure of the coordinates of a stage** (Core, `def:component-measure`):
`χ'^{(j)}(B_j) g_j^{𝖽 #D*_j} dB_j`, with `𝖽 = dim 𝔤` and the characteristic function `χ'^{(j)}` of
`g_j ‖B_j(b)‖ < δ'_j` for all `b ∈ D*_j` (`def:preparatory-tests`(v)). -/
def stageVariableMeasure :
    Measure (ℓ.stageStarBonds P.toOperationParams X j hj → LieSpace 𝔫.cubeTest.hG) :=
  ENNReal.ofReal (𝔫.g j ^ (Module.finrank ℝ (LieSpace 𝔫.cubeTest.hG) *
      #(ℓ.stageStarBonds P.toOperationParams X j hj))) •
    volume.restrict {B | ∀ b, 𝔫.g j * ‖LieSpace.val (B b)‖ < P.δ' j}

/-- **The outer variable `A'_j` at the bonds of `T^{(j)}`**, extended by zero. -/
def outerVariableAt (A : ℓ.componentOuterBonds X j hj → LieSpace 𝔫.cubeTest.hG) :
    Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG :=
  Function.extend Subtype.val A 0

/-- **The factors of the measure `ν^{(j)}_X`** (Core, `def:component-measure`,
`def:step-operation`): the factor of `Z_{j+1} ∩ X` in the indicator `𝟏_{Λ_{j+1}}`
(`AreSmallOld.regionIndicator_eq_mul_prod_outerVariableAt`) and the factors of `χ^{(j)}` of the
cubes of `𝗌_{j+1}` in `X`, in `Ω_{j+1}^{∼-1} \ Λ_{j+1}`, functions of the outer variable. -/
def outerVariableWeight (t : ℝ≥0∞) (A : ℓ.componentOuterBonds X j hj → LieSpace 𝔫.cubeTest.hG) :
    ℝ :=
  let hk := hj.trans_le ℓ.ord_le
  let a := fluctMagnitude (𝔫.g j) (ℓ.outerVariableAt X 𝔫 j hj A)
  C.pieceIndicator hk ((C.r (j + 1) hk).inner (ℓ.Ω (j + 1))) ∅ t (ℓ.stepLargeCubes X j hj) a *
    fluctPassProduct hk (𝔫.ϑ j) a ((C.s (j + 1) hk).inner ((C.pi n ℓ.ord_le).unionSites X ∩
      ((C.r (j + 1) hk).shrinkSites (ℓ.Ω (j + 1)) 1 \ ℓ.Λ (j + 1))))

/-- **The measure `ν^{(j)}_X`** (Core, `def:component-measure`): the Lebesgue measure of the outer
variable `A'_j` on `𝖡^out_{Z_{j+1} ∩ X}` times the factors `outerVariableWeight`. -/
def outerVariableMeasure (t : ℝ≥0∞) :
    Measure (ℓ.componentOuterBonds X j hj → LieSpace 𝔫.cubeTest.hG) :=
  volume.withDensity fun A ↦ ENNReal.ofReal (ℓ.outerVariableWeight X 𝔫 j hj t A)

/-- `χ^{(j)}_cpl(A'_j) ν^{(j)}_X(dA'_j)`. -/
def cplVariableMeasure (t : ℝ≥0∞) :
    Measure (ℓ.componentOuterBonds X j hj → LieSpace 𝔫.cubeTest.hG) :=
  (ℓ.outerVariableMeasure X 𝔫 j hj t).withDensity fun A ↦ ENNReal.ofReal
    (ℓ.stageOuterTest X 𝔫 j hj fun μ y ↦ LieSpace.val (ℓ.outerVariableAt X 𝔫 j hj A (μ, y)))

instance : SigmaFinite (ℓ.stageVariableMeasure P X 𝔫 j hj) := by
  unfold stageVariableMeasure
  exact inferInstanceAs (SigmaFinite ((_ : ℝ≥0) • _))

instance (t : ℝ≥0∞) : SigmaFinite (ℓ.outerVariableMeasure X 𝔫 j hj t) :=
  SigmaFinite.withDensity_ofReal _

instance (t : ℝ≥0∞) : SigmaFinite (ℓ.cplVariableMeasure X 𝔫 j hj t) :=
  SigmaFinite.withDensity_ofReal _

variable {ℓ P X 𝔫 j hj}

omit [CompactSpace G.carrier] in
theorem outerVariableAt_apply (A : ℓ.componentOuterBonds X j hj → LieSpace 𝔫.cubeTest.hG)
    (b : ℓ.componentOuterBonds X j hj) : ℓ.outerVariableAt X 𝔫 j hj A b = A b :=
  Subtype.val_injective.extend_apply A 0 b

omit [CompactSpace G.carrier] in
/-- The extension by zero is continuous. -/
theorem continuous_outerVariableAt : Continuous (ℓ.outerVariableAt X 𝔫 j hj) := by
  refine continuous_pi fun b ↦ ?_
  by_cases h : ∃ a : ℓ.componentOuterBonds X j hj, a.1 = b
  · obtain ⟨a, rfl⟩ := h
    simpa only [outerVariableAt, Subtype.val_injective.extend_apply] using continuous_apply a
  · simpa only [outerVariableAt, Function.extend_apply' _ _ _ h] using continuous_const

omit [CompactSpace G.carrier] in
/-- The factors of `ν^{(j)}_X` are Borel functions of the outer variable. -/
theorem measurable_outerVariableWeight (t : ℝ≥0∞) :
    Measurable (ℓ.outerVariableWeight X 𝔫 j hj t) := by
  have ha (b) : Measurable fun A ↦ fluctMagnitude (𝔫.g j) (ℓ.outerVariableAt X 𝔫 j hj A) b :=
    ((continuous_fluctMagnitude_apply _ b).comp continuous_outerVariableAt).measurable
  unfold outerVariableWeight
  exact (CubeSystem.measurable_pieceIndicator ha).mul (measurable_fluctPassProduct ha _ _)

omit [CompactSpace G.carrier] in
/-- **The indicator `𝟏_{Λ_{j+1}}` in the measures of the treated components** (Core,
`def:component-measure`, `lem:region-components`): for a set `𝒳` of small and old components and a
step `j + 1`, `h ≤ j < n`, whose set `𝖱` has no cube in them, the indicator at a field `A` is the
product of the condition on the label, of the factor of the cubes of `Z_{j+1}` off `𝒳`, and for
every `X ∈ 𝒳` of the first factor of `outerVariableWeight` at the outer variable of `X`, the
restriction of `A` to `𝖡^out_{Z_{j+1} ∩ X}`. -/
theorem AreSmallOld.regionIndicator_eq_mul_prod_outerVariableAt
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hP : P.oldOrder n ≤ j) (hΩ : (C.r (j + 1) (hj.trans_le ℓ.ord_le)).IsUnion (ℓ.Ω (j + 1)))
    (hΛ : (C.r (j + 1) (hj.trans_le ℓ.ord_le)).IsUnion (ℓ.Λ (j + 1)))
    {R : Finset (C.s (j + 1) (hj.trans_le ℓ.ord_le)).Idx}
    (hR : ∀ X ∈ 𝒳, ∀ c ∈ R, parent (C.s (j + 1) (hj.trans_le ℓ.ord_le))
      (C.r (j + 1) (hj.trans_le ℓ.ord_le)) c ∉ ℓ.stepLargeCubes X j hj)
    (t : ℝ≥0∞) (A : Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG) :
    let hk := hj.trans_le ℓ.ord_le
    let Ω := (C.r (j + 1) hk).inner (ℓ.Ω (j + 1))
    let Z := (C.r (j + 1) hk).inner (ℓ.Z (j + 1))
    let a := fluctMagnitude (𝔫.g j) A
    C.regionIndicator hk Ω R t ((C.r (j + 1) hk).inner (ℓ.Λ (j + 1))) a =
      (if (C.cascadeStart hk Ω R)ᶜ ⊆ Z then 1 else 0) *
        (C.pieceIndicator hk Ω R t (Z \ 𝒳.biUnion fun X ↦ ℓ.stepLargeCubes X j hj) a *
          ∏ X ∈ 𝒳, C.pieceIndicator hk Ω ∅ t (ℓ.stepLargeCubes X j hj)
            (fluctMagnitude (𝔫.g j) (ℓ.outerVariableAt X 𝔫 j hj fun b ↦ A b))) :=
  h𝒳.regionIndicator_eq_mul_prod hP hj hΩ hΛ hR fun X _ b hb hbX ↦ by
    rw [fluctMagnitude, fluctMagnitude,
      outerVariableAt_apply (X := X) (fun b ↦ A b) ⟨b, mem_inter.2 ⟨hb, hbX⟩⟩]

omit [CompactSpace G.carrier] in
/-- `χ^{(j)}_cpl` is a Borel function of the outer variable. -/
theorem measurable_stageOuterTest_outerVariableAt : Measurable fun A ↦
    ℓ.stageOuterTest X 𝔫 j hj fun μ y ↦ LieSpace.val (ℓ.outerVariableAt X 𝔫 j hj A (μ, y)) :=
  (measurable_stageOuterTest j hj).comp <| Continuous.measurable <| continuous_pi fun μ ↦
    continuous_pi fun y ↦ LieSpace.continuous_val.comp
      ((continuous_apply (μ, y)).comp (continuous_outerVariableAt (𝔫 := 𝔫)))

omit [CompactSpace G.carrier] in
/-- The factors of `ν^{(j)}_X` have values in `[0, 1]`. -/
theorem outerVariableWeight_mem_Icc (t : ℝ≥0∞)
    (A : ℓ.componentOuterBonds X j hj → LieSpace 𝔫.cubeTest.hG) :
    ℓ.outerVariableWeight X 𝔫 j hj t A ∈ Set.Icc 0 1 := by
  have h := fluctPassProduct_mem_Icc (hk := hj.trans_le ℓ.ord_le) (𝔫.ϑ j)
    (fluctMagnitude (𝔫.g j) (ℓ.outerVariableAt X 𝔫 j hj A))
  unfold outerVariableWeight
  exact unitInterval.mul_mem CubeSystem.pieceIndicator_mem_Icc (h _)

omit [CompactSpace G.carrier] in
/-- **`χ^{(j)}_cpl ν^{(j)}_X` is at most the Lebesgue measure**: its factors have values in
`[0, 1]`. -/
theorem cplVariableMeasure_le (t : ℝ≥0∞) : ℓ.cplVariableMeasure X 𝔫 j hj t ≤ volume :=
  ((withDensity_mono (ae_of_all _ fun _ ↦
      ENNReal.ofReal_le_one.2 (stageOuterTest_mem_Icc j hj _).2)).trans withDensity_one.le).trans <|
    (withDensity_mono (ae_of_all _ fun A ↦
      ENNReal.ofReal_le_one.2 (outerVariableWeight_mem_Icc t A).2)).trans withDensity_one.le

omit [CompactSpace G.carrier] in
/-- **The mass of the coordinates of a stage** is the Lebesgue measure of the ball `‖Y‖ < δ'_j` of
`𝔤` to the power `#D*_j`: the factor `g_j^{𝖽 #D*_j}` is the Jacobian of `Y = g_j B_j`. -/
theorem stageVariableMeasure_univ (hg : 0 < 𝔫.g j) :
    ℓ.stageVariableMeasure P X 𝔫 j hj Set.univ =
      volume {Y : LieSpace 𝔫.cubeTest.hG | ‖LieSpace.val Y‖ < P.δ' j} ^
        #(ℓ.stageStarBonds P.toOperationParams X j hj) := by
  rw [stageVariableMeasure, smul_apply, Measure.restrict_apply_univ,
    volume_forall_mul_norm_val_lt hg, Fintype.card_coe, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one,
    one_mul]

end Stage

/-! ### The old region -/

section Old

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)

variable (G) in
/-- **The fields of the old region of a component** (Core, `def:component-measure`): the fields of
the component `Z_h ∩ X` of the region of large fields of the label of the order `h`, with the
measure `τ⁰`, and the data which they and the field at scale `h` on the bonds `oldHaarBonds` give
(the variable `F`, `def:box-fluctuation`(v)).  They come from a term of the order `h`
(`OldRegionFields.ofComponentForm`). -/
structure OldRegionFields where
  /-- The fields of the component `Z_h ∩ X`. -/
  Φ : Type
  [measurableSpace : MeasurableSpace Φ]
  /-- The measure `τ⁰_{Z_h ∩ X}`, without the exponentials of relic terms. -/
  τ : Measure Φ
  [sigmaFinite : SigmaFinite τ]
  /-- The data `F` of the label of the order `h` near the old region, in the gauge of
  `def:box-fluctuation`(iv). -/
  data : (ℓ.oldHaarBonds P.toOperationParams X → G.carrier) × Φ → Data G C.toScales
  measurable_data : Measurable data
  /-- On the Haar distributed bonds the data at scale `h` are the field at scale `h`. -/
  data_apply : ∀ p (b : ℓ.oldHaarBonds P.toOperationParams X),
    data p (P.oldOrder n) b.1.1 b.1.2 = p.1 b

attribute [instance] OldRegionFields.measurableSpace OldRegionFields.sigmaFinite

/-- **The test function `χ_{h,1/2}(F)`** (Core, `def:box-fluctuation`(v)) as a function of the data
`F` in the gauge of (iv); `Label.boxHalfFactor` is this function of the gauged data
(`boxHalfFactor_eq_boxHalfFactorAt`). -/
def boxHalfFactorAt (F : Data G C.toScales) : ℝ :=
  softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 F / 𝔫.ε (P.oldOrder n))

theorem boxHalfFactor_eq_boxHalfFactorAt (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales) :
    ℓ.boxHalfFactor P X 𝔫 R W₀ W =
      ℓ.boxHalfFactorAt P X 𝔫 (ℓ.boxGaugedData P.toOperationParams X R W₀ W) :=
  rfl

theorem measurable_boxHalfFactorAt : Measurable (ℓ.boxHalfFactorAt P X 𝔫) :=
  (measurable_softChi _).comp (((ℓ.measurable_boxHalfTest P X 𝔫).const_mul 2).div_const _)

variable {ℓ P X}

/-- **The measure `λ_h`** (Core, `def:component-measure`): the product of the Haar measure of the
field at scale `h` on the bonds `oldHaarBonds` and of `τ⁰`. -/
def OldRegionFields.lam (O : ℓ.OldRegionFields G P X) :
    Measure ((ℓ.oldHaarBonds P.toOperationParams X → G.carrier) × O.Φ) :=
  (Measure.pi fun _ ↦ haar G).prod O.τ

/-- **The measure `χ_{h,1/2}(F) λ_h(dF)` of the old region** (Core, `def:component-measure`). -/
def OldRegionFields.measure (O : ℓ.OldRegionFields G P X) :
    Measure ((ℓ.oldHaarBonds P.toOperationParams X → G.carrier) × O.Φ) :=
  O.lam.withDensity fun F ↦ ENNReal.ofReal (ℓ.boxHalfFactorAt P X 𝔫 (O.data F))

instance (O : ℓ.OldRegionFields G P X) : SigmaFinite O.lam :=
  inferInstanceAs (SigmaFinite (Measure.prod _ _))

instance (O : ℓ.OldRegionFields G P X) : SigmaFinite (O.measure 𝔫) :=
  SigmaFinite.withDensity_ofReal _

theorem OldRegionFields.measurable_boxHalfFactorAt_data (O : ℓ.OldRegionFields G P X) :
    Measurable fun F ↦ ℓ.boxHalfFactorAt P X 𝔫 (O.data F) :=
  (ℓ.measurable_boxHalfFactorAt P X 𝔫).comp O.measurable_data

/-- **`χ_{h,1/2} λ_h ≤ λ_h`**: the test function takes its values in `[0, 1]`. -/
theorem OldRegionFields.measure_le (O : ℓ.OldRegionFields G P X) : O.measure 𝔫 ≤ O.lam := by
  refine (withDensity_mono (ae_of_all _ fun F ↦ ?_)).trans withDensity_one.le
  exact ENNReal.ofReal_le_one.2 (softChi_mem_Icc _ _).2

end Old

/-! ### The measure of the component -/

namespace IsSmallOld

variable {ℓ} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (t : ℕ → ℝ≥0∞) (O : ℓ.OldRegionFields G P X) (R : SignedPerm (Fin 4))

/-- **The variables `(B', (B_j)_j, (A'_j)_j)`** of the integral of a component (Core,
`def:component-measure`), `j = h + m` for `m < N`. -/
abbrev FluctVariables : Type :=
  (hX.boxVariableBonds hL R → LieSpace 𝔫.cubeTest.hG) ×
    ((∀ m : Fin P.depth, ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m)
        (hX.isActive.oldOrder_add_lt m.2) → LieSpace 𝔫.cubeTest.hG) ×
      ∀ m : Fin P.depth, ℓ.componentOuterBonds X (P.oldOrder n + m)
        (hX.isActive.oldOrder_add_lt m.2) → LieSpace 𝔫.cubeTest.hG)

/-- **The variables `f = (B', (B_j)_j, (A'_j)_j, F)`** of the integral of a component (Core,
`def:component-measure`). -/
abbrev TreatedVariables : Type :=
  hX.FluctVariables hL 𝔫 R × ((ℓ.oldHaarBonds P.toOperationParams X → G.carrier) × O.Φ)

/-- The measure of the variables `(B', (B_j)_j, (A'_j)_j)` (Core, `def:component-measure`). -/
def fluctVariableMeasure : Measure (hX.FluctVariables hL 𝔫 R) :=
  (hX.boxVariableMeasure hL 𝔫.cubeTest.hG R).prod
    ((Measure.pi fun m : Fin P.depth ↦ ℓ.stageVariableMeasure P X 𝔫 (P.oldOrder n + m)
        (hX.isActive.oldOrder_add_lt m.2)).prod
      (Measure.pi fun m : Fin P.depth ↦ ℓ.cplVariableMeasure X 𝔫 (P.oldOrder n + m)
        (hX.isActive.oldOrder_add_lt m.2) (t (P.oldOrder n + m))))

instance : SigmaFinite (hX.fluctVariableMeasure hL 𝔫 t R) :=
  inferInstanceAs (SigmaFinite (Measure.prod _ (Measure.prod _ _)))

/-- **The measure `μ^r_X` of a treated component** (Core, `def:component-measure`). -/
def treatedMeasure : Measure (hX.TreatedVariables hL 𝔫 O R) :=
  (hX.fluctVariableMeasure hL 𝔫 t R).prod (O.measure 𝔫)

instance : SigmaFinite (hX.treatedMeasure hL 𝔫 t O R) :=
  inferInstanceAs (SigmaFinite (Measure.prod _ _))

/-- **The support of `μ^r_X`**: at almost every point `‖B'(b)‖ < δ'_n` on `𝐁₀ \ T^r_0` and
`g_j ‖B_j(b)‖ < δ'_j` on `D*_j`. -/
theorem ae_treatedMeasure : ∀ᵐ f ∂hX.treatedMeasure hL 𝔫 t O R,
    (∀ b, ‖LieSpace.val (f.1.1 b)‖ < P.δ' n) ∧
      ∀ (m : Fin P.depth) (b), 𝔫.g (P.oldOrder n + m) * ‖LieSpace.val (f.1.2.1 m b)‖ <
        P.δ' (P.oldOrder n + m) := by
  have h₁ := ae_restrict_mem (μ := volume.withDensity fun B : hX.boxVariableBonds hL R → _ ↦
    ∏ b, ENNReal.ofReal (haarDensity 𝔫.cubeTest.hG (B b)))
    (measurableSet_forall_norm_val_lt 𝔫.cubeTest.hG (hX.boxVariableBonds hL R) 1 (P.δ' n))
  have h₂ (m : Fin P.depth) : ∀ᵐ B ∂ℓ.stageVariableMeasure P X 𝔫 (P.oldOrder n + m)
      (hX.isActive.oldOrder_add_lt m.2), ∀ b, 𝔫.g (P.oldOrder n + m) * ‖LieSpace.val (B b)‖ <
        P.δ' (P.oldOrder n + m) :=
    Measure.ae_smul_measure (ae_restrict_mem (measurableSet_forall_norm_val_lt ..)) _
  simp only [one_mul] at h₁
  have h₃ := (Measure.quasiMeasurePreserving_fst (ν := Measure.pi fun m : Fin P.depth ↦
    ℓ.cplVariableMeasure X 𝔫 (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)
      (t (P.oldOrder n + m)))).ae (ae_all_iff.2 fun m ↦ (Measure.quasiMeasurePreserving_eval
        (fun m : Fin P.depth ↦ ℓ.stageVariableMeasure P X 𝔫 (P.oldOrder n + m)
          (hX.isActive.oldOrder_add_lt m.2)) m).ae (h₂ m))
  exact Measure.quasiMeasurePreserving_fst.ae
    ((Measure.quasiMeasurePreserving_fst.ae h₁).and (Measure.quasiMeasurePreserving_snd.ae h₃))

/-! ### The disjoint union over the signed permutations -/

/-- **The measure of the integral over a component** (Core, `def:component-measure`): on the
disjoint union of the spaces for the signed permutations `r`, the measure `dμ^r_X/384` on each. -/
def treatedMeasureMean : Measure (Σ R, hX.TreatedVariables hL 𝔫 O R) :=
  Measure.sum fun R ↦ (384 : ℝ≥0)⁻¹ • (hX.treatedMeasure hL 𝔫 t O R).map (Sigma.mk R)

theorem lintegral_treatedMeasureMean (f : (Σ R, hX.TreatedVariables hL 𝔫 O R) → ℝ≥0∞) :
    ∫⁻ x, f x ∂hX.treatedMeasureMean hL 𝔫 t O =
      ∑ R, (384 : ℝ≥0∞)⁻¹ * ∫⁻ x, f ⟨R, x⟩ ∂hX.treatedMeasure hL 𝔫 t O R := by
  rw [treatedMeasureMean, lintegral_sum_measure, tsum_fintype]
  refine sum_congr rfl fun R _ ↦ ?_
  rw [lintegral_smul_measure, (MeasurableEmbedding.sigmaMk R).lintegral_map]
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]

instance : SigmaFinite (hX.treatedMeasureMean hL 𝔫 t O) := by
  have (R : SignedPerm (Fin 4)) :
      SigmaFinite ((hX.treatedMeasure hL 𝔫 t O R).map (Sigma.mk R)) :=
    (MeasurableEmbedding.sigmaMk R).sigmaFinite_map
  exact @sum.sigmaFinite _ _ _ _ _ fun R ↦ SMul.sigmaFinite _

end IsSmallOld

end Label

end Factors

/-! ### The relation to the component forms of the terms -/

namespace Label

variable {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))

/-- **The bonds `𝖡^out_X` of the last step of a label**: for a component `X` of `Z_{n+1}` of the
label which a step forms, a bond belongs to `componentOuterBonds` if and only if it is an outer bond
of the step and `X` is the component which it meets. -/
theorem mem_componentOuterBonds_step {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : X ∈ (ℓ.step σ hLR).largeComponents) {b : Fin 4 × Site (C.cellNum n)} :
    b ∈ (ℓ.step σ hLR).componentOuterBonds X n n.lt_succ_self ↔
      C.unitBond n hk b ∈ σ.outerBonds σ.newΛ ∧ (ℓ.step σ hLR).bondComponent hk.le b = X := by
  have hZ : (ℓ.step σ hLR).Z (n + 1) ∩ (C.pi (n + 1) hk).unionSites X =
      (C.pi (n + 1) hk).unionSites X :=
    inter_eq_right.2 (unionSites_subset_Z_of_mem_largeComponents hX)
  have hΛ : b ∈ (ℓ.step σ hLR).componentOuterBonds X n n.lt_succ_self →
      b ∉ C.bondsWithin n hk.le ((C.r (n + 1) hk).unionSites σ.newΛ) := fun h ↦ by
    rw [← ℓ.step_Λ_succ σ hLR]
    exact disjoint_left.1 (disjoint_componentOuterBonds_bondsWithin ..) h
  have hb : b ∈ (ℓ.step σ hLR).componentOuterBonds X n n.lt_succ_self ↔
      b ∈ C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites σ.region) ∧
        b ∈ C.bondsMeeting n hk.le ((C.pi (n + 1) hk).unionSites X) := by
    rw [componentOuterBonds, mem_inter, hZ, step_Ω_succ]
  rw [bondComponent_eq_iff n.le_succ hX, Scales.mem_unitStarBondsOut]
  exact ⟨fun h ↦ ⟨⟨(hb.1 h).1, hΛ h⟩, (hb.1 h).2⟩, fun h ↦ hb.2 ⟨h.1.1, h.2⟩⟩

end Label

namespace CoreTerm

open DensityTerm.ComponentForm

variable [CompactSpace G.carrier] [NeZero N] (t : CoreTerm C G n) (c : DensityConstants C G)
  {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
  (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
  (Λ : Finset (C.r (n + 1) hk).Idx)

/-- **The outer variables of a new term which belong to a component `X`** (`stepVarComponent`, the
fields of `X` in the component form of the new term) are those on the bonds `𝖡^out_X` of
`def:component-measure` for its label. -/
theorem stepVarComponent_outer_eq_iff_mem_componentOuterBonds
    (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ = Λ)
    {b : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ} {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : X ∈ (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents) :
    t.stepVarComponent c T Ω R Λ (.inr (.inr b)) = X ↔ (C.unitBond n hk).symm b ∈
      (t.label.step (.ofCascade Ω R Λ) T.hLR).componentOuterBonds X n n.lt_succ_self := by
  rw [Label.mem_componentOuterBonds_step _ _ hX, Equiv.apply_symm_apply, hΛ]
  exact (and_iff_right b.2).symm

end CoreTerm

section Relation

variable [CompactSpace G.carrier] {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The fields of the old region from a term of the order `h`** (Core, `def:component-measure`):
the fields of the components of its region `Z_h` of large fields in `X` with the measures `τ` of its
component form (`DensityTerm.ComponentForm`), and the data of the term.  The data are read at the
field `1` on the other Haar distributed bonds and at the values `base` of the fields of the other
components. -/
def Label.OldRegionFields.ofComponentForm {t : CoreTerm C G (P.oldOrder n)} (f : t.ComponentForm)
    (hf : f.StateLocal) (hB : ℓ.oldHaarBonds P.toOperationParams X ⊆ t.haarBonds)
    (base : f.Fields) : ℓ.OldRegionFields G P X where
  Φ := ∀ Z : {Z : t.label.largeComponents //
    (C.pi _ t.label.ord_le).unionSites Z ⊆ (C.pi n ℓ.ord_le).unionSites X}, f.Φ Z.1
  τ := Measure.pi fun Z ↦ f.τ Z.1
  data p := t.data (f.fibrePoint
    (fun Z ↦ if h : (C.pi _ t.label.ord_le).unionSites Z ⊆ (C.pi n ℓ.ord_le).unionSites X
      then p.2 ⟨Z, h⟩ else base Z)
    fun b ↦ if h : b.1 ∈ ℓ.oldHaarBonds P.toOperationParams X then p.1 ⟨b, h⟩ else 1)
  measurable_data := by
    have h₁ : Measurable fun (φ : ∀ Z : {Z : t.label.largeComponents //
        (C.pi _ t.label.ord_le).unionSites Z ⊆ (C.pi n ℓ.ord_le).unionSites X}, f.Φ Z.1)
        (Z : t.label.largeComponents) ↦
        if h : (C.pi _ t.label.ord_le).unionSites Z ⊆ (C.pi n ℓ.ord_le).unionSites X
        then φ ⟨Z, h⟩ else base Z := by
      refine .of_eval fun Z ↦ ?_
      split_ifs with h
      exacts [measurable_pi_apply _, measurable_const]
    have h₂ : Measurable fun (V : ℓ.oldHaarBonds P.toOperationParams X → G.carrier)
        (b : t.haarBonds) ↦
        if h : b.1 ∈ ℓ.oldHaarBonds P.toOperationParams X then V ⟨b, h⟩ else 1 := by
      refine .of_eval fun b ↦ ?_
      split_ifs with h
      exacts [measurable_pi_apply _, measurable_const]
    exact t.measurable_data.comp (f.measurable_fibrePoint.comp
      ((h₁.comp measurable_snd).prodMk (h₂.comp measurable_fst)))
  data_apply p b := by
    rw [hf.data_self, DensityTerm.ComponentForm.toBlock_fibrePoint, GField.glue_of_mem (hB b.2),
      dite_eq_left b.2]

variable {t : DensityTerm C G n} {f : t.ComponentForm} {X : t.label.largeComponents}

/-- **An integral over the old fields of a treated component formed with the measure `μ_X`** (Core,
`def:component-measure`: "the integral `𝐓'_n(X)` of `thm:r-operation`(v) is formed with `μ_X`"): the
coordinates are the variables of `treatedMeasureMean`, for given old fields `point` and density
`dens` (the factors of the term in `X` which read the variables of the integral). -/
def DensityTerm.ComponentForm.ComponentIntegral.ofTreatedMeasure
    (hX : t.label.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (T : ℕ → ℝ≥0∞) (O : t.label.OldRegionFields G P X)
    (point : (t.label.offBoxBonds P X → G.carrier) × (Σ R, hX.TreatedVariables hL 𝔫 O R) → f.Φ X)
    (measurable_point : Measurable point)
    (dens : (t.label.offBoxBonds P X → G.carrier) × (Σ R, hX.TreatedVariables hL 𝔫 O R) → ℝ≥0)
    (measurable_dens : Measurable dens) : f.ComponentIntegral P X where
  Coord := Σ R, hX.TreatedVariables hL 𝔫 O R
  ν := hX.treatedMeasureMean hL 𝔫 T O
  point := point
  measurable_point := measurable_point
  dens := dens
  measurable_dens := measurable_dens

/-- The mass of an integral formed with the measure `μ_X` is the mean over `r` of the integrals of
its density with respect to the measures `μ^r_X`. -/
theorem DensityTerm.ComponentForm.ComponentIntegral.mass_ofTreatedMeasure
    {hX : t.label.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {T : ℕ → ℝ≥0∞} {O : t.label.OldRegionFields G P X}
    {point : (t.label.offBoxBonds P X → G.carrier) × (Σ R, hX.TreatedVariables hL 𝔫 O R) → f.Φ X}
    {measurable_point : Measurable point}
    {dens : (t.label.offBoxBonds P X → G.carrier) × (Σ R, hX.TreatedVariables hL 𝔫 O R) → ℝ≥0}
    {measurable_dens : Measurable dens} (W : t.label.offBoxBonds P X → G.carrier) :
    (ofTreatedMeasure hX hL 𝔫 T O point measurable_point dens measurable_dens).mass W =
      ∑ R, (384 : ℝ≥0∞)⁻¹ * ∫⁻ x, dens (W, ⟨R, x⟩) ∂hX.treatedMeasure hL 𝔫 T O R :=
  hX.lintegral_treatedMeasureMean hL 𝔫 T O fun x ↦ (dens (W, x) : ℝ≥0∞)

end Relation

end WilsonLoop

end CoreLean
