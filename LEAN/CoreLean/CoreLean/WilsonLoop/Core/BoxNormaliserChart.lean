import CoreLean.WilsonLoop.Core.TreatedBoxRegion
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiDiracOnFinset
import CoreLean.WilsonLoop.GaugeGroup.LogChartBall

/-!
# The normalisation of the box in exponential coordinates

## Main definitions

* `Label.boxFreeField` fills in `1` on the gauge tree and retains the outer field.
* `Label.boxChartField` writes the free bonds as `e^{iB} V^r_Λ`.
* `Label.boxChartIntegral` is the integral after the substitution `B = g_n B̂`.
* `Label.BoxChartHyp` records existence of the background and the cut-off conditions
  for the change of variables.

## Main statements

* `Label.boxNormaliser_eq_lintegral_free` removes the Dirac factors on the gauge tree.
* `Label.boxNormaliser_eq_integral_chart` gives the integral of “The variable” in
  Core `prop:box-denominator`.
* `Label.boxNormaliser_eq_mul_boxChartIntegral` extracts the background action and the
  Gaussian constant. `Label.boxNormaliser_pos_iff_boxChartIntegral_pos` and
  `Label.boxRemainder_eq_neg_log_boxChartIntegral` reduce the remaining claims to `𝒥₀`.

## Implementation notes

The index set is `Label.boxFreeBonds` unfolded so `Core.BoxDenominator` can import this file.
Upstream's `RetainedUnit.lem_haar_density` treats the chart of a single bond. We use
`setLIntegral_pi_image_chartBall` for the right translates on all free bonds.
The weight includes the indicator of the domain of the minimiser. At a fixed outer field
`boxBackground_glue` makes the background constant, so only the Borel property of the
minimiser is needed. No measurability in the outer field enters here.

The scaling uses the same `exp_haarBondConstant` as `exp_stepConstant`. Here the index
set consists of the free bonds and there is no gauge normalisation factor. As with the
index set, we unfold `Label.boxGaussianLog` and `Label.boxRemainder` in the conclusions
to keep the imports acyclic.

## References

* Core, `def:box-weight`, `prop:box-denominator`, `lem:logarithm`, `lem:haar-density`,
  `eq:box-denominator`, `eq:step-constant`.
-/

open Finset MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The product Haar integral of a nonnegative Borel function supported in a translated
chart, in real coordinates on the whole Lie algebra (Core, `lem:haar-density`,
`prop:box-denominator`). Both sides read as zero for an infinite integral. -/
theorem toReal_lintegral_pi_haar_eq_integral_chart (hG : G.LieInput)
    {ι : Type*} [Fintype ι] (a : ι → G.carrier) {f : (ι → G.carrier) → ℝ}
    (hf : Measurable f) (hn : ∀ v, 0 ≤ f v)
    (hs : Function.support f ⊆ Set.univ.pi
      (fun i ↦ (fun Y ↦ LieSpace.expChart Y * a i) '' chartBall hG)) :
    (∫⁻ v, ENNReal.ofReal (f v) ∂Measure.pi fun _ ↦ haar G).toReal =
      ∫ B, f (LieSpace.expChartAt a B) * ∏ i, haarDensity hG (B i) := by
  have hσ (B : ι → LieSpace hG) : 0 ≤ ∏ i, haarDensity hG (B i) :=
    prod_nonneg fun _ _ ↦ haarDensity_nonneg hG _
  have hm : Measurable fun B : ι → LieSpace hG ↦ ∏ i, haarDensity hG (B i) :=
    Finset.measurable_prod _ fun i _ ↦ (measurable_haarDensity hG).comp (measurable_pi_apply i)
  have hs' : Function.support (fun v ↦ ENNReal.ofReal (f v)) ⊆ Function.support f := by
    intro v hv hz
    exact hv (by simp [hz])
  rw [← setLIntegral_eq_of_support_subset (hs'.trans hs),
    setLIntegral_pi_image_chartBall hG a hf.ennreal_ofReal,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun B ↦ mul_nonneg (hn _) (hσ B))
      ((hf.comp (LieSpace.continuous_expChartAt a).measurable).mul hm).aestronglyMeasurable]
  congr 1
  simp_rw [ENNReal.ofReal_mul (hn _),
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ haarDensity_nonneg hG _, mul_comm (ENNReal.ofReal _)]
  refine setLIntegral_eq_of_support_subset fun B hB i _ ↦ ?_
  by_contra hi
  apply hB
  have hz := haarDensity_eq_zero_of_notMem hG hi
  exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (by rw [hz, ENNReal.ofReal_zero])) _

/-- Substitute `B = g B̂` in the integral with a product Haar density and extract
`exp(-c)` and the constant `g^{dim 𝔤} σ₀` per coordinate (Core, `prop:box-denominator`,
“The integral”, `eq:step-constant`). This works for any finite set of bonds. -/
theorem integral_mul_prod_haarDensity_eq (hG : G.LieInput) {ι : Type*} [Fintype ι]
    {g : ℝ} (hg : 0 < g) (c : ℝ) (f : (ι → LieSpace hG) → ℝ) :
    (∫ B, f B * ∏ b, haarDensity hG (B b)) =
      Real.exp (-c + Fintype.card ι * haarBondConstant hG g) *
        ∫ B, f (g • B) * Real.exp c *
          ∏ b, (haarDensity hG (g • B b) / haarDensityZero hG) := by
  have hscale := Measure.integral_comp_smul_of_nonneg volume
    (fun B : ι → LieSpace hG ↦ f B * ∏ b, haarDensity hG (B b)) g (hR := hg.le)
  rw [Module.finrank_pi_fintype, sum_const, card_univ, eq_inv_smul_iff₀ (pow_pos hg _).ne',
    smul_eq_mul, smul_eq_mul] at hscale
  rw [← hscale, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun B ↦ ?_)
  simp only [Pi.smul_apply]
  rw [Real.exp_add, Real.exp_neg, Real.exp_nat_mul, exp_haarBondConstant hG hg, mul_pow,
    ← pow_mul, Nat.mul_comm, prod_div_distrib, prod_const, card_univ]
  have hσ := (haarDensityZero_pos hG).ne'
  field_simp

namespace Label

variable {n : ℕ} {C : CubeSystem}
  (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
  (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)

/-- The field of `def:box-weight`(ii) with free values `v`, tree values `1` and exterior `V`. -/
def boxFreeField (V : GField G (C.cellNum n))
    (v : ↥(ℓ.treatedBoxBonds P X \ ℓ.boxGaugeTreeAt P X R) → G.carrier) :
    GField G (C.cellNum n) :=
  GField.glue (ℓ.treatedBoxBonds P X) (fun b ↦ Function.extend Subtype.val v (fun _ ↦ 1) b.1) V

/-- The field `e^{iB} V^r_Λ` of `prop:box-denominator` on the free bonds, with tree values
`1` and exterior `V`. -/
def boxChartField (hG : G.LieInput) (V : GField G (C.cellNum n))
    (B : ↥(ℓ.treatedBoxBonds P X \ ℓ.boxGaugeTreeAt P X R) → LieSpace hG) :
    GField G (C.cellNum n) :=
  ℓ.boxFreeField P X R V (LieSpace.expChartAt
    (GField.restrict _ (ℓ.boxBackgroundAt P X 𝔫 R s V)) B)

/-- The conditions for “The variable” in `prop:box-denominator`. The positive scales are
those of `def:admissible` and `def:soft-test`. We retain the Core's bound by `r_G` for
membership in `𝔤` and allow equality at `log 2` since the cut-off then vanishes. -/
structure BoxChartHyp (V : GField G (C.cellNum n)) : Prop where
  /-- The background exists at the outer field. -/
  background : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V
  /-- The softness is positive. -/
  κs_pos : 0 < 𝔫.κs
  /-- The threshold is positive and finite. -/
  ε_pos : 0 < (𝔫.ε n).toReal
  /-- The support of the cut-offs lies within the logarithm and Haar chart radii. -/
  radius : (1 + 𝔫.κs) * (P.M₀ * (𝔫.ε n).toReal) ≤ min 𝔫.cubeTest.r (Real.log 2)

/-- The Core's `𝒥` before the step “The exponent” in `prop:box-denominator`.
In `w^r_X` we substitute `B = g_n B̂`, extract the action at the background and
divide each Haar density by `σ₀`. The weight retains the indicator of the domain
of `U_{n,X}` from `eq:box-weight`. -/
def boxChartIntegral (hG : G.LieInput) (V : GField G (C.cellNum n)) : ℝ :=
  ∫ B, ℓ.boxWeight P X 𝔫 R s (ℓ.boxChartField P X 𝔫 R s hG V (𝔫.g n • B)) *
    Real.exp (ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) / 𝔫.g n ^ 2) *
    ∏ b, (haarDensity hG (𝔫.g n • B b) / haarDensityZero hG)

variable {ℓ P X 𝔫 R s} {V : GField G (C.cellNum n)} {hG : G.LieInput}

omit [CompactSpace G.carrier] in
@[simp]
theorem boxFreeField_apply
    (v : ↥(ℓ.treatedBoxBonds P X \ ℓ.boxGaugeTreeAt P X R) → G.carrier)
    (b : ↥(ℓ.treatedBoxBonds P X \ ℓ.boxGaugeTreeAt P X R)) :
    ℓ.boxFreeField P X R V v b.1.1 b.1.2 = v b := by
  rw [boxFreeField, GField.glue_of_mem (mem_sdiff.mp b.2).1, Function.extend_val_apply b.2]

/-- At zero the field is the background, since the latter is `1` on `G_r`
(Core, `def:box-background`, `prop:box-denominator`). -/
theorem boxChartField_zero
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V) :
    ℓ.boxChartField P X 𝔫 R s hG V 0 = ℓ.boxBackgroundAt P X 𝔫 R s V := by
  rw [boxChartField, LieSpace.expChartAt_zero, boxFreeField]
  refine Eq.trans ?_ (GField.glue_restrict_of_mem_extensions
    (W := ℓ.boxBackgroundAt P X 𝔫 R s V) CubeTestParams.boxBackground_mem_extensions)
  congr 1
  funext b
  by_cases hb : b.1 ∈ ℓ.boxGaugeTreeAt P X R
  · have hn : b.1 ∉ ℓ.treatedBoxBonds P X \ ℓ.boxGaugeTreeAt P X R :=
      fun h ↦ (mem_sdiff.mp h).2 hb
    rw [Function.extend_val_apply' hn, GField.restrict_apply]
    exact ((CubeTestParams.boxBackground_spec hV).2 b.1 hb).symm
  · rw [Function.extend_val_apply (mem_sdiff.mpr ⟨b.2, hb⟩)]
    rfl

/-- The logarithm in `eq:box-weight` is exactly the free coordinate wherever that
coordinate is in the ball of `lem:haar-density` (Core, `prop:box-denominator`). -/
theorem bondLog_boxChartField
    {B : ↥(ℓ.treatedBoxBonds P X \ ℓ.boxGaugeTreeAt P X R) → LieSpace hG}
    {b : ↥(ℓ.treatedBoxBonds P X \ ℓ.boxGaugeTreeAt P X R)} (hb : B b ∈ chartBall hG) :
    bondLog (ℓ.boxChartField P X 𝔫 R s hG V B) (ℓ.boxBackgroundAt P X 𝔫 R s V) b.1 =
      LieSpace.val (B b) := by
  rw [bondLog, boxChartField, boxFreeField_apply, LieSpace.expChartAt_apply,
    GField.restrict_apply, mul_inv_cancel_right, LieSpace.smul_logU_expChart hb]

/-- The Dirac factors of `def:box-weight`(ii) leave just product Haar measure on the
free bonds (Core, `prop:box-denominator`). -/
theorem boxNormaliser_eq_lintegral_free (V : GField G (C.cellNum n)) :
    ℓ.boxNormaliser P X 𝔫 R s V =
      ∫⁻ v, ENNReal.ofReal (ℓ.boxWeight P X 𝔫 R s (ℓ.boxFreeField P X R V v))
        ∂Measure.pi fun _ ↦ haar G := by
  rw [boxNormaliser_eq_lintegral, boxHaar, Measure.lintegral_piDiracOn_sdiff]
  rfl

/-- The support of the weight at fixed exterior lies in the product of the translated
chart images (Core, `prop:box-denominator`, “The variable”). -/
theorem BoxChartHyp.mem_pi_image_chartBall (h : ℓ.BoxChartHyp P X 𝔫 R s V) (hG : G.LieInput)
    {v : ↥(ℓ.treatedBoxBonds P X \ ℓ.boxGaugeTreeAt P X R) → G.carrier}
    (hv : ℓ.boxWeight P X 𝔫 R s (ℓ.boxFreeField P X R V v) ≠ 0) :
    v ∈ Set.univ.pi (fun b ↦ (fun Y ↦ LieSpace.expChart Y *
      GField.restrict _ (ℓ.boxBackgroundAt P X 𝔫 R s V) b) '' chartBall hG) := by
  obtain ⟨hd, hc⟩ := boxWeight_ne_zero_iff.mp hv
  intro b _
  have hb := (mem_sdiff.mp b.2).1
  have hdev := hd.bondDeviation_lt_one b.1 hb
  have hχ := CubeTestParams.boxWeightCutoff_ne_zero_iff.mp hc b.1 hb
  have hlt := lt_of_not_ge (mt (softChiReal_eq_zero h.κs_pos) hχ)
  have hB := (div_lt_iff₀ (mul_pos P.M₀_pos h.ε_pos)).mp hlt |>.trans_le h.radius
  have hbg : ℓ.boxBackgroundAt P X 𝔫 R s (ℓ.boxFreeField P X R V v) =
      ℓ.boxBackgroundAt P X 𝔫 R s V :=
    CubeTestParams.boxBackground_glue h.background _
  rw [bondLog, boxFreeField_apply] at hB
  rw [bondDeviation, boxFreeField_apply] at hdev
  rw [← ENNReal.coe_one, ENNReal.coe_lt_coe] at hdev
  obtain ⟨Y, hY, he⟩ := LieSpace.mem_image_expChart_of_logU hG 𝔫.cubeTest.hr
    (W := v b * (ℓ.boxBackgroundAt P X 𝔫 R s (ℓ.boxFreeField P X R V v) b.1.1 b.1.2)⁻¹)
    hdev (lt_min_iff.mp hB).2 (lt_min_iff.mp hB).1.le
  exact ⟨Y, hY, by simp only [he, hbg, GField.restrict_apply, inv_mul_cancel_right]⟩

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {eMc : ℕ} (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc)

include hS in
/-- At fixed exterior with a background, the weight is Borel on the free bonds
(Core, `def:box-weight`(ii), `thm:minimiser`). This does not require continuity up
to gauge or Borel dependence of the background on the exterior. -/
theorem measurable_boxWeight_boxFreeField
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V) :
    Measurable fun v ↦ ℓ.boxWeight P X 𝔫 R s (ℓ.boxFreeField P X R V v) := by
  have hm : Measurable (ℓ.boxFreeField P X R V) :=
    (GField.measurable_glue_left V).comp (measurable_pi_iff.mpr fun b ↦
      (measurable_pi_apply b.1).comp (measurable_extend_val 1))
  have hbg : Measurable fun v ↦ ℓ.boxBackgroundAt P X 𝔫 R s (ℓ.boxFreeField P X R V v) := by
    simp only [boxFreeField, CubeTestParams.boxBackground_glue hV]
    exact measurable_const
  have H := hS.minimiserHyp_freeSeq ℓ.ord_le ((C.pi n ℓ.ord_le).isUnion_unionSites X)
  have hD := 𝔫.cubeTest.isClosed_setOf_isFreeDefined 𝔫.𝔱 H.toMinimiserUniquenessHyp
  have hU := 𝔫.cubeTest.measurable_freeMinimiser 𝔫.𝔱 n ℓ.ord_le _
    H.two_mul_L_le H.containsLayerBlocks H.containsΩOneBonds H.minimalOrbit H.a₁v_nonneg
    fun W ↦ constraintSet_subset_avgDomainOn H.two_mul_L_le H.containsLayerBlocks H.a₀v_nonneg
      H.a₀v_le W
  have hA : Measurable (ℓ.boxWeightAction X 𝔫) :=
    Complex.continuous_re.measurable.comp ((continuous_plaquetteAction _).measurable.comp
      (GField.continuous_toConfig.measurable.comp
        ((SupportField.continuous_extend 1).measurable.comp hU)))
  refine Measurable.mul ?_ (Real.measurable_exp.comp ((hA.comp hm).neg.div_const _))
  change Measurable (((ℓ.boxFreeField P X R V) ⁻¹' {W | ℓ.IsBoxWeightDefined P X 𝔫 R s W}).indicator
    fun v ↦ ℓ.boxWeightCutoff P X 𝔫 R s (ℓ.boxFreeField P X R V v))
  refine Measurable.indicator (Finset.measurable_prod _ fun b _ ↦
    (continuous_softChiReal _).measurable.comp ((hm.bondLog hbg b).norm.div_const _)) ?_
  simp only [IsBoxWeightDefined, CubeTestParams.isBoxWeightDefined_iff, Set.ofPred_and,
    Set.ofPred_forall, Set.preimage_inter, Set.preimage_iInter]
  exact (MeasurableSet.univ.congr (Set.eq_univ_of_forall fun _ ↦
    CubeTestParams.hasBoxBackground_glue.2 hV).symm).inter ((MeasurableSet.iInter fun b ↦
      .iInter fun _ ↦ measurableSet_lt (hm.bondDeviation hbg b) measurable_const).inter
        (hD.measurableSet.preimage hm))

include hS in
/-- **The variable** in Core `prop:box-denominator`. The normaliser is the integral over
the Lie algebra on the free bonds, with the product Haar density (zero off the chart).
The weight still vanishes wherever the configuration is undefined. -/
theorem boxNormaliser_eq_integral_chart (h : ℓ.BoxChartHyp P X 𝔫 R s V) :
    ℓ.boxNormaliser P X 𝔫 R s V =
      ENNReal.ofReal (∫ B, ℓ.boxWeight P X 𝔫 R s (ℓ.boxChartField P X 𝔫 R s hG V B) *
        ∏ b, haarDensity hG (B b)) := by
  rw [← ENNReal.ofReal_toReal (boxNormaliser_ne_top V), boxNormaliser_eq_lintegral_free]
  exact congrArg ENNReal.ofReal (toReal_lintegral_pi_haar_eq_integral_chart hG
    (GField.restrict _ (ℓ.boxBackgroundAt P X 𝔫 R s V))
    (measurable_boxWeight_boxFreeField hS h.background) (fun _ ↦ (boxWeight_mem_Icc _).1)
    fun _ hv ↦ h.mem_pi_image_chartBall hG hv)

/-! ### The substitution `B = g B̂` -/

omit [NeZero N] in
/-- The integral of `prop:box-denominator` depends only on the exterior where the
background exists (the remark after the proposition). -/
theorem boxChartIntegral_glue
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
    (v : ℓ.treatedBoxBonds P X → G.carrier) :
    ℓ.boxChartIntegral P X 𝔫 R s hG (GField.glue _ v V) = ℓ.boxChartIntegral P X 𝔫 R s hG V := by
  simp only [boxChartIntegral, boxChartField, boxFreeField, GField.glue_glue,
    CubeTestParams.boxBackground_glue hV]

/-- The unexpanded integral of `prop:box-denominator` is nonnegative. -/
theorem boxChartIntegral_nonneg (V : GField G (C.cellNum n)) :
    0 ≤ ℓ.boxChartIntegral P X 𝔫 R s hG V :=
  integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (boxWeight_mem_Icc _).1 (Real.exp_pos _).le)
    (prod_nonneg fun _ _ ↦ div_nonneg (haarDensity_nonneg hG _) (haarDensityZero_pos hG).le)

include hS

/-- **The normaliser after rescaling**, Core `prop:box-denominator`, “The integral”.
This is `𝒩^r_X = exp(-A(ζ_X,U^r_0)/g_n² - boxGaussianLog) 𝒥₀`, with `boxGaussianLog`
unfolded. The two minus signs reflect the convention that the constant of a bond
is `log(g_n^{dim 𝔤} σ₀)`. -/
theorem boxNormaliser_eq_mul_boxChartIntegral (h : ℓ.BoxChartHyp P X 𝔫 R s V)
    (hg : 0 < 𝔫.g n) :
    ℓ.boxNormaliser P X 𝔫 R s V = ENNReal.ofReal
      (Real.exp (-ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) / 𝔫.g n ^ 2 -
        -(#(ℓ.treatedBoxBonds P X \ ℓ.boxGaugeTreeAt P X R) * haarBondConstant hG (𝔫.g n))) *
      ℓ.boxChartIntegral P X 𝔫 R s hG V) := by
  rw [boxNormaliser_eq_integral_chart hS h, sub_neg_eq_add, neg_div]
  have he := integral_mul_prod_haarDensity_eq hG hg
    (ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) / 𝔫.g n ^ 2)
    fun B ↦ ℓ.boxWeight P X 𝔫 R s (ℓ.boxChartField P X 𝔫 R s hG V B)
  rw [Fintype.card_coe] at he
  exact congrArg ENNReal.ofReal he

/-- The positivity assertion of Core `prop:box-denominator` is equivalent to positivity
of the rescaled integral. -/
theorem boxNormaliser_pos_iff_boxChartIntegral_pos (h : ℓ.BoxChartHyp P X 𝔫 R s V)
    (hg : 0 < 𝔫.g n) :
    0 < ℓ.boxNormaliser P X 𝔫 R s V ↔ 0 < ℓ.boxChartIntegral P X 𝔫 R s hG V := by
  rw [boxNormaliser_eq_mul_boxChartIntegral hS h hg, ENNReal.ofReal_pos,
    mul_pos_iff_of_pos_left (Real.exp_pos _)]

/-- **`I^r_X = -log 𝒥₀`**, Core `eq:box-denominator` with `Label.boxRemainder` unfolded.
Positivity excludes the zero at which the real logarithm would take its junk value. -/
theorem boxRemainder_eq_neg_log_boxChartIntegral (h : ℓ.BoxChartHyp P X 𝔫 R s V)
    (hg : 0 < 𝔫.g n) (hJ : 0 < ℓ.boxChartIntegral P X 𝔫 R s hG V) :
    -Real.log (ℓ.boxNormaliser P X 𝔫 R s V).toReal -
      ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) / 𝔫.g n ^ 2 -
      -(#(ℓ.treatedBoxBonds P X \ ℓ.boxGaugeTreeAt P X R) * haarBondConstant hG (𝔫.g n)) =
        -Real.log (ℓ.boxChartIntegral P X 𝔫 R s hG V) := by
  rw [boxNormaliser_eq_mul_boxChartIntegral hS h hg,
    ENNReal.toReal_ofReal (mul_pos (Real.exp_pos _) hJ).le,
    Real.log_mul (Real.exp_pos _).ne' hJ.ne', Real.log_exp]
  ring

end Label

end CoreLean.WilsonLoop
