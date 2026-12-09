import CoreLean.WilsonLoop.Core.NormalisedWeight
import CoreLean.WilsonLoop.Core.OperationFactors
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiOneOn
import CoreLean.WilsonLoop.Lattice.Resample
import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes

/-!
# The weight of the box and the operation `𝐑'_X` on a measure

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:normalised-weight`)
integrates out, in a small and old component `X`, the field `V_n` on the bonds with an end in the
box `Λ_X`, and distributes it anew with a weight formed with the action alone.  This file defines
that weight, the measures `ν^r_X`, `ν_X` and `ν̄_X` (`def:box-weight`), the operations `𝐑'_X` and
`𝐑̄'_X` on measures (`eq:r-prime`), and proves their normalisation (`lem:r-normalisation`).

## The definitions of the Core (`def:box-weight`)

Let `X` be small and old, and `V_n` a field on the bonds of `T^{(n)}` in `X`.
* (i) With `V' = V_n (V^r_Λ)⁻¹` on the bonds `b` with an end in `Λ_X`,
  `w^r_X(V_n) = ∏_b χ̄(‖(1/i) log V'(b)‖/(M₀ ε_n)) exp(-A(ζ_X, U_{n,X}(V_n))/g_n²)`, and `0` where
  the logarithm or the configuration is not defined.
* (ii) `ν^r_X` is the probability measure on the fields on the bonds with an end in `Λ_X`, carried
  by the fields equal to `id` on `G_r`, with the density `w^r_X/𝒩^r_X` with respect to the Haar
  measure of the other bonds, `𝒩^r_X` the integral of `w^r_X`; it depends on the field `V^out_n` on
  the bonds of `X` with no end in `Λ_X`.
* (iii) `ν_X = (1/384) ∑_r ν^r_X`, and `ν̄_X` is the image of `ν_X ⊗ Haar(u)` under
  `(V_n, u) ↦ V_n^u`, `u` the gauge transformations of the points of `T^{(n)}` in `Λ_X`.
* (iv) `𝐑'_X τ = ν_X(·; V^out_n) ⊗ τ^out`, `𝐑̄'_X τ = ν̄_X(·; V^out_n) ⊗ τ^out`.

## Main definitions

* `CoreLean.WilsonLoop.Label.treatedBoxBonds`, `Label.boxGaugeTreeAt`, `Label.boxBackgroundAt`:
  the bonds with an end in `Λ_X`, `G_r` and `V^r_Λ`.
* `CoreLean.WilsonLoop.Label.boxWeight`: `w^r_X`.
* `CoreLean.WilsonLoop.Label.boxHaar`: the Haar measure of the fields on the bonds with an end in
  `Λ_X` which equal `1` on `G_r`.
* `CoreLean.WilsonLoop.Label.boxNormaliser`, `Label.boxMeasureAt`: `𝒩^r_X` and `ν^r_X`.
* `CoreLean.WilsonLoop.Label.boxMean`, `Label.boxGaugeHaar`, `Label.boxMeanGauge`: `ν_X`, the Haar
  measure of the gauge transformations of the points in `Λ_X`, and `ν̄_X`.
* `CoreLean.WilsonLoop.Label.rPrime`, `Label.rPrimeGauge`: `𝐑'_X` and `𝐑̄'_X`.

## Main statements

* `Label.isProbabilityMeasure_boxMean`, `Label.isProbabilityMeasure_boxMeanGauge`:
  `lem:r-normalisation`(i).
* `Label.integral_rPrime`, `Label.rPrime_apply_univ`: `lem:r-normalisation`(ii).
* `Label.integral_rPrimeGauge`: `lem:r-normalisation`(iii).
* `Label.measurable_boxWeight`, `Label.measurable_boxMeasureAt`, `Label.measurable_boxMean`: the
  weight is a Borel function of the field, and the measures are measurable in the outer field,
  under the named measurability hypotheses.

## Implementation notes

* **The fields.**  The measures `τ` are measures on the whole field `V_n` of `T^{(n)}`; the Core's
  `τ^out`, the image under the restriction to the bonds with no end in `Λ_X`, enters through the
  gluing (`GField.resample`): `𝐑'_X τ` draws `V` from `τ`, then the values on the bonds of `Λ_X`
  from `ν_X(·; V)`, and glues.  The measures `ν^r_X(·; V)` read `V` only off these bonds, through
  the field glued from the integration variable and `V`.
* **Pointwise measures.**  `ν^r_X`, `ν_X` and `ν̄_X` are measures for each outer field, defined
  without hypotheses: `ν^r_X = (𝒩^r_X)⁻¹ • w^r_X · Haar`, which is a probability measure where
  `𝒩^r_X > 0` and `0` where `𝒩^r_X = 0` (`w^r_X ≤ 1`, so `𝒩^r_X ≤ 1`).  They are measurable in the
  outer field, hence kernels, under the hypotheses of the measurability of `U_{n,X}` and of
  `V^r_Λ` (`Label.IsBoxWeightMeasurable`): the statements which integrate against `𝐑'_X τ` take
  them, as the measurability of the factors of the operation does (`Label.IsBoxMeasurable`).
* **The zero convention.**  `w^r_X = 0` where `‖V'(b) - 1‖ ≥ 1` for a bond `b` (the series of the
  logarithm, `bondLog`, does not converge) or where `U_{n,X}(V_n)` is not defined
  (`IsFreeDefined`).
* **The parameters.**  The isometry `r` is a signed permutation `R` of the axes, so the mean over
  `r` has `384 = 2⁴ 4!` terms (`card_signedPerm`); the number `s` of the critical set of `V^r_Λ`
  is a parameter (the Core's `c₉ M⁻¹⁰`, `prop:box-general`), as in `boxFactor`.
* `ε_n` enters as the real number `(ε_n).toReal`, as in `boxTestFactorAt`.

## References

* Core, `sec:normalised-weight`, `def:box-weight`, `eq:box-weight`, `eq:r-prime`,
  `lem:r-normalisation`, `def:box-background`, `def:soft-test`.
-/

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **There are `384` isometries `r`** of the Core's mean `ν_X = (1/384) ∑_r ν^r_X`: the signed
permutations of the four axes. -/
theorem card_signedPerm : Fintype.card (SignedPerm (Fin 4)) = 384 := by
  rw [SignedPerm.card]
  rfl

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {G : GaugeGroup N} [CompactSpace G.carrier]

section Weight

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)

/-- **The bonds of `T^{(n)}` with an end in the box `Λ_X`** (Core, `def:box-weight`). -/
abbrev treatedBoxBonds : Finset (Fin 4 × Site (C.cellNum n)) :=
  C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X)

/-- **The points of `T^{(n)}` in the box `Λ_X`**, whose gauge transformations `ν̄_X` averages
over (Core, `def:box-weight`(iii)). -/
abbrev treatedBoxPoints : Finset (Site (C.cellNum n)) :=
  (C.cells n ℓ.ord_le).pointsIn (ℓ.treatedBox P.toOperationParams X)

/-- **The gauge tree `G_r` of the box of `X`** (Core, `def:box-background`(ii)), for the isometry
`r` the signed permutation `R` of the axes. -/
abbrev boxGaugeTreeAt (R : SignedPerm (Fin 4)) : Finset (Fin 4 × Site (C.cellNum n)) :=
  gaugeTree (LatticeSymm.ofSignedPerm R) (ℓ.treatedBoxPoints P X)

/-- **The background `V^r_Λ` of the box of `X`** (Core, `def:box-background`(iii)) at the field
`V_n`, for the isometry `R` and the number `s` of the critical set. -/
abbrev boxBackgroundAt (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) :
    GField G (C.cellNum n) :=
  𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V

/-- **The weight is defined** at the field `V_n`: `‖V'(b) - 1‖ < 1` on the bonds with an end in
`Λ_X`, `V' = V_n (V^r_Λ)⁻¹` (the logarithm converges), and `U_{n,X}(V_n)` is defined. -/
def IsBoxWeightDefined (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) : Prop :=
  (∀ b ∈ ℓ.treatedBoxBonds P X, bondDeviation V (ℓ.boxBackgroundAt P X 𝔫 R s V) b < 1) ∧
    𝔫.cubeTest.IsFreeDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V

/-- The cut-off factor `∏_b χ̄(‖(1/i) log V'(b)‖/(M₀ ε_n))` of the weight (Core, `eq:box-weight`),
`V' = V_n (V^r_Λ)⁻¹`, the product over the bonds with an end in `Λ_X`. -/
def boxWeightCutoff (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) : ℝ :=
  ∏ b ∈ ℓ.treatedBoxBonds P X,
    softChiReal 𝔫.κs (‖bondLog V (ℓ.boxBackgroundAt P X 𝔫 R s V) b‖ / (P.M₀ * (𝔫.ε n).toReal))

/-- The weighted action `A(ζ_X, U_{n,X}(V_n))` of the weight (Core, `eq:box-weight`), the real part
of `plaquetteAction` (it is real, `im_plaquetteAction_eq_zero`). -/
def boxWeightAction (V : GField G (C.cellNum n)) : ℝ :=
  (plaquetteAction (ℓ.boxActionWeight X)
    ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V).extend
      1).toConfig).re

open Classical in
/-- **The weight of the box `w^r_X`** (Core, `def:box-weight`(i), `eq:box-weight`):
`∏_b χ̄(‖(1/i) log V'(b)‖/(M₀ ε_n)) exp(-A(ζ_X, U_{n,X}(V_n))/g_n²)` where it is defined
(`IsBoxWeightDefined`), and `0` elsewhere. -/
def boxWeight (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) : ℝ :=
  if ℓ.IsBoxWeightDefined P X 𝔫 R s V then
    ℓ.boxWeightCutoff P X 𝔫 R s V * Real.exp (-ℓ.boxWeightAction X 𝔫 V / 𝔫.g n ^ 2)
  else 0

/-- **The hypotheses under which the weight of the box is a Borel function** of the field:
`U_{n,X}` is continuous where it is defined (`IsFreeMinimiserContinuous`), and the background
`V^r_Λ` is a Borel function of the field.

The Core leaves the measurability of `V^r_Λ` implicit: it is a choice in the critical orbit of
`prop:free-data`, unique where it exists (`existsUnique_smul_eq_one_on_gaugeTree`), and not
measurable by construction (`CubeTestParams.IsBoxMinimiserMeasurable` asks for that of
`U^r_0 = U_{n,X}(V^r_Λ)`, which does not give it). -/
structure IsBoxWeightMeasurable (R : SignedPerm (Fin 4)) (s : ℝ) : Prop where
  /-- `U_{n,X}` is continuous where it is defined. -/
  freeMinimiserContinuous :
    𝔫.cubeTest.IsFreeMinimiserContinuous 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
  /-- `V^r_Λ` is a Borel function of the field. -/
  measurable_boxBackground : Measurable (ℓ.boxBackgroundAt P X 𝔫 R s)

variable {ℓ P X 𝔫} {R : SignedPerm (Fin 4)} {s : ℝ}

/-- `A(ζ_X, U_{n,X}(V_n)) ≥ 0`: the weight `ζ_X` is nonnegative and `U_{n,X}(V_n)` is a gauge
field (`lem:action`(i)). -/
theorem boxWeightAction_nonneg [NeZero N] (V : GField G (C.cellNum n)) :
    0 ≤ ℓ.boxWeightAction X 𝔫 V :=
  re_plaquetteAction_nonneg (fun p ↦ (boxActionWeight_mem_Icc p).1)
    (GField.isGField_toConfig _).gauge

/-- The cut-off factor lies in `[0, 1]`. -/
theorem boxWeightCutoff_mem_Icc (V : GField G (C.cellNum n)) :
    ℓ.boxWeightCutoff P X 𝔫 R s V ∈ Set.Icc (0 : ℝ) 1 :=
  unitInterval.prod_mem fun _ _ ↦ ⟨softChiReal_nonneg _ _, softChiReal_le_one _ _⟩

/-- **`w^r_X ∈ [0, 1]`.** -/
theorem boxWeight_mem_Icc [NeZero N] (V : GField G (C.cellNum n)) :
    ℓ.boxWeight P X 𝔫 R s V ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold boxWeight
  split_ifs
  · refine unitInterval.mul_mem (boxWeightCutoff_mem_Icc V) ⟨(Real.exp_pos _).le, ?_⟩
    exact Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (boxWeightAction_nonneg V)) (sq_nonneg _))
  · exact ⟨le_rfl, zero_le_one⟩

theorem boxWeight_of_isBoxWeightDefined (h : ℓ.IsBoxWeightDefined P X 𝔫 R s V) :
    ℓ.boxWeight P X 𝔫 R s V =
      ℓ.boxWeightCutoff P X 𝔫 R s V * Real.exp (-ℓ.boxWeightAction X 𝔫 V / 𝔫.g n ^ 2) := by
  classical
  simp [boxWeight, h]

theorem boxWeight_of_not_isBoxWeightDefined (h : ¬ℓ.IsBoxWeightDefined P X 𝔫 R s V) :
    ℓ.boxWeight P X 𝔫 R s V = 0 := by
  classical
  simp [boxWeight, h]

end Weight

/-! ### The measures `ν^r_X`, `ν_X` and `ν̄_X` -/

section Measures

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)

/-- **The Haar measure of the fields on the bonds with an end in `Λ_X` which equal `1` on `G_r`**
(Core, `def:box-weight`(ii)): the product of the Haar measures of the bonds off `G_r` and of the
Dirac masses at `1` on `G_r` (`Measure.piOneOn`). -/
def boxHaar (G : GaugeGroup N) [CompactSpace G.carrier] (R : SignedPerm (Fin 4)) :
    Measure (ℓ.treatedBoxBonds P X → G.carrier) :=
  Measure.piOneOn {b | b.1 ∈ ℓ.boxGaugeTreeAt P X R} (haar G)

instance (R : SignedPerm (Fin 4)) : IsProbabilityMeasure (ℓ.boxHaar P X G R) := by
  unfold boxHaar
  infer_instance

/-- **The normalisation `𝒩^r_X`** (Core, `def:box-weight`(ii)): the integral of the weight `w^r_X`
of the field glued from the values `v` on the bonds with an end in `Λ_X` and the outer field `V`,
against the Haar measure of the fields equal to `1` on `G_r`. -/
def boxNormaliser (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (ℓ.boxWeight P X 𝔫 R s (GField.glue _ v V)) ∂ℓ.boxHaar P X G R

/-- **The measure `ν^r_X`** (Core, `def:box-weight`(ii)) at the outer field `V`: the measure with
the density `w^r_X/𝒩^r_X` with respect to `boxHaar`, a probability measure where `𝒩^r_X ≠ 0`
(`isProbabilityMeasure_boxMeasureAt`) and `0` where `𝒩^r_X = 0`. -/
def boxMeasureAt (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) :
    Measure (ℓ.treatedBoxBonds P X → G.carrier) :=
  (ℓ.boxNormaliser P X 𝔫 R s V)⁻¹ • (ℓ.boxHaar P X G R).withDensity
    fun v ↦ ENNReal.ofReal (ℓ.boxWeight P X 𝔫 R s (GField.glue _ v V))

/-- **The measure `ν_X`** (Core, `def:box-weight`(iii)) at the outer field `V`: the mean
`(1/384) ∑_r ν^r_X` over the `384` signed permutations `r` of the axes (`card_signedPerm`). -/
def boxMean (s : ℝ) (V : GField G (C.cellNum n)) : Measure (ℓ.treatedBoxBonds P X → G.carrier) :=
  (384 : ℝ≥0∞)⁻¹ • ∑ R, ℓ.boxMeasureAt P X 𝔫 R s V

/-- **The Haar measure of the gauge transformations of the points of `T^{(n)}` in `Λ_X`** (Core,
`def:box-weight`(iii)): the product of the Haar measures at the points in `Λ_X` and of the Dirac
masses at `1` at the other points. -/
def boxGaugeHaar (G : GaugeGroup N) [CompactSpace G.carrier] :
    Measure (GaugeTransform G.carrier (C.cellNum n)) :=
  (Measure.piOneOn (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n)))ᶜ (haar G)).map
    GaugeTransform.ofFun

/-- **The measure `ν̄_X`** (Core, `def:box-weight`(iii)) at the outer field `V`: the image of
`ν_X ⊗ Haar(u)` under `(v, u) ↦ u • v`, `u` the gauge transformations of the points in `Λ_X`. -/
def boxMeanGauge (s : ℝ) (V : GField G (C.cellNum n)) :
    Measure (ℓ.treatedBoxBonds P X → G.carrier) :=
  ((ℓ.boxMean P X 𝔫 s V).prod (ℓ.boxGaugeHaar P X G)).map fun p ↦ p.2 • p.1

/-- **The operation `𝐑'_X` on a measure** (Core, `def:box-weight`(iv), `eq:r-prime`):
`𝐑'_X τ = ν_X(·; V^out_n) ⊗ τ^out`, the field on the bonds with an end in `Λ_X` resampled with the
law `ν_X` (`GField.resample`). -/
def rPrime (s : ℝ) (τ : Measure (GField G (C.cellNum n))) : Measure (GField G (C.cellNum n)) :=
  GField.resample (ℓ.treatedBoxBonds P X) (ℓ.boxMean P X 𝔫 s) τ

/-- **The operation `𝐑̄'_X` on a measure** (Core, `def:box-weight`(iv), `eq:r-prime`):
`𝐑̄'_X τ = ν̄_X(·; V^out_n) ⊗ τ^out`. -/
def rPrimeGauge (s : ℝ) (τ : Measure (GField G (C.cellNum n))) :
    Measure (GField G (C.cellNum n)) :=
  GField.resample (ℓ.treatedBoxBonds P X) (ℓ.boxMeanGauge P X 𝔫 s) τ

end Measures

end Label

end WilsonLoop

end CoreLean
