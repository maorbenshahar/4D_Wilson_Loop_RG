import CoreLean.WilsonLoop.Core.AveragedPlaquettes
import CoreLean.WilsonLoop.Core.BoxBackgroundExtension
import CoreLean.WilsonLoop.Core.BoxGaussianBounds
import CoreLean.WilsonLoop.Core.BoxHessianBounds
import CoreLean.WilsonLoop.Core.BoxIntegralSmallness
import CoreLean.WilsonLoop.Core.BoxPoincareCrossing
import CoreLean.WilsonLoop.Core.BoxSlice
import CoreLean.WilsonLoop.Core.BoxNormaliserChart
import CoreLean.WilsonLoop.Core.DataActionGradient
import CoreLean.WilsonLoop.Core.LastTestsConditions
import CoreLean.WilsonLoop.Core.MinimiserRegime
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.PolydiscBounds
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TaylorRemainder
import CoreLean.WilsonLoop.ForMathlib.Probability.NearGaussianIntegralPi
import CoreLean.WilsonLoop.GaugeGroup.HaarDensityLog
import CoreLean.WilsonLoop.GaugeGroup.LieSpaceGaussian

/-!
# The denominator of the operation: `prop:box-denominator` and the density of the box

The normalisation `𝒩^r_X` of the measures of the box is, by `prop:box-denominator` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:box-denominator`),
`log 𝒩^r_X = -A(ζ_X, U^r_0)/g_n² - #(Λ_X ∖ G_r) (½ dim 𝔤 log g_n⁻² - log σ₀) - I`,
with a function `I` of the outer field which is bounded by `C₁₄ M⁵`: a Gaussian integral in the
variables `V_n (V^r_Λ)⁻¹` on the bonds of the box off the gauge tree.  With it the densities of
`ν̄^r_X` and `ν^r_X` with respect to the Haar measures take the explicit form `eq:box-density` of
`lem:r-term`.

The equation determines `I`.  So `I` is defined here by it (`Label.boxRemainder`), the equation and
the exponential form of the density hold wherever `𝒩^r_X ≠ 0`, and the content of the proposition is
the positivity of `𝒩^r_X` and the bound of `I` (`box_denominator`, owed).

## Main definitions

* `CoreLean.WilsonLoop.Label.boxFreeBonds`: `Λ_X ∖ G_r`, the bonds with an end in `Λ_X` off `G_r`.
* `CoreLean.WilsonLoop.Label.boxDensityCutoff`: `k^r_X`, the product of the cut-offs of the weight,
  read in the gauge in which the field equals `1` on `G_r`.
* `CoreLean.WilsonLoop.Label.boxRemainder`: the function `I^r_X`.
* `CoreLean.WilsonLoop.Label.boxExpDensity`: the exponential form `eq:box-density` of the density.
* `CoreLean.WilsonLoop.Label.boxGaussianLog`: `#(Λ_X ∖ G_r) (½ dim 𝔤 log g_n⁻² - log σ₀)`.
* `CoreLean.WilsonLoop.Label.DenominatorHyp`, `Label.BoxDenominatorProperty`: the hypotheses and the
  conclusion of `prop:box-denominator` at a field.
* `CoreLean.WilsonLoop.MinimiserConstants.HoldsInDenominatorRegime`: a property holds for all
  admissible systems and fields of the proposition.
* `CoreLean.WilsonLoop.MinimiserConstants.IsBoxDenominatorConstants`: the numbers of
  `prop:box-denominator`.

## Main statements

* `CoreLean.WilsonLoop.Label.boxWeightAction_smul`: the action `A(ζ_X, U_{n,X}(V))` is gauge
  invariant.
* `CoreLean.WilsonLoop.Label.boxRemainder_glue`: `I^r_X` is a function of the outer field.
* `CoreLean.WilsonLoop.Label.log_boxNormaliser_eq`: `eq:box-denominator`.
* `CoreLean.WilsonLoop.Label.boxDensity_glue_eq_boxExpDensity`: `boxDensity` in the form
  `eq:box-density`, where `𝒩^r_X ≠ 0`; the measures are in `Core/RTerm.lean`.
* `CoreLean.WilsonLoop.box_denominator`: `prop:box-denominator`, the positivity of `𝒩^r_X` and the
  bound of `I^r_X` (sorried).
* `Label.DenominatorHyp.hasBoxBackground_of_isBoxSmall` and
  `Label.DenominatorHyp.boxRemainder_glue_of_isBoxSmall` give the existence of `V^r_Λ` and the
  dependence of `I^r_X` on the outer field alone under the size conditions of `prop:box-background`.
  `Label.DenominatorHyp.hasBoxBackground` and `Label.DenominatorHyp.boxRemainder_glue` deduce
  these results for sufficiently small reference couplings.

## Implementation notes

* **`I^r_X` by the equation.**  `log_boxNormaliser_eq` holds by the definition of `boxRemainder` and
  says nothing on its size.  Where `𝒩^r_X = 0` the logarithm is the junk value `0`, and the
  statements on the densities assume `𝒩^r_X ≠ 0`, as `lem:r-term` does.
* **The holomorphic extension** of `I` to the averages of the pairs of `𝔘^c_n(X; α_{0,n}, α_{1,n})`,
  with `|Im I| ≤ π/3`, the last clause of `prop:box-denominator`, is not stated here.
  `eq:box-density` does not use it.
* **The constants.**  "The constants of the construction chosen and the system admissible" is
  read as: `M` at least a number which depends on the numbers of `thm:minimiser`, and the reference
  couplings at most a number `γ₀` which depends on `M`, on `M₀` and on the constants of the
  admissible system.  For `p₀ = 0` the proof of the Core asks in addition that `M₀ A₀` is large
  against `M`; `p₀ < 0` is not covered (`MinimiserConstants.HoldsInDenominatorRegime`).
* **Where `V^r_Λ` does not exist** (`CubeTestParams.HasBoxBackground` fails) `w^r_X = 0`, so that
  `𝒩^r_X = 0` (`Label.hasBoxBackground_of_boxNormaliser_ne_zero`), and `boxBackgroundAt` is its junk
  value, the field itself.  `log_boxNormaliser_eq` holds there too, but it is the formula of the
  Core only where `V^r_Λ` exists.
* **The choice of `γ₀`.**  Once `M` and `a` are fixed, take `γ₀` at most the positive
  `AdmissibleConstants.boxCouplingBound` for `L`, `M` and `c₁₀`. Then `R_n ≥ 7` and
  `eq:box-smallness` follow at every order by `lem:last-tests-conditions`.

## References

* Core, `prop:box-denominator`, `eq:box-denominator`, `lem:r-term`, `eq:box-density`,
  `def:box-weight`, `prop:box-background`, `lem:last-tests-conditions`, `lem:haar-density`,
  `def:admissible`.
-/

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {G : GaugeGroup N} [CompactSpace G.carrier]

section Remainder

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)
  (R : SignedPerm (Fin 4)) (s : ℝ)

/-- **The bonds `Λ_X ∖ G_r`** (Core, `prop:box-denominator`): the bonds with an end in `Λ_X` which
are not in `G_r`, the variables of the integral `𝒩^r_X`. -/
def boxFreeBonds : Finset (Fin 4 × Site (C.cellNum n)) :=
  ℓ.treatedBoxBonds P X \ ℓ.boxGaugeTreeAt P X R

/-- **The product `k^r_X` of the cut-offs** (Core, `eq:box-density`): the product of the cut-offs
`χ̄(‖(1/i) log V'(b)‖/(M₀ ε_n))` of the weight (`boxWeightCutoff`), read in the gauge in which the
field equals `1` on `G_r` (`boxGauge`), and `0` where the weight is not defined there, as in
`eq:box-weight` (`boxWeightCutoffOn`). -/
def boxDensityCutoff (V : GField G (C.cellNum n)) : ℝ :=
  ℓ.boxWeightCutoffOn P X 𝔫 R s (ℓ.boxGauge P X R V • V)

/-- **The constant `#(Λ_X ∖ G_r) (½ dim 𝔤 log g_n⁻² - log σ₀)`** of `eq:box-denominator` and
`eq:box-density` (Core): the terms with `g_n` and `σ₀` of minus the logarithm of the Gaussian
integral over the bonds `Λ_X ∖ G_r`, `σ₀` the density of the Haar measure at `1` in the exponential
coordinates (`haarDensityZero`).  Per bond it is minus the constant `dim 𝔤 log g_n + log σ₀` of
`eq:step-constant` (`haarBondConstant`); `boxGaussianLog_eq` is the Core's form. -/
def boxGaussianLog (hG : G.LieInput) : ℝ :=
  -(#(ℓ.boxFreeBonds P X R) * haarBondConstant hG (𝔫.g n))

/-- The constant of `eq:box-denominator` in the Core's form. -/
theorem boxGaussianLog_eq (hG : G.LieInput) : ℓ.boxGaussianLog P X 𝔫 R hG =
    #(ℓ.boxFreeBonds P X R) * (1 / 2 * Module.finrank ℝ (GaugeGroup.LieSpace hG) *
      Real.log (𝔫.g n ^ (-2 : ℤ)) - Real.log (haarDensityZero hG)) := by
  rw [boxGaussianLog, haarBondConstant, Real.log_zpow]
  push_cast
  ring

/-- **The function `I^r_X`** (Core, `prop:box-denominator`), as the number which
`eq:box-denominator` determines:
`I = -log 𝒩^r_X - A(ζ_X, U^r_0)/g_n² - #(Λ_X ∖ G_r) (½ dim 𝔤 log g_n⁻² - log σ₀)`,
`U^r_0 = U_{n,X}(V^r_Λ)`.  It is a function of the outer field where `V^r_Λ` is defined
(`boxRemainder_glue`), and has the meaning of the Core only there; its bound is
`box_denominator`. -/
def boxRemainder (hG : G.LieInput) (V : GField G (C.cellNum n)) : ℝ :=
  -Real.log (ℓ.boxNormaliser P X 𝔫 R s V).toReal
    - ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) / 𝔫.g n ^ 2
    - ℓ.boxGaussianLog P X 𝔫 R hG

/-- **The exponential form `eq:box-density` of the density** (Core, `lem:r-term`) at the outer field
`V` and the field `W` (`W = V` off the bonds with an end in `Λ_X`):
`k^r_X exp(-A(ζ_X, U_{n,X}(W))/g_n² + A(ζ_X, U^r_0)/g_n²
  + #(Λ_X ∖ G_r) (½ dim 𝔤 log g_n⁻² - log σ₀) + I^r_X)`,
with `U^r_0 = U_{n,X}(V^r_Λ)` and `I^r_X` at `V`. -/
def boxExpDensity (hG : G.LieInput) (V W : GField G (C.cellNum n)) : ℝ :=
  ℓ.boxDensityCutoff P X 𝔫 R s W * Real.exp (
    -ℓ.boxWeightAction X 𝔫 W / 𝔫.g n ^ 2
      + ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) / 𝔫.g n ^ 2
      + ℓ.boxGaussianLog P X 𝔫 R hG
      + ℓ.boxRemainder P X 𝔫 R s hG V)

variable {ℓ P X 𝔫 R s}

/-- The bonds `Λ_X ∖ G_r`: a bond with an end in `Λ_X` which is not in `G_r`. -/
theorem mem_boxFreeBonds {b : Fin 4 × Site (C.cellNum n)} :
    b ∈ ℓ.boxFreeBonds P X R ↔ b ∈ ℓ.treatedBoxBonds P X ∧ b ∉ ℓ.boxGaugeTreeAt P X R :=
  mem_sdiff

/-- `k^r_X ≥ 0`. -/
theorem boxDensityCutoff_nonneg (V : GField G (C.cellNum n)) :
    0 ≤ ℓ.boxDensityCutoff P X 𝔫 R s V :=
  (boxWeightCutoffOn_mem_Icc _).1

/-- `k^r_X ≤ 1`. -/
theorem boxDensityCutoff_le_one (V : GField G (C.cellNum n)) :
    ℓ.boxDensityCutoff P X 𝔫 R s V ≤ 1 :=
  (boxWeightCutoffOn_mem_Icc _).2

/-- The weight in the gauge of `G_r` is `k^r_X exp(-A(ζ_X, U_{n,X})/g_n²)`. -/
theorem boxWeight_boxGauge_smul (V : GField G (C.cellNum n)) :
    ℓ.boxWeight P X 𝔫 R s (ℓ.boxGauge P X R V • V) = ℓ.boxDensityCutoff P X 𝔫 R s V *
      Real.exp (-ℓ.boxWeightAction X 𝔫 (ℓ.boxGauge P X R V • V) / 𝔫.g n ^ 2) :=
  rfl

/-- **`eq:box-denominator`** (Core, `prop:box-denominator`):
`log 𝒩^r_X = -A(ζ_X, U^r_0)/g_n² - #(Λ_X ∖ G_r) (½ dim 𝔤 log g_n⁻² - log σ₀) - I^r_X`, by the
definition of `I^r_X`.  The bound of `I^r_X` is `box_denominator`. -/
theorem log_boxNormaliser_eq (hG : G.LieInput) (V : GField G (C.cellNum n)) :
    Real.log (ℓ.boxNormaliser P X 𝔫 R s V).toReal =
      -ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) / 𝔫.g n ^ 2
        - ℓ.boxGaussianLog P X 𝔫 R hG - ℓ.boxRemainder P X 𝔫 R s hG V := by
  rw [boxRemainder]
  ring

/-- `𝒩^r_X` as an exponential (`eq:box-denominator`), where it does not vanish. -/
theorem toReal_boxNormaliser_eq_exp [NeZero N] (hG : G.LieInput) {V : GField G (C.cellNum n)}
    (hN : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    (ℓ.boxNormaliser P X 𝔫 R s V).toReal =
      Real.exp (-ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) / 𝔫.g n ^ 2
        - ℓ.boxGaussianLog P X 𝔫 R hG - ℓ.boxRemainder P X 𝔫 R s hG V) := by
  rw [← log_boxNormaliser_eq, Real.exp_log (ENNReal.toReal_pos hN (boxNormaliser_ne_top V))]

/-- **`I^r_X` is a function of the outer field** (Core, `prop:box-denominator`), where `V^r_Λ` is
defined. -/
theorem boxRemainder_glue (hG : G.LieInput) {V : GField G (C.cellNum n)}
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
    (v : ℓ.treatedBoxBonds P X → G.carrier) :
    ℓ.boxRemainder P X 𝔫 R s hG (GField.glue _ v V) = ℓ.boxRemainder P X 𝔫 R s hG V := by
  rw [boxRemainder, boxRemainder, boxNormaliser_glue, boxBackgroundAt_def, boxBackgroundAt_def,
    CubeTestParams.boxBackground_glue hV]

variable (ℓ P X 𝔫 R s) in
/-- **The conclusion of `prop:box-denominator`** (Core) at a field `V_n` and an isometry `r`, with
the bound `c` of `I^r_X` (`c = C₁₄ M⁵`): `𝒩^r_X > 0`, and `|I^r_X| ≤ c` for the function `I^r_X`
which `eq:box-denominator` determines (`log_boxNormaliser_eq`). -/
structure BoxDenominatorProperty (hG : G.LieInput) (V : GField G (C.cellNum n)) (c : ℝ) :
    Prop where
  /-- `𝒩^r_X > 0`. -/
  boxNormaliser_ne_zero : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0
  /-- `|I^r_X| ≤ c`. -/
  abs_boxRemainder_le : |ℓ.boxRemainder P X 𝔫 R s hG V| ≤ c

end Remainder

/-! ### The gauge invariance of the action of the weight -/

section Setting

variable {ℓ} [NeZero N] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G}

/-- **The action `A(ζ_X, U_{n,X}(V))` of the weight is gauge invariant** in `V` (Core,
`lem:action`(ii) with `lem:problem-covariance`), in the setting of `thm:minimiser`: `ζ_X` vanishes
at the plaquettes not in `X`, and at those in `X` the plaquettes of `U_{n,X}` are gauge
invariant. -/
theorem boxWeightAction_smul {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc : ℕ} (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc)
    (u : GaugeTransform G.carrier (C.cellNum n)) (V : GField G (C.cellNum n)) :
    ℓ.boxWeightAction X 𝔫 (u • V) = ℓ.boxWeightAction X 𝔫 V := by
  have H := hS.minimiserHyp_freeSeq ℓ.ord_le ((C.pi n ℓ.ord_le).isUnion_unionSites X)
  have key (p : Site C.size × Fin 4 × Fin 4) : ℓ.boxActionWeight X p * (1 / 2 * (plaqDev
        ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (u • V)).extend 1) p : ℝ) ^ 2) =
      ℓ.boxActionWeight X p * (1 / 2 * (plaqDev
        ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          V).extend 1) p : ℝ) ^ 2) := by
    by_cases hp : plaqCorners p.1 p.2.1 p.2.2 ⊆ (C.pi n ℓ.ord_le).unionSites X
    · rw [CubeTestParams.plaqDev_freeMinimiser_smul H.toMinimiserUniquenessHyp u V hp]
    · obtain ⟨c, hc, hcX⟩ := not_subset.1 hp
      rw [boxActionWeight_eq_zero_of_dinf_le hc hcX (by rw [Blocks.dinf_self]; positivity),
        zero_mul, zero_mul]
  simp only [boxWeightAction_eq, key]

/-- **The density `w^r_X(V^{u_V})/𝒩^r_X` in the exponential form** `eq:box-density` (Core,
`lem:r-term`), where `𝒩^r_X ≠ 0`, in the setting of `thm:minimiser`: `𝒩^r_X` is written by
`eq:box-denominator` (`log_boxNormaliser_eq`), and the action is read at the field itself, being
gauge invariant (`boxWeightAction_smul`). -/
theorem boxDensity_glue_eq_boxExpDensity {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc) {R : SignedPerm (Fin 4)} {s : ℝ}
    {V : GField G (C.cellNum n)} (hN : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0)
    (v : ℓ.treatedBoxBonds P X → G.carrier) :
    ℓ.boxDensity P X 𝔫 R s (GField.glue _ v V) =
      ℓ.boxExpDensity P X 𝔫 R s hG V (GField.glue _ v V) := by
  rw [boxDensity, boxNormaliser_glue, boxWeight_boxGauge_smul, boxWeightAction_smul hS,
    boxExpDensity, mul_div_assoc, toReal_boxNormaliser_eq_exp hG hN, ← Real.exp_sub]
  congr 2
  ring

end Setting

/-! ### The hypotheses of `prop:box-denominator` -/

/-- **The tests of `prop:box-denominator` do not vanish at `V_n`** (Core, `prop:box-background`):
`χ_{n,Λ}(V_n) ≠ 0`, and the test function `χ_n` of the label on the cubes of `𝗌_n` in
`X ∩ Ω_n^{∼4}` does not vanish at `V_n`. -/
structure IsBoxTested (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (𝔫 : StageNumbers C G) (V : GField G (C.cellNum n)) : Prop where
  /-- `χ_{n,Λ}(V_n) ≠ 0`. -/
  boxTestFactorAt_ne_zero : ℓ.boxTestFactorAt P X 𝔫 V ≠ 0
  /-- `χ_n(X ∩ Ω_n^{∼4})(V_n) ≠ 0`. -/
  testProduct_ne_zero : 𝔫.cubeTest.testProduct n ℓ.ord_le 𝔫.κs (𝔫.ε n)
    ((C.pi n ℓ.ord_le).unionSites X ∩ (C.r n ℓ.ord_le).unionSites
      (Cubes.enlargeIter 4 ((C.r n ℓ.ord_le).inner (ℓ.Ω n)))) V ≠ 0

/-- **The hypotheses of `prop:box-denominator` on the numbers** (Core), for an admissible system `S`
with the constants `a` and the reference couplings `ĝ ≤ γ₀`: the numbers `𝔫` have the coupling
`g_n`, the threshold `ε_n` and the softness `κ_s ≤ 1/4` of the system, in the setting of
`thm:minimiser`. -/
structure DenominatorNumbers [NeZero N] {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (a : AdmissibleConstants) (γ₀ : ℝ)
    (S : ParameterSystem) (ĝ : ℕ → ℝ) (𝔫 : StageNumbers S.toCubeSystem G) (n : ℕ) : Prop where
  /-- The system of parameters is admissible (`def:admissible`). -/
  isAdmissible : S.IsAdmissible a ĝ
  /-- The reference couplings are at most `γ₀`. -/
  ref_le : ĝ S.k ≤ γ₀
  /-- `κ_s ≤ 1/4`, a condition of `prop:box-background`. -/
  κs_le : S.κs ≤ 1 / 4
  /-- The plaquette tests are those of the numbers `K` of `thm:minimiser`. -/
  minimiserSetting : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc
  /-- The softness of the tests is the `κ_s` of the system. -/
  κs_eq : 𝔫.κs = S.κs
  /-- The coupling of the order `n` is the `g_n` of the system. -/
  g_eq : 𝔫.g n = S.coupling n
  /-- The threshold of the order `n` is the `ε_n` of the system. -/
  ε_eq : 𝔫.ε n = ENNReal.ofReal (S.ε n)

/-- **The hypotheses of `prop:box-denominator`** (Core) on the numbers `𝔫`
(`Label.DenominatorNumbers`) and a field `V_n`: `X` is small and old, and `χ_{n,Λ}` and the test
function `χ_n` of the label on the cubes of `𝗌_n` in `X ∩ Ω_n^{∼4}` do not vanish at `V_n`
(`Label.IsBoxTested`; "let `V_n` be as in `prop:box-background`"; `box_background`). -/
structure DenominatorHyp [NeZero N] {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (a : AdmissibleConstants) (γ₀ : ℝ)
    (S : ParameterSystem) (ĝ : ℕ → ℝ) (𝔫 : StageNumbers S.toCubeSystem G) {n : ℕ}
    (ℓ : Label S.toCubeSystem n) (P : ROperationParams) (X : Finset (S.pi n ℓ.ord_le).Idx)
    (V : GField G (S.cellNum n)) : Prop
    extends DenominatorNumbers K hr hG eMc a γ₀ S ĝ 𝔫 n, ℓ.IsBoxTested P X 𝔫 V where
  /-- `X` is a small and old component (`def:treated-components`). -/
  isSmallOld : ℓ.IsSmallOld P.toOperationParams X

namespace DenominatorHyp

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {a : AdmissibleConstants} {γ₀ : ℝ}
  {S : ParameterSystem} {ĝ : ℕ → ℝ} {𝔫 : StageNumbers S.toCubeSystem G} {n : ℕ}
  {ℓ : Label S.toCubeSystem n} {P : ROperationParams} {X : Finset (S.pi n ℓ.ord_le).Idx}
  {V : GField G (S.cellNum n)} {c₉ B₈ c₁₀ C₁₄ : ℝ}
  (h : ℓ.DenominatorHyp K hr hG eMc a γ₀ S ĝ 𝔫 P X V)
  (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)

include h hb

/-- The size conditions of `prop:box-background` at the order of `prop:box-denominator`,
by Core `lem:last-tests-conditions` with the positive `c₁₀` of `prop:box-general`. -/
theorem isBoxSmall (hγ : γ₀ ≤ a.boxCouplingBound S.L S.M c₁₀) : S.IsBoxSmall c₁₀ n :=
  h.isAdmissible.box_smallness hb.pos (h.ref_le.trans hγ) ℓ.ord_le

/-- **`V^r_Λ` exists at the fields of `prop:box-denominator`** (Core, `prop:box-background`(i)), for
every isometry `r`, given `R_n ≥ 7` and `eq:box-smallness` at the order in question. -/
theorem hasBoxBackground_of_isBoxSmall (hsmall : S.IsBoxSmall c₁₀ n)
    (R : SignedPerm (Fin 4)) :
    𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) (c₉ * (S.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R)
      V := by
  have hS := h.minimiserSetting
  have hε := S.ε_pos n ℓ.ord_le
  have h1 := h.boxTestFactorAt_ne_zero
  have h2 := h.testProduct_ne_zero
  rw [boxTestFactorAt, h.κs_eq, h.ε_eq, ENNReal.toReal_ofReal hε.le, hS.cubeTest_eq] at h1
  rw [h.κs_eq, h.ε_eq, hS.cubeTest_eq] at h2
  rw [hS.cubeTest_eq]
  exact (box_background hr hG K eMc (hS.L_eq ▸ hS.R₂_mul_M₁_le) hb
    S.toCubeSystem hS.L_eq hS.eMc_le_mT hS.eMc_le_eM₂ 𝔫.𝔱 n ℓ P.toOperationParams X h.isSmallOld
    S.κs S.κs_pos h.κs_le hsmall.seven_le_R (S.ε n) hε hsmall.pow_sixteen_mul_ε_le
    hsmall.pow_five_mul_R_mul_ε_le V h1 h2).2.hasBoxBackground_of_isFreeDataRegion
      h.isSmallOld.isFreeDataRegion _

/-- **`I^r_X` is a function of the outer field at the fields of `prop:box-denominator`** (Core),
given the size conditions of `prop:box-background` at this order. -/
theorem boxRemainder_glue_of_isBoxSmall (hsmall : S.IsBoxSmall c₁₀ n)
    (R : SignedPerm (Fin 4)) (v : ℓ.treatedBoxBonds P X → G.carrier) :
    ℓ.boxRemainder P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG (GField.glue _ v V) =
      ℓ.boxRemainder P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V :=
  Label.boxRemainder_glue hG (h.hasBoxBackground_of_isBoxSmall hb hsmall R) v

/-- The background of `prop:box-background`(i) exists at the fields of `prop:box-denominator`
for reference couplings below the bound of Core `lem:last-tests-conditions`. -/
theorem hasBoxBackground (hγ : γ₀ ≤ a.boxCouplingBound S.L S.M c₁₀)
    (R : SignedPerm (Fin 4)) :
    𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) (c₉ * (S.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R)
      V :=
  h.hasBoxBackground_of_isBoxSmall hb (h.isBoxSmall hb hγ) R

/-- The remainder of `prop:box-denominator` depends only on the outer field for reference
couplings below the bound of Core `lem:last-tests-conditions`. -/
theorem boxRemainder_glue (hγ : γ₀ ≤ a.boxCouplingBound S.L S.M c₁₀)
    (R : SignedPerm (Fin 4)) (v : ℓ.treatedBoxBonds P X → G.carrier) :
    ℓ.boxRemainder P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG (GField.glue _ v V) =
      ℓ.boxRemainder P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V :=
  h.boxRemainder_glue_of_isBoxSmall hb (h.isBoxSmall hb hγ) R v

end DenominatorHyp

end Label

/-! ### `prop:box-denominator` -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace MinimiserConstants

variable {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
  (eMc : ℕ)

/-- **A property `Φ` holds in the regime of `prop:box-denominator`** (Core: "let the constants of
the construction be chosen and the system of parameters be admissible, and let `V_n` be as in
`prop:box-background`"), at the numbers `K` of `thm:minimiser`, the block size `M_c = L^{eMc}`, a
lower bound `Mmin` of the block sizes `M`, and lower bounds `ρmin M` of `M₀ A₀`, which are read for
`p₀ = 0` only.  For every `M ≥ Mmin`, every `M₀ > 0` and all constants `a` of an admissible system
with `p₀ > 0`, or with `p₀ = 0` and `M₀ A₀ ≥ ρmin M`, there is `γ₀ > 0` such that for every
admissible system with the block size `M` and reference couplings at most `γ₀`, every small and old
`X` and every field `V_n` of the proposition (`Label.DenominatorHyp`), and every isometry `r`, `Φ`
holds.

What the regime leaves out or leaves free:

* `p₀ < 0` is not covered.  The cut-offs of the weight have the radius `M₀ ε_n`, and by
  `def:admissible` `M₀ ε_n/g_n` is of the order `M₀ A₀ (log ĝ_n⁻²)^{p₀}`.  For `p₀ < 0` it tends to
  zero with the coupling, so that the integral is not Gaussian, and `I^r_X`, which compares it with
  the Gaussian one, is not bounded.  The Core takes `p₀ ≥ 0` in
  `lem:last-tests-conditions`, and the proof here for `p₀ > 0` and `p₀ = 0` only.
* The depth and the width of the operation `P` are free: they enter through "`X` is small and old"
  only.  The Core has them from its choice of the constants.
* `L ≥ 28`, a standing assumption of the Core on the scale factor, is not assumed: `L` enters
  through the numbers `K`, at which `thm:minimiser` holds. -/
def HoldsInDenominatorRegime (Mmin : ℕ) (ρmin : ℕ → ℝ)
    (Φ : ∀ (S : ParameterSystem) (_ : StageNumbers S.toCubeSystem G) (n : ℕ)
      (ℓ : Label S.toCubeSystem n) (_ : ROperationParams) (_ : Finset (S.pi n ℓ.ord_le).Idx)
      (_ : GField G (S.cellNum n)) (_ : SignedPerm (Fin 4)), Prop) : Prop :=
  ∀ M ≥ Mmin, ∀ M₀ > (0 : ℝ), ∀ a : AdmissibleConstants,
    0 < a.p₀ ∨ a.p₀ = 0 ∧ ρmin M ≤ M₀ * a.A₀ → ∃ γ₀ > (0 : ℝ),
      ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ) (𝔫 : StageNumbers S.toCubeSystem G) (n : ℕ)
        (ℓ : Label S.toCubeSystem n) (P : ROperationParams) (X : Finset (S.pi n ℓ.ord_le).Idx)
        (V : GField G (S.cellNum n)), S.M = M → P.M₀ = M₀ →
        ℓ.DenominatorHyp K hr hG eMc a γ₀ S ĝ 𝔫 P X V → ∀ R : SignedPerm (Fin 4),
          Φ S 𝔫 n ℓ P X V R

variable {K hr hG eMc} in
/-- A property which follows from `Φ` at the fields of `prop:box-denominator` holds in the regime of
the proposition if `Φ` does. -/
theorem HoldsInDenominatorRegime.mono {Mmin : ℕ} {ρmin : ℕ → ℝ}
    {Φ Ψ : ∀ (S : ParameterSystem) (_ : StageNumbers S.toCubeSystem G) (n : ℕ)
      (ℓ : Label S.toCubeSystem n) (_ : ROperationParams) (_ : Finset (S.pi n ℓ.ord_le).Idx)
      (_ : GField G (S.cellNum n)) (_ : SignedPerm (Fin 4)), Prop}
    (h : K.HoldsInDenominatorRegime hr hG eMc Mmin ρmin Φ)
    (hΦ : ∀ ⦃a : AdmissibleConstants⦄ ⦃γ₀ : ℝ⦄ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄
      ⦃𝔫 : StageNumbers S.toCubeSystem G⦄ ⦃n : ℕ⦄ ⦃ℓ : Label S.toCubeSystem n⦄
      ⦃P : ROperationParams⦄ ⦃X : Finset (S.pi n ℓ.ord_le).Idx⦄ ⦃V : GField G (S.cellNum n)⦄,
      ℓ.DenominatorHyp K hr hG eMc a γ₀ S ĝ 𝔫 P X V → ∀ R : SignedPerm (Fin 4),
        Φ S 𝔫 n ℓ P X V R → Ψ S 𝔫 n ℓ P X V R) :
    K.HoldsInDenominatorRegime hr hG eMc Mmin ρmin Ψ := fun M hM M₀ hM₀ a ha ↦
  let ⟨γ₀, hγ₀, h⟩ := h M hM M₀ hM₀ a ha
  ⟨γ₀, hγ₀, fun S ĝ 𝔫 n ℓ P X V hSM hP hV R ↦ hΦ hV R (h S ĝ 𝔫 n ℓ P X V hSM hP hV R)⟩

/-- **The numbers of `prop:box-denominator`** (Core) at the numbers `K` of `thm:minimiser`, the
block size `M_c = L^{eMc}` and the number `c₉` of `prop:free-data`: a bound `Cd` (the Core's
`C₁₄`), and `Mmin`, `ρmin`, such that in the regime of the proposition
(`MinimiserConstants.HoldsInDenominatorRegime`) `𝒩^r_X > 0` and `|I^r_X| ≤ Cd M⁵`
(`Label.BoxDenominatorProperty`).  `V^r_Λ` is formed with the small extensions of `prop:free-data`,
`s = c₉ M^{-10}`. -/
structure IsBoxDenominatorConstants (c₉ Cd : ℝ) (Mmin : ℕ) (ρmin : ℕ → ℝ) : Prop where
  /-- `𝒩^r_X > 0` and `|I^r_X| ≤ Cd M⁵` in the regime of the proposition. -/
  property : K.HoldsInDenominatorRegime hr hG eMc Mmin ρmin fun S 𝔫 _ ℓ P X V R ↦
    ℓ.BoxDenominatorProperty P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V (Cd * (S.M : ℝ) ^ 5)

end MinimiserConstants

/-- **`prop:box-denominator`** (Core, the denominator): the positivity of `𝒩^r_X` and the bound
`‖I‖ ≤ C₁₄ M⁵` of the function `I` of `eq:box-denominator` (`Label.log_boxNormaliser_eq`).  Let `K`
be numbers of `thm:minimiser` beyond some thresholds (`MinimiserConstants.orbitRegime`), `M_c` a
block size of the minimal sequences which is large in terms of `K`, and `c₉`, `B₈` numbers of
`prop:free-data` for them.  There are numbers of the proposition
(`MinimiserConstants.IsBoxDenominatorConstants`).

`sorry`: the Core expands the exponent about `V^r_Λ` in the variables `V_n (V^r_Λ)⁻¹ = e^{iB}` on
the bonds `Λ_X ∖ G_r`.  The term of the first order is exponentially small
(`prop:box-background`(iii)), the form of the second order is bounded below (`lem:axial-poincare`)
and above, and the integral is Gaussian up to a factor close to one; `M₀ ε_n/g_n` is large.

The Core has one number `C₁₄` for this bound and for `prop:box-general`; its bounds there increase
with `C₁₄`, so the larger of the two serves both.  The holomorphic extension of `I`, the last clause
of the proposition, is not stated (module docstring). -/
theorem box_denominator {r : ℝ} [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → ∃ (Cd : ℝ) (Mmin : ℕ) (ρmin : ℕ → ℝ),
        K.IsBoxDenominatorConstants hr hG eMc c₉ Cd Mmin ρmin := by
  -- “The exponent” in `prop:box-denominator`. Integrate DF along [0, B] for |F(B)| ≤ 2 C_G D r⋆.
  have _ := @Convex.norm_image_sub_le_of_norm_fderiv_single_le.{0, 0, 0, 0}
  -- The same estimate with derivatives within a convex part of the chart.
  have _ := @Convex.norm_image_sub_le_of_norm_fderivWithin_single_le.{0, 0, 0, 0}
  -- Sum the single-bond bounds on DF(0) with loss √D in the ℓ² norm.
  have _ := @ContinuousLinearMap.norm_apply_le_mul_sqrt_card_of_single.{0, 0, 0, 0}
  -- Bound the boundary Hessian D²Φ_{1-ζ}(0) by Cauchy's estimate on the polydisc.
  have _ := @AnalyticOnNhd.norm_fderiv_fderiv_le_of_single.{0, 0, 0}
  -- Subtract the comparison and boundary errors from the crossing-bond Poincaré bound.
  have _ := @mul_sq_le_sub_of_poincare
  -- Add the boundary error to the Schur bound to obtain C_H = C_K + 2.
  have _ := @sub_le_mul_sq_of_abs_le
  -- Take M = 2 C_G D r⋆ for the cubic remainder R₃ on the half ball.
  have _ := @AnalyticOnNhd.norm_taylor_remainder_two_le_of_ball.{0, 0}
  have _ := @Scales.sum_norm_bondCurvature_levelAverage_sq_le_pair2 -- 𝖰₀(δ) ≥ ‖dδ‖²
  have _ := @axial_poincare_box_of_crossing.{0} -- lem:axial-poincare with the joining bond of G_r
  -- the function `I` whose bound is claimed is a function of the outer field, as the Core says
  have _ := @Label.DenominatorHyp.boxRemainder_glue
  -- The change of variables in `prop:box-denominator` uses the background V^r_Λ.
  have _ := @Label.DenominatorHyp.hasBoxBackground
  -- Substitute B = g_n B̂ in the box integral. It remains to bound 𝒥₀ above and below.
  have _ := @Label.boxNormaliser_eq_mul_boxChartIntegral
  have _ := @Label.boxNormaliser_pos_iff_boxChartIntegral_pos
  have _ := @Label.boxRemainder_eq_neg_log_boxChartIntegral
  -- For the linear term of η_E in `prop:box-denominator`, take C = 1 and δ = 3 δ₂ M
  -- in `lem:last-tests-conditions` to get exp(-3 δ₂ M R_n) ≤ ε_n.
  have _ := @AdmissibleConstants.exists_box_background_conditions
  -- “The integral” in `prop:box-denominator` compares J with G and bounds the tail and log G.
  have _ := @ProbabilityTheory.integrable_cutoff_mul_exp_neg_half_add.{0}
  have _ := @ProbabilityTheory.integral_cutoff_mul_exp_neg_half_add_div_mem_Icc.{0}
  have _ := @ProbabilityTheory.integral_cutoff_mul_exp_neg_half_add_pos.{0}
  have _ := @ProbabilityTheory.abs_log_integral_cutoff_mul_exp_neg_half_add_div_le.{0}
  have _ := @ProbabilityTheory.measureReal_exists_lt_abs_inner_gaussianOfForm_le.{0, 0}
  have _ := @ProbabilityTheory.integral_exp_neg_half_mem_Icc.{0}
  have _ := @ProbabilityTheory.abs_log_integral_exp_neg_half_sub_le.{0}
  -- The estimate of Φ − Φ_{1−ζ} in `prop:box-denominator` uses `lem:data-action`(ii).
  have _ := @RetainedVariational.RetainedVariationalProblemOnSupportAt.exists_dataAction
  -- The Haar term of η_E: |Σ_b log (σ(g B̂(b))/σ₀)| ≤ C D (M₀ ε_n)² on the support of the cut-off.
  have _ := @exists_abs_sum_log_haarDensity_div_le.{0}
  -- The choice of γ₀ which makes η_E, the sum of the linear, cubic and Haar errors, small.
  have _ := @AdmissibleConstants.exists_box_integral_error_le
  -- The mass of μ where ‖B̂(b)‖ > ρ₀ for some b is at most 2 d D exp(-κ'' ρ₀²/(2 N d)).
  have _ := @GaugeGroup.LieSpace.measureReal_compl_forall_norm_val_le_gaussianOfForm_le.{0}
  -- The choice of Mmin, ρmin and γ₀ which makes this mass at most 1/2 (or any other tolerance).
  have _ := @exists_box_gaussian_tail_le
  -- 𝒥 > 0, hence 𝒩^r_X > 0, and |I| = |log 𝒥| ≤ ½ d D (log 2π + max{|log κ''|, |log C_H|}) + 1
  -- from the two bounds of H₂, the bound η_E of the perturbation and the mass of the tail.
  have _ := @ProbabilityTheory.integral_cutoff_mul_exp_neg_half_add_pi_pos_and_abs_log_le.{0, 0}
  have _ :=
    @ProbabilityTheory.integral_cutoff_mul_exp_neg_half_add_pi_pos_and_abs_log_le_add_one.{0, 0}
  -- The choice of Mmin which bounds the right-hand side by Cd M⁵.
  have _ := @exists_box_gaussian_log_cost_le
  sorry

end WilsonLoop

end CoreLean
