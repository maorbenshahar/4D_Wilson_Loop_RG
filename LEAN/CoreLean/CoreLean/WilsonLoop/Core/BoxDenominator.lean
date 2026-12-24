module

public import CoreLean.WilsonLoop.Core.BoxBackgroundExtension
public import CoreLean.WilsonLoop.Core.BoxBoundaryGradient
public import CoreLean.WilsonLoop.Core.BoxChartData
public import CoreLean.WilsonLoop.Core.BoxChartDefined
public import CoreLean.WilsonLoop.Core.BoxFreeBonds
public import CoreLean.WilsonLoop.Core.BoxGaussianBounds
public import CoreLean.WilsonLoop.Core.BoxHessianBackground
public import CoreLean.WilsonLoop.Core.BoxHessianBounds
public import CoreLean.WilsonLoop.Core.BoxIntegralSmallness
public import CoreLean.WilsonLoop.Core.BoxMinimiserFamily
public import CoreLean.WilsonLoop.Core.BoxSlice
public import CoreLean.WilsonLoop.Core.DataActionGradient
public import CoreLean.WilsonLoop.Core.BoxDenominatorIntegral
public import CoreLean.WilsonLoop.Core.BoxWeightSplitting
public import CoreLean.WilsonLoop.Core.FreeHessianComparison
public import CoreLean.WilsonLoop.Core.LastTestsConditions
public import CoreLean.WilsonLoop.Core.MinimiserRegime
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.PolydiscBounds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TaylorRemainder
public import CoreLean.WilsonLoop.ForMathlib.Probability.NearGaussianIntegralPi
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensityLog
public import CoreLean.WilsonLoop.GaugeGroup.LieSpaceGaussian

/-!
# The denominator of the operation: `prop:box-denominator` and the density of the box

The normalisation `𝒩^r_X` of the measures of the box is, by `prop:box-denominator` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:box-denominator`),
`log 𝒩^r_X = -A(ζ_X, U^r_0)/g_n² - #(Λ_X ∖ G_r) (½ dim 𝔤 log g_n⁻² - log σ₀) - I`,
with a function `I` of the outer field which is bounded by `C₁₄ M⁵`: a Gaussian integral in the
variables `V_n (V^r_Λ)⁻¹` on the bonds of the box off the gauge tree.  With it the densities of
`ν̄^r_X` and `ν^r_X` with respect to the Haar measures take the explicit form `eq:box-density` of
`lem:r-term`.

`Core.BoxDenominatorDefs` defines `I` by this equation (`Label.boxRemainder`). The equation and
the exponential form of the density hold wherever `𝒩^r_X ≠ 0`, and the content of the proposition is
the positivity of `𝒩^r_X` and the bound of `I` (`box_denominator`, reduced to `box_chart_integral`).

## Main definitions

* `CoreLean.WilsonLoop.Label.boxDensityCutoff`: `k^r_X`, the product of the cut-offs of the weight,
  read in the gauge in which the field equals `1` on `G_r`.
* `CoreLean.WilsonLoop.Label.boxExpDensity`: the exponential form `eq:box-density` of the density.
* `CoreLean.WilsonLoop.MinimiserConstants.HoldsInDenominatorRegime`: a property holds for all
  admissible systems and fields of the proposition.
* `CoreLean.WilsonLoop.MinimiserConstants.IsBoxDenominatorConstants`: the numbers of
  `prop:box-denominator`.

## Main statements

* `CoreLean.WilsonLoop.Label.boxWeightAction_smul`: the action `A(ζ_X, U_{n,X}(V))` is gauge
  invariant.
* `CoreLean.WilsonLoop.Label.boxDensity_glue_eq_boxExpDensity`: `boxDensity` in the form
  `eq:box-density`, where `𝒩^r_X ≠ 0`; the measures are in `Core/RTerm.lean`.
* `CoreLean.WilsonLoop.MinimiserConstants.isBoxDenominatorConstants_of_boxChartIntegral`
  reduces the proposition to positivity and a logarithmic bound on the rescaled integral.
* `CoreLean.WilsonLoop.box_chart_integral` is the remaining integral estimate (sorried).
* `CoreLean.WilsonLoop.box_denominator`: `prop:box-denominator`, the positivity of `𝒩^r_X` and the
  bound of `I^r_X`, by the preceding reduction.
* `MinimiserConstants.eventually_exists_box_hessian`: the lower bound of the second derivative at
  the background `V^r_Λ`, `Re 𝖰(δ) ≥ 3 (16 ℓ⁵)⁻¹ ‖δ‖₂²` with `ℓ = 1600 M`, in the regime of the
  proposition.
* `Label.DenominatorHyp.boxBackgroundProperty_of_isBoxSmall` is the conclusion of
  `prop:box-background`(i) at the fields of the proposition.
* `CoreLean.WilsonLoop.Label.DenominatorHyp.hasBoxBackground_of_isBoxSmall` and
  `CoreLean.WilsonLoop.Label.DenominatorHyp.boxRemainder_glue_of_isBoxSmall` give the existence
  of `V^r_Λ` and dependence of `I^r_X` on the outer field alone under the size conditions of
  `prop:box-background`. The theorems `CoreLean.WilsonLoop.Label.DenominatorHyp.hasBoxBackground`
  and `CoreLean.WilsonLoop.Label.DenominatorHyp.boxRemainder_glue` give these results for
  sufficiently small reference couplings.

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
* **The choice of `γ₀`.** Once `M`, `M₀` and `a` are fixed, take the minimum of the bound `γ`
  for the integral estimate, the bound `δ` from `AdmissibleConstants.exists_box_chart_radius`
  at the chart radius `r_G`, and `AdmissibleConstants.boxCouplingBound` for `L`, `M` and `c₁₀`.
  Then the cut-offs lie in the chart and `R_n ≥ 7` and `eq:box-smallness` hold at every order
  by `lem:last-tests-conditions`.

## References

* Core, `prop:box-denominator`, `eq:box-denominator`, `lem:r-term`, `eq:box-density`,
  `def:box-weight`, `prop:box-background`, `lem:last-tests-conditions`, `lem:haar-density`,
  `def:admissible`.
-/

@[expose] public section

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

/-- **The product `k^r_X` of the cut-offs** (Core, `eq:box-density`): the product of the cut-offs
`χ̄(‖(1/i) log V'(b)‖/(M₀ ε_n))` of the weight (`boxWeightCutoff`), read in the gauge in which the
field equals `1` on `G_r` (`boxGauge`), and `0` where the weight is not defined there, as in
`eq:box-weight` (`boxWeightCutoffOn`). -/
def boxDensityCutoff (V : GField G (C.cellNum n)) : ℝ :=
  ℓ.boxWeightCutoffOn P X 𝔫 R s (ℓ.boxGauge P X R V • V)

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
      rw [boxActionWeight_eq_zero_of_dinf_le hc hcX
          (by simp only [Blocks.dinf_self, Nat.cast_zero]; positivity),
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

/-- **The conclusion of `prop:box-background`(i) at the fields of `prop:box-denominator`** (Core),
for the numbers `𝔫` and every isometry `r`, given `R_n ≥ 7` and `eq:box-smallness` at the order in
question. -/
theorem boxBackgroundProperty_of_isBoxSmall (hsmall : S.IsBoxSmall c₁₀ n) :
    𝔫.cubeTest.BoxBackgroundProperty 𝔫.𝔱 n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) (c₉ * (S.M : ℝ)⁻¹ ^ 10) V
      (5 * B₈ * (S.M : ℝ) ^ 6 * S.ε n) (C₁₄ * (S.M : ℝ) ^ 7 * S.ε n)
      (5 * K.B₃ * B₈ * (S.M : ℝ) ^ 6 * S.ε n) := by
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
    hsmall.pow_five_mul_R_mul_ε_le V h1 h2).2

/-- **`V^r_Λ` exists at the fields of `prop:box-denominator`** (Core, `prop:box-background`(i)), for
every isometry `r`, given `R_n ≥ 7` and `eq:box-smallness` at the order in question. -/
theorem hasBoxBackground_of_isBoxSmall (hsmall : S.IsBoxSmall c₁₀ n)
    (R : SignedPerm (Fin 4)) :
    𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) (c₉ * (S.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R)
      V :=
  (h.boxBackgroundProperty_of_isBoxSmall hb hsmall).hasBoxBackground_of_isFreeDataRegion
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

variable {K hr hG eMc} in
/-- **Reduction of `prop:box-denominator` to the rescaled integral in its full regime.**
Shrink the coupling bound for the integral estimate to ensure both the existence
of the background and coverage of the cut-offs by the chart. -/
theorem isBoxDenominatorConstants_of_boxChartIntegral
    {c₉ B₈ c₁₀ C₁₄ Cd : ℝ} {Mmin : ℕ} {ρmin : ℕ → ℝ}
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hJ : K.HoldsInDenominatorRegime hr hG eMc Mmin ρmin fun S 𝔫 _ ℓ P X V R ↦
      0 < ℓ.boxChartIntegral P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V ∧
        |Real.log (ℓ.boxChartIntegral P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V)| ≤
          Cd * (S.M : ℝ) ^ 5) :
    K.IsBoxDenominatorConstants hr hG eMc c₉ Cd Mmin ρmin := by
  constructor
  intro M hM M₀ hM₀ a ha
  obtain ⟨γ, hγ, hbound⟩ := hJ M hM M₀ hM₀ a ha
  obtain ⟨rG, hrG, hcover⟩ := hr.exists_chart_radius hG
  obtain ⟨δ, hδ, hchart⟩ := a.exists_box_chart_radius hM₀ hrG
  refine ⟨min γ (min δ (a.boxCouplingBound L M c₁₀)),
    lt_min hγ (lt_min hδ (a.boxCouplingBound_pos _ _ _)), ?_⟩
  intro S ĝ 𝔫 n ℓ P X V hSM hP h R
  have hbg := h.hasBoxBackground hb (by
    rw [show S.L = L from h.minimiserSetting.L_eq, hSM]
    exact (min_le_right _ _).trans (min_le_right _ _)) R
  have hρ := hchart h.isAdmissible h.κs_le
    (h.ref_le.trans ((min_le_right _ _).trans (min_le_left _ _))) n ℓ.ord_le
  rw [← hP] at hρ
  exact (h.boxDenominatorProperty_iff hbg (hcover.coversLogBall.mono hρ) _).mpr
    (hbound S ĝ 𝔫 n ℓ P X V hSM hP { h with ref_le := h.ref_le.trans (min_le_left _ _) } R)

/-- **The Hessian of the box at the background `V^r_Λ`** (Core `prop:box-denominator`, the exponent:
`𝖰(δ) ≥ 𝖰₀(δ) - (16 ℓ⁵)⁻¹ ‖δ‖₂²` and `𝖰₀(δ) ≥ (4 ℓ⁵)⁻¹ ‖δ‖₂²`, `ℓ = 1600 M`), in the regime of the
proposition. Here `𝖰` is the bracket of `eq:data-expansion` at `U^r_0 = U_{n,X}(V^r_Λ)`
(`CubeTestParams.freeHessian`), and `δ` a real variation on the bonds `Λ_X ∖ G_r`, extended by zero.
The plaquettes of `V^r_Λ` in `X` are at most `5 B₈ M⁶ ε_n` (`prop:box-background`(i)), so that
`eventually_exists_box_hessian_of_plaqSmallOn` asks for `M^{12} R_n ε_n` small, as the Core does; it
is small for small reference couplings (`lem:last-tests-conditions`). There is no lower bound of `M`
or of `M₀ A₀`. The inner domain is taken at the block size `L^m` and the setback `R₁` of
`thm:support`, chosen after `K` and before `M_c`. -/
theorem eventually_exists_box_hessian [ConnectedSpace G.carrier] (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ m R₁ : ℕ, ∀ᶠ eMc in Filter.atTop, ∀ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.HoldsInDenominatorRegime hr hG eMc 0 0 fun S 𝔫 n ℓ P X V R ↦
        ∀ δ : Fin 4 × Site (S.cellNum n) → GaugeGroup.LieSpace hG,
        (∀ b, δ b ≠ 0 → b ∈ ℓ.boxFreeBonds P X R) →
        3 * (16 * (1600 * (S.M : ℝ)) ^ 5)⁻¹ * ∑ b, ‖δ b‖ ^ 2 ≤
          (𝔫.cubeTest.freeHessian 𝔫.𝔱 n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) m R₁
            (ℓ.boxBackgroundAt P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V) δ).re := by
  filter_upwards [eventually_isMinimalOrbit, eventually_exists_box_hessian_of_plaqSmallOn hL hr hG]
    with K hK hH
  obtain ⟨m, R₁, κ, hκ, hH⟩ := hH
  refine ⟨m, R₁, ?_⟩
  filter_upwards [hH, K.eventually_le_blockSize (K.R₂ * K.M₁)] with eMc hH hMc
  intro c₉ B₈ hc M _ M₀ _ a _
  obtain ⟨c₁₀, C₁₄, hb⟩ := box_general hr hG K hK eMc hMc hc
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hc.one_le
  refine ⟨min (a.boxCouplingBound L M c₁₀) (a.boxCouplingBound L M (κ / (5 * B₈ * (M : ℝ) ^ 7))),
    lt_min (a.boxCouplingBound_pos L M _) (a.boxCouplingBound_pos L M _), ?_⟩
  intro S ĝ 𝔫 n ℓ P X V hSM _ hV R δ hδ
  have hS := hV.minimiserSetting
  have hSL : S.L = L := hS.L_eq
  subst hSM hSL
  have hM : 0 < (S.M : ℝ) := by exact_mod_cast (pow_pos S.L_pos _ : 0 < S.M)
  have hs := (hV.isAdmissible.box_smallness (div_pos hκ (by positivity))
    (hV.ref_le.trans (min_le_right _ _)) ℓ.ord_le).pow_five_mul_R_mul_ε_le
  rw [le_div_iff₀ (by positivity)] at hs
  have hp := (hV.boxBackgroundProperty_of_isBoxSmall hb
    (hV.isBoxSmall hb (min_le_left _ _))).plaqSmallOn R.perm fun μ ↦ decide (R.sign μ = 1)
  rw [hS.cubeTest_eq]
  exact hH S.toCubeSystem rfl hS.eMc_le_mT hS.eMc_le_eM₂ 𝔫.𝔱 n ℓ P X hV.isSmallOld _ _ hp
    (le_trans (le_of_eq (by ring)) hs) R δ fun b hb ↦ Label.mem_boxFreeBonds.1 (hδ b hb)

end MinimiserConstants

/-- **The integral of Core `prop:box-denominator`**. The rescaled integral `𝒥₀`, before
“The exponent”, is positive and satisfies `|log 𝒥₀| ≤ Cd M⁵`, for the numbers `K` of `thm:minimiser`
beyond some thresholds and `M_c` large in terms of `K`.

This is the Core's reformulation `I = -log 𝒥`, equivalent to the real conclusion of the
proposition by `Label.DenominatorHyp.boxDenominatorProperty_iff`. In either direction,
after fixing `M`, `M₀` and the admissibility constants, decrease the coupling bound to
ensure the background exists and the chart covers the cut-offs. This leaves `Cd`,
`Mmin` and `ρmin` unchanged.

`sorry`: expand the action about `V^r_Λ`. The linear term is exponentially small by
`prop:box-background`(iii) and locality. The quadratic term is coercive by
`lem:free-hessian` and `lem:axial-poincare`. Control the higher orders and the Haar
density on the cut-off, then estimate the Gaussian tail beyond `M₀ ε_n/g_n`. -/
theorem box_chart_integral {r : ℝ} [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → ∃ (Cd : ℝ) (Mmin : ℕ) (ρmin : ℕ → ℝ),
        K.HoldsInDenominatorRegime hr hG eMc Mmin ρmin fun S 𝔫 _ ℓ P X V R ↦
          0 < ℓ.boxChartIntegral P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V ∧
            |Real.log (ℓ.boxChartIntegral P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V)| ≤
              Cd * (S.M : ℝ) ^ 5 := by
  -- Expand at the background V^r_Λ.
  have _ := @Label.DenominatorHyp.hasBoxBackground
  -- “The variable”: apply free data to the extension in box_background (i).
  have _ := @Label.DenominatorHyp.freeDataProperty_of_isBoxSmall
  -- Take s = c₉ M⁻¹⁰.  The cut-off lies in the chart, where the Haar density is positive.
  have _ := @AdmissibleConstants.exists_box_plaquette_bound
  have _ := @AdmissibleConstants.exists_box_chart_radius
  have _ := @Label.boxChartIntegral_eq_integral
  -- The rescaled cut-off imposes ‖B̂‖∞ ≤ 2ρ₀ in the matrix operator norm.
  have _ := @norm_le_of_prod_softChiReal_smul_ne_zero.{0, 0}
  -- “The exponent”: split on X, then use the chart representatives up to gauge.
  have _ := @Label.boxWeightAction_eq_freeAction_sub
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_boxMinimiser_family
  -- The fluctuation φ(B) vanishes at B = 0 and has values in 𝔤^c, and its derivative in B is that
  -- of 𝓗(𝔟_B) along the rows.
  have _ := @DomainSeq.familyOn_zero
  have _ := @DomainSeq.familyOn_mem_lieC
  have _ := @DomainSeq.fderiv_familyOn
  -- Both terms continue analytically in B.
  have _ := @Label.analyticOnNhd_boxExponent
  -- The unweighted action has no linear term there, by prop:box-background(iii).
  have _ := @Label.hasFDerivAt_freeAction_boxChartField
  have _ := @Label.hasDerivAt_freeAction_boxChartField
  -- The minimiser in the chart is that of thm:background-field for the data e^{iB} V₀, with B on
  -- bonds which have both ends in the last domain.
  have _ := @Label.freeMinimiser_boxChartField
  have _ := @Label.eqOnLayers_cubeData_boxChartField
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
  -- 𝖰(δ) ≥ 3 (16ℓ⁵)⁻¹ ‖δ‖₂² at the base U^r_0, for δ = 0 on G_r with its joining bond.
  have _ := @MinimiserConstants.eventually_exists_box_hessian
  -- For the linear term of η_E, take C = 1 and δ = 3 δ₂ M to get exp(-3 δ₂ M R_n) ≤ ε_n.
  have _ := @AdmissibleConstants.exists_box_background_conditions
  -- The number of the free bonds is at most 5ℓ⁴, ℓ = 1600 M.
  have _ := @Label.IsSmallOld.card_boxFreeBonds_le
  -- The form of the second order at a pure gauge: 𝖰₀(δ) ≥ ‖dδ‖² ≥ (4ℓ⁵)⁻¹ ‖δ‖², the last step by
  -- lem:axial-poincare with the joining bond of G_r; then its comparison with the background.
  have _ := @Scales.sum_norm_bondCurvature_levelAverage_sq_le_pair2
  have _ := @Label.IsSmallOld.sum_norm_sq_boxFreeBonds_le.{0}
  have _ := @exists_freeHessianComparison
  -- “The integral” in `prop:box-denominator` compares J with G and bounds the tail and log G.
  have _ := @ProbabilityTheory.integrable_cutoff_mul_exp_neg_half_add.{0}
  have _ := @ProbabilityTheory.integral_cutoff_mul_exp_neg_half_add_div_mem_Icc.{0}
  have _ := @ProbabilityTheory.integral_cutoff_mul_exp_neg_half_add_pos.{0}
  have _ := @ProbabilityTheory.abs_log_integral_cutoff_mul_exp_neg_half_add_div_le.{0}
  have _ := @ProbabilityTheory.measureReal_exists_lt_abs_inner_gaussianOfForm_le.{0, 0}
  have _ := @ProbabilityTheory.integral_exp_neg_half_mem_Icc.{0}
  have _ := @ProbabilityTheory.abs_log_integral_exp_neg_half_sub_le.{0}
  -- The bound of DΦ in the direction of one bond of 𝖡, by lem:data-action(ii), and that of
  -- DΦ_{1−ζ}, with the factor exp(-3 δ₂ M R_n), as the weight 1 - ζ_X is at least 7 M R_n a_n from
  -- the free bonds.  The base is regular with B₃ ε by freeMinimiser_mem_regularFields.
  have _ := @DomainSeq.norm_fderiv_plaquetteActionOn_familyOn_single_le
  have _ := @Label.IsSmallOld.norm_fderiv_boxBoundaryAction_le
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

/-- **`prop:box-denominator`** (Core, the denominator): the positivity of `𝒩^r_X` and the bound
`‖I‖ ≤ C₁₄ M⁵` of the function `I` of `eq:box-denominator` (`Label.log_boxNormaliser_eq`).  Let `K`
be numbers of `thm:minimiser` beyond some thresholds (`MinimiserConstants.orbitRegime`), `M_c` a
block size of the minimal sequences which is large in terms of `K`, and `c₉`, `B₈` numbers of
`prop:free-data` for them.  There are numbers of the proposition
(`MinimiserConstants.IsBoxDenominatorConstants`).

The Core has one number `C₁₄` for this bound and for `prop:box-general`; its bounds there increase
with `C₁₄`, so the larger of the two serves both.  The holomorphic extension of `I`, the last clause
of the proposition, is not stated (module docstring). -/
theorem box_denominator {r : ℝ} [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → ∃ (Cd : ℝ) (Mmin : ℕ) (ρmin : ℕ → ℝ),
        K.IsBoxDenominatorConstants hr hG eMc c₉ Cd Mmin ρmin := by
  -- The remainder in `eq:box-denominator` depends only on the outer field.
  have _ := @Label.DenominatorHyp.boxRemainder_glue
  filter_upwards [box_chart_integral hr hG hL, MinimiserConstants.eventually_isMinimalOrbit]
    with K hJ hK
  filter_upwards [hJ, K.eventually_le_blockSize (K.R₂ * K.M₁)] with eMc hJ hMc c₉ B₈ hc
  obtain ⟨c₁₀, C₁₄, hb⟩ := box_general hr hG K hK eMc hMc hc
  obtain ⟨Cd, Mmin, ρmin, hJ⟩ := hJ c₉ B₈ hc
  exact ⟨Cd, Mmin, ρmin, MinimiserConstants.isBoxDenominatorConstants_of_boxChartIntegral hb hJ⟩

end WilsonLoop

end CoreLean
