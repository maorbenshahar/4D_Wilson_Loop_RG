module

public import CoreLean.WilsonLoop.Core.BoxChartData
public import CoreLean.WilsonLoop.Core.BoxChartDefined
public import CoreLean.WilsonLoop.Core.BoxExponentBounds
public import CoreLean.WilsonLoop.Core.BoxFreeBonds
public import CoreLean.WilsonLoop.Core.BoxGaussianBounds
public import CoreLean.WilsonLoop.Core.BoxHessianBounds
public import CoreLean.WilsonLoop.Core.BoxIntegralSmallness
public import CoreLean.WilsonLoop.Core.BoxSlice
public import CoreLean.WilsonLoop.Core.BoxDenominatorIntegral
public import CoreLean.WilsonLoop.Core.BoxDenominatorRegime
public import CoreLean.WilsonLoop.Core.BoxWeightSplitting
public import CoreLean.WilsonLoop.Core.ExponentIntegral
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensityLog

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

## Implementation notes

* **`I^r_X` by the equation.**  `log_boxNormaliser_eq` holds by the definition of `boxRemainder` and
  says nothing on its size.  Where `𝒩^r_X = 0` the logarithm is the junk value `0`, and the
  statements on the densities assume `𝒩^r_X ≠ 0`, as `lem:r-term` does.
* **The holomorphic extension** of `I` to the averages of the pairs of `𝔘^c_n(X; α_{0,n}, α_{1,n})`,
  with `|Im I| ≤ π/3`, the last clause of `prop:box-denominator`, is not stated here.
  `eq:box-density` does not use it.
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

end Label

/-! ### `prop:box-denominator` -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace MinimiserConstants

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ}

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

end MinimiserConstants

/-- **The integral of Core `prop:box-denominator`**. The rescaled integral `𝒥₀`, before
“The exponent”, is positive and satisfies `|log 𝒥₀| ≤ Cd M⁵`.

This is the Core's reformulation `I = -log 𝒥`, equivalent to the real conclusion of the
proposition by `Label.DenominatorHyp.boxDenominatorProperty_iff`. In either direction,
after fixing `M`, `M₀` and the admissibility constants, decrease the coupling bound to
ensure the background exists and the chart covers the cut-offs. This leaves `Cd`,
`Mmin` and `ρmin` unchanged.

`sorry`: expand the action about `V^r_Λ`. The bounds of the linear term, of the second
derivative of the boundary term and of the cubic remainder are those of `IsExponentSplitting`.
The integral of an exponent with these properties is estimated in
`IsExponentSplitting.integral_pos_and_abs_log_le`. It remains to identify `D²Φ(0)` with the bracket
of `eq:data-expansion`, which is coercive by `lem:free-hessian` and `lem:axial-poincare`, and to
choose the numbers in the regime. -/
theorem box_chart_integral {r : ℝ} [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (K : MinimiserConstants G r L) (hK : K.IsMinimalOrbit hr hG)
    (eMc : ℕ) (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) {c₉ B₈ : ℝ}
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) :
    ∃ (Cd : ℝ) (Mmin : ℕ) (ρmin : ℕ → ℝ),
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
  -- F = Φ - Φ_{1-ζ} in the chart, with Φ the increment of the least action.  Φ_{1-ζ} is
  -- holomorphic, with the factor exp(-3 δ₂ M R_n) in the derivative in the direction of one bond.
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_isBoxBoundaryAction
  -- The derivative of Φ in the direction of one bond is bounded by lem:data-action(ii).
  have _ := @DomainSeq.norm_fderiv_plaquetteActionOn_familyOn_single_le
  -- DΦ(0) = 0 by prop:box-background(iii), so Φ and Φ_{1-ζ} satisfy the hypotheses of the
  -- expansion.
  have _ := @Label.IsBoxBoundaryAction.isExponentSplitting
  -- Hence |F(B)| ≤ 2 C_G D r, |DF(0)[δ]| ≤ C α e^{-3δ₂MR_n} √D ‖δ‖₂,
  -- |D²Φ_{1-ζ}(0)[δ, δ]| ≤ C (α + r) e^{-3δ₂MR_n} D r⁻¹ ‖δ‖₂² and |R₃(B)| ≤ 4 C_G D r (‖B‖/r)³.
  have _ := @IsExponentSplitting.norm_sub_le_two_mul.{0, 0}
  have _ := @IsExponentSplitting.fderiv_fderiv_sub_zero.{0, 0}
  have _ := @IsExponentSplitting.norm_fderiv_fderiv_right_le.{0, 0}
  -- The minimiser in the chart is that of thm:background-field for the data e^{iB} V₀, with B on
  -- bonds which have both ends in the last domain.
  have _ := @Label.freeMinimiser_boxChartField
  have _ := @Label.eqOnLayers_cubeData_boxChartField
  -- Subtract the comparison and boundary errors from the crossing-bond Poincaré bound.
  have _ := @mul_sq_le_sub_of_poincare
  -- Add the boundary error to the Schur bound to obtain C_H = C_K + 2.
  have _ := @sub_le_mul_sq_of_abs_le
  -- For the linear term of η_E, take C = 1 and δ = 3 δ₂ M to get exp(-3 δ₂ M R_n) ≤ ε_n.
  have _ := @AdmissibleConstants.exists_box_background_conditions
  -- The number of the free bonds is at most 5ℓ⁴, ℓ = 1600 M.
  have _ := @Label.IsSmallOld.card_boxFreeBonds_le
  -- 𝖰(δ) ≥ 3 (16ℓ⁵)⁻¹ ‖δ‖₂² at the base U^r_0, for δ = 0 on G_r with its joining bond; the step by
  -- lem:axial-poincare for the variations on the free bonds.
  have _ := @MinimiserConstants.eventually_exists_box_hessian
  have _ := @Label.IsSmallOld.sum_norm_sq_boxFreeBonds_le.{0}
  -- “The integral” in `prop:box-denominator` compares J with G and bounds the tail and log G.
  have _ := @ProbabilityTheory.integrable_cutoff_mul_exp_neg_half_add.{0}
  -- 𝒥 > 0 and |log 𝒥| ≤ ½ d D (log 2π + max{|log κ''|, |log C_H|}) + 1 from the splitting, the
  -- two bounds of H₂, η_E ≤ 1/4 and the mass 1/2 of the tail.
  have _ := @IsExponentSplitting.integral_pos_and_abs_log_le.{0}
  -- The Haar term of η_E: |Σ_b log (σ(g B̂(b))/σ₀)| ≤ C D (M₀ ε_n)² on the support of the cut-off.
  have _ := @exists_abs_sum_log_haarDensity_div_le.{0}
  -- The choice of γ₀ which makes η_E, the sum of the linear, cubic and Haar errors, small.
  have _ := @AdmissibleConstants.exists_box_integral_error_le
  -- The choice of Mmin, ρmin and γ₀ which makes the mass of the tail,
  -- 2 d D exp(-κ'' ρ₀²/(2 N d)), at most 1/2 (or any other tolerance).
  have _ := @exists_box_gaussian_tail_le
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
  filter_upwards [MinimiserConstants.eventually_isMinimalOrbit] with K hK
  filter_upwards [K.eventually_le_blockSize (K.R₂ * K.M₁)] with eMc hMc c₉ B₈ hc
  obtain ⟨c₁₀, C₁₄, hb⟩ := box_general hr hG K hK eMc hMc hc
  obtain ⟨Cd, Mmin, ρmin, hJ⟩ := box_chart_integral hr hG K hK eMc hMc hc
  exact ⟨Cd, Mmin, ρmin, MinimiserConstants.isBoxDenominatorConstants_of_boxChartIntegral hb hJ⟩

end WilsonLoop

end CoreLean
