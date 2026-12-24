module

public import CoreLean.WilsonLoop.Core.BoxChartData
public import CoreLean.WilsonLoop.Core.BoxDenominatorRegime
public import CoreLean.WilsonLoop.Core.BoxExpansion
public import CoreLean.WilsonLoop.Core.BoxExpansionNumbers
public import CoreLean.WilsonLoop.Core.BoxExponentBounds
public import CoreLean.WilsonLoop.Core.BoxFreeBonds
public import CoreLean.WilsonLoop.Core.BoxHessianBounds
public import CoreLean.WilsonLoop.Core.BoxWeightSplitting

/-!
# The expansion of the exponent of the box exists

Core `prop:box-denominator`, "The exponent": about the background `V^r_Λ` the increment of the
action with the weight `ζ_X` is `Φ - Φ_{1-ζ}`, with a small linear term, a form `H₂` of the second
order between `(8ℓ⁵)⁻¹` and `C_H`, and a cubic remainder.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.eventually_exists_box_expansion`: the expansion exists in
  the regime of the proposition, with numbers chosen before `M` (sorried).

## References

* Core, `prop:box-denominator` ("The exponent"), `lem:data-action`, `prop:free-data`,
  `lem:free-hessian`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The expansion of the exponent of the box** (Core `prop:box-denominator`, "The exponent"), in
the regime of the proposition.  Let `K` be numbers of `thm:minimiser` beyond some thresholds, `M_c`
large in terms of `K`, and `c₉`, `B₈` numbers of `prop:free-data`.  There are numbers `E`, chosen
before `M`, `M₀` and the couplings, such that the increment of the action with the weight `ζ_X`
about `V^r_Λ` has an expansion (`Label.IsBoxExpansion`) on the polydisc of radius `E.r`, with the
size `α = E.A M⁶ ε_n` of the base, the factor `κ = e^{-3δ₂ M R_n}` of the gradient of `Φ_{1-ζ}`, and
`(8ℓ⁵)⁻¹ ‖δ‖₂² ≤ H₂(δ, δ) ≤ C_H ‖δ‖₂²`, `ℓ = 1600 M`.  There is no lower bound of `M` or `M₀ A₀`.

`sorry`: the function `Φ_{1-ζ}` is given by `exists_isBoxBoundaryAction`, and the splitting by
`Label.IsBoxBoundaryAction.isExponentSplitting`.  It remains to restrict the function `Φ` of
`prop:free-data` to the free bonds, with the gradient of `lem:data-action`(ii) and the second
derivative `𝖰` of `lem:free-hessian`, to subtract `D²Φ_{1-ζ}(0)` from the lower bound of `𝖰`, and
to bound `𝖰` from above by the test of Schur, `C_H = C_K + 2`. -/
theorem MinimiserConstants.eventually_exists_box_expansion {r : ℝ} [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → ∃ E : BoxExpansionNumbers,
        K.HoldsInDenominatorRegime hr hG eMc 0 0 fun S 𝔫 n ℓ P X V R ↦
          ∃ Φ Ψ : (↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG) → ℂ,
            ℓ.IsBoxExpansion P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V E.r
              (E.A * (S.M : ℝ) ^ 6 * S.ε n) E.C_G E.C₀
              (Real.exp (-(3 * E.δ₂ * (S.M * S.R n)))) (8 * (1600 * (S.M : ℝ)) ^ 5)⁻¹ E.C_H
              Φ Ψ := by
  -- V^r_Λ exists, and its plaquettes are at most 5 B₈ M⁶ ε_n.
  have _ := @Label.DenominatorHyp.boxBackgroundProperty_of_isBoxSmall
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
  -- |D²Φ_{1-ζ}(0)[δ, δ]| ≤ C (α + r) e^{-3δ₂MR_n} D r⁻¹ ‖δ‖₂² by Cauchy's estimate.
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
  -- The factor exp(-3 δ₂ M R_n) is at most ε_n for small couplings.
  have _ := @AdmissibleConstants.exists_box_background_conditions
  -- 𝖰(δ) ≥ 3 (16ℓ⁵)⁻¹ ‖δ‖₂² at the base U^r_0, for δ = 0 on G_r with its joining bond; the step by
  -- lem:axial-poincare for the variations on the free bonds.
  have _ := @MinimiserConstants.eventually_exists_box_hessian
  have _ := @Label.IsSmallOld.sum_norm_sq_boxFreeBonds_le.{0}
  -- Variants of the estimates which the proof does not need.
  have _ := @IsExponentSplitting.norm_sub_le_two_mul.{0, 0}
  have _ := @norm_le_of_prod_softChiReal_smul_ne_zero.{0, 0}
  have _ := @ProbabilityTheory.integrable_cutoff_mul_exp_neg_half_add.{0}
  sorry

end CoreLean.WilsonLoop
