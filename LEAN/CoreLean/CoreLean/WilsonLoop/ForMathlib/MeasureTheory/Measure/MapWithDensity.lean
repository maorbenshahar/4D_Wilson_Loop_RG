module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integration along a map with a density on the target

## Main result

`MeasureTheory.Measure.integrable_comp_iff_and_integral_comp_of_map_eq_withDensity`
transfers integrability and Bochner integrals from a source measure to a reference
measure on the target, given the density of the image measure.

## Implementation notes

The Bochner formulas for `withDensity` multiply the observable by
`(ENNReal.ofReal (w x)).toReal`. Almost everywhere nonnegativity of `w` lets us replace
this scalar by `w x` in both formulas, even when the density vanishes.

## Application

For matched terms in the physical variables of Supplement `def:matched-terms` and
`lem:matched-terms`, [WL] `sec:shells` and `thm:lf-comparison` use the product of a test
and the remaining density against a common measure. Given the pushforward identity,
the constant one and the conditional word give the mass and the numerator of
[WL] `eq:term-expectation` without dividing by the mass.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

/-- If the image of `ν` under `φ` has density `w` with respect to `μ`, then `g ∘ φ` is
integrable for `ν` exactly when `w • g` is integrable for `μ`, and their integrals agree
even in the nonintegrable case. Almost everywhere strong measurability of `g` is only
required for the image measure. In the application to [WL] `sec:shells`, the pushforward
identity is assumed here (expected from [WL] `thm:lf-comparison`). -/
theorem integrable_comp_iff_and_integral_comp_of_map_eq_withDensity
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure α} {μ : Measure β} {φ : α → β} {w : β → ℝ}
    (hφ : AEMeasurable φ ν) (hw : 0 ≤ᵐ[μ] w) (hm : AEMeasurable w μ)
    (he : ν.map φ = μ.withDensity (fun x ↦ ENNReal.ofReal (w x)))
    (g : β → E) (hg : AEStronglyMeasurable g (ν.map φ)) :
    (Integrable (g ∘ φ) ν ↔ Integrable (fun x ↦ w x • g x) μ) ∧
      (∫ y, g (φ y) ∂ν) = ∫ x, w x • g x ∂μ := by
  have hfin : ∀ᵐ x ∂μ, ENNReal.ofReal (w x) < ∞ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hsmul : (fun x ↦ (ENNReal.ofReal (w x)).toReal • g x) =ᵐ[μ]
      fun x ↦ w x • g x := by
    filter_upwards [hw] with x hx
    rw [ENNReal.toReal_ofReal hx]
  rw [← integrable_map_measure hg hφ, ← integral_map hφ hg, he,
    integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal hfin,
    integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal hfin]
  exact ⟨integrable_congr hsmul, integral_congr_ae hsmul⟩

end MeasureTheory.Measure
