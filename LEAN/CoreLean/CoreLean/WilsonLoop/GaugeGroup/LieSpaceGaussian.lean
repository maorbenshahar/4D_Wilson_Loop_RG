import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianFormPiLp
import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# The Gaussian tail for the operator norm cut-off on free bonds

## Main statements

* `LieSpace.measureReal_compl_forall_norm_val_le_gaussianOfForm_le` bounds the probability
  that a bond exceeds the cut-off in Core `prop:box-denominator`.

## Implementation notes

The form and the event live on the ordinary function space used in the chart integral.
Transport the Gaussian to the Hilbert product by `map_gaussianOfForm`. The scalar product
on each factor gives the normalised Hilbert–Schmidt norm (`LieSpace.norm_eq_hs`), so
`LieSpace.norm_val_le` gives the factor `√N` in the operator norm comparison.

## References

* Core `prop:box-denominator`, “The integral”, and `def:group`(ii).
-/

open MeasureTheory ProbabilityTheory Module
open scoped Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup.LieSpace

/-- Outside the plateau of the cut-off the Gaussian mass is at most
`2 d D exp(-κ ρ² / (2 N d))`, with `D` bonds and `d = dim 𝔤` (Core `prop:box-denominator`).
The lower bound uses the sum of squared Hilbert–Schmidt norms. -/
theorem measureReal_compl_forall_norm_val_le_gaussianOfForm_le
    {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {ι : Type*} [Fintype ι]
    {Q : QuadraticForm ℝ (ι → LieSpace hG)} {κ ρ : ℝ} (hκ : 0 < κ)
    (hl : ∀ x, κ * (∑ i, ‖x i‖ ^ 2) ≤ Q x) (hρ : 0 ≤ ρ) :
    (gaussianOfForm Q).real {x | ∀ i, ‖val (x i)‖ ≤ ρ}ᶜ ≤
      2 * finrank ℝ (LieSpace hG) * Fintype.card ι *
        Real.exp (-κ * ρ ^ 2 / (2 * N * finrank ℝ (LieSpace hG))) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ LieSpace hG)
  have h : ∀ x, κ * ‖x‖ ^ 2 ≤ (Q.comp e.toLinearMap) x := by
    intro x
    rw [PiLp.norm_sq_eq_of_L2]
    exact hl x.ofLp
  have ht := measureReal_compl_forall_le_gaussianOfForm_le hκ h (Nat.cast_nonneg N)
    (u := fun X ↦ ‖val X‖) norm_val_le hρ
  have hm : (gaussianOfForm Q).map e.symm = gaussianOfForm (Q.comp e.toLinearMap) :=
    map_gaussianOfForm Q e.symm
  have he : MeasurableEmbedding e.symm := e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← hm, Measure.real, he.map_apply] at ht
  exact ht

end CoreLean.GaugeGroup.LieSpace
