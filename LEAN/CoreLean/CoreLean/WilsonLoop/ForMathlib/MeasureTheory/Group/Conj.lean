import Mathlib.MeasureTheory.Group.Integral

/-!
# Conjugation preserves a left and right invariant measure

A measure on a group which is invariant under the left and the right multiplications is invariant
under the conjugations `x ↦ g * x * g⁻¹`.  This is the case of the Haar measure of a compact group,
and of the product of such measures on a power of the group, which is the Haar measure of the
group of gauge transformations of a set of points.

## Main statements

* `MeasureTheory.measurePreserving_conj`: `x ↦ g * x * g⁻¹` preserves `μ`.
* `MeasureTheory.integral_conj_eq_self`: `∫ f (g * x * g⁻¹) dμ = ∫ f dμ`.

## Implementation notes

A Mathlib candidate, for `Mathlib/MeasureTheory/Group/Integral.lean` (next to
`MeasureTheory.integral_mul_left_eq_self`).  It is used for the normalisation of the group of the
gauge transformations of one stage by the group of a later stage (Balaban Core,
`lem:r-decomposition`, proof; `Label.integral_stageGaugeConj`).
-/

namespace MeasureTheory

variable {G E : Type*} [MeasurableSpace G] [Group G] [MeasurableMul G] [NormedAddCommGroup E]
  [NormedSpace ℝ E] (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

/-- **Conjugation preserves a left and right invariant measure.** -/
theorem measurePreserving_conj (g : G) : MeasurePreserving (fun x ↦ g * x * g⁻¹) μ μ := by
  simp_rw [mul_assoc]
  exact (measurePreserving_mul_left μ g).comp (measurePreserving_mul_right μ g⁻¹)

/-- **The integral against a left and right invariant measure is invariant under conjugation.** -/
theorem integral_conj_eq_self (f : G → E) (g : G) :
    ∫ x, f (g * x * g⁻¹) ∂μ = ∫ x, f x ∂μ := by
  simp_rw [mul_assoc]
  rw [integral_mul_right_eq_self (fun x ↦ f (g * x)) g⁻¹, integral_mul_left_eq_self]

end MeasureTheory
