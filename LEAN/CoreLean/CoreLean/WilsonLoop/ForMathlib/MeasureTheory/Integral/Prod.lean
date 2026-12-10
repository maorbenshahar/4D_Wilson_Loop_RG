import Mathlib.MeasureTheory.Integral.Prod

/-!
# The set integral of a function of two variables over the second

If `F` is a.e.-strongly measurable on `s ×ˢ t` for the product of two s-finite measures, then the
integral `x ↦ ∫ y in t, F (x, y) ∂ν` is a.e.-strongly measurable for `μ` restricted to `s`.  This
is Mathlib's `AEStronglyMeasurable.integral_prod_right'` for the restricted measures, through
`Measure.prod_restrict`; it lets a function which is measurable only on the domain `s ×ˢ t` of its
meaningful values be integrated over `t`.

## Main statements

* `MeasureTheory.AEStronglyMeasurable.setIntegral_prod_right'`.
-/

open MeasureTheory

namespace MeasureTheory.AEStronglyMeasurable

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The set integral over the second variable of a function a.e.-strongly measurable on
`s ×ˢ t` is a.e.-strongly measurable on `s`**, for s-finite measures. -/
theorem setIntegral_prod_right' [SFinite μ] [SFinite ν] {s : Set α} {t : Set β} ⦃f : α × β → E⦄
    (hf : AEStronglyMeasurable f ((μ.prod ν).restrict (s ×ˢ t))) :
    AEStronglyMeasurable (fun x ↦ ∫ y in t, f (x, y) ∂ν) (μ.restrict s) := by
  rw [← Measure.prod_restrict] at hf
  exact hf.integral_prod_right'

end MeasureTheory.AEStronglyMeasurable
