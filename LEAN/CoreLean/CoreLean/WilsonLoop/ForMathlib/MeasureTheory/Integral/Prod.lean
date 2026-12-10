import Mathlib.MeasureTheory.Integral.Prod

/-!
# Set integrals of a function of two variables

* If `F` is a.e.-strongly measurable on `s ×ˢ t` for the product of two s-finite measures, then
  the integral `x ↦ ∫ y in t, F (x, y) ∂ν` is a.e.-strongly measurable for `μ` restricted to `s`.
  This is Mathlib's `AEStronglyMeasurable.integral_prod_right'` for the restricted measures,
  through `Measure.prod_restrict`; it lets a function which is measurable only on the domain
  `s ×ˢ t` of its meaningful values be integrated over `t`.
* **Fubini on a measurable set of the product.**  The integral over a measurable set `s` of the
  product of two s-finite measures of a function integrable on `s` is the iterated integral over
  the sections `Prod.mk x ⁻¹' s` of `s`.  Mathlib's `setIntegral_prod` is the case of a rectangle
  `s ×ˢ t`.  So a finite sum may be taken out of an iterated integral over the sections of `s`
  once each summand is integrable on `s`.

## Main statements

* `MeasureTheory.AEStronglyMeasurable.setIntegral_prod_right'`.
* `MeasureTheory.setIntegral_prod_eq_integral_setIntegral`: Fubini on a measurable set `s`.
* `MeasureTheory.integral_setIntegral_finsetSum`: a finite sum out of the iterated integral over
  the sections of `s`.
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

namespace MeasureTheory

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [SFinite μ] [SFinite ν] {s : Set (α × β)}

/-- **Fubini on a measurable set of the product**: for s-finite measures, the integral over a
measurable set `s` of a function integrable on `s` is the iterated integral over the sections
`Prod.mk x ⁻¹' s` of `s`.  `setIntegral_prod` is the case of a rectangle. -/
theorem setIntegral_prod_eq_integral_setIntegral (hs : MeasurableSet s) {f : α × β → E}
    (hf : IntegrableOn f s (μ.prod ν)) :
    ∫ z in s, f z ∂μ.prod ν = ∫ x, ∫ y in Prod.mk x ⁻¹' s, f (x, y) ∂ν ∂μ := by
  rw [← integral_indicator hs, integral_prod _ ((integrable_indicator_iff hs).2 hf)]
  congr 1 with x
  rw [← integral_indicator (measurable_prodMk_left hs)]
  rfl

/-- **A finite sum out of the iterated integral over the sections of a measurable set** `s` of
the product of two s-finite measures, for summands integrable on `s`
(`setIntegral_prod_eq_integral_setIntegral`, `integral_finsetSum`). -/
theorem integral_setIntegral_finsetSum {ι : Type*} (S : Finset ι) (hs : MeasurableSet s)
    {f : ι → α × β → E} (hf : ∀ i ∈ S, IntegrableOn (f i) s (μ.prod ν)) :
    ∫ x, ∫ y in Prod.mk x ⁻¹' s, ∑ i ∈ S, f i (x, y) ∂ν ∂μ =
      ∑ i ∈ S, ∫ x, ∫ y in Prod.mk x ⁻¹' s, f i (x, y) ∂ν ∂μ := by
  rw [← setIntegral_prod_eq_integral_setIntegral hs (integrable_finsetSum S hf),
    integral_finsetSum S hf]
  exact Finset.sum_congr rfl fun i hi ↦ setIntegral_prod_eq_integral_setIntegral hs (hf i hi)

end MeasureTheory
