module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Change of variables on an image from an identity of measures

Let `φ` be a measurable embedding on a measurable set `s`, and `d` a real function, nonnegative on
`s`.  If the image under `φ` of the measure `d μ` on `s` is `ν` restricted to `φ '' s`, then for
every function `g` with values in a real normed space

`∫ y in φ '' s, g y ∂ν = ∫ x in s, d x • g (φ x) ∂μ`,

and `g` is integrable on `φ '' s` if and only if `x ↦ d x • g (φ x)` is integrable on `s`.  No
measurability or integrability of `g` is assumed.  Mathlib has the case of the Jacobian of a
differentiable map of a vector space with a Haar measure
(`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`,
`MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul`); here the density may come
from anywhere, for instance from charts of a Lie group.

## Main statements

* `MeasureTheory.Measure.map_restrict_eq_map_domRestrict_comap`: the image of `μ.restrict s` under
  `φ` is the image under `s.domRestrict φ` of the measure `μ` induces on the subtype `s`.
* `MeasureTheory.integrableOn_image_iff_integrableOn_smul_of_map_withDensity`: integrability.
* `MeasureTheory.integral_image_eq_integral_smul_of_map_withDensity`: the change of variables.

Mathlib candidates, for `Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean`, next to
`integral_withDensity_eq_integral_toReal_smul₀`; the first one for
`Mathlib/MeasureTheory/Measure/AEMeasurable.lean`.
-/

@[expose] public section

open Set

open scoped ENNReal

namespace MeasureTheory

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {s : Set α} {φ : α → β}

/-- **The image of a restricted measure, through the subtype**: if `φ` is measurable on the
measurable set `s`, the image of `μ.restrict s` under `φ` is the image under `s.domRestrict φ` of
the measure which `μ` induces on `s`. -/
theorem Measure.map_restrict_eq_map_domRestrict_comap (hs : MeasurableSet s)
    (hφ : Measurable (s.domRestrict φ)) (μ : Measure α) :
    (μ.restrict s).map φ = (μ.comap ((↑) : s → α)).map (s.domRestrict φ) := by
  have hφm : AEMeasurable φ (μ.restrict s) := aemeasurable_restrict_of_measurable_subtype hs hφ
  rw [← map_comap_subtype_coe hs] at hφm ⊢
  exact AEMeasurable.map_map_of_aemeasurable hφm measurable_subtype_coe.aemeasurable

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {d : α → ℝ}

/-- **Integrability on an image, from an identity of measures**: if `φ` is a measurable embedding
on the measurable set `s` and the image under `φ` of the measure `d μ` on `s` is `ν` restricted to
`φ '' s`, then `g` is integrable on `φ '' s` if and only if `x ↦ d x • g (φ x)` is integrable on
`s`. -/
theorem integrableOn_image_iff_integrableOn_smul_of_map_withDensity (hs : MeasurableSet s)
    (hφ : MeasurableEmbedding (s.domRestrict φ))
    (hd : AEMeasurable (fun x ↦ ENNReal.ofReal (d x)) (μ.restrict s)) (hd0 : ∀ x ∈ s, 0 ≤ d x)
    (h : ((μ.restrict s).withDensity fun x ↦ ENNReal.ofReal (d x)).map φ = ν.restrict (φ '' s))
    (g : β → E) :
    IntegrableOn g (φ '' s) ν ↔ IntegrableOn (fun x ↦ d x • g (φ x)) s μ := by
  rw [IntegrableOn, ← h, ← restrict_withDensity hs,
    Measure.map_restrict_eq_map_domRestrict_comap hs hφ.measurable, hφ.integrable_map_iff,
    show g ∘ s.domRestrict φ = (g ∘ φ) ∘ ((↑) : s → α) from rfl,
    ← (MeasurableEmbedding.subtype_coe hs).integrable_map_iff, map_comap_subtype_coe hs,
    restrict_withDensity hs,
    integrable_withDensity_iff_integrable_smul₀' hd (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrableOn_congr_fun
    (fun x hx ↦ by simp only [ENNReal.toReal_ofReal (hd0 x hx), Function.comp_apply]) hs

/-- **Change of variables on an image, from an identity of measures**: if `φ` is a measurable
embedding on the measurable set `s` and the image under `φ` of the measure `d μ` on `s` is `ν`
restricted to `φ '' s`, then `∫ y in φ '' s, g y ∂ν = ∫ x in s, d x • g (φ x) ∂μ` for every
function `g`. -/
theorem integral_image_eq_integral_smul_of_map_withDensity (hs : MeasurableSet s)
    (hφ : MeasurableEmbedding (s.domRestrict φ))
    (hd : AEMeasurable (fun x ↦ ENNReal.ofReal (d x)) (μ.restrict s)) (hd0 : ∀ x ∈ s, 0 ≤ d x)
    (h : ((μ.restrict s).withDensity fun x ↦ ENNReal.ofReal (d x)).map φ = ν.restrict (φ '' s))
    (g : β → E) :
    ∫ y in φ '' s, g y ∂ν = ∫ x in s, d x • g (φ x) ∂μ := by
  rw [← h, ← restrict_withDensity hs,
    Measure.map_restrict_eq_map_domRestrict_comap hs hφ.measurable, hφ.integral_map,
    show (fun x ↦ g (s.domRestrict φ x)) = fun x : s ↦ (g ∘ φ) x from rfl,
    ← (MeasurableEmbedding.subtype_coe hs).integral_map, map_comap_subtype_coe hs,
    restrict_withDensity hs,
    integral_withDensity_eq_integral_toReal_smul₀ hd (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun hs
    fun x hx ↦ by simp only [ENNReal.toReal_ofReal (hd0 x hx), Function.comp_apply]

end MeasureTheory
