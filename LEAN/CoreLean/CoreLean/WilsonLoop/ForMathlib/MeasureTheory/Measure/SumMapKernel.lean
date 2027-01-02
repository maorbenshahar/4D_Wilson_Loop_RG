module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.WithDensityMap
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Sums of image measures under a common weighted transition

## Main statements

* `MeasureTheory.Measure.sum_map_kernel` expresses a finite sum of output laws in terms
  of the sum of input laws.
* `MeasureTheory.Measure.sum_map_kernel_eq` compares families on different spaces.

## Implementation notes

The transition adjoins an independent variable with an s-finite measure, weights the
product and takes its image. Both the weight and the output depend on the original
point only through a measurable observation. This is the measure calculation for a
fixed key in Core `thm:step-density` and `eq:r-exponentiation`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {ι ι' : Type*} {X : ι → Type*} {X' : ι' → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (X' i)]
  {S B T : Type*} [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace T]

/-- Sum the laws of the observations before adjoining the independent variable,
weighting and mapping to the new state (Core `thm:step-density`). -/
theorem sum_map_kernel (s : Finset ι) (μ : ∀ i, Measure (X i))
    {σ : ∀ i, X i → S} (hσ : ∀ i, Measurable (σ i)) (ν : Measure B) [SFinite ν]
    {w : S × B → ℝ≥0∞} (hw : Measurable w) {q : S × B → T} (hq : Measurable q) :
    ∑ i ∈ s, (((μ i).prod ν).withDensity fun p ↦ w (σ i p.1, p.2)).map
        (fun p ↦ q (σ i p.1, p.2)) =
      (((∑ i ∈ s, (μ i).map (σ i)).prod ν).withDensity w).map q := by
  rw [← sum_coe_finset, ← sum_coe_finset, prod_sum_left, withDensity_sum,
    map_sum hq.aemeasurable]
  refine congrArg Measure.sum (funext fun i ↦ ?_)
  have h : Measurable (Prod.map (σ i) (id : B → B)) := (hσ i).prodMap measurable_id
  have he := map_prod_map (μ i) ν (hσ i) measurable_id
  rw [map_id] at he
  rw [he, ← map_withDensity_comp _ h hw, map_map hq h]
  rfl

/-- A common weighted transition preserves equality of sums of image measures
(Core `eq:r-exponentiation`), even for different index sets and source spaces. -/
theorem sum_map_kernel_eq (s : Finset ι) (s' : Finset ι')
    (μ : ∀ i, Measure (X i)) (μ' : ∀ i, Measure (X' i))
    {σ : ∀ i, X i → S} {σ' : ∀ i, X' i → S}
    (hσ : ∀ i, Measurable (σ i)) (hσ' : ∀ i, Measurable (σ' i))
    (h : ∑ i ∈ s, (μ i).map (σ i) = ∑ i ∈ s', (μ' i).map (σ' i))
    (ν : Measure B) [SFinite ν] {w : S × B → ℝ≥0∞} (hw : Measurable w)
    {q : S × B → T} (hq : Measurable q) :
    ∑ i ∈ s, (((μ i).prod ν).withDensity fun p ↦ w (σ i p.1, p.2)).map
        (fun p ↦ q (σ i p.1, p.2)) =
      ∑ i ∈ s', (((μ' i).prod ν).withDensity fun p ↦ w (σ' i p.1, p.2)).map
        (fun p ↦ q (σ' i p.1, p.2)) := by
  rw [sum_map_kernel s μ hσ ν hw hq, sum_map_kernel s' μ' hσ' ν hw hq, h]

end MeasureTheory.Measure
