import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Change of variables along a measure-preserving map, and averages of products

Mathlib's `MeasureTheory.MeasurePreserving.integral_comp` asks the map to be a measurable
embedding, and `MeasureTheory.MeasurePreserving.integral_comp'` asks it to be a measurable
equivalence.  Neither is needed when the integrand is almost everywhere strongly measurable for
the target measure.

In [WL] it is used in the proof of reflection positivity
(`lem:lattice-reflection-positivity`).

The average of `g ψ`, for a weight `g ≥ 0` of average one and `ψ` with values in `[0, 1]`, lies in
`[0, 1]`; no measurability of `ψ` is needed.  In the Core it bounds the averages `θ̄_j` of the
operation `𝐑` (`lem:r-decomposition`).

## Main results

* `MeasureTheory.MeasurePreserving.integral_comp_of_aestronglyMeasurable`
* `MeasureTheory.integral_mul_mem_Icc`

## Implementation notes

Mathlib candidates, for `Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`.
-/

namespace MeasureTheory

/-- **Change of variables** along a measure-preserving map, for an integrand which is almost
everywhere strongly measurable for the target measure.  No injectivity of the map is needed. -/
theorem MeasurePreserving.integral_comp_of_aestronglyMeasurable {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {ν : Measure Y} {φ : X → Y} (hφ : MeasurePreserving φ μ ν) {g : Y → E}
    (hg : AEStronglyMeasurable g ν) : ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hφ.map_eq] at hg ⊢
  exact (integral_map hφ.aemeasurable hg).symm

/-- **The average of `g ψ` lies in `[0, 1]`** for a weight `g ≥ 0` of average one and `ψ` with
values in `[0, 1]`, almost everywhere: `0 ≤ g ψ ≤ g`.  No measurability of `ψ` is needed, a
function which is not integrable having the integral `0`. -/
theorem integral_mul_mem_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α} {g ψ : α → ℝ}
    (hg : 0 ≤ᵐ[μ] g) (hψ : ∀ᵐ a ∂μ, ψ a ∈ Set.Icc (0 : ℝ) 1) (h : ∫ a, g a ∂μ = 1) :
    ∫ a, g a * ψ a ∂μ ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ᵐ[μ] fun a ↦ g a * ψ a := by
    filter_upwards [hg, hψ] with a h1 h2 using mul_nonneg h1 h2.1
  have hint : Integrable g μ := Integrable.of_integral_ne_zero (by rw [h]; exact one_ne_zero)
  refine ⟨integral_nonneg_of_ae h0, ?_⟩
  calc ∫ a, g a * ψ a ∂μ ≤ ∫ a, g a ∂μ :=
        integral_mono_of_nonneg h0 hint
          (by filter_upwards [hg, hψ] with a h1 h2 using mul_le_of_le_one_right h1 h2.2)
    _ = 1 := h

end MeasureTheory
