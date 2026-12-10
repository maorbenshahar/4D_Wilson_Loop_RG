import CoreLean.WilsonLoop.Lattice.Resample

/-!
# The resampling of a gauge field and densities

The resampling `GField.resample B κ` of the field on a set `B` of bonds (Core, `def:box-weight`(iv),
`eq:r-prime`) is additive in the measure resampled, and it commutes with a density which does not
read the field on `B`.  These are the two properties which make the operations `𝐑_X` of the Core
(`def:r-operation`(iii), `eq:r-component`: `χ 𝐑̄'_X τ + (1 - χ) 𝐑'_X τ`) of different components
commute (`Core/RComponentComm.lean`).

## Main statements

* `CoreLean.WilsonLoop.GField.resample_zero`, `CoreLean.WilsonLoop.GField.resample_add`: the
  resampling is additive, for every family of measures.
* `CoreLean.WilsonLoop.GField.resample_withDensity`: `resample B κ (g τ) = g (resample B κ τ)` for
  a measurable density `g` which does not read the field on `B`, for every measure `τ`.

## References

* Core, `def:box-weight`(iv), `eq:r-prime`, `def:r-operation`, `eq:r-component`.
-/

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

namespace GField

variable {N m : ℕ} {G : GaugeGroup N} {B : Finset (Fin 4 × Site m)}

section Family

variable (B) (κ : GField G m → Measure (B → G.carrier))

/-- The resampling of the zero measure is zero. -/
@[simp]
theorem resample_zero : resample B κ 0 = 0 := by
  by_cases hκ : Measurable κ
  · exact (resample_of_measurable hκ).trans (Measure.bind_zero_left _)
  · exact resample_of_not_measurable hκ

/-- **The resampling is additive** in the measure resampled. -/
theorem resample_add (μ ν : Measure (GField G m)) :
    resample B κ (μ + ν) = resample B κ μ + resample B κ ν := by
  by_cases hκ : Measurable κ
  · simp only [resample_of_measurable hκ, Measure.comp_add]
  · simp only [resample_of_not_measurable hκ, add_zero]

end Family

/-- **The resampling on `B` commutes with a density which does not read the field on `B`** (Core,
`eq:r-component`): `κ(·; V) ⊗ (g τ) = g (κ(·; V) ⊗ τ)`, for every measure `τ`, a measurable
`g ≥ 0` with `g(glue v V) = g(V)` and an s-finite kernel `κ`.  The resampling does not move the
field off `B`, on which `g` reads it. -/
theorem resample_withDensity (κ : Kernel (GField G m) (B → G.carrier)) [IsSFiniteKernel κ]
    (τ : Measure (GField G m)) {g : GField G m → ℝ≥0∞} (hg : Measurable g)
    (hgB : ∀ v V, g (glue B v V) = g V) :
    resample B κ (τ.withDensity g) = (resample B κ τ).withDensity g := by
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_resample κ τ (hg.indicator hs),
    resample_eq_comp, Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_withDensity_eq_lintegral_mul _ hg (Kernel.measurable_coe _ hs)]
  refine lintegral_congr fun V ↦ ?_
  have hsV : MeasurableSet {v | glue B v V ∈ s} := measurable_glue_left V hs
  have e : (fun v ↦ s.indicator g (glue B v V)) =
      fun v ↦ g V * {v | glue B v V ∈ s}.indicator 1 v := funext fun v ↦ by
      by_cases hv : glue B v V ∈ s
      · simp [hv, hgB, Set.indicator_of_mem, show v ∈ {v | glue B v V ∈ s} from hv]
      · simp [hv, Set.indicator_of_notMem, show v ∉ {v | glue B v V ∈ s} from hv]
  rw [Pi.mul_apply, e, lintegral_const_mul _ (measurable_one.indicator hsV),
    lintegral_indicator_one hsV, resampleKernel_apply,
    Measure.map_apply (measurable_glue_left V) hs]
  rfl

end GField

end WilsonLoop

end CoreLean
