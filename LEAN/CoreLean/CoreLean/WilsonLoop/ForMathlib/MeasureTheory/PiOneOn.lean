import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Finite products of a measure with Dirac masses at `1` on some coordinates

For a finite index type `ι`, a set `T` of indices and a measure `μ` on a space `M` with a point
`1`, `Measure.piOneOn T μ` is the product measure on `ι → M` with the factor `μ` on the
coordinates off `T` and the Dirac mass at `1` on the coordinates of `T`: the law of a random point
whose coordinates off `T` are independent with law `μ`, and which equals `1` on `T`.

In lattice gauge theory it is the Haar measure of the gauge fields on a set of bonds which equal
the identity on a tree (Core `def:box-weight`(ii), the measure of the field on the bonds with an end
in the box, carried by the fields equal to `id` on the gauge tree `G_r`), and the Haar measure of
the gauge transformations of a set `A` of points, which equal `1` off `A` (Core
`def:box-weight`(iii)).

## Main definitions

* `MeasureTheory.Measure.piOneOn T μ`: the product of `μ` off `T` and of the Dirac masses at `1`
  on `T`.

## Main statements

* `MeasureTheory.Measure.ae_piOneOn`: almost every point equals `1` on `T`.
* The instance `IsProbabilityMeasure (piOneOn T μ)` for a probability measure `μ`.
-/

open Set

namespace MeasureTheory

namespace Measure

variable {ι M : Type*} [Fintype ι] [MeasurableSpace M] [One M]

open Classical in
/-- **The product of `μ` off `T` and of the Dirac masses at `1` on `T`**: the measure on `ι → M`
of a random point whose coordinates off `T` are independent with law `μ` and which equals `1` on
`T`. -/
noncomputable def piOneOn (T : Set ι) (μ : Measure M) : Measure (ι → M) :=
  Measure.pi (T.piecewise (fun _ ↦ dirac 1) fun _ ↦ μ)

variable (T : Set ι) (μ : Measure M)

open Classical in
theorem piOneOn_eq_pi : piOneOn T μ = Measure.pi (T.piecewise (fun _ ↦ dirac 1) fun _ ↦ μ) :=
  rfl

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (piOneOn T μ) := by
  classical
  have (i : ι) : IsProbabilityMeasure (T.piecewise (fun _ ↦ dirac (1 : M)) (fun _ ↦ μ) i) := by
    by_cases hi : i ∈ T <;> simp only [Set.piecewise, hi, ↓reduceIte] <;> infer_instance
  rw [piOneOn_eq_pi]
  infer_instance

/-- **Almost every point equals `1` on `T`.** -/
theorem ae_piOneOn [MeasurableSingletonClass M] [IsProbabilityMeasure μ] :
    ∀ᵐ v ∂piOneOn T μ, ∀ i ∈ T, v i = 1 := by
  classical
  have (i : ι) : IsProbabilityMeasure (T.piecewise (fun _ ↦ dirac (1 : M)) (fun _ ↦ μ) i) := by
    by_cases hi : i ∈ T <;> simp only [Set.piecewise, hi, ↓reduceIte] <;> infer_instance
  refine ae_all_iff.2 fun i ↦ ?_
  by_cases hi : i ∈ T
  · refine Filter.Eventually.mono ?_ fun v hv _ ↦ hv
    have h := (measurePreserving_eval (T.piecewise (fun _ ↦ dirac (1 : M)) fun _ ↦ μ) i)
    rw [piOneOn_eq_pi]
    refine h.quasiMeasurePreserving.ae (p := fun x ↦ x = 1) ?_
    simp only [Set.piecewise, hi, ↓reduceIte, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  · exact Filter.Eventually.of_forall fun _ h ↦ (hi h).elim

end Measure

end MeasureTheory
