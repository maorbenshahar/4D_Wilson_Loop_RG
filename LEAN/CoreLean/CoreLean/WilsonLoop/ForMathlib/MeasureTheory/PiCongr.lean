import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiCongr
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Reindexing and fibrewise measure-preserving equivalences preserve the product measure

For an equivalence `e : ι' ≃ ι` of finite types and linear equivalences
`w b : φ (e b) ≃ₗ[R] ψ b` which preserve the measures, the linear equivalence
`LinearEquiv.piCongr e w : B ↦ (b ↦ w b (B (e b)))` preserves the product measures: the
reindexing does (`MeasureTheory.measurePreserving_piCongrLeft`), and so do the maps in each
coordinate (`MeasureTheory.measurePreserving_pi`).  In particular, when the weights are linear
isometries of finite-dimensional inner product spaces, it preserves the Lebesgue measure.  The
changes of variables of lattice gauge theory under the symmetries of the lattice are of this form.

## Main statements

* `LinearEquiv.measurePreserving_piCongr`: `piCongr e w` maps `Measure.pi μ` to `Measure.pi ν`
  when each `w b` maps `μ (e b)` to `ν b`.
* `LinearEquiv.volume_preserving_piCongr`: the same for the volumes.
* `LinearIsometryEquiv.volume_preserving_piCongr`: with isometric weights `piCongr` preserves the
  volume.

## Implementation notes

A Mathlib candidate, for `Mathlib/MeasureTheory/Constructions/Pi.lean` (the first two) and
`Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean` (the isometric case).
-/

open MeasureTheory

namespace LinearEquiv

variable {R : Type*} [Semiring R] {ι ι' : Type*} [Fintype ι] [Fintype ι'] {φ : ι → Type*}
  {ψ : ι' → Type*} [∀ i, AddCommMonoid (φ i)] [∀ i, Module R (φ i)] [∀ b, AddCommMonoid (ψ b)]
  [∀ b, Module R (ψ b)]

/-- **Reindexing and fibrewise measure-preserving maps preserve the product measure**: if each
`w b` maps `μ (e b)` to `ν b`, then `piCongr e w : B ↦ (b ↦ w b (B (e b)))` maps `Measure.pi μ`
to `Measure.pi ν`. -/
theorem measurePreserving_piCongr [∀ i, MeasurableSpace (φ i)] [∀ b, MeasurableSpace (ψ b)]
    (e : ι' ≃ ι) (w : ∀ b, φ (e b) ≃ₗ[R] ψ b) (μ : ∀ i, Measure (φ i)) (ν : ∀ b, Measure (ψ b))
    [∀ i, SigmaFinite (μ i)] [∀ b, SigmaFinite (ν b)]
    (hw : ∀ b, MeasurePreserving (w b) (μ (e b)) (ν b)) :
    MeasurePreserving (piCongr e w) (Measure.pi μ) (Measure.pi ν) :=
  (measurePreserving_pi _ ν hw).comp (measurePreserving_piCongrLeft μ e).symm

/-- **Reindexing and fibrewise volume-preserving maps preserve the volume** of the finite
product. -/
theorem volume_preserving_piCongr [∀ i, MeasureSpace (φ i)] [∀ b, MeasureSpace (ψ b)]
    [∀ i, SigmaFinite (volume : Measure (φ i))] [∀ b, SigmaFinite (volume : Measure (ψ b))]
    (e : ι' ≃ ι) (w : ∀ b, φ (e b) ≃ₗ[R] ψ b) (hw : ∀ b, MeasurePreserving (w b)) :
    MeasurePreserving (piCongr e w) :=
  measurePreserving_piCongr e w _ _ hw

end LinearEquiv

namespace LinearIsometryEquiv

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {φ : ι → Type*} {ψ : ι' → Type*}
  [∀ i, NormedAddCommGroup (φ i)] [∀ i, InnerProductSpace ℝ (φ i)]
  [∀ i, FiniteDimensional ℝ (φ i)] [∀ i, MeasurableSpace (φ i)] [∀ i, BorelSpace (φ i)]
  [∀ b, NormedAddCommGroup (ψ b)] [∀ b, InnerProductSpace ℝ (ψ b)]
  [∀ b, FiniteDimensional ℝ (ψ b)] [∀ b, MeasurableSpace (ψ b)] [∀ b, BorelSpace (ψ b)]

/-- **Reindexing and fibrewise linear isometries preserve the volume**: for an equivalence
`e : ι' ≃ ι` of finite types and linear isometries `w b` of finite-dimensional inner product
spaces, `B ↦ (b ↦ w b (B (e b)))` preserves the Lebesgue measure
(`LinearIsometryEquiv.measurePreserving`). -/
theorem volume_preserving_piCongr (e : ι' ≃ ι) (w : ∀ b, φ (e b) ≃ₗᵢ[ℝ] ψ b) :
    MeasurePreserving (LinearEquiv.piCongr e fun b ↦ (w b).toLinearEquiv) :=
  LinearEquiv.volume_preserving_piCongr e _ fun b ↦ (w b).measurePreserving

end LinearIsometryEquiv
