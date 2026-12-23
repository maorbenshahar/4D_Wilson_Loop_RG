import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Invertible continuous linear maps: restriction of scalars and finite dimension

The restriction of scalars of an invertible continuous linear map is invertible, with the
restriction of the inverse as inverse, and an invertible endomorphism of a finite-dimensional space
is invertible as a continuous linear map.  So a unit of the algebra of the complex endomorphisms
gives an invertible continuous real linear map, to which the calculus over `ℝ` applies.

## Main statements

* `ContinuousLinearMap.IsInvertible.restrictScalars`,
  `ContinuousLinearMap.IsInvertible.inverse_restrictScalars`: the restriction of scalars.
* `IsUnit.isInvertible_toContinuousLinearMap`, `IsUnit.inverse_toContinuousLinearMap`: the
  endomorphisms of a finite-dimensional space.
-/

namespace ContinuousLinearMap

variable {S M N : Type*} (R : Type*) [Semiring R] [Semiring S] [AddCommMonoid M] [AddCommMonoid N]
  [TopologicalSpace M] [TopologicalSpace N] [Module R M] [Module R N] [Module S M] [Module S N]
  [LinearMap.CompatibleSMul M N R S] [LinearMap.CompatibleSMul N M R S] {f : M →L[S] N}

/-- The restriction of scalars of an invertible continuous linear map is invertible. -/
theorem IsInvertible.restrictScalars (hf : f.IsInvertible) :
    (f.restrictScalars R).IsInvertible := by
  obtain ⟨e, rfl⟩ := hf
  exact .of_inverse (g := (e.symm : N →L[S] M).restrictScalars R) (by ext; simp) (by ext; simp)

/-- The inverse of the restriction of scalars of an invertible continuous linear map is the
restriction of its inverse. -/
theorem IsInvertible.inverse_restrictScalars (hf : f.IsInvertible) :
    (f.restrictScalars R).inverse = f.inverse.restrictScalars R := by
  obtain ⟨e, rfl⟩ := hf
  rw [inverse_equiv]
  exact inverse_eq (by ext; simp) (by ext; simp)

end ContinuousLinearMap

section FiniteDimensional

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup V]
  [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] {f : Module.End 𝕜 V}

/-- An invertible endomorphism of a finite-dimensional space is invertible as a continuous linear
map (`ContinuousLinearMap.isInvertible_iff_isUnit`). -/
theorem IsUnit.isInvertible_toContinuousLinearMap (hf : IsUnit f) :
    (LinearMap.toContinuousLinearMap f).IsInvertible :=
  (hf.map (Module.End.toContinuousLinearMap V)).isInvertible

/-- The inverse of an invertible endomorphism of a finite-dimensional space as a continuous linear
map is that of the endomorphism. -/
theorem IsUnit.inverse_toContinuousLinearMap (hf : IsUnit f) :
    (LinearMap.toContinuousLinearMap f).inverse =
      LinearMap.toContinuousLinearMap (Ring.inverse f) :=
  ContinuousLinearMap.inverse_eq
    (ContinuousLinearMap.ext (LinearMap.congr_fun (Ring.mul_inverse_cancel f hf)))
    (ContinuousLinearMap.ext (LinearMap.congr_fun (Ring.inverse_mul_cancel f hf)))

end FiniteDimensional
