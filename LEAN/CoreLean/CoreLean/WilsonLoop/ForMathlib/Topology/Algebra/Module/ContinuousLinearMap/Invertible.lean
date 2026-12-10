import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Invertible continuous linear endomorphisms are the units

A continuous linear map `f : M →L[R] M` is invertible in the sense of
`ContinuousLinearMap.IsInvertible` (the forward map of a continuous linear equivalence) if and only
if it is a unit of the monoid `M →L[R] M`, whose product is the composition.  This lets the
invertibility of an endomorphism be obtained from the theory of units, e.g. from the units of a
complete normed ring (`Units.oneSub`, the series of Neumann).

## Main statements

* `ContinuousLinearMap.isInvertible_iff_isUnit`, with `ContinuousLinearMap.IsInvertible.isUnit` and
  `IsUnit.isInvertible`.
* `ContinuousLinearEquiv.val_toUnit`, `ContinuousLinearEquiv.val_inv_toUnit`: the unit
  `ContinuousLinearEquiv.toUnit e` and its inverse are `e` and `e.symm`.
* `ContinuousLinearMap.IsInvertible.prodMap`: the product of two invertible maps is invertible.
-/

namespace ContinuousLinearEquiv

variable {R M : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]

@[simp]
theorem val_toUnit (e : M ≃L[R] M) : (e.toUnit : M →L[R] M) = e :=
  rfl

@[simp]
theorem val_inv_toUnit (e : M ≃L[R] M) : (↑e.toUnit⁻¹ : M →L[R] M) = e.symm :=
  rfl

end ContinuousLinearEquiv

namespace ContinuousLinearMap

variable {R M : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]

/-- A continuous linear endomorphism is invertible if and only if it is a unit of the monoid of
continuous linear endomorphisms. -/
theorem isInvertible_iff_isUnit {f : M →L[R] M} : f.IsInvertible ↔ IsUnit f := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A.toUnit, rfl⟩
  · rintro ⟨u, rfl⟩
    exact .of_inverse u.mul_inv u.inv_mul

alias ⟨IsInvertible.isUnit, _root_.IsUnit.isInvertible⟩ := isInvertible_iff_isUnit

/-- **The product of two invertible maps is invertible**: `f × g` is the forward map of
`ContinuousLinearEquiv.prodCongr`. -/
theorem IsInvertible.prodMap {M₂ N₁ N₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂]
    [Module R M₂] [TopologicalSpace N₁] [AddCommMonoid N₁] [Module R N₁] [TopologicalSpace N₂]
    [AddCommMonoid N₂] [Module R N₂] {f : M →L[R] N₁} {g : M₂ →L[R] N₂} (hf : f.IsInvertible)
    (hg : g.IsInvertible) : (f.prodMap g).IsInvertible := by
  obtain ⟨e, rfl⟩ := hf
  obtain ⟨e', rfl⟩ := hg
  exact ⟨e.prodCongr e', rfl⟩

end ContinuousLinearMap
