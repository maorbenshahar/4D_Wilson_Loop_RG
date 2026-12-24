module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Covariant

/-!
# Multiples and germs of covariant families

The multiples `x ↦ r A(x)` of a family `A` covariant near `x₀` (`Representation.IsCovariantNear`)
are covariant near `x₀` (`Representation.IsCovariantNear.const_smul`), as are its sums and
negatives (`Representation.IsCovariantNear.add`, `Representation.IsCovariantNear.neg`).  The
covariance near `0` depends on the germ of the family at `0` only
(`Representation.IsCovariantNear.congr`).

## Implementation notes

This belongs in `Covariant.lean`, next to `Representation.IsCovariantNear.add`.  It is in a file of
its own because that file is upstream of most of the folder, so that an edit to it rebuilds every
slot; it is to be moved there with the next batched move.
-/

@[expose] public section

open scoped Topology

namespace Representation

variable {𝕜 G E V W : Type*} [NontriviallyNormedField 𝕜] [Group G] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
  [NormedSpace 𝕜 W] {τ : Representation 𝕜 G E} {ρ : Representation 𝕜 G V}
  {σ : Representation 𝕜 G W} {A : E → V →L[𝕜] W} {x₀ : E}

/-- **The multiples of covariant families are covariant.** -/
theorem IsCovariantNear.const_smul (hA : τ.IsCovariantNear ρ σ A x₀) (r : 𝕜) :
    τ.IsCovariantNear ρ σ (fun x ↦ r • A x) x₀ := fun g ↦ by
  filter_upwards [hA g] with x hx
  rw [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_smul, hx, map_smul]

/-- **The covariance near `0` is a property of the germ at `0`**: the representation `τ` fixes `0`
and is continuous. -/
theorem IsCovariantNear.congr [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
    (hA : τ.IsCovariantNear ρ σ A 0) {B : E → V →L[𝕜] W} (h : B =ᶠ[𝓝 0] A) :
    τ.IsCovariantNear ρ σ B 0 := fun g ↦ by
  have ht : Filter.Tendsto (τ g) (𝓝 0) (𝓝 0) :=
    (τ g).continuous_of_finiteDimensional.tendsto' _ _ (map_zero _)
  filter_upwards [hA g, h, ht.eventually h] with x hx h₁ h₂
  rw [h₁, h₂, hx]

end Representation
