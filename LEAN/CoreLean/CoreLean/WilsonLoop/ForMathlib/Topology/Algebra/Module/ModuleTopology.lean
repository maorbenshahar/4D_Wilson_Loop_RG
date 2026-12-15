import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Composition of linear maps in the module topology

For modules `M`, `N`, `P` over a topological ring `R`, with the spaces of linear maps carrying
their module topologies, the composition `(g, f) ↦ g ∘ₗ f` is jointly continuous when the space
`N →ₗ[R] P` of the left factors is a finite module: it is the bilinear map `LinearMap.llcomp`,
continuous in the module topology (`IsModuleTopology.continuous_bilinear_of_finite_left`).  This
is the case of the operators between finite-dimensional spaces, such as the symbols of the
operators of a lattice on the functions on a cell.

## Main statements

* `LinearMap.continuous_uncurry_comp`: `(g, f) ↦ g ∘ₗ f` is continuous.
-/

namespace LinearMap

variable {R M N P : Type*} [TopologicalSpace R] [CommRing R] [IsTopologicalRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  [TopologicalSpace (N →ₗ[R] P)] [IsModuleTopology R (N →ₗ[R] P)]
  [TopologicalSpace (M →ₗ[R] N)] [IsModuleTopology R (M →ₗ[R] N)]
  [TopologicalSpace (M →ₗ[R] P)] [IsModuleTopology R (M →ₗ[R] P)]

/-- **Composition of linear maps is jointly continuous in the module topology**, when the space of
the left factors is a finite module. -/
theorem continuous_uncurry_comp [Module.Finite R (N →ₗ[R] P)] :
    Continuous (Function.uncurry fun (g : N →ₗ[R] P) (f : M →ₗ[R] N) ↦ g ∘ₗ f) :=
  IsModuleTopology.continuous_bilinear_of_finite_left (LinearMap.llcomp R M N P)

end LinearMap
