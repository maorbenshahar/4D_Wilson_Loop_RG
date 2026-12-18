import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSesq
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The adjoint of the complexifications is continuous

For complexifications `V`, `V'` of finite-dimensional real inner product spaces, the adjoint
`T ↦ T^*` for the extended inner products (`RealForm.adjoint`) is conjugate linear
(`RealForm.adjointₛₗ`), hence continuous for any topologies of `V →ₗ[ℂ] V'` and `V' →ₗ[ℂ] V`
which are their module topologies (`IsModuleTopology.continuous_of_linearMapₛₗ`).  For the
symbols of the operators of a lattice, functions of the momentum with values in the operators
between the fields of the cells, the adjoint of a continuous symbol is continuous.

## Main statements

* `RealForm.continuous_adjoint`: the adjoint is continuous.
-/

namespace RealForm

variable {E E' V V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (e : RealForm E V) (e' : RealForm E' V')
  [TopologicalSpace (V →ₗ[ℂ] V')] [IsModuleTopology ℂ (V →ₗ[ℂ] V')]
  [TopologicalSpace (V' →ₗ[ℂ] V)] [IsModuleTopology ℂ (V' →ₗ[ℂ] V)]

/-- **The adjoint is continuous** for the module topologies of the spaces of linear maps: it is
conjugate linear (`adjointₛₗ`), and the conjugation of `ℂ` is continuous. -/
@[fun_prop]
theorem continuous_adjoint : Continuous (e.adjoint e') := by
  have := IsModuleTopology.toContinuousAdd ℂ (V' →ₗ[ℂ] V)
  have := IsModuleTopology.toContinuousSMul ℂ (V' →ₗ[ℂ] V)
  exact IsModuleTopology.continuous_of_linearMapₛₗ Complex.continuous_conj (e.adjointₛₗ e')

end RealForm
