import Mathlib.Algebra.CharP.Invertible
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Real.Lemmas
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Families of quadratic forms continuous in a parameter

A family `x ↦ Q_x` of quadratic forms on a finite-dimensional real Hausdorff topological vector
space whose values
`Q_x(y)` are continuous in the parameter at `x₀` for every vector `y` is jointly continuous at
`(x₀, y₀)`: in the coordinates of a basis, `Q_x(y) = c ⬝ᵥ M_x c` for `c` the coordinates of `y`
and `M_x` the matrix of the polar form, whose entries are `Q_x` at sums of basis vectors.

## Main statements

* `QuadraticForm.continuousAt_uncurry_of_forall`: the joint continuity at a point.
* `QuadraticForm.continuousOn_uncurry_of_forall`: its form on a set of parameters, all vectors.
-/

open Filter
open scoped Topology

namespace QuadraticForm

variable {X E : Type*} [TopologicalSpace X] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
  {Q : X → QuadraticForm ℝ E}

/-- **A family of quadratic forms continuous in the parameter at every vector is jointly
continuous**: if `x ↦ Q_x(y)` is continuous at `x₀` for every `y`, then `(x, y) ↦ Q_x(y)` is
continuous at `(x₀, y₀)` (`QuadraticForm.apply_eq_dotProduct_toMatrix`: in a basis,
`Q_x(y) = c ⬝ᵥ M_x c`, the entries of `M_x` being `Q_x(b_i, b_j)`). -/
theorem continuousAt_uncurry_of_forall {x₀ : X} (hQ : ∀ y, ContinuousAt (fun x ↦ Q x y) x₀)
    (y₀ : E) : ContinuousAt (fun p : X × E ↦ Q p.1 p.2) (x₀, y₀) := by
  have b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  have hM : ∀ i j, ContinuousAt (fun x ↦ QuadraticMap.associated (Q x) (b i) (b j)) x₀ :=
    fun i j ↦ by
      simp only [QuadraticMap.associated_apply]
      exact continuousAt_const.mul (((hQ _).sub (hQ _)).sub (hQ _))
  have hc : Continuous (b.equivFun : E → Fin (Module.finrank ℝ E) → ℝ) :=
    LinearMap.continuous_of_finiteDimensional _
  simp_rw [QuadraticForm.apply_eq_dotProduct_toMatrix (Q _) b, dotProduct, Matrix.mulVec,
    dotProduct, LinearMap.BilinForm.toMatrix_apply]
  have hM' := fun i j ↦ (hM i j).comp (x := (x₀, y₀)) continuousAt_fst
  simp only [Function.comp_def] at hM'
  have hc' : ∀ i, Continuous fun p : X × E ↦ b.equivFun p.2 i :=
    fun i ↦ (continuous_apply i).comp (hc.comp continuous_snd)
  exact tendsto_finsetSum _ fun i _ ↦ (hc' i).continuousAt.mul
    (tendsto_finsetSum _ fun j _ ↦ (hM' i j).mul (hc' j).continuousAt)

/-- **A family of quadratic forms continuous in the parameter on a set at every vector is jointly
continuous on the set times the space**, `continuousAt_uncurry_of_forall` at each point, the
continuity in the parameter being continuity at the points of the set. -/
theorem continuousOn_uncurry_of_forall {s : Set X}
    (hQ : ∀ x ∈ s, ∀ y, ContinuousAt (fun x ↦ Q x y) x) :
    ContinuousOn (fun p : X × E ↦ Q p.1 p.2) (s ×ˢ Set.univ) :=
  fun p hp ↦ (continuousAt_uncurry_of_forall (hQ p.1 hp.1) p.2).continuousWithinAt

end QuadraticForm
