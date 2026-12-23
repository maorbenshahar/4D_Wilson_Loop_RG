import CoreLean.Lattice
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.FiniteDimensionalTendsto
import CoreLean.WilsonLoop.Lattice.ConfigFamily

/-!
# The topology of the configurations

A configuration `U : Config N n` is a family of invertible matrices `U(μ, x) ∈ GL(N, ℂ)`, and
carries the product topology.  The invertible matrices carry the topology of the matrices
(`Matrix.isEmbedding_units_val`), so that a family of configurations converges iff its values
do, as matrices.

## Main statements

* `CoreLean.Config.tendsto_nhds_iff`: a family of configurations converges iff its values,
  read in the matrices, do.
* `CoreLean.Config.AnalyticFamilyAt.tendsto` gives convergence to the value of an analytic
  family at the base point.
-/

open Filter
open scoped Topology

namespace CoreLean.Config

variable {N n : ℕ}

/-- **A family of configurations tends to `U` iff its values, read in the matrices, do**: the
topology of `GL(N, ℂ)` is that of the matrices (`Matrix.isEmbedding_units_val`). -/
theorem tendsto_nhds_iff {α : Type*} {l : Filter α} {f : α → Config N n} {U : Config N n} :
    Tendsto f l (𝓝 U) ↔
      ∀ μ x, Tendsto (fun a ↦ ((f a μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))
        l (𝓝 ((U μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) := by
  simp only [tendsto_pi_nhds, Matrix.isEmbedding_units_val.tendsto_nhds_iff, Function.comp_def]

/-- An analytic family of configurations converges to its value at the base point
(Core `thm:unit-lattice`(iii)). -/
theorem AnalyticFamilyAt.tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Config N n} {p₀ : E} (hU : AnalyticFamilyAt U p₀) {V : Config N n}
    (hV : U p₀ = V) : Tendsto U (𝓝 p₀) (𝓝 V) := by
  rw [← hV, tendsto_nhds_iff]
  exact hU.continuousFamilyAt

end CoreLean.Config
