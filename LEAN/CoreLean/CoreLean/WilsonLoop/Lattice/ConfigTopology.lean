import CoreLean.Lattice
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.FiniteDimensionalTendsto

/-!
# The topology of the configurations

A configuration `U : Config N n` is a family of invertible matrices `U(μ, x) ∈ GL(N, ℂ)`, and
carries the product topology.  The invertible matrices carry the topology of the matrices
(`Matrix.isEmbedding_units_val`), so that a family of configurations converges iff its values
do, as matrices.

## Main statements

* `CoreLean.Config.tendsto_nhds_iff`: a family of configurations converges iff its values,
  read in the matrices, do.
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

end CoreLean.Config
