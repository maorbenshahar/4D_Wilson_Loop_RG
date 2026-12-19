import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# The logarithm chart of the gauge group is continuous near `1`

The chart `logChart : G → 𝔤` (`W ↦ (1/i) log W`, the projection to `𝔤` of Mathlib's
`Unitary.argSelfAdjoint`) is a left inverse of the exponential chart `X ↦ e^{iX}` on the ball
`‖X‖ < π`, and a right inverse near `1` (Core `lem:logarithm`).  This file proves that it is
continuous at every `W` with `‖W - 1‖ < 2` in the operator norm, from the continuity of
`Unitary.argSelfAdjoint` on that ball (`Unitary.continuousOn_argSelfAdjoint`).

## Main statements

* `CoreLean.GaugeGroup.LieSpace.continuousAt_logChart`: `logChart` is continuous at `W` for
  `‖W - 1‖ < 2`.

## References

* Core `lem:logarithm`.
-/

open Filter Metric
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The logarithm chart is continuous near `1`** (Core `lem:logarithm`): at every `W ∈ G` with
`‖W - 1‖ < 2` in the operator norm, `W ↦ (1/i) log W ∈ 𝔤` (`logChart`) is continuous: the argument
`Unitary.argSelfAdjoint` is continuous on that ball (`Unitary.continuousOn_argSelfAdjoint`), and
the projection to `𝔤` is linear. -/
theorem continuousAt_logChart {W : G.carrier} (hW : ‖((W : GLN) : Mat) - 1‖ < 2) :
    ContinuousAt (logChart hG) W := by
  -- `W ↦ W` as a unitary matrix
  have hu : Continuous fun V : G.carrier ↦
      (⟨((V : GLN) : Mat), G.unitary _ V.2⟩ : _root_.unitary Mat) :=
    (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  have harg : ContinuousAt (Unitary.argSelfAdjoint (A := Mat))
      ⟨((W : GLN) : Mat), G.unitary _ W.2⟩ :=
    Unitary.continuousOn_argSelfAdjoint.continuousAt (isOpen_ball.mem_nhds (by
      rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
      exact hW))
  have hlin : Continuous fun A : Mat ↦
      (lieTrace hG).orthogonalProjectionOnto ((TraceSpace.equiv N).symm A) :=
    (lieTrace hG).orthogonalProjectionOnto.continuous.comp
      (TraceSpace.equiv N).symm.toLinearMap.continuous_of_finiteDimensional
  have h2 : ContinuousAt (fun V : G.carrier ↦
      Unitary.argSelfAdjoint (⟨((V : GLN) : Mat), G.unitary _ V.2⟩ : _root_.unitary Mat)) W :=
    harg.comp (f := fun V : G.carrier ↦
      (⟨((V : GLN) : Mat), G.unitary _ V.2⟩ : _root_.unitary Mat)) hu.continuousAt
  exact hlin.continuousAt.comp (continuous_subtype_val.continuousAt.comp h2)

end CoreLean.GaugeGroup.LieSpace
