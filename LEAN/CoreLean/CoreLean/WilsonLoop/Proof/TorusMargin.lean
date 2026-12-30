module

public import CoreLean.WilsonLoop.Core.MinimalSequence

/-!
# The quarter period and the dependence range on a torus

## Main definitions and statements

* `Scales.torusMargin` is a quarter period in units of the given scale.
  `Scales.torusMargin_succ` changes units at the next scale.
* `CubeSystem.dependenceRange` adds the widths of the current and earlier steps.
  `CubeSystem.dependenceRangeBound` is the upper bound `6 L² M R_j`.

## Implementation notes

The torus is cubic. Its smallest period at scale `j` is the number of cells per side.
We divide in `ℝ`, as in the margin of the step remainder.

## References

[WL] `eq:torus-margin`, `eq:dependence-range`, `lem:torus-condition`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-- The quarter period `ι_{T,j}` in units of the scale `j` ([WL] `eq:torus-margin`). -/
def Scales.torusMargin (S : Scales) (j : ℕ) : ℝ := (S.cellNum j : ℝ) / 4

/-- The margin in the previous scale's units ([WL] `eq:torus-margin`). -/
theorem Scales.torusMargin_succ (S : Scales) {j : ℕ} (hj : j < S.mT + S.k) :
    S.torusMargin j = S.L * S.torusMargin (j + 1) := by
  rw [torusMargin, torusMargin, ← S.L_mul_cellNum_succ hj, Nat.cast_mul, mul_div_assoc]

/-- A choice of the radius `R_D^{(j)}` of [WL] `eq:dependence-range`. Charge each step
`i ≤ j` its full width `(2L² + 1024) M R_i` and convert to units of scale `j`. This is
a numerical allowance. Containment of the dependence sets requires the locality estimates. -/
def CubeSystem.dependenceRange (C : CubeSystem) (j : ℕ) : ℝ :=
  (2 * (C.L : ℝ) ^ 2 + 1024) * C.M *
    ∑ m ∈ Finset.range (j + 1), (C.R (j - m) : ℝ) * (C.L : ℝ)⁻¹ ^ m

/-- The uniform upper bound on the dependence range ([WL] `eq:dependence-range`). -/
def CubeSystem.dependenceRangeBound (C : CubeSystem) (j : ℕ) : ℝ :=
  6 * (C.L : ℝ) ^ 2 * C.M * C.R j

end CoreLean.WilsonLoop
