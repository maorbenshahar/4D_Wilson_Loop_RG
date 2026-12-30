module

public import CoreLean.WilsonLoop.Core.MinimalSequence
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The quarter period and the dependence range on a torus

## Main definitions and statements

* `Scales.torusMargin` is a quarter period in units of the given scale.
  `Scales.L_mul_torusMargin_succ` changes units at the next scale.
* `CubeSystem.dependenceRange` adds the widths of the current and earlier steps.
  `CubeSystem.dependenceRangeBound` is the upper bound `6 L² M R_j`.
* `hasSum_one_add_mul_mul_inv_pow` sums the weight series of `eq:dependence-range`.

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

/-- `ι_{T,j} = L ι_{T,j+1}` ([WL] `eq:torus-margin`): the margin of the next scale, in units of
the scale `j`. -/
theorem Scales.L_mul_torusMargin_succ (S : Scales) {j : ℕ} (hj : j < S.mT + S.k) :
    S.L * S.torusMargin (j + 1) = S.torusMargin j := by
  rw [torusMargin, torusMargin, ← S.L_mul_cellNum_succ hj, Nat.cast_mul, mul_div_assoc]

/-- A choice of the radius `R_D^{(j)}` of [WL] `eq:dependence-range`. Charge each step
`i ≤ j` its full width `(2L² + 1024) M R_i` and convert to units of scale `j`.

This is the numerical radius only. The geometric half of `eq:dependence-range` (the dependence
set of an object of the step `j + 1` lies within this distance of its network) is not stated
here; it needs the networks and the locality of the construction. -/
def CubeSystem.dependenceRange (C : CubeSystem) (j : ℕ) : ℝ :=
  (2 * (C.L : ℝ) ^ 2 + 1024) * C.M *
    ∑ m ∈ Finset.range (j + 1), (C.R (j - m) : ℝ) * (C.L : ℝ)⁻¹ ^ m

/-- The uniform upper bound on the dependence range ([WL] `eq:dependence-range`). -/
def CubeSystem.dependenceRangeBound (C : CubeSystem) (j : ℕ) : ℝ :=
  6 * (C.L : ℝ) ^ 2 * C.M * C.R j

end CoreLean.WilsonLoop

/-- The weight series of [WL] `eq:dependence-range`, including the current scale:
`Σ_{m ≥ 0} (1 + (x + 1) m) x⁻ᵐ = 2 x² / (x - 1)²` for `x > 1`. -/
theorem hasSum_one_add_mul_mul_inv_pow {x : ℝ} (hx : 1 < x) :
    HasSum (fun m : ℕ ↦ (1 + (x + 1) * m) * x⁻¹ ^ m) (2 * x ^ 2 / (x - 1) ^ 2) := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hi : ‖x⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hx
  have hs := (hasSum_geometric_of_norm_lt_one hi).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hi).mul_left (x + 1))
  have he : (1 - x⁻¹)⁻¹ + (x + 1) * (x⁻¹ / (1 - x⁻¹) ^ 2) = 2 * x ^ 2 / (x - 1) ^ 2 := by
    have : 0 < x - 1 := sub_pos.mpr hx
    rw [show 1 - x⁻¹ = (x - 1) / x by field_simp]
    field_simp
    ring
  rw [← he]
  exact hs.congr_fun fun m ↦ by ring
