module

public import CoreLean.WilsonLoop.Proof.LevelTubeSetting
public import CoreLean.WilsonLoop.Proof.TorusMargin

/-!
# The torus condition up to the stopping step

## Main statements

* `TubeSetting.Admits.sixteen_mul_dependenceRangeBound_le_torusMargin`
  bounds the quarter period at every earlier step of a torus admitting the last step.
* `TubeSetting.sixteen_mul_dependenceRangeBound_le_torusMargin`
  obtains the bound from the level and stopping conditions.

## Implementation notes

The torus is cubic, so its smallest period at scale `j` is `S.cubeSystem.cellNum j`.
As in the margin of the step remainder, we divide in `ℝ`. The stopping identity and the
one-step cube size bound already give `2 L⁴ M R_j ≤ N_j` via `Admits.le_cellNum`. This
avoids the polynomial growth estimate and makes `192 ≤ L` sufficient.

## References

[WL] `lem:torus-condition`, `eq:torus-margin`, `eq:dependence-range`,
`eq:stopping-identity-index`, `lem:tube-cubes`(ii).
-/

@[expose] public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}

/-- The quarter period dominates `16 L` times the upper bound in [WL] `eq:dependence-range`
on every torus admitting the step ([WL] `lem:torus-condition`, valid already for `L ≥ 192`). -/
theorem Admits.sixteen_mul_dependenceRangeBound_le_torusMargin
    (h : S.Admits) (hL : 192 ≤ L) {j : ℕ} (hj : j ≤ S.k) :
    16 * (L : ℝ) * S.cubeSystem.dependenceRangeBound j ≤ S.cubeSystem.torusMargin j := by
  rw [CubeSystem.dependenceRangeBound, cubeSystem_L, Scales.torusMargin,
    le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have hperiod : 2 * (L : ℝ) ^ 4 * S.cubeSystem.M * S.cubeSystem.R j ≤
      S.cubeSystem.cellNum j := by exact_mod_cast h.le_cellNum hj
  refine le_trans ?_ hperiod
  calc
    _ = 2 * 192 * (L : ℝ) ^ 3 * S.cubeSystem.M * S.cubeSystem.R j := by ring
    _ ≤ 2 * (L : ℝ) * L ^ 3 * S.cubeSystem.M * S.cubeSystem.R j := by
      gcongr
      exact_mod_cast hL
    _ = _ := by ring

/-- **The torus condition** ([WL] `lem:torus-condition`, first inequality). The ensemble
enters only through `IsLevel`, i.e. `m_T + q ≥ 1`. Take the order of the setting to be
the stopping step to obtain the estimate simultaneously for all `j ≤ K'`. -/
theorem sixteen_mul_dependenceRangeBound_le_torusMargin
    (S : PC.TubeSetting) (hL : 192 ≤ L) {q : ℕ} (hq : S.IsLevel q)
    (hk : S.k + (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q ≤ S.K)
    {j : ℕ} (hj : j ≤ S.k) :
    16 * (L : ℝ) * S.cubeSystem.dependenceRangeBound j ≤ S.cubeSystem.torusMargin j :=
  (S.admits_of_add_stoppingIndex_le hk hq).sixteen_mul_dependenceRangeBound_le_torusMargin hL hj

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
