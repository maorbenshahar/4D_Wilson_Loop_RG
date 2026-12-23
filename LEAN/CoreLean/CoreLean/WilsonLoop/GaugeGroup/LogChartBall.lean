import CoreLean.WilsonLoop.GaugeGroup.ExpUnitary
import CoreLean.WilsonLoop.GaugeGroup.HaarDensity
import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic
import CoreLean.WilsonLoop.Proof.BlockAverage

/-!
# Detecting the exponential chart by the logarithm series

## Main statements

* `GaugeGroup.LieSpace.smul_logU_expChart` identifies the logarithm in the cut-offs
  with the coordinate on `chartBall`.
* `GaugeGroup.LieSpace.mem_image_expChart_of_logU` recovers chart membership from
  the convergence test and bounds on the logarithm.

## Implementation notes

Core `lem:logarithm`(ii) applies to a bound on `W - 1`, while `eq:box-weight` bounds
`log W`. Upstream's `conjTranspose_neg_I_smul_LogM` assumes `‖log W‖ < 1/4`.
Using `LogM_exp` for both exponents gives self-adjointness up to `log 2`, hence the
sharp bound `‖W - 1‖ ≤ ‖log W‖`. The group radius still matters. Even in a compact
group a small principal logarithm need not belong to the Lie algebra.

## References

* Core, `lem:logarithm`, `lem:haar-density`, `prop:box-denominator`.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The distance to the identity of a unitary is bounded by the norm of its logarithm
on the series chart (Core, `lem:logarithm`(i), (iii)). -/
theorem norm_sub_one_le_norm_logM {W : GLN} (hu : (W : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hW : ‖(W : Mat) - 1‖ < 1) (hL : ‖LogM (W : Mat)‖ < Real.log 2) :
    ‖(W : Mat) - 1‖ ≤ ‖LogM (W : Mat)‖ := by
  set A := LogM (W : Mat)
  have he : exp A = (W : Mat) := exp_LogM hW
  have hneg : exp (-A) = (W : Mat)ᴴ := by
    have h := Matrix.mem_unitaryGroup_iff.mp hu
    rw [← Matrix.star_eq_conjTranspose, ← one_mul (star (W : Mat)),
      ← BakerCampbellHausdorff.exp_neg_mul_exp ℂ A, mul_assoc, he, h, mul_one]
  have hstar : Aᴴ = -A := by
    rw [← LogM_exp (Z := Aᴴ) (by rwa [Matrix.l2_opNorm_conjTranspose]),
      Matrix.exp_conjTranspose, he, ← hneg, LogM_exp (by rwa [norm_neg])]
  have hs : IsSelfAdjoint ((1 / Complex.I : ℂ) • A) := by
    change ((1 / Complex.I : ℂ) • A)ᴴ = _
    rw [one_div, Complex.inv_I, neg_smul, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_smul, hstar, Complex.star_def, Complex.conj_I, smul_neg, neg_smul,
      neg_neg]
  have h := norm_expU_I_smul_sub_one_le hs
  rw [expU_I_smul_logM hW, norm_smul_logM] at h
  exact h

namespace GaugeGroup.LieSpace

open WilsonLoop

variable {G : GaugeGroup N} {hG : G.LieInput}

/-- The series coordinate of `e^{iX}` is `X` on the full ball of `lem:haar-density`
(Core, `lem:logarithm`(i)), by upstream's `RetainedUnit.log_chartG`. -/
theorem smul_logU_expChart {X : LieSpace hG} (hX : X ∈ chartBall hG) :
    (-Complex.I) • Average.logU (expChart X : GLN) = val X := by
  rw [← Complex.inv_I, ← one_div, ← chartG_equivLieSub]
  exact RetainedUnit.log_chartG hG (X := equivLieSub hG X) hX

/-- Where the logarithm series converges and its norm is below `log 2` and at most `r_G`,
`logChart` recovers the coordinate and `W` is in the chart (Core, `lem:logarithm`(ii),
`prop:box-denominator`, “The variable”). -/
theorem mem_image_expChart_of_logU (hG : G.LieInput) {r : ℝ} (hr : G.IsLogRadius r)
    {W : G.carrier} (hW : ‖((W : GLN) : Mat) - 1‖ < 1)
    (hL : ‖(-Complex.I) • Average.logU (W : GLN)‖ < Real.log 2)
    (h : ‖(-Complex.I) • Average.logU (W : GLN)‖ ≤ r) :
    W ∈ expChart '' chartBall hG := by
  rw [Average.logU, ← Complex.inv_I, ← one_div, norm_smul_logM] at hL h
  have hd := (norm_sub_one_le_norm_logM (G.unitary _ W.2) hW hL).trans h
  refine ⟨logChart hG W, ?_, expChart_logChart hG hr hd⟩
  rwa [mem_chartBall, val_logChart_eq_smul_logM hr hd, norm_smul_logM]

end GaugeGroup.LieSpace

end CoreLean
