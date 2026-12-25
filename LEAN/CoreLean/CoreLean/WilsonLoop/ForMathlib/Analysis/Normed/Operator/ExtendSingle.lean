module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.ExtendSingle
public import Mathlib.Analysis.Complex.Basic

/-!
# Norm estimates for the complex extension of a real field map

The test fields are the real and imaginary parts of the scalar coefficients times a
fixed real vector, as in `LinearMap.extendSingle`.

## Main statements

* `LinearMap.norm_extendSingle_le` bounds a linear extension by two real tests.
* `LinearMap.norm_extendSingle₂_le` uses four real tests for a bilinear extension.

## References

The real decomposition of a complex number and the triangle inequality.
-/

@[expose] public section

namespace LinearMap

variable {β E M : Type*} [Fintype β] [DecidableEq β] [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedSpace ℝ M] [IsScalarTower ℝ ℂ M]
  {X : E} {w u : β → ℂ} {C : ℝ}

/-- Bound the extension using just the two real fields defining the complex direction. -/
theorem norm_extendSingle_le {L : (β → E) →ₗ[ℝ] M}
    (h : ∀ r ∈ ({Complex.re, Complex.im} : Set (ℂ → ℝ)),
      ‖L (fun b ↦ r (w b) • X)‖ ≤ C) :
    ‖L.extendSingle X w‖ ≤ 2 * C := by
  have hw : w = (fun b ↦ ((w b).re : ℂ)) + Complex.I • (fun b ↦ ((w b).im : ℂ)) := by
    funext b
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I] using
      (Complex.re_add_im (w b)).symm
  conv_lhs => rw [hw, map_add, map_smul, extendSingle_ofReal, extendSingle_ofReal]
  rw [two_mul]
  exact norm_add_le_of_le (h _ (Set.mem_insert _ _)) (by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact h Complex.im (by simp))

/-- The bilinear extension is bounded by testing the real and imaginary parts in each slot. -/
theorem norm_extendSingle₂_le {L : (β → E) →ₗ[ℝ] (β → E) →ₗ[ℝ] M}
    (h : ∀ r ∈ ({Complex.re, Complex.im} : Set (ℂ → ℝ)),
      ∀ s ∈ ({Complex.re, Complex.im} : Set (ℂ → ℝ)),
        ‖L (fun b ↦ r (w b) • X) (fun b ↦ s (u b) • X)‖ ≤ C) :
    ‖L.extendSingle₂ X w u‖ ≤ 4 * C := by
  let T : (β → E) →ₗ[ℝ] M :=
    ∑ b, u b • (L.flip (Pi.single b X))
  have e (v) : T v = (L v).extendSingle X u := by
    unfold T
    rw [LinearMap.sum_apply]
    rfl
  rw [extendSingle₂_eq_extendSingle, ← show T.extendSingle X w =
      ∑ b, w b • (L (Pi.single b X)).extendSingle X u by simp only [extendSingle_apply, e]]
  rw [show 4 * C = 2 * (2 * C) by ring]
  apply norm_extendSingle_le
  intro r hr
  rw [e]
  exact norm_extendSingle_le (h r hr)

end LinearMap
