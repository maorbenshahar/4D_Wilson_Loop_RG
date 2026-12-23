import Mathlib.Analysis.InnerProductSpace.Positive
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormCoercive
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormInner

/-!
# Inverse bounds for positive and coercive operators

## Main definitions

We use the extended inner product on `RealForm.WithInner`.

## Main statements

* `LinearMap.IsPositive.mul_norm_sq_le_re_inner_ringInverse` reverses an upper form bound.
* `RealForm.exists_norm_ringInverse_le` gives a bound in an arbitrary fixed norm.

## Implementation notes

Only the second result needs finite dimension, to compare the two norms.

## References

The coercivity estimate is `RealForm.sq_mul_re_sesqExtend_ringInverse_le`.
-/

open scoped InnerProductSpace

noncomputable section

/-- An upper form bound on an invertible positive operator gives a lower form bound
on its inverse, by completing the square at `T⁻¹ y - c y`. -/
theorem LinearMap.IsPositive.mul_norm_sq_le_re_inner_ringInverse
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {T : Module.End 𝕜 E} (hT : T.IsPositive) (hu : IsUnit T) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, c * RCLike.re ⟪x, T x⟫_𝕜 ≤ ‖x‖ ^ 2) (y : E) :
    c * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, Ring.inverse T y⟫_𝕜 := by
  have hy : T (Ring.inverse T y) = y := by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
  have hp := hT.re_inner_nonneg_right (Ring.inverse T y - (c : 𝕜) • y)
  have he : ⟪Ring.inverse T y, T y⟫_𝕜 = ⟪y, y⟫_𝕜 := by rw [← hT.isSymmetric, hy]
  rw [map_sub, hy, map_smul, inner_sub_left, inner_sub_right, inner_smul_real_right,
    he, inner_smul_real_left, inner_sub_right, inner_smul_real_right] at hp
  simp only [map_sub, RCLike.smul_re, ← norm_sq_eq_re_inner] at hp
  rw [inner_re_symm]
  linarith [mul_le_mul_of_nonneg_left (h y) hc]

/-- In a fixed norm, the inverse bound for a coercive operator costs at most the
product of the norms of the identification with the inner product space and its inverse. -/
theorem RealForm.exists_norm_ringInverse_le {E V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (e : RealForm E V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Module.End ℂ V) (c : ℝ), 0 < c →
      (∀ v, c * (e.sesqExtend (innerₗ E) v v).re ≤ (e.sesqExtend (innerₗ E) (T v) v).re) →
      ‖LinearMap.toContinuousLinearMap (Ring.inverse T)‖ ≤ C * c⁻¹ := by
  let f := e.toWithInner.toContinuousLinearEquiv
  refine ⟨‖f.symm.toContinuousLinearMap‖ * ‖f.toContinuousLinearMap‖, by positivity,
    fun T c hc h ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_⟩
  have hsq := e.sq_mul_re_sesqExtend_ringInverse_le hc h w
  have hn (x : V) : (e.sesqExtend (innerₗ E) x x).re = ‖f x‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm
  rw [hn, hn, ← mul_pow] at hsq
  have hb : ‖f (Ring.inverse T w)‖ ≤ c⁻¹ * ‖f w‖ :=
    (le_inv_mul_iff₀ hc).2 ((sq_le_sq₀ (by positivity) (norm_nonneg _)).1 hsq)
  change ‖Ring.inverse T w‖ ≤ _
  calc
    _ ≤ ‖f.symm.toContinuousLinearMap‖ * ‖f (Ring.inverse T w)‖ := by
      simpa using f.symm.toContinuousLinearMap.le_opNorm (f (Ring.inverse T w))
    _ ≤ ‖f.symm.toContinuousLinearMap‖ * (c⁻¹ * (‖f.toContinuousLinearMap‖ * ‖w‖)) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left
        (f.toContinuousLinearMap.le_opNorm w) (by positivity))) (norm_nonneg _)
    _ = _ := by ring
