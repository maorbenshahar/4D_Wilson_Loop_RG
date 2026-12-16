import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Derivatives of families of units, and of products with a factor vanishing at the point

Two small facts of the calculus of normed algebras.

* In a normed algebra `A` with summable geometric series (for instance a complete one), the
  inverse `Ring.inverse` has the derivative `h ↦ -x⁻¹ h x⁻¹` at every unit `x`
  (`hasFDerivAt_ringInverse`).  So along a family `g : E → Aˣ` of units whose values have the
  derivative `g'` at `x`, the values of the inverses have the derivative
  `h ↦ -(g x)⁻¹ g'(h) (g x)⁻¹` (`HasFDerivAt.val_units_inv`, and `HasDerivAt.val_units_inv` for
  curves).  This is the form in which curves of invertible matrices, such as `t ↦ e^{itX}`, occur.
* If `f x = 0`, the product `g f` of a curve `f` differentiable at `x` with a curve `g` that is
  only continuous at `x` is differentiable at `x`, with the derivative `g x * f'`
  (`ContinuousAt.hasDerivAt_mul_of_eq_zero`): the slope of `g f` is `g` times the slope of `f`.

Mathlib candidates, for `Mathlib/Analysis/Calculus/FDeriv/Mul.lean` and
`Mathlib/Analysis/Calculus/Deriv/Mul.lean`; the analytic counterpart of the first is
`AnalyticAt.val_units_inv`.

## Main statements

* `HasFDerivAt.val_units_inv`, `HasDerivAt.val_units_inv`: the derivative of `p ↦ (g p)⁻¹`.
* `ContinuousAt.hasDerivAt_mul_of_eq_zero`: `(g f)'(x) = g(x) f'(x)` where `f(x) = 0`.
-/

open Filter Topology

section Units

variable {𝕜 E A : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedRing A] [NormedAlgebra 𝕜 A] [HasSummableGeomSeries A]

/-- **The derivative of the inverses of a family of units**: where `p ↦ (g p : A)` has the
derivative `g'`, `p ↦ ((g p)⁻¹ : A)` has the derivative `h ↦ -(g x)⁻¹ g'(h) (g x)⁻¹`
(`hasFDerivAt_ringInverse`). -/
theorem HasFDerivAt.val_units_inv {g : E → Aˣ} {g' : E →L[𝕜] A} {x : E}
    (hg : HasFDerivAt (fun p ↦ (g p : A)) g' x) :
    HasFDerivAt (fun p ↦ (((g p)⁻¹ : Aˣ) : A))
      ((-ContinuousLinearMap.mulLeftRight 𝕜 A ↑(g x)⁻¹ ↑(g x)⁻¹).comp g') x := by
  have h := (hasFDerivAt_ringInverse (𝕜 := 𝕜) (g x)).comp x hg
  simp_rw [Function.comp_def, Ring.inverse_unit] at h
  exact h

/-- **The derivative of the inverses of a curve of units**: where `t ↦ (g t : A)` has the
derivative `g'`, `t ↦ ((g t)⁻¹ : A)` has the derivative `-(g x)⁻¹ g' (g x)⁻¹`. -/
theorem HasDerivAt.val_units_inv {g : 𝕜 → Aˣ} {g' : A} {x : 𝕜}
    (hg : HasDerivAt (fun t ↦ (g t : A)) g' x) :
    HasDerivAt (fun t ↦ (((g t)⁻¹ : Aˣ) : A)) (-(↑(g x)⁻¹ * g' * ↑(g x)⁻¹)) x := by
  have h := hg.hasFDerivAt.val_units_inv.hasDerivAt
  simpa [mul_assoc] using h

end Units

section MulOfEqZero

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]

/-- **The derivative of a product whose second factor vanishes at the point**: if `f x = 0`, `f`
has the derivative `f'` at `x` and `g` is continuous at `x`, then `t ↦ g t * f t` has the
derivative `g x * f'` at `x`.  The slope of `g f` at `x` is `g` times the slope of `f`. -/
theorem ContinuousAt.hasDerivAt_mul_of_eq_zero {f g : 𝕜 → A} {f' : A} {x : 𝕜}
    (hg : ContinuousAt g x) (hf : HasDerivAt f f' x) (h0 : f x = 0) :
    HasDerivAt (fun t ↦ g t * f t) (g x * f') x := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((hg.tendsto.mono_left nhdsWithin_le_nhds).mul hf.tendsto_slope).congr fun t ↦ ?_
  simp only [slope_def_module, h0, mul_zero, sub_zero, mul_smul_comm]

end MulOfEqZero
