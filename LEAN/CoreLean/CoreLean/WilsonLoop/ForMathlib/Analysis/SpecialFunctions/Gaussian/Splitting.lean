import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Group.Integral
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.SchurComplement

/-!
# The Gaussian integral over a subspace, by completing the square

For a quadratic form `Q` on a real vector space `E` and a linear map `ι : E' →ₗ E` from a
finite-dimensional space along which `Q ∘ ι` is nondegenerate, completing the square
(`QuadraticForm.apply_add_eq_comp_add_schurShift_add_schurComplement`) and the translation
invariance of the measure give

`∫ e^{-Q(ι x + y)/2} dμ(x) = (∫ e^{-(Q ∘ ι)(x)/2} dμ(x)) e^{-S(y)/2}`,

`S` the Schur complement of `Q` along `ι`.  This is the integral over the inner field of the
splitting of the Gaussian weight of a step of the Balaban Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:gaussian-splitting`).  For a Lebesgue measure and
`Q ∘ ι` positive definite the first factor is `det(2π (Q ∘ ι)⁻¹)^{1/2}` in orthonormal coordinates
(`QuadraticMap.PosDef.integral_exp_neg_div_two_eq`, `Gaussian/Analytic.lean`).

## Main statements

* `QuadraticForm.integral_exp_neg_half_apply_add`.

## References

* Core, `lem:gaussian-splitting`; upstream's matrix form `CoreLean.gaussian_splitting_integral`
  (`CoreLean/GaussianSplitting.lean`).

A Mathlib candidate.
-/

open MeasureTheory QuadraticMap

namespace QuadraticForm

section Integral

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [MeasurableAdd E'] {Q : QuadraticForm ℝ E}
  {ι : E' →ₗ[ℝ] E}

/-- **The Gaussian integral over the variable of `E'`** (Core `lem:gaussian-splitting`): for a
translation invariant measure `μ` on `E'`,
`∫ e^{-Q(ι x + y)/2} dμ(x) = (∫ e^{-(Q ∘ ι)(x)/2} dμ(x)) e^{-S(y)/2}`, `S` the Schur complement.
For a Lebesgue measure and `Q ∘ ι` positive definite the first factor is `det(2π (Q ∘ ι)⁻¹)^{1/2}`
in orthonormal coordinates (`QuadraticMap.PosDef.integral_exp_neg_div_two_eq`). -/
theorem integral_exp_neg_half_apply_add (h : (associated (Q.comp ι)).Nondegenerate)
    (μ : Measure E') [μ.IsAddRightInvariant] (y : E) :
    ∫ x, Real.exp (-Q (ι x + y) / 2) ∂μ =
      (∫ x, Real.exp (-(Q.comp ι) x / 2) ∂μ) * Real.exp (-schurComplement Q ι y / 2) := by
  simp_rw [apply_add_eq_comp_add_schurShift_add_schurComplement h, neg_add, add_div,
    Real.exp_add]
  rw [integral_mul_const,
    integral_add_right_eq_self (fun x ↦ Real.exp (-(Q.comp ι) x / 2)) (schurShift Q ι y)]

end Integral

end QuadraticForm
