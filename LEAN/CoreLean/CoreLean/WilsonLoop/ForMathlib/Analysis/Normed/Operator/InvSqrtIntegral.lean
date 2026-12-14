import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.InverseOn
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The inverse square root as an integral of resolvents

For a symmetric positive definite operator `A` on a Euclidean space,
`A^{-1/2} = π^{-1}∫_0^∞ x^{-1/2}(x + A)^{-1} dx`, by the spectral decomposition and
`π^{-1}∫_0^∞ x^{-1/2}(x + t)^{-1} dx = t^{-1/2}` for `t > 0` (upstream's `inv_sqrt_integral` in
`CoreLean/SquareRootIntegral.lean`).  Here `A` is symmetric and positive definite on the real
elements `W ∩ Fix R` of the range of a projection `R` (`ContinuousLinearMap.IsSymmPosDefOn`), the
resolvents are inverses of `x R + A` on a set `V ⊇ W ∩ Fix R` (`ContinuousLinearMap.IsInverseOn`),
and the integral is an inverse square root of `A` there (`ContinuousLinearMap.IsInvSqrtOn`).

In the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) this is the last step of the proof of
`lem:square-root-walks`: "at a quadruple at which `Γ` is symmetric and positive definite, its
spectrum lies in `(0, ∞)`, and `Γ^{-1/2} = π^{-1}∫_0^∞ x^{-1/2}(x + Γ)^{-1} dx`, by the spectral
decomposition".

## Main statements

* `ContinuousLinearMap.IsSymmPosDefOn.isInvSqrtOn_integral`: the integral of the resolvents
  against `π^{-1}x^{-1/2}` is an inverse square root (`sorry`; see the implementation notes).

## Implementation notes

The resolvents are given as a function `X` of `x`, which is integrable against `π^{-1}x^{-1/2}` on
`(0, ∞)` by hypothesis: on `W ∩ Fix R` the resolvents are determined and bounded by `x^{-1}` times
a constant for large `x`, but off `V` they are arbitrary, so that the integral of `X` is not
determined by the other hypotheses.

The proof (open) is the matrix case transported: upstream's
`CoreLean.SquareRootMatrix.inv_sqrt_matrix` (`CoreLean/SquareRootMatrix.lean`) proves
`A^{-1/2} = π^{-1}∫_0^∞ x^{-1/2}(x + A)^{-1} dx` entrywise for a positive definite real matrix `A`
(`Matrix.PosDef`), through its diagonalisation (`resolvent_diag`).  In an orthonormal basis of the
Euclidean space `(W ∩ Fix R, re B)` (`IsRealFormOn`) the operator `A` is such a matrix; on
`W ∩ Fix R` the resolvents `X(x)` are `(x + A)^{-1}` (`IsInverseOn.left_inv`), and `X = R X R`
passes to the integral.
-/

open MeasureTheory Set Real
open Function (fixedPoints)

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : E →L[ℂ] E} {V W : Set E}
  {B : LinearMap.BilinForm ℂ E}

/-- **`A^{-1/2} = π^{-1}∫_0^∞ x^{-1/2}(x + A)^{-1} dx`** (Core, proof of `lem:square-root-walks`):
in finite dimension, for a form `B` whose real part is a scalar product on the elements of `W` fixed
by `R` (`IsRealFormOn`) and an operator `A` symmetric and positive definite there, if `X(x)` is an
inverse of `x R + A` on a set `V ⊇ W ∩ Fix R` for every `x > 0` and `π^{-1}x^{-1/2}X(x)` is
integrable on `(0, ∞)`, then `∫_0^∞ π^{-1}x^{-1/2}X(x) dx` is an inverse square root of `A` on
`W ∩ Fix R`. -/
theorem IsSymmPosDefOn.isInvSqrtOn_integral [FiniteDimensional ℂ E] (hB : IsRealFormOn R W B)
    {A : E →L[ℂ] E} (hA : IsSymmPosDefOn R W B A) (hWV : W ∩ fixedPoints R ⊆ V) {X : ℝ → E →L[ℂ] E}
    (hX : ∀ x ∈ Ioi (0 : ℝ), IsInverseOn R V ((x : ℂ) • R + A) (X x))
    (hint : IntegrableOn (fun x : ℝ ↦ ((π⁻¹ * x ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) • X x) (Ioi 0)) :
    IsInvSqrtOn R W B A (∫ x in Ioi (0 : ℝ), ((π⁻¹ * x ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) • X x) := by
  sorry

end ContinuousLinearMap
