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
  against `π^{-1}x^{-1/2}` is an inverse square root (`sorry`: the spectral decomposition of `A`
  on the Euclidean space `W ∩ Fix R`, with the scalar product `re B`, and `inv_sqrt_integral` on
  each eigenvalue).

## Implementation notes

The resolvents are given as a function `X` of `x`, which is integrable against `π^{-1}x^{-1/2}` on
`(0, ∞)` by hypothesis: on `W ∩ Fix R` the resolvents are determined and bounded by `x^{-1}` times
a constant for large `x`, but off `V` they are arbitrary, so that the integral of `X` is not
determined by the other hypotheses.
-/

open MeasureTheory Set Real
open Function (fixedPoints)

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : E →L[ℂ] E} {V W : Set E}
  {B : LinearMap.BilinForm ℂ E}

/-- **`A^{-1/2} = π^{-1}∫_0^∞ x^{-1/2}(x + A)^{-1} dx`** (Core, proof of `lem:square-root-walks`):
in finite dimension, for a set `W` closed under real linear combinations on
whose elements fixed by `R` the form `B` is symmetric with a positive definite real part, and an
operator `A` symmetric and positive definite there, if `X(x)` is an inverse of `x R + A` on a set
`V ⊇ W ∩ Fix R` for every `x > 0` and `π^{-1}x^{-1/2}X(x)` is integrable on `(0, ∞)`, then
`∫_0^∞ π^{-1}x^{-1/2}X(x) dx` is an inverse square root of `A` on `W ∩ Fix R`. -/
theorem IsSymmPosDefOn.isInvSqrtOn_integral [FiniteDimensional ℂ E]
    (hW : ∀ μ ∈ W, ∀ ν ∈ W, ∀ a b : ℝ, (a : ℂ) • μ + (b : ℂ) • ν ∈ W)
    (hBsymm : ∀ μ ∈ W ∩ fixedPoints R, ∀ ν ∈ W ∩ fixedPoints R, B μ ν = B ν μ)
    (hBpos : ∀ μ ∈ W ∩ fixedPoints R, μ ≠ 0 → 0 < RCLike.re (B μ μ)) {A : E →L[ℂ] E}
    (hA : IsSymmPosDefOn R W B A) (hWV : W ∩ fixedPoints R ⊆ V) {X : ℝ → E →L[ℂ] E}
    (hX : ∀ x ∈ Ioi (0 : ℝ), IsInverseOn R V ((x : ℂ) • R + A) (X x))
    (hint : IntegrableOn (fun x : ℝ ↦ ((π⁻¹ * x ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) • X x) (Ioi 0)) :
    IsInvSqrtOn R W B A (∫ x in Ioi (0 : ℝ), ((π⁻¹ * x ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) • X x) := by
  sorry

end ContinuousLinearMap
