import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.InverseOn
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The logarithm as an integral of resolvents

For a symmetric positive definite operator `A` on a Euclidean space and a number `γ > 0`,
`log(A/γ) = -∫_0^γ (x + A)^{-1} dx - ∫_γ^∞ ((x + A)^{-1} - x^{-1}) dx`, by the spectral
decomposition and the identity of numbers (Core, `eq:logarithm-resolvent`)
`log(t/γ) = -∫_0^γ (x + t)^{-1} dx - ∫_γ^∞ ((x + t)^{-1} - x^{-1}) dx` for `t > 0`: the first
integral is `log((γ + t)/t)`, the second `-log((γ + t)/γ)`.  On `[γ, ∞)` the identity is
subtracted from the resolvent so that the integrand decreases like `x^{-2}`.

Here, as for the inverse square root (`InvSqrtIntegral.lean`), `A` is symmetric and positive
definite on the real elements `W ∩ Fix R` of the range of a projection `R`
(`ContinuousLinearMap.IsSymmPosDefOn`), the resolvents are inverses of `x R + A` on a set
`V ⊇ W ∩ Fix R` (`ContinuousLinearMap.IsInverseOn`), the identity is `R`, and the integral is a
logarithm of `A/γ` there (`ContinuousLinearMap.IsLogOn`).

In the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) this is the last step of the proof of
`lem:logarithm-walks`: "at a quadruple at which `Γ` is symmetric and positive definite, its
spectrum lies in `(0, ∞)`, and by the spectral decomposition and `eq:logarithm-resolvent` with
`γ = γ_r`, `log(Γ/γ_r) = -∫_0^{γ_r}(x + Γ)^{-1} dx - ∫_{γ_r}^∞((x + Γ)^{-1} - x^{-1}I) dx`".

## Main statements

* `ContinuousLinearMap.IsSymmPosDefOn.isLogOn_integral`: the integral of the resolvents is a
  logarithm (`sorry`; see the implementation notes).

## Implementation notes

The resolvents are given as a function `X` of `x`, integrable on `(0, γ]`, and less `x^{-1}R`
integrable on `(γ, ∞)`, by hypothesis, as in `IsSymmPosDefOn.isInvSqrtOn_integral`: off `V` they
are arbitrary, so that their integrals are not determined by the other hypotheses.  No
idempotence of `R` is assumed: the integrability of `X(x) - x^{-1}R` on `(γ, ∞)` with
`X(x) = R X(x) R` forces `R^3 = R`.

The proof (open) is the one of `IsSymmPosDefOn.isInvSqrtOn_integral`, with another function of the
eigenvalues: on an eigenvector `μ ∈ W ∩ Fix R` of `A` for `t > 0`, `X(x)μ = (x + t)^{-1}μ`
(`IsInverseOn.left_inv`), so that the integral maps `μ` to `log(t/γ)μ`; and the eigenvectors of
`A` in `W ∩ Fix R` span it, `A` being symmetric for the scalar product `re B` there
(`IsRealFormOn`).  Both statements should be proved from one lemma on the integrals of the
resolvents against a weight, by the spectral decomposition.
-/

open MeasureTheory Set
open Function (fixedPoints)

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : E →L[ℂ] E} {V W : Set E}
  {B : LinearMap.BilinForm ℂ E}

/-- **`log(A/γ) = -∫_0^γ (x + A)^{-1} dx - ∫_γ^∞ ((x + A)^{-1} - x^{-1}) dx`** (Core,
`eq:logarithm-resolvent` and the proof of `lem:logarithm-walks`): in finite dimension, for a form
`B` whose real part is a scalar product on the elements of `W` fixed by `R` (`IsRealFormOn`), an
operator `A` symmetric and positive definite there and a number `γ > 0`, if `X(x)` is an inverse
of `x R + A` on a set `V ⊇ W ∩ Fix R` for every `x > 0`, `X` is integrable on `(0, γ]` and
`X(x) - x^{-1}R` is integrable on `(γ, ∞)`, then
`-∫_0^γ X(x) dx - ∫_γ^∞ (X(x) - x^{-1}R) dx` is a logarithm of `γ^{-1}A` on `W ∩ Fix R`. -/
theorem IsSymmPosDefOn.isLogOn_integral [FiniteDimensional ℂ E] (hB : IsRealFormOn R W B)
    {A : E →L[ℂ] E} (hA : IsSymmPosDefOn R W B A) (hWV : W ∩ fixedPoints R ⊆ V) {X : ℝ → E →L[ℂ] E}
    (hX : ∀ x ∈ Ioi (0 : ℝ), IsInverseOn R V ((x : ℂ) • R + A) (X x)) {γ : ℝ} (hγ : 0 < γ)
    (hint₀ : IntegrableOn X (Ioc 0 γ))
    (hint₁ : IntegrableOn (fun x : ℝ ↦ X x - (x : ℂ)⁻¹ • R) (Ioi γ)) :
    IsLogOn R W B ((γ : ℂ)⁻¹ • A)
      (-(∫ x in Ioc 0 γ, X x) - ∫ x in Ioi γ, X x - (x : ℂ)⁻¹ • R) := by
  sorry

end ContinuousLinearMap
