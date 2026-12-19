import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# The derivative through a split surjection

For a continuous linear map `T : E →L[𝕜] F` with a continuous linear right inverse `S`
(`T ∘ S = id`), a function `g : F → G` is differentiable at `T x` if and only if `g ∘ T` is
differentiable at `x` (`g` is `g ∘ T` composed with the affine map `y ↦ S y + (x - S (T x))`), so
the chain rule `D(g ∘ T)(x) = Dg(T x) ∘ T` holds with no differentiability of `g`: both sides are
the junk value `0` together.  Mathlib has this for continuous linear equivalences
(`ContinuousLinearEquiv.comp_right_fderiv`).  A Mathlib candidate, for
`Mathlib/Analysis/Calculus/FDeriv/Comp.lean`.

## Main statements

* `ContinuousLinearMap.differentiableAt_comp_iff_of_rightInverse`
* `ContinuousLinearMap.fderiv_comp_of_rightInverse`
-/

namespace ContinuousLinearMap

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {T : E →L[𝕜] F} {S : F →L[𝕜] E}

/-- **Differentiability through a split surjection**: if `T ∘ S = id`, then `g ∘ T` is
differentiable at `x` if and only if `g` is differentiable at `T x`. -/
theorem differentiableAt_comp_iff_of_rightInverse (hTS : ∀ y, T (S y) = y) {g : F → G}
    {x : E} : DifferentiableAt 𝕜 (g ∘ T) x ↔ DifferentiableAt 𝕜 g (T x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp x T.differentiableAt⟩
  have e : g = (g ∘ T) ∘ fun y ↦ S y + (x - S (T x)) := funext fun y ↦ by
    simp [hTS]
  rw [e]
  exact DifferentiableAt.comp (T x) (by simpa using h) (S.differentiableAt.add_const _)

/-- **The derivative through a split surjection**: if `T ∘ S = id`, then
`D(g ∘ T)(x) = Dg(T x) ∘ T`, whether or not `g` is differentiable at `T x`. -/
theorem fderiv_comp_of_rightInverse (hTS : ∀ y, T (S y) = y) (g : F → G) (x : E) :
    fderiv 𝕜 (g ∘ T) x = (fderiv 𝕜 g (T x)).comp T := by
  by_cases hg : DifferentiableAt 𝕜 g (T x)
  · rw [fderiv_comp x hg T.differentiableAt, T.fderiv]
  · rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt
      ((differentiableAt_comp_iff_of_rightInverse hTS).not.2 hg), zero_comp]

end ContinuousLinearMap
