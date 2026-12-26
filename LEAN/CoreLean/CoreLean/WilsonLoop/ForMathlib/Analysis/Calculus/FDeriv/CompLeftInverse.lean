module

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Derivatives through a continuous linear map with a continuous left inverse

For a continuous linear map `L` with a continuous left inverse `P` (`P ∘L L = id`), the function
`y ↦ L (f y)` is differentiable exactly where `f` is, so that `D(L ∘ f) = L ∘ Df` and
`D²(L ∘ f) = L ∘ D²f` hold at every point, with no hypothesis of differentiability: where `f` is not
differentiable both sides vanish.  The example is the inclusion `ℝ → ℂ`, with the left inverse
`Complex.reCLM`: the second derivative of the complexification of a real function is the
complexification of its second derivative.

## Main statements

* `ContinuousLinearMap.differentiableAt_comp_left_iff_of_comp_eq_id`
* `ContinuousLinearMap.fderiv_comp_left_of_comp_eq_id`
* `ContinuousLinearMap.fderiv_fderiv_comp_left_of_comp_eq_id`
-/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F G : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] (L : F →L[𝕜] G) {P : G →L[𝕜] F}

/-- **A function composed with a continuous linear map with a continuous left inverse is
differentiable exactly where the function is.** -/
theorem differentiableAt_comp_left_iff_of_comp_eq_id (hPL : P.comp L = .id 𝕜 F) {f : E → F}
    {x : E} : DifferentiableAt 𝕜 (fun y ↦ L (f y)) x ↔ DifferentiableAt 𝕜 f x := by
  refine ⟨fun h ↦ ?_, fun h ↦ L.differentiableAt.comp x h⟩
  have := P.differentiableAt.comp x h
  simpa only [Function.comp_def, ← ContinuousLinearMap.comp_apply, hPL, id_apply] using this

/-- **`D(L ∘ f)(x) = L ∘ Df(x)` for a continuous linear map `L` with a continuous left inverse**,
at every point: where `f` is not differentiable, neither is `L ∘ f`
(`differentiableAt_comp_left_iff_of_comp_eq_id`), and both derivatives vanish. -/
theorem fderiv_comp_left_of_comp_eq_id (hPL : P.comp L = .id 𝕜 F) (f : E → F) (x : E) :
    fderiv 𝕜 (fun y ↦ L (f y)) x = L.comp (fderiv 𝕜 f x) := by
  by_cases hf : DifferentiableAt 𝕜 f x
  · exact L.fderiv_comp_left hf
  · rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt
      ((L.differentiableAt_comp_left_iff_of_comp_eq_id hPL).not.2 hf), comp_zero]

/-- **`D²(L ∘ f)(x) = L ∘ D²f(x)` for a continuous linear map `L` with a continuous left
inverse**, at every point: `fderiv_comp_left_of_comp_eq_id` twice, the second time for the map
`A ↦ L ∘L A`, whose left inverse is `B ↦ P ∘L B`.  Unlike
`ContinuousLinearMap.fderiv_fderiv_comp_left`, no smoothness of `f` is assumed. -/
theorem fderiv_fderiv_comp_left_of_comp_eq_id (hPL : P.comp L = .id 𝕜 F) (f : E → F) (x : E) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ L (f y)) x = compL 𝕜 E F G L ∘L fderiv 𝕜 (fderiv 𝕜 f) x := by
  have h : (fderiv 𝕜 fun y ↦ L (f y)) = fun y ↦ compL 𝕜 E F G L (fderiv 𝕜 f y) :=
    funext fun y ↦ L.fderiv_comp_left_of_comp_eq_id hPL f y
  rw [h]
  refine (compL 𝕜 E F G L).fderiv_comp_left_of_comp_eq_id (P := compL 𝕜 E G F P) ?_ _ x
  ext A u
  change P (L (A u)) = A u
  rw [← comp_apply, hPL, id_apply]

end ContinuousLinearMap
