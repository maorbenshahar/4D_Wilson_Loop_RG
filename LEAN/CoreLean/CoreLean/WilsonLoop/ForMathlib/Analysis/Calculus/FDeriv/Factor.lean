import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# The derivatives of two functions which factor through each other

If `f = f' ∘ T` and `f' = f ∘ T'` with continuous linear maps `T`, `T'`, then
`Df(0) = Df'(0) ∘ T`, whether or not the functions are differentiable at `0`: if `f'` is
differentiable at `0` this is the chain rule, and otherwise neither is (`f' = f ∘ T'`), and both
derivatives vanish.  This is how a function of the values of its argument on a finite set (a
local function on a lattice) has the same derivative on all the spaces which hold that set: the
two functions read the same data through the restriction maps `T` and `T'`.

## Main statements

* `fderiv_eq_comp_of_factors`: `Df(0) = Df'(0) ∘ T`.
-/

variable {𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The derivatives at `0` of two functions which factor through each other**: if
`f = f' ∘ T` and `f' = f ∘ T'` with continuous linear maps `T`, `T'`, then `Df(0) = Df'(0) ∘ T`,
also when `f'`, and so `f`, is not differentiable at `0`. -/
theorem fderiv_eq_comp_of_factors {f : E → F} {f' : E' → F} (T : E →L[𝕜] E') (T' : E' →L[𝕜] E)
    (h : ∀ x, f x = f' (T x)) (h' : ∀ x', f' x' = f (T' x')) :
    fderiv 𝕜 f 0 = (fderiv 𝕜 f' 0).comp T := by
  have hf : f = f' ∘ T := funext h
  by_cases hd : DifferentiableAt 𝕜 f' 0
  · rw [hf, fderiv_comp 0 (by rwa [map_zero]) T.differentiableAt, map_zero, T.fderiv]
  · have hd' : ¬ DifferentiableAt 𝕜 f 0 := fun hdf ↦ hd <| by
      rw [show f' = f ∘ T' from funext h']
      exact (by rwa [map_zero]  : DifferentiableAt 𝕜 f (T' 0)).comp 0 T'.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hd', fderiv_zero_of_not_differentiableAt hd,
      ContinuousLinearMap.zero_comp]
