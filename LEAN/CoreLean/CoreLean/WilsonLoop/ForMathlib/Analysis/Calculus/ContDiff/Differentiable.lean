import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Differentiability near a point of a function of class `Cⁿ` at the point

A function of class `C¹` at `x` is differentiable on a neighbourhood of `x`
(`ContDiffAt.eventually_differentiableAt`), and the derivative of a function of class `C²` at `x`
is differentiable at `x` (`ContDiffAt.differentiableAt_fderiv`).  These are the two facts used to
compute a second derivative `D²f(x)` by the chain rule, for instance as a mixed partial
derivative.  Mathlib candidates, for `Mathlib/Analysis/Calculus/ContDiff/Comp.lean`.
-/

open Filter
open scoped Topology

namespace ContDiffAt

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E} {n : WithTop ℕ∞}

/-- A function of class `Cⁿ`, `n ≠ 0`, at `x` is differentiable on a neighbourhood of `x` (the
hypothesis of `ContDiffAt.differentiableAt`). -/
theorem eventually_differentiableAt (hf : ContDiffAt 𝕜 n f x) (hn : n ≠ 0) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y :=
  ((hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)).eventually (by simp)).mono
    fun _ hy ↦ hy.differentiableAt one_ne_zero

/-- The derivative of a function of class `Cⁿ`, `n ≥ 2`, at `x` is differentiable at `x`. -/
theorem differentiableAt_fderiv (hf : ContDiffAt 𝕜 n f x) (hn : 2 ≤ n) :
    DifferentiableAt 𝕜 (fderiv 𝕜 f) x :=
  ((hf.of_le hn).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

end ContDiffAt
