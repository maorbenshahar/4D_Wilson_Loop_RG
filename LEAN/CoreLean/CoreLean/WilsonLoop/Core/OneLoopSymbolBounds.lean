import CoreLean.WilsonLoop.Core.OneLoopSymbol
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.FiniteDimension

/-!
# Bounds of the one-loop integrand from bounds of the propagator and the vertices

Supplement `S-prop:bare-polarisation`, Step 2: the singularities of the one-loop integrand are
counted from those of its factors.  The integrand `oneLoopSymbol s₀ s₁ s₁' s₂` is a trace of
products of the symbols of the propagator `s₀` and of the vertices `s₁`, `s₁'`, `s₂`, so it is
bounded by the products of their operator norms:
`‖𝓜(p', p)‖ ≲ ‖s₀(p')‖ ‖s₂(p', p)‖ + ‖s₀(p')‖ ‖s₁'(p' + p, p)‖ ‖s₀(p' + p)‖ ‖s₁(p', p)‖`.

## Main statements

* `isBigO_oneLoopSymbol`: **the bound of the trace formula** by bounds of its factors, along any
  filter, in the operator norm of the symbols (`LinearMap.toContinuousLinearMap`) and the
  `L²` operator norm of the matrices.

## Implementation notes

The matrices carry the `L²` operator norm (`Matrix.Norms.L2Operator`), as in the statement of the
bound of the bare polarisation; all the norms of the matrices of a fixed size are equivalent, and
the bound is proved entrywise.
-/

open Asymptotics Filter Module
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- A family of matrices is `O(g)` if its entries are (in the `L²` operator norm of the
matrices; all the norms of the matrices of a fixed size are equivalent). -/
theorem _root_.Matrix.isBigO_of_forall_isBigO_apply {𝕜 : Type*} [RCLike 𝕜] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {α F : Type*} [SeminormedAddCommGroup F]
    {l : Filter α} {f : α → Matrix m n 𝕜} {g : α → F}
    (h : ∀ i j, (fun x ↦ f x i j) =O[l] g) : f =O[l] g :=
  (((Matrix.ofLinearEquiv 𝕜).symm.toContinuousLinearEquiv).isBigO_comp_rev f l).trans <|
    isBigO_pi.2 fun i ↦ isBigO_pi.2 fun j ↦ by simpa using h i j

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P W : Type*} [Add P] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- **The bound of the one-loop integrand by the bounds of the propagator and the vertices**
(Supplement `S-prop:bare-polarisation`, Step 2): along a filter on the pairs of momenta
`(p', p) = (x' y, x y)`, if the propagators `s₀(p')` and `s₀(p' + p)` are `O(w₀)` and `O(w₀')`,
and the vertices `s₁(p', p)`, `s₁'(p' + p, p)` and `s₂(p', p)` are `O(w₁)`, `O(w₁')` and `O(w₂)`,
in operator norm, then the integrand `oneLoopSymbol s₀ s₁ s₁' s₂ p' p` is
`O(|w₀ w₂| + |w₀ w₁' w₀' w₁|)`: the tadpole and the bubble. -/
theorem isBigO_oneLoopSymbol {α : Type*} {l : Filter α} {s₀ : P → Module.End ℂ W}
    {s₁ s₁' : P → P → Fin 4 → E → Module.End ℂ W}
    {s₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ W} {x' x : α → P}
    {w₀ w₀' w₁ w₁' w₂ : α → ℝ}
    (h₀ : (fun y ↦ LinearMap.toContinuousLinearMap (s₀ (x' y))) =O[l] w₀)
    (h₀' : (fun y ↦ LinearMap.toContinuousLinearMap (s₀ (x' y + x y))) =O[l] w₀')
    (h₁ : ∀ ν X, (fun y ↦ LinearMap.toContinuousLinearMap (s₁ (x' y) (x y) ν X)) =O[l] w₁)
    (h₁' : ∀ μ X,
      (fun y ↦ LinearMap.toContinuousLinearMap (s₁' (x' y + x y) (x y) μ X)) =O[l] w₁')
    (h₂ : ∀ μ ν X,
      (fun y ↦ LinearMap.toContinuousLinearMap (s₂ (x' y) (x y) μ ν X)) =O[l] w₂) :
    (fun y ↦ oneLoopSymbol s₀ s₁ s₁' s₂ (x' y) (x y)) =O[l]
      fun y ↦ ‖w₀ y * w₂ y‖ + ‖w₀ y * w₁' y * w₀' y * w₁ y‖ := by
  refine Matrix.isBigO_of_forall_isBigO_apply fun μ ν ↦ ?_
  simp only [oneLoopSymbol, Matrix.of_apply]
  refine IsBigO.const_mul_left (IsBigO.fun_sum fun a _ ↦ ?_) _
  set X := stdOrthonormalBasis ℝ E a
  have ht := (LinearMap.isBigO_trace l fun y ↦ s₀ (x' y) * s₂ (x' y) (x y) μ ν X).trans
    (h₀.toContinuousLinearMap_comp (h₂ μ ν X))
  have hb := (LinearMap.isBigO_trace l fun y ↦ s₀ (x' y) * s₁' (x' y + x y) (x y) μ X *
      s₀ (x' y + x y) * s₁ (x' y) (x y) ν X).trans
    (((h₀.toContinuousLinearMap_comp (h₁' μ X)).toContinuousLinearMap_comp
      h₀').toContinuousLinearMap_comp (h₁ ν X))
  simpa only [sub_eq_add_neg] using ht.add_add hb.neg_left

end CoreLean.WilsonLoop
