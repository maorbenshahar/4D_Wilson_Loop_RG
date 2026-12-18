import CoreLean.WilsonLoop.Core.VertexSymbolsContinuous

/-!
# Vertices which vanish at zero momenta

Supplement `S-prop:bare-polarisation`, Step 2: "`|(DᵀD)₁| ≤ C(a + a')`, and `|𝐇₁| ≤ C(a + a')`,
because `𝐇₁` is a trigonometric polynomial which vanishes at zero momenta".  A vertex of first
order whose symbol is `C¹` in the momenta and vanishes at `p' = p = 0` is `O(|p'| + |p|)` near zero
momenta: by the mean value theorem, a `C¹` map is `O` of the distance to a point near that point
(`WeaklyContDiff.isBigO_toContinuousLinearMap_sub`).  The bound replaces the bound `O(1)` of the
vertices on the bounded momenta (`VertexSymbols.IsContinuous.isBigO_s₁`) in the bounds of the
one-loop integrand on the inner region `|ℓ| ≲ |ξ|` (Step 3).

## Main definitions

* `VertexSymbols.FirstOrderVanishesAtZero σ`: the vertices `s₁`, `s₁'` of first order of `σ`
  vanish at `p' = p = 0`.

## Main statements

* `VertexSymbols.FirstOrderVanishesAtZero.comp`, `.comp_of_f₀_zero`, `.withSymbolZero`: the
  vanishing passes to composites (the Leibniz rule `VertexSymbols.comp`), in particular to the
  composites of two factors whose symbols vanish at `0`.
* `VertexSymbols.FirstOrderVanishesAtZero.isBigO_s₁`,
  `VertexSymbols.FirstOrderVanishesAtZero.isBigO_s₁'`: along momenta tending to `0`, the vertices
  of first order of `C¹` symbols which vanish at zero momenta are `O(|p'| + |p|)`.

## References

* Supplement `S-prop:bare-polarisation` (Steps 2 and 3).
-/

open Asymptotics Filter
open scoped Topology

namespace CoreLean.WilsonLoop.VertexSymbols

section Algebra

variable {E D V' D' W' D'' U' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U']

/-- **The vertices of first order vanish at zero momenta** (Supplement
`S-prop:bare-polarisation`, Step 2, "`𝐇₁` … vanishes at zero momenta"): `s₁(0, 0)_{νX} = 0` and
`s₁'(0, 0)_{μX} = 0` for all directions and all `X`. -/
structure FirstOrderVanishesAtZero (σ : VertexSymbols E D V' D' W') : Prop where
  /-- The vertices of first order at the plane waves vanish at zero momenta. -/
  s₁ (ν : Fin 4) (X : E) : σ.s₁ 0 0 ν X = 0
  /-- The vertices of first order at the conjugate plane waves vanish at zero momenta. -/
  s₁' (μ : Fin 4) (X : E) : σ.s₁' 0 0 μ X = 0

namespace FirstOrderVanishesAtZero

variable {σ : VertexSymbols E D V' D' W'} {τ : VertexSymbols E D' W' D'' U'}

/-- The vanishing of the vertices does not see the symbol at `0`. -/
theorem withSymbolZero (h : σ.FirstOrderVanishesAtZero)
    (g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')) :
    (σ.withSymbolZero g₀).FirstOrderVanishesAtZero :=
  ⟨h.s₁, h.s₁'⟩

/-- **The vertices of first order of a composite vanish at zero momenta if those of its factors
do**, by the Leibniz rule `(τσ)₁ = τ₁ σ₀ + τ₀ σ₁` (`VertexSymbols.comp`). -/
theorem comp (hτ : τ.FirstOrderVanishesAtZero) (hσ : σ.FirstOrderVanishesAtZero) :
    (τ.comp σ).FirstOrderVanishesAtZero :=
  ⟨fun ν X ↦ by simp [comp_s₁, hτ.s₁, hσ.s₁], fun μ X ↦ by simp [comp_s₁', hτ.s₁', hσ.s₁']⟩

/-- **The vertices of first order of a composite of two factors whose symbols vanish at `0`
vanish at zero momenta**, by the Leibniz rule `(τσ)₁ = τ₁ σ₀ + τ₀ σ₁` (`VertexSymbols.comp`):
the case of `Dᵀ D`, with `D₀(0) = 0` and `D₀ᵀ(0) = 0`. -/
theorem comp_of_f₀_zero (hτ : τ.f₀ 0 = 0) (hσ : σ.f₀ 0 = 0) :
    (τ.comp σ).FirstOrderVanishesAtZero :=
  ⟨fun ν X ↦ by simp [comp_s₁, hτ, hσ], fun μ X ↦ by simp [comp_s₁', hτ, hσ]⟩

end FirstOrderVanishesAtZero

end Algebra

/-! ### The bounds near zero momenta -/

section Bounds

variable {E D V' D' W' : Type*} [Fintype D] [NormedAddCommGroup V'] [NormedSpace ℂ V']
  [FiniteDimensional ℂ V'] [Fintype D'] [NormedAddCommGroup W'] [NormedSpace ℂ W']
  [FiniteDimensional ℂ W'] {σ : VertexSymbols E D V' D' W'} {n : WithTop ℕ∞}
  {α : Type*} {l : Filter α} {x' x : α → EuclideanSpace ℝ (Fin 4)}

/-- The distance of `(p', p)` to `(0, 0)` is at most `|p'| + |p|`. -/
private theorem isBigO_prodMk_sub_zero :
    (fun y ↦ (x' y, x y) - (0, 0)) =O[l] fun y ↦ ‖x' y‖ + ‖x y‖ :=
  isBigO_of_le l fun y ↦ by
    rw [Prod.mk_zero_zero, sub_zero, Real.norm_of_nonneg (by positivity)]
    exact norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (norm_nonneg _),
      le_add_of_nonneg_left (norm_nonneg _)⟩

namespace FirstOrderVanishesAtZero

/-- **A vertex of first order which vanishes at zero momenta is `O(|p'| + |p|)`** (Supplement
`S-prop:bare-polarisation`, Step 2: `|𝐇₁| ≤ C(a + a')`, `|(DᵀD)₁| ≤ C(a + a')`): along momenta
`p' = x'`, `p = x` tending to `0`, a weakly `C¹` symbol `s₁` with `s₁(0, 0) = 0` is
`O(|p'| + |p|)` in operator norm (`WeaklyContDiff.isBigO_toContinuousLinearMap_of_eq_zero`). -/
theorem isBigO_s₁ (h : σ.FirstOrderVanishesAtZero) (hσ : σ.IsContDiff n) (hn : n ≠ 0) (ν : Fin 4)
    (X : E) (hx' : Tendsto x' l (𝓝 0)) (hx : Tendsto x l (𝓝 0)) :
    (fun y ↦ LinearMap.toContinuousLinearMap (σ.s₁ (x' y) (x y) ν X)) =O[l]
      fun y ↦ ‖x' y‖ + ‖x y‖ :=
  ((hσ.weaklyContDiff_s₁ ν X).isBigO_toContinuousLinearMap_of_eq_zero hn (h.s₁ ν X)
    (hx'.prodMk_nhds hx)).trans isBigO_prodMk_sub_zero

/-- The twin of `isBigO_s₁` for the vertices of first order at the conjugate plane waves. -/
theorem isBigO_s₁' (h : σ.FirstOrderVanishesAtZero) (hσ : σ.IsContDiff n) (hn : n ≠ 0) (μ : Fin 4)
    (X : E) (hx' : Tendsto x' l (𝓝 0)) (hx : Tendsto x l (𝓝 0)) :
    (fun y ↦ LinearMap.toContinuousLinearMap (σ.s₁' (x' y) (x y) μ X)) =O[l]
      fun y ↦ ‖x' y‖ + ‖x y‖ :=
  ((hσ.weaklyContDiff_s₁' μ X).isBigO_toContinuousLinearMap_of_eq_zero hn (h.s₁' μ X)
    (hx'.prodMk_nhds hx)).trans isBigO_prodMk_sub_zero

end FirstOrderVanishesAtZero

end Bounds

end CoreLean.WilsonLoop.VertexSymbols
