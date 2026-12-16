import CoreLean.WilsonLoop.Core.VertexSymbols
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Weak

/-!
# Smooth symbols of families and of their vertices

Supplement `S-lem:naive-continuum` ("The symbols `v¹` and `v²` are trigonometric polynomials in
`(ℓ/2, ξ/2)`") and `S-lem:infrared`, last assertion: the symbols of the vertices of the local
operators are smooth in the momenta, so that the integrals with one propagator are smooth in the
external momentum.  This file gives the predicate that the four symbols of a family
(`VertexSymbols`) are `C^n` in the momenta, and its closure under the operations on the symbols,
as `Core/VertexSymbolsContinuous.lean` does for continuity.

## Main definitions

* `VertexSymbols.IsContDiff n σ`: the symbol at `0` and the symbols of the vertices are weakly
  `C^n` in the momenta (`WeaklyContDiff`): every `ℂ`-linear form of them is `C^n`.

## Main statements

* `VertexSymbols.IsContDiff.add`, `.neg`, `.sub`, `.comp`, `isContDiff_const`, `.withSymbolZero`,
  `.of_le`: the `C^n` symbols are closed under the operations on the symbols, except the inverses,
  whose symbols at `0` are singular.

## Implementation notes

The values of the symbols are linear maps between the cells, which carry no norm; at the use sites
the cells are `𝔤^c`-valued, with the `L²` operator norm of the matrices as a scoped instance only.
The smoothness is therefore that of every linear form (`WeaklyContDiff`), which on
finite-dimensional spaces is the smoothness for any norm (`weaklyContDiff_iff_contDiff`) and implies
the continuity for the module topology (`VertexSymbols.IsContDiff.isContinuous`), and the closure
under composites asks for finite-dimensional cells, as `VertexSymbols.IsContinuous.comp` does.
-/

open scoped ContDiff

noncomputable section

namespace CoreLean.WilsonLoop

namespace VertexSymbols

variable {E D V' D' W' D'' U' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U'] {n m : WithTop ℕ∞}

/-- **The symbols are `C^n` in the momenta** (Supplement `S-lem:naive-continuum`, "trigonometric
polynomials"): the symbol `f₀(p')` at `b = 0` and the symbols `s₁(p', p)`, `s₁'(p', p)`,
`s₂(p', p)` of the vertices are weakly `C^n` functions of the momenta (`WeaklyContDiff`), jointly
in `(p', p)`.  The symbols of the local operators (`D`, `Dᵀ`, `𝐇` at `U = 1`) are trigonometric
polynomials and have this property for every `n`; their inverses do not. -/
structure IsContDiff (n : WithTop ℕ∞) (σ : VertexSymbols E D V' D' W') : Prop where
  /-- The symbol `f₀(p')` at `b = 0` is weakly `C^n` in `p'`. -/
  weaklyContDiff_f₀ : WeaklyContDiff ℂ n σ.f₀
  /-- The symbols `s₁(p', p)` of the vertices of first order at the plane waves are jointly
  weakly `C^n` in `(p', p)`, for each direction `ν` and each `X : E`. -/
  weaklyContDiff_s₁ (ν : Fin 4) (X : E) :
    WeaklyContDiff ℂ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      σ.s₁ x.1 x.2 ν X
  /-- The symbols `s₁'(p', p)` of the vertices of first order at the conjugate plane waves are
  jointly weakly `C^n` in `(p', p)`, for each direction `μ` and each `X : E`. -/
  weaklyContDiff_s₁' (μ : Fin 4) (X : E) :
    WeaklyContDiff ℂ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      σ.s₁' x.1 x.2 μ X
  /-- The symbols `s₂(p', p)` of the vertices of second order are jointly weakly `C^n` in
  `(p', p)`, for each pair of directions `μ`, `ν` and each `X : E`. -/
  weaklyContDiff_s₂ (μ ν : Fin 4) (X : E) :
    WeaklyContDiff ℂ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      σ.s₂ x.1 x.2 μ ν X

namespace IsContDiff

variable {σ σ' : VertexSymbols E D V' D' W'} {τ : VertexSymbols E D' W' D'' U'}

theorem of_le (hσ : σ.IsContDiff n) (h : m ≤ n) : σ.IsContDiff m where
  weaklyContDiff_f₀ := hσ.weaklyContDiff_f₀.of_le h
  weaklyContDiff_s₁ ν X := (hσ.weaklyContDiff_s₁ ν X).of_le h
  weaklyContDiff_s₁' μ X := (hσ.weaklyContDiff_s₁' μ X).of_le h
  weaklyContDiff_s₂ μ ν X := (hσ.weaklyContDiff_s₂ μ ν X).of_le h

theorem zero : (0 : VertexSymbols E D V' D' W').IsContDiff n where
  weaklyContDiff_f₀ := weaklyContDiff_const 0
  weaklyContDiff_s₁ _ _ := weaklyContDiff_const 0
  weaklyContDiff_s₁' _ _ := weaklyContDiff_const 0
  weaklyContDiff_s₂ _ _ _ := weaklyContDiff_const 0

theorem add (hσ : σ.IsContDiff n) (hσ' : σ'.IsContDiff n) : (σ + σ').IsContDiff n where
  weaklyContDiff_f₀ := hσ.weaklyContDiff_f₀.add hσ'.weaklyContDiff_f₀
  weaklyContDiff_s₁ ν X := (hσ.weaklyContDiff_s₁ ν X).add (hσ'.weaklyContDiff_s₁ ν X)
  weaklyContDiff_s₁' μ X := (hσ.weaklyContDiff_s₁' μ X).add (hσ'.weaklyContDiff_s₁' μ X)
  weaklyContDiff_s₂ μ ν X := (hσ.weaklyContDiff_s₂ μ ν X).add (hσ'.weaklyContDiff_s₂ μ ν X)

theorem neg (hσ : σ.IsContDiff n) : (-σ).IsContDiff n where
  weaklyContDiff_f₀ := hσ.weaklyContDiff_f₀.neg
  weaklyContDiff_s₁ ν X := (hσ.weaklyContDiff_s₁ ν X).neg
  weaklyContDiff_s₁' μ X := (hσ.weaklyContDiff_s₁' μ X).neg
  weaklyContDiff_s₂ μ ν X := (hσ.weaklyContDiff_s₂ μ ν X).neg

theorem sub (hσ : σ.IsContDiff n) (hσ' : σ'.IsContDiff n) : (σ - σ').IsContDiff n where
  weaklyContDiff_f₀ := hσ.weaklyContDiff_f₀.sub hσ'.weaklyContDiff_f₀
  weaklyContDiff_s₁ ν X := (hσ.weaklyContDiff_s₁ ν X).sub (hσ'.weaklyContDiff_s₁ ν X)
  weaklyContDiff_s₁' μ X := (hσ.weaklyContDiff_s₁' μ X).sub (hσ'.weaklyContDiff_s₁' μ X)
  weaklyContDiff_s₂ μ ν X := (hσ.weaklyContDiff_s₂ μ ν X).sub (hσ'.weaklyContDiff_s₂ μ ν X)

/-- The symbols of a constant family are `C^n` if its symbol at `0` is. -/
theorem _root_.CoreLean.WilsonLoop.VertexSymbols.isContDiff_const
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')} (hc : WeaklyContDiff ℂ n c₀) :
    (const c₀ : VertexSymbols E D V' D' W').IsContDiff n where
  weaklyContDiff_f₀ := hc
  weaklyContDiff_s₁ _ _ := weaklyContDiff_const 0
  weaklyContDiff_s₁' _ _ := weaklyContDiff_const 0
  weaklyContDiff_s₂ _ _ _ := weaklyContDiff_const 0

theorem withSymbolZero (hσ : σ.IsContDiff n)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')} (hg : WeaklyContDiff ℂ n g₀) :
    (σ.withSymbolZero g₀).IsContDiff n where
  weaklyContDiff_f₀ := hg
  weaklyContDiff_s₁ := hσ.weaklyContDiff_s₁
  weaklyContDiff_s₁' := hσ.weaklyContDiff_s₁'
  weaklyContDiff_s₂ := hσ.weaklyContDiff_s₂

/-- **The symbols of a composite of families with `C^n` symbols are `C^n`**: the Leibniz rules of
`VertexSymbols.comp` are sums of composites of `C^n` symbols at the momenta `p'`, `p' + p` and
`p' - p` (`WeaklyContDiff.linearMap_comp`). -/
theorem comp [Finite D'] [Finite D''] [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U']
    (hτ : τ.IsContDiff n) (hσ : σ.IsContDiff n) : (τ.comp σ).IsContDiff n := by
  have hf₀ := hσ.weaklyContDiff_f₀.comp_contDiff
    (contDiff_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 4)) (F := EuclideanSpace ℝ (Fin 4)))
  refine ⟨hτ.weaklyContDiff_f₀.linearMap_comp hσ.weaklyContDiff_f₀, fun ν X ↦ ?_,
    fun μ X ↦ ?_, fun μ ν X ↦ ?_⟩
  · exact ((hτ.weaklyContDiff_s₁ ν X).linearMap_comp hf₀).add
      ((hτ.weaklyContDiff_f₀.comp_contDiff (contDiff_fst.add contDiff_snd)).linearMap_comp
        (hσ.weaklyContDiff_s₁ ν X))
  · exact ((hτ.weaklyContDiff_s₁' μ X).linearMap_comp hf₀).add
      ((hτ.weaklyContDiff_f₀.comp_contDiff (contDiff_fst.sub contDiff_snd)).linearMap_comp
        (hσ.weaklyContDiff_s₁' μ X))
  · have h₁ := (hτ.weaklyContDiff_s₁' μ X).comp_contDiff
      ((contDiff_fst.add contDiff_snd).prodMk contDiff_snd)
    have h₂ := (hτ.weaklyContDiff_s₁ ν X).comp_contDiff
      ((contDiff_fst.sub contDiff_snd).prodMk contDiff_snd)
    exact ((((hτ.weaklyContDiff_s₂ μ ν X).linearMap_comp hf₀).add
      (h₁.linearMap_comp (hσ.weaklyContDiff_s₁ ν X))).add
      (h₂.linearMap_comp (hσ.weaklyContDiff_s₁' μ X))).add
      ((hτ.weaklyContDiff_f₀.comp_contDiff contDiff_fst).linearMap_comp
        (hσ.weaklyContDiff_s₂ μ ν X))

end IsContDiff

end VertexSymbols

end CoreLean.WilsonLoop
