import CoreLean.WilsonLoop.Core.VertexSymbols
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.FiniteDimension

/-!
# Continuous symbols of families and of their vertices

Supplement `S-prop:bare-polarisation`, Step 2: the symbols of the vertices of the Feynman gauge
and ghost families are trigonometric polynomials in the momenta, hence bounded, and the
singularities of the one-loop integrands come from their propagators alone.  This file gives the
predicate that the four symbols of a family (`VertexSymbols`) are continuous functions of the
momenta in operator norm, its closure under the operations on the symbols, and the bounds it gives
on compact sets of momenta.

## Main definitions

* `VertexSymbols.IsContinuous σ`: the symbol at `0` and the symbols of the vertices are continuous
  in the momenta, in operator norm (`LinearMap.toContinuousLinearMap`).

## Main statements

* `VertexSymbols.IsContinuous.add`, `.neg`, `.sub`, `.comp`, `isContinuous_const`,
  `.withSymbolZero`: the continuous symbols are closed under the operations on the symbols, except
  the inverses, whose symbols at `0` are singular.
* `VertexSymbols.IsContinuous.isBigO_s₁`, `.isBigO_s₁'`, `.isBigO_s₂`, `.isBigO_f₀`: on a set of
  momenta mapped into a compact set, the symbols are `O(1)`.

## Implementation notes

The functions `D → V'` on a finite cell carry the sup norm of the normed space `V'`, and the
symbols, linear maps between finite-dimensional spaces, are read as continuous linear maps with
the operator norm.

The statements carry the additive structure of the normed space `V'`.  For symbols on a space
whose norm is a scoped instance, such as `𝔤^c` with the `L²` operator norm of the matrices, the
sum of two symbols is checked against that of the definitions by the kernel slowly; there the
sum is taken componentwise (`isContinuous_bareFeynmanGaugeSymbols`).
-/

open Asymptotics Filter Set

noncomputable section

namespace CoreLean.WilsonLoop

namespace VertexSymbols

variable {E D V' D' W' D'' U' : Type*} [Fintype D] [NormedAddCommGroup V'] [NormedSpace ℂ V']
  [FiniteDimensional ℂ V'] [NormedAddCommGroup W'] [NormedSpace ℂ W'] [NormedAddCommGroup U']
  [NormedSpace ℂ U']

/-- **The symbols are continuous in the momenta** (Supplement `S-prop:bare-polarisation`, Step 2):
the symbol `f₀(p')` at `0` and the symbols `s₁(p', p)`, `s₁'(p', p)`, `s₂(p', p)` of the vertices
are continuous functions of the momenta, jointly in `(p', p)`, in operator norm.  The symbols of
the local operators (`D`, `Dᵀ`, `𝐇` at `U = 1`) are trigonometric polynomials and have this
property; their inverses do not. -/
structure IsContinuous (σ : VertexSymbols E D V' D' W') : Prop where
  /-- The symbol `f₀(p')` at `b = 0` is continuous in `p'`, in operator norm. -/
  continuous_f₀ : Continuous fun p' ↦ LinearMap.toContinuousLinearMap (σ.f₀ p')
  /-- The symbols `s₁(p', p)` of the vertices of first order at the plane waves are jointly
  continuous in `(p', p)`, in operator norm, for each direction `ν` and each `X : E`. -/
  continuous_s₁ (ν : Fin 4) (X : E) :
    Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      LinearMap.toContinuousLinearMap (σ.s₁ x.1 x.2 ν X)
  /-- The symbols `s₁'(p', p)` of the vertices of first order at the conjugate plane waves are
  jointly continuous in `(p', p)`, in operator norm, for each direction `μ` and each `X : E`. -/
  continuous_s₁' (μ : Fin 4) (X : E) :
    Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      LinearMap.toContinuousLinearMap (σ.s₁' x.1 x.2 μ X)
  /-- The symbols `s₂(p', p)` of the vertices of second order are jointly continuous in
  `(p', p)`, in operator norm, for each pair of directions `μ`, `ν` and each `X : E`. -/
  continuous_s₂ (μ ν : Fin 4) (X : E) :
    Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      LinearMap.toContinuousLinearMap (σ.s₂ x.1 x.2 μ ν X)

namespace IsContinuous

variable {σ σ' : VertexSymbols E D V' D' W'} {τ : VertexSymbols E D' W' D'' U'}

theorem zero : (0 : VertexSymbols E D V' D' W').IsContinuous where
  continuous_f₀ := by simpa using continuous_const
  continuous_s₁ _ _ := by simpa using continuous_const
  continuous_s₁' _ _ := by simpa using continuous_const
  continuous_s₂ _ _ _ := by simpa using continuous_const

theorem add (hσ : σ.IsContinuous) (hσ' : σ'.IsContinuous) : (σ + σ').IsContinuous where
  continuous_f₀ := by simpa using hσ.continuous_f₀.fun_add hσ'.continuous_f₀
  continuous_s₁ ν X := by simpa using (hσ.continuous_s₁ ν X).fun_add (hσ'.continuous_s₁ ν X)
  continuous_s₁' μ X := by simpa using (hσ.continuous_s₁' μ X).fun_add (hσ'.continuous_s₁' μ X)
  continuous_s₂ μ ν X := by simpa using (hσ.continuous_s₂ μ ν X).fun_add (hσ'.continuous_s₂ μ ν X)

theorem neg (hσ : σ.IsContinuous) : (-σ).IsContinuous where
  continuous_f₀ := by simpa using hσ.continuous_f₀.fun_neg
  continuous_s₁ ν X := by simpa using (hσ.continuous_s₁ ν X).fun_neg
  continuous_s₁' μ X := by simpa using (hσ.continuous_s₁' μ X).fun_neg
  continuous_s₂ μ ν X := by simpa using (hσ.continuous_s₂ μ ν X).fun_neg

theorem sub (hσ : σ.IsContinuous) (hσ' : σ'.IsContinuous) : (σ - σ').IsContinuous := by
  simpa only [sub_eq_add_neg] using hσ.add hσ'.neg

/-- The symbols of a constant family are continuous if its symbol at `0` is. -/
theorem _root_.CoreLean.WilsonLoop.VertexSymbols.isContinuous_const
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hc : Continuous fun p' ↦ LinearMap.toContinuousLinearMap (c₀ p')) :
    (const c₀ : VertexSymbols E D V' D' W').IsContinuous where
  continuous_f₀ := hc
  continuous_s₁ _ _ := by simpa using continuous_const
  continuous_s₁' _ _ := by simpa using continuous_const
  continuous_s₂ _ _ _ := by simpa using continuous_const

theorem withSymbolZero (hσ : σ.IsContinuous)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hg : Continuous fun p' ↦ LinearMap.toContinuousLinearMap (g₀ p')) :
    (σ.withSymbolZero g₀).IsContinuous where
  continuous_f₀ := hg
  continuous_s₁ := hσ.continuous_s₁
  continuous_s₁' := hσ.continuous_s₁'
  continuous_s₂ := hσ.continuous_s₂

/-- **The symbols of a composite of families with continuous symbols are continuous**: the Leibniz
rules of `VertexSymbols.comp` are sums of composites of continuous symbols at the momenta `p'`,
`p' + p` and `p' - p`. -/
theorem comp [Fintype D'] [Finite D''] [FiniteDimensional ℂ W'] (hτ : τ.IsContinuous)
    (hσ : σ.IsContinuous) : (τ.comp σ).IsContinuous := by
  have := Fintype.ofFinite D''
  have hf₀ := hσ.continuous_f₀.comp
    (continuous_fst (X := EuclideanSpace ℝ (Fin 4)) (Y := EuclideanSpace ℝ (Fin 4)))
  refine ⟨by simpa using hτ.continuous_f₀.clm_comp hσ.continuous_f₀, fun ν X ↦ ?_, fun μ X ↦ ?_,
    fun μ ν X ↦ ?_⟩
  · simpa using ((hτ.continuous_s₁ ν X).clm_comp hf₀).fun_add
      ((hτ.continuous_f₀.comp (continuous_fst.add continuous_snd)).clm_comp
        (hσ.continuous_s₁ ν X))
  · simpa using ((hτ.continuous_s₁' μ X).clm_comp hf₀).fun_add
      ((hτ.continuous_f₀.comp (continuous_fst.sub continuous_snd)).clm_comp
        (hσ.continuous_s₁' μ X))
  · have h₁ := (hτ.continuous_s₁' μ X).comp ((continuous_fst.add continuous_snd).prodMk
      continuous_snd)
    have h₂ := (hτ.continuous_s₁ ν X).comp ((continuous_fst.sub continuous_snd).prodMk
      continuous_snd)
    simpa using ((((hτ.continuous_s₂ μ ν X).clm_comp hf₀).fun_add
      (h₁.clm_comp (hσ.continuous_s₁ ν X))).fun_add (h₂.clm_comp (hσ.continuous_s₁' μ X))).fun_add
      ((hτ.continuous_f₀.comp continuous_fst).clm_comp (hσ.continuous_s₂ μ ν X))

/-! ### Bounds on compact sets -/

variable [Fintype D'] {α : Type*} {s : Set α}

/-- On a set of pairs of momenta mapped into a compact set, the symbol at `0` is `O(1)`. -/
theorem isBigO_f₀ (hσ : σ.IsContinuous) {x' : α → EuclideanSpace ℝ (Fin 4)}
    {K : Set (EuclideanSpace ℝ (Fin 4))} (hK : IsCompact K) (hx : MapsTo x' s K) :
    (fun y ↦ LinearMap.toContinuousLinearMap (σ.f₀ (x' y))) =O[𝓟 s] fun _ ↦ (1 : ℝ) :=
  hσ.continuous_f₀.isBigO_one_of_mapsTo hK hx

/-- On a set of pairs of momenta mapped into a compact set, the symbols of the vertices of first
order at the plane waves are `O(1)`. -/
theorem isBigO_s₁ (hσ : σ.IsContinuous) (ν : Fin 4) (X : E)
    {x : α → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    {K : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))} (hK : IsCompact K)
    (hx : MapsTo x s K) :
    (fun y ↦ LinearMap.toContinuousLinearMap (σ.s₁ (x y).1 (x y).2 ν X)) =O[𝓟 s]
      fun _ ↦ (1 : ℝ) :=
  (hσ.continuous_s₁ ν X).isBigO_one_of_mapsTo hK hx

/-- On a set of pairs of momenta mapped into a compact set, the symbols of the vertices of first
order at the conjugate plane waves are `O(1)`. -/
theorem isBigO_s₁' (hσ : σ.IsContinuous) (μ : Fin 4) (X : E)
    {x : α → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    {K : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))} (hK : IsCompact K)
    (hx : MapsTo x s K) :
    (fun y ↦ LinearMap.toContinuousLinearMap (σ.s₁' (x y).1 (x y).2 μ X)) =O[𝓟 s]
      fun _ ↦ (1 : ℝ) :=
  (hσ.continuous_s₁' μ X).isBigO_one_of_mapsTo hK hx

/-- On a set of pairs of momenta mapped into a compact set, the symbols of the vertices of second
order are `O(1)`. -/
theorem isBigO_s₂ (hσ : σ.IsContinuous) (μ ν : Fin 4) (X : E)
    {x : α → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    {K : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))} (hK : IsCompact K)
    (hx : MapsTo x s K) :
    (fun y ↦ LinearMap.toContinuousLinearMap (σ.s₂ (x y).1 (x y).2 μ ν X)) =O[𝓟 s]
      fun _ ↦ (1 : ℝ) :=
  (hσ.continuous_s₂ μ ν X).isBigO_one_of_mapsTo hK hx

end IsContinuous

end VertexSymbols

end CoreLean.WilsonLoop
