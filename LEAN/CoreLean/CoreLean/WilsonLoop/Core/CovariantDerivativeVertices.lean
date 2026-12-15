import CoreLean.WilsonLoop.Core.BareFamilyCovariance
import CoreLean.WilsonLoop.Core.LaplacianFibreSymbol
import CoreLean.WilsonLoop.Core.VertexCalculus

/-!
# The covariant derivative along `b ↦ e^{ib}` on the bare torus

Supplement `S-eq:vertex-symbols`, `S-lem:naive-continuum` and `S-sec:symbols`, "Symbols"; Core
`def:differences`.  The operators of the cosets of the bare torus are built from the covariant
derivative `D_U` from the `0`-forms to the `1`-forms and its adjoint `D_Uᵀ`, the ghost operator
`D_Uᵀ D_U + P₀` among them.  This file sets up the families `b ↦ D_{e^{ib}}` and
`b ↦ D_{e^{ib}}ᵀ` (`bareMapFamily`) as factors for the calculus of the vertices
(`HasVertexSymbols.comp`):

* at `b = 0` they are the forward and backward differences, whose fibres are their stencil
  symbols `f(p) = (e^{ip_μ} - 1)_μ` and `f(p)^*` on every torus (`forwardDifferenceSymbol`,
  `backwardDifferenceSymbol`, `isTorusSymbolOf_blochFibre_extendHom_covariantDerivative_one`,
  `isTorusSymbolOf_blochFibre_extendHom_adjoint_covariantDerivative_one`);
* the ghost family is `b ↦ D_{e^{ib}}ᵀ D_{e^{ib}} + P₀` (`bareGhostFamily_eq`).

The vertices of first and second order of `b ↦ D_{e^{ib}}` and of `b ↦ D_{e^{ib}}ᵀ` have
explicit symbols, trigonometric polynomials in the momenta with no singular points
(`hasVertexSymbols_bareCovariantDerivativeFamily`,
`hasVertexSymbols_bareAdjointCovariantDerivativeFamily`).  With
`(D_U λ)_μ(x) = Ad(U_μ(x)) λ(x + e_μ) - λ(x)` and `U_μ(x) = e^{i b_μ(x)}`, the parts of order
`1` and `2` in `b` at the bond `(μ, x)` are `⁅X, ·⁆ = i ad X` (`extendAd`) and its square, times
the shift by `e_μ`; read on the Bloch waves of `p'` at the plane waves of `p`, this gives
`e^{ip'_ν} ⁅X, ·⁆` on the component `ν` for `D`, and `-e^{-i(p'_ν + p_ν)} ⁅X, ·⁆` from the
component `ν` for `Dᵀ`.  These two statements are not proved here: their parts of order `1` and
`2` in `b` are bond-local stencils modulated by the plane wave, whose fibres are products of
symbols at `p'` and `p' + p` (`blochFibre_stencilOp_comp_modulationOp_comp_stencilOp_planeWave`).

## Main definitions

* `extendAd hG X`: `⁅X, ·⁆ = i ad X` on `𝔤^c`, the complex extension of the bracket of `𝔤`.
* `forwardDifferenceSymbol hG p`, `backwardDifferenceSymbol hG p`: the symbols of `D(1)` and
  `D(1)ᵀ`.

## Main statements

* `bareGhostFamily_eq`: the ghost family is the composite of the two families plus `P₀`.
* `hasVertexSymbols_bareCovariantDerivativeFamily`,
  `hasVertexSymbols_bareAdjointCovariantDerivativeFamily`: the symbols of the vertices of
  `b ↦ D_{e^{ib}}` and of `b ↦ D_{e^{ib}}ᵀ` (**sorried**).
* `hasVertexSymbols_bareGhostFamily_of`: the vertices of the ghost family have the symbols of the
  Leibniz rules (`HasVertexSymbols.comp`) if those of `b ↦ D_{e^{ib}}` and of `b ↦ D_{e^{ib}}ᵀ`
  have the symbols `s` and `t`.

## Implementation notes

The phases of the Bloch waves and of the plane waves are taken at the sites, not at the midpoints
of the bonds as in the source (see `HasVertexSymbols`): the symbols differ from the source's by
the phases `e^{±ip_μ/2}`, `e^{±ip'_μ/2}`.

## References

* Supplement `S-eq:vertex-symbols`, `S-lem:naive-continuum` and its proof ("Trigonometric
  polynomials"), `S-sec:symbols`; Core `def:differences`, `def:group`(i).
-/

open Filter Function Representation CoreLean.MomentumSymbols
open scoped Topology Real

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup
open scoped LieSpace

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The families and their covariance -/

section Family

variable {K : ℕ} [NeZero K]

/-- **The family of the covariant derivative on the bare torus**: `b ↦ D_{e^{ib}}`, from the
`0`-forms to the `1`-forms (`bareMapFamily`, Core `def:differences`). -/
abbrev bareCovariantDerivativeFamily :=
  bareMapFamily hG (V := LieSpace.L2 hG (Site K)) (W := LieSpace.L2 hG (Fin 4 × Site K))
    (covariantDerivative hG 1)

/-- **The family of the adjoint of the covariant derivative on the bare torus**:
`b ↦ D_{e^{ib}}ᵀ`, from the `1`-forms to the `0`-forms, upstream's covariant divergence
(`adjoint_covariantDerivative`). -/
abbrev bareAdjointCovariantDerivativeFamily :=
  bareMapFamily hG (V := LieSpace.L2 hG (Fin 4 × Site K)) (W := LieSpace.L2 hG (Site K))
    fun U ↦ (covariantDerivative hG 1 U).adjoint

omit [NeZero N] in
/-- **The ghost family is `b ↦ D_{e^{ib}}ᵀ D_{e^{ib}} + P₀`**, the composite of the families of
the covariant derivative and of its adjoint plus the projection onto the coset of `ℤψ_q`, which
does not depend on `b` (`cosetGhostOperator`). -/
theorem bareGhostFamily_eq (q : Site K) :
    bareGhostFamily hG q = fun b ↦
      (bareAdjointCovariantDerivativeFamily hG b).comp
          (bareCovariantDerivativeFamily hG b) +
        LinearMap.toContinuousLinearMap ((siteTranslationRep (AddMonoidHom.id (Site K)) hG
          ).realBlochProj (planeWave q) ((planeWave q).blochPair 0)) := by
  funext b
  ext f
  rfl

end Family

/-! ### The families at `b = 0` -/

section Zero

omit [NeZero N] in
/-- **The symbol of the covariant derivative at `U = 1`** (Core `def:differences`): the symbol
`f(p) = (e^{ip_μ} - 1)_μ` of the forward difference `(Dλ)_μ(x) = λ(x + e_μ) - λ(x)`
(`scalarStencilSymbol_unitShift_d0Coeff`), from the functions on the one-point cell of the sites
to those on the cell `Fin 4 × Unit` of the bonds. -/
def forwardDifferenceSymbol (p : EuclideanSpace ℝ (Fin 4)) :
    (Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG) :=
  stencilSymbol (unitShift 1)
    (fun r i' i ↦ d0Coeff r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)) p ∘ₗ
      LinearMap.funLeft ℂ (G.lieCSubmodule hG) Prod.snd

omit [NeZero N] in
/-- **The symbol of the adjoint of the covariant derivative at `U = 1`** (Core `def:differences`):
the symbol `f(p)^*` of the backward difference `(Dᵀ A)(x) = Σ_μ (A_μ(x - e_μ) - A_μ(x))`
(`scalarStencilSymbol_unitShift_ds1Coeff`), from the functions on the cell of the bonds to those
on the one-point cell of the sites. -/
def backwardDifferenceSymbol (p : EuclideanSpace ℝ (Fin 4)) :
    (Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG) :=
  LinearMap.funLeft ℂ (G.lieCSubmodule hG) (fun d : Unit ↦ ((), d)) ∘ₗ
    stencilSymbol (unitShift (-1))
      (fun r i' i ↦ ds1Coeff r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)) p

/-- **The fibres of the covariant derivative at `U = 1` are its stencil symbol** (Core
`def:differences`): the complex extension of `D(1)`, the forward difference
`(Dλ)_μ(x) = λ(x + e_μ) - λ(x)` (`extend_covariantDerivative_one`), has on the labels of the tori
the symbol `f(p') = (e^{ip'_μ} - 1)_μ` (`forwardDifferenceSymbol`) of the stencil, read at the one
component of the `0`-forms. -/
theorem isTorusSymbolOf_blochFibre_extendHom_covariantDerivative_one
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun (K : ℕ+) q' (_ : Site K) ↦
      blochFibre (AddAction.FundamentalChart.self (Site K))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        (planeWave q') ((RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extendHom
          (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
          (covariantDerivative hG 1 (1 : Config N K))))
      fun p' _ ↦ forwardDifferenceSymbol hG p' := by
  let : TopologicalSpace ((Unit × Unit → G.lieCSubmodule hG) →ₗ[ℂ]
    (Fin 4 × Unit → G.lieCSubmodule hG)) := moduleTopology ℂ _
  have : IsModuleTopology ℂ ((Unit × Unit → G.lieCSubmodule hG) →ₗ[ℂ]
    (Fin 4 × Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd ℂ ((Unit × Unit → G.lieCSubmodule hG) →ₗ[ℂ]
    (Fin 4 × Unit → G.lieCSubmodule hG))
  have := IsModuleTopology.toContinuousSMul ℂ ((Unit × Unit → G.lieCSubmodule hG) →ₗ[ℂ]
    (Fin 4 × Unit → G.lieCSubmodule hG))
  have hT (K : ℕ+) : (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extendHom
      (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (covariantDerivative hG 1 (1 : Config N K)) =
      stencilOp (fun r i ↦ (unitShift 1 r i : ZMod K))
        (fun r i' i ↦ d0Coeff r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)) ∘ₗ
        LinearMap.funLeft ℂ _ Prod.snd := by
    rw [← Complex.ofReal_one, extend_covariantDerivative_one, inv_one, one_smul]
    rfl
  have key := (hasFibreSymbol_stencilOp atTop (K := fun K : ℕ+ ↦ (K : ℕ)) (unitShift 1)
    fun r i' i ↦ d0Coeff r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)).comp_funLeft_snd
  refine (HasFibreSymbol.isTorusSymbolOf key (fun ℓ hℓ p ↦ ?_) ?_).congr
    (fun K _ _ ↦ by rw [hT]) fun _ _ ↦ rfl
  · rw [stencilSymbol_add_of_mem_cubicLattice _ _ _ hℓ]
  · set L : ((Unit × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) →ₗ[ℂ]
        ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) :=
      LinearMap.lcomp ℂ _ (LinearMap.funLeft ℂ (G.lieCSubmodule hG) Prod.snd)
    have := IsModuleTopology.toContinuousAdd ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))
    have := IsModuleTopology.toContinuousSMul ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))
    exact ((IsModuleTopology.continuous_of_linearMap L).comp (continuous_stencilSymbol
      (unitShift 1) fun r i' i ↦ d0Coeff r i' i • LinearMap.id)).continuousOn

/-- **The fibres of the adjoint of the covariant derivative at `U = 1` are its stencil symbol**
(Core `def:differences`): the complex extension of `D(1)ᵀ`, the backward difference
`(Dᵀ A)(x) = Σ_μ (A_μ(x - e_μ) - A_μ(x))` (`extendHom_adjoint_covariantDerivative_one`), has on
the labels of the tori the symbol `f(p')^*` (`backwardDifferenceSymbol`) of the stencil, read at
the one component of the `0`-forms. -/
theorem isTorusSymbolOf_blochFibre_extendHom_adjoint_covariantDerivative_one
    [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun (K : ℕ+) q' (_ : Site K) ↦
      blochFibre ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        (AddAction.FundamentalChart.self (Site K))
        (planeWave q') ((RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2).extendHom
          (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2)
          (covariantDerivative hG (1 : ℂ) (1 : Config N K)).adjoint))
      fun p' _ ↦ backwardDifferenceSymbol hG p' := by
  let : TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ]
    (Unit × Unit → G.lieCSubmodule hG)) := moduleTopology ℂ _
  have : IsModuleTopology ℂ ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ]
    (Unit × Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd ℂ ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ]
    (Unit × Unit → G.lieCSubmodule hG))
  have := IsModuleTopology.toContinuousSMul ℂ ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ]
    (Unit × Unit → G.lieCSubmodule hG))
  have hT (K : ℕ+) : (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2).extendHom
      (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2)
      (covariantDerivative hG (1 : ℂ) (1 : Config N K)).adjoint =
      LinearMap.funLeft ℂ _ (fun x : Site K ↦ ((), x)) ∘ₗ
        stencilOp (fun r i ↦ (unitShift (-1) r i : ZMod K))
          (fun r i' i ↦ ds1Coeff r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)) := by
    rw [← Complex.ofReal_one, extendHom_adjoint_covariantDerivative_one, inv_one, one_smul]
    rfl
  have key := (hasFibreSymbol_stencilOp atTop (K := fun K : ℕ+ ↦ (K : ℕ)) (unitShift (-1))
    fun r i' i ↦ ds1Coeff r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)).funLeft_comp ()
  refine (HasFibreSymbol.isTorusSymbolOf key (fun ℓ hℓ p ↦ ?_) ?_).congr
    (fun K _ _ ↦ by rw [hT]) fun _ _ ↦ rfl
  · rw [stencilSymbol_add_of_mem_cubicLattice _ _ _ hℓ]
  · set L : ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit × Unit → G.lieCSubmodule hG)) →ₗ[ℂ]
        ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) :=
      LinearMap.llcomp ℂ _ _ _ (LinearMap.funLeft ℂ (G.lieCSubmodule hG) fun d : Unit ↦ ((), d))
    have := IsModuleTopology.toContinuousAdd ℂ
      ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))
    have := IsModuleTopology.toContinuousSMul ℂ
      ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))
    exact ((IsModuleTopology.continuous_of_linearMap L).comp (continuous_stencilSymbol
      (unitShift (-1)) fun r i' i ↦ ds1Coeff r i' i • LinearMap.id)).continuousOn

end Zero

/-! ### The bracket on `𝔤^c` -/

section Bracket

omit [NeZero N] in
/-- **The bracket with `X ∈ 𝔤` on `𝔤^c`**: the complex extension of `⁅X, ·⁆`, which is
`i ad X = i [X, ·]` in the Hermitian convention (`val_lie`; Core `def:group`(i)).  It is the
derivative `d/dt Ad(e^{itX})` at `t = 0`, the vertex of first order of `Ad(U)` at `U = e^{ib}`. -/
def extendAd (X : LieSpace hG) : Module.End ℂ (G.lieCSubmodule hG) :=
  (LieSpace.realForm hG).extend (LieAlgebra.ad ℝ (LieSpace hG) X)

omit [NeZero N] in
@[simp]
theorem extendAd_realForm_incl (X Y : LieSpace hG) :
    extendAd hG X ((LieSpace.realForm hG).incl Y) = (LieSpace.realForm hG).incl ⁅X, Y⁆ :=
  RealForm.extend_incl _ _ _

end Bracket

/-! ### The vertices -/

section Vertices

/-- **The vertices of the covariant derivative have explicit symbols** (Supplement
`S-eq:vertex-symbols`, `S-lem:naive-continuum` and its proof, "Trigonometric polynomials"; Core
`def:differences`): the vertices of first and second order of `b ↦ D_{e^{ib}}`, from the
`0`-forms to the `1`-forms, at the plane waves of `q`, have on the labels of the tori the symbols
* `s₁(p', p)_ν[X] = s₁'(p', p)_ν[X] = e^{ip'_ν} ⁅X, ·⁆` into the component `ν`;
* `s₂(p', p)_{μν}[X] = δ_{μν} e^{ip'_μ} ⁅X, ⁅X, ·⁆⁆` into the component `μ`,

with `⁅X, ·⁆ = i ad X` on `𝔤^c` (`extendAd`): trigonometric polynomials with no singular points,
independent of `K` and of `p`.

`(D_U λ)_μ(x) = Ad(U_μ(x)) λ(x + e_μ) - λ(x)` and `U_μ(x) = e^{i b_μ(x)}`, so the parts of order
`1` and `2` in the field `X 𝟙_{(ν, y)}` are `⁅X, λ(y + e_ν)⁆` and `⁅X, ⁅X, λ(y + e_ν)⁆⁆` at the
bond `(ν, y)`.  At the plane wave `w(ν', y) = δ_{νν'} e^{ip·y}` the first is
`(V λ)_ν(x) = e^{ip·x} ⁅X, λ(x + e_ν)⁆`, and on the Bloch wave `λ(x) = e^{ip'·x} v` its value at
`x = 0` is `e^{ip'_ν} ⁅X, v⁆`; at the conjugate plane wave the phase `e^{-ip·x}` is `1` at `x = 0`.
The vertex of second order at `w̄_μ`, `w_ν` sees `|e^{ip·y}|² = 1` at the bonds of direction
`μ = ν`.

**Sorried**: the derivatives of `b ↦ Ad(e^{i b_μ(x)})` and the stencil form of the vertices are not
formalised. -/
theorem hasVertexSymbols_bareCovariantDerivativeFamily
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))] :
    HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K _ ↦ bareCovariantDerivativeFamily hG (K := K))
      (fun p' _ ν X ↦ Complex.exp (Complex.I * (p' ν : ℂ)) •
        (LinearMap.single ℂ (fun _ : Fin 4 × Unit ↦ G.lieCSubmodule hG) (ν, ()) ∘ₗ
          extendAd hG X ∘ₗ LinearMap.proj ()))
      (fun p' _ μ X ↦ Complex.exp (Complex.I * (p' μ : ℂ)) •
        (LinearMap.single ℂ (fun _ : Fin 4 × Unit ↦ G.lieCSubmodule hG) (μ, ()) ∘ₗ
          extendAd hG X ∘ₗ LinearMap.proj ()))
      (fun p' _ μ ν X ↦ if μ = ν then Complex.exp (Complex.I * (p' μ : ℂ)) •
        (LinearMap.single ℂ (fun _ : Fin 4 × Unit ↦ G.lieCSubmodule hG) (μ, ()) ∘ₗ
          extendAd hG X ∘ₗ extendAd hG X ∘ₗ LinearMap.proj ()) else 0) := by
  -- The planned proof: the vertices are bond-local stencils modulated by the plane wave.
  have _ :=
    @blochFibre_stencilOp_comp_modulationOp_comp_stencilOp_planeWave.{0, 0, 0, 0, 0, 0, 0, 0}
  sorry

/-- **The vertices of the covariant derivative have symbols**
(`hasVertexSymbols_bareCovariantDerivativeFamily`). -/
theorem exists_hasVertexSymbols_bareCovariantDerivativeFamily
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))] :
    ∃ s₁ s₁' s₂, HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K _ ↦ bareCovariantDerivativeFamily hG (K := K)) s₁ s₁' s₂ :=
  ⟨_, _, _, hasVertexSymbols_bareCovariantDerivativeFamily hG⟩

/-- **The vertices of the adjoint of the covariant derivative have explicit symbols** (Supplement
`S-eq:vertex-symbols`, `S-lem:naive-continuum` and its proof, "Trigonometric polynomials"; Core
`def:differences`): the vertices of first and second order of `b ↦ D_{e^{ib}}ᵀ`, from the
`1`-forms to the `0`-forms, at the plane waves of `q`, have on the labels of the tori the symbols
* `t₁(p', p)_ν[X] = -e^{-i(p'_ν + p_ν)} ⁅X, ·⁆` from the component `ν`;
* `t₁'(p', p)_μ[X] = -e^{i(p_μ - p'_μ)} ⁅X, ·⁆` from the component `μ`;
* `t₂(p', p)_{μν}[X] = δ_{μν} e^{-ip'_μ} ⁅X, ⁅X, ·⁆⁆` from the component `μ`,

with `⁅X, ·⁆ = i ad X` on `𝔤^c` (`extendAd`): trigonometric polynomials with no singular points,
independent of `K`.

`(D_Uᵀ A)(x) = Σ_μ (Ad(U_μ(x - e_μ))⁻¹ A_μ(x - e_μ) - A_μ(x))` (`adjoint_covariantDerivative`), and
`Ad(e^{ib})⁻¹ = Ad(e^{-ib})`, so the parts of order `1` and `2` in the field `X 𝟙_{(ν, y)}` are
`-⁅X, A_ν(y)⁆` and `⁅X, ⁅X, A_ν(y)⁆⁆` at the site `y + e_ν`.  At the plane wave of `q` and on the
Bloch wave `A(ν, x) = e^{ip'·x} v_ν`, the value at `x = 0` carries the phase
`e^{ip·(-e_ν)} e^{ip'·(-e_ν)}`; at the conjugate plane wave `e^{-ip·(-e_μ)} e^{ip'·(-e_μ)}`.

**Sorried**: as for `hasVertexSymbols_bareCovariantDerivativeFamily`. -/
theorem hasVertexSymbols_bareAdjointCovariantDerivativeFamily
    [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))] :
    HasVertexSymbols
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K _ ↦ bareAdjointCovariantDerivativeFamily hG (K := K))
      (fun p' p ν X ↦ -(Complex.exp (-(Complex.I * ((p' ν + p ν : ℝ) : ℂ))) •
        (LinearMap.single ℂ (fun _ : Unit ↦ G.lieCSubmodule hG) () ∘ₗ extendAd hG X ∘ₗ
          LinearMap.proj (ν, ()))))
      (fun p' p μ X ↦ -(Complex.exp (Complex.I * ((p μ - p' μ : ℝ) : ℂ)) •
        (LinearMap.single ℂ (fun _ : Unit ↦ G.lieCSubmodule hG) () ∘ₗ extendAd hG X ∘ₗ
          LinearMap.proj (μ, ()))))
      (fun p' _ μ ν X ↦ if μ = ν then Complex.exp (-(Complex.I * (p' μ : ℂ))) •
        (LinearMap.single ℂ (fun _ : Unit ↦ G.lieCSubmodule hG) () ∘ₗ extendAd hG X ∘ₗ
          extendAd hG X ∘ₗ LinearMap.proj (μ, ())) else 0) := by
  -- The planned proof: as for `hasVertexSymbols_bareCovariantDerivativeFamily`.
  have _ :=
    @blochFibre_stencilOp_comp_modulationOp_comp_stencilOp_planeWave.{0, 0, 0, 0, 0, 0, 0, 0}
  sorry

/-- **The vertices of the adjoint of the covariant derivative have symbols**
(`hasVertexSymbols_bareAdjointCovariantDerivativeFamily`). -/
theorem exists_hasVertexSymbols_bareAdjointCovariantDerivativeFamily
    [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))] :
    ∃ t₁ t₁' t₂, HasVertexSymbols
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K _ ↦ bareAdjointCovariantDerivativeFamily hG (K := K)) t₁ t₁' t₂ :=
  ⟨_, _, _, hasVertexSymbols_bareAdjointCovariantDerivativeFamily hG⟩

/-- **The vertices of the ghost family have the symbols of the Leibniz rules** (Supplement
`S-eq:vertex-symbols`; `S-sec:symbols`, "Symbols"): the ghost family is
`b ↦ D_{e^{ib}}ᵀ D_{e^{ib}} + P₀` (`bareGhostFamily_eq`), whose vertices are `D₁ᵀ D₀ + D₀ᵀ D₁` and
`D₂ᵀ D₀ + D₁ᵀ D₁ + D₁ᵀ D₁ + D₀ᵀ D₂` in the polarised form (`HasVertexSymbols.comp`,
`HasVertexSymbols.add_const`).  If the vertices of `b ↦ D_{e^{ib}}` and of `b ↦ D_{e^{ib}}ᵀ` have
the symbols `s` and `t`, those of the ghost family are
* `t₁(p', p) f(p') + f(p' + p)^* s₁(p', p)` at the plane waves;
* `t₁'(p', p) f(p') + f(p' - p)^* s₁'(p', p)` at the conjugate plane waves;
* `t₂(p', p) f(p') + t₁'(p' + p, p) s₁(p', p) + t₁(p' - p, p) s₁'(p', p) + f(p')^* s₂(p', p)`
  for the vertices of second order,

with `f` and `f^*` the symbols of the differences at `U = 1` (`forwardDifferenceSymbol`,
`backwardDifferenceSymbol`). -/
theorem hasVertexSymbols_bareGhostFamily_of
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace hG →
      (Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace hG →
      (Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)}
    {t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace hG →
      (Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)}
    {t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace hG →
      (Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)}
    (hD : HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K _ ↦ bareCovariantDerivativeFamily hG (K := K)) s₁ s₁' s₂)
    (hDt : HasVertexSymbols
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K _ ↦ bareAdjointCovariantDerivativeFamily hG (K := K)) t₁ t₁' t₂) :
    HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareGhostFamily hG (K := K) q)
      (fun p' p ν X ↦ t₁ p' p ν X ∘ₗ forwardDifferenceSymbol hG p' +
        backwardDifferenceSymbol hG (p' + p) ∘ₗ s₁ p' p ν X)
      (fun p' p μ X ↦ t₁' p' p μ X ∘ₗ forwardDifferenceSymbol hG p' +
        backwardDifferenceSymbol hG (p' - p) ∘ₗ s₁' p' p μ X)
      (fun p' p μ ν X ↦ t₂ p' p μ ν X ∘ₗ forwardDifferenceSymbol hG p' +
        t₁' (p' + p) p μ X ∘ₗ s₁ p' p ν X + t₁ (p' - p) p ν X ∘ₗ s₁' p' p μ X +
          backwardDifferenceSymbol hG p' ∘ₗ s₂ p' p μ ν X) := by
  -- the families are analytic at `b = 0`
  have hD₀ (K : ℕ+) : AnalyticAt ℝ (bareCovariantDerivativeFamily hG (K := K)) 0 :=
    analyticAt_toContinuousLinearMap_iff.2 fun f ↦ analyticAt_covariantDerivative_apply hG 1
      (fun σ w ↦ analyticAt_expField_apply hG 1 σ w 0) f
  have hDt₀ (K : ℕ+) : AnalyticAt ℝ (bareAdjointCovariantDerivativeFamily hG (K := K)) 0 :=
    analyticAt_toContinuousLinearMap_iff.2
      (AnalyticAt.linearMap_adjoint (analyticAt_toContinuousLinearMap_iff.1 (hD₀ K)))
  have hf₀ : IsTorusSymbolOf {0} (fun (K : ℕ+) q' (_ : Site K) ↦
      blochFibre (AddAction.FundamentalChart.self (Site K))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (planeWave q')
        ((RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extendHom
          (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
          (bareCovariantDerivativeFamily hG (K := K) 0).toLinearMap))
      fun p' _ ↦ forwardDifferenceSymbol hG p' :=
    (isTorusSymbolOf_blochFibre_extendHom_covariantDerivative_one hG).congr
      (fun K _ _ ↦ by rw [bareCovariantDerivativeFamily, bareMapFamily_zero]; rfl) fun _ _ ↦ rfl
  have hg₀ : IsTorusSymbolOf {0} (fun (K : ℕ+) q' (_ : Site K) ↦
      blochFibre ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        (AddAction.FundamentalChart.self (Site K)) (planeWave q')
        ((RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extendHom
          (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
          (bareAdjointCovariantDerivativeFamily hG (K := K) 0).toLinearMap))
      fun p' _ ↦ backwardDifferenceSymbol hG p' :=
    (isTorusSymbolOf_blochFibre_extendHom_adjoint_covariantDerivative_one hG).congr
      (fun K _ _ ↦ by rw [bareAdjointCovariantDerivativeFamily, bareMapFamily_zero]; rfl)
      fun _ _ ↦ rfl
  have h := (hD.comp (fun K ↦ isComplexification_siteTranslationRep_id hG (K := K))
    (fun K ↦ isComplexification_bondTranslationRep_id hG (K := K))
    (fun K _ ↦ (isTranslationCovariant_covariantDerivative hG
      (AddMonoidHom.id (Site K)) 1).isCovariantNear_bareMapFamily hG)
    (fun K _ ↦ (hD₀ K).contDiffAt) (fun K _ ↦ (hDt₀ K).contDiffAt) hf₀ hg₀ hDt).add_const
      fun K q ↦ LinearMap.toContinuousLinearMap
        ((siteTranslationRep (AddMonoidHom.id (Site K)) hG).realBlochProj (planeWave q)
          ((planeWave q).blochPair 0))
  have hfam : (fun (K : ℕ+) (q : Site K) ↦ bareGhostFamily hG q) = fun (K : ℕ+) (q : Site K) b ↦
      (bareAdjointCovariantDerivativeFamily hG b).comp (bareCovariantDerivativeFamily hG b) +
        LinearMap.toContinuousLinearMap ((siteTranslationRep (AddMonoidHom.id (Site K)) hG
          ).realBlochProj (planeWave q) ((planeWave q).blochPair 0)) :=
    funext fun _ ↦ funext fun q ↦ bareGhostFamily_eq hG q
  rw [hfam]
  exact h

end Vertices

end CoreLean.WilsonLoop
