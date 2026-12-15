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
  symbols `f(p) = (e^{ip_μ} - 1)_μ` and `f(p)^*` on every torus
  (`isTorusSymbolOf_blochFibre_extendHom_covariantDerivative_one`,
  `isTorusSymbolOf_blochFibre_extendHom_adjoint_covariantDerivative_one`);
* the family of the adjoints of an analytic family is analytic
  (`analyticAt_bareMapFamily_adjoint`);
* the ghost family is `b ↦ D_{e^{ib}}ᵀ D_{e^{ib}} + P₀` (`bareGhostFamily_eq`).

The vertices of first and second order of `b ↦ D_{e^{ib}}` and of `b ↦ D_{e^{ib}}ᵀ` have symbols
(`exists_hasVertexSymbols_bareCovariantDerivativeFamily`,
`exists_hasVertexSymbols_bareAdjointCovariantDerivativeFamily`): their parts of order `1` and `2`
in `b` are bond-local stencils modulated by the plane wave, whose fibres are products of symbols
at `p'` and `p' + p` (`blochFibre_stencilOp_comp_modulationOp_comp_stencilOp_planeWave`).  These
two statements are not proved here.

## Main statements

* `bareGhostFamily_eq`: the ghost family is the composite of the two families plus `P₀`.
* `exists_hasVertexSymbols_bareGhostFamily_of`: the vertices of the ghost family have symbols if
  those of `b ↦ D_{e^{ib}}` and of `b ↦ D_{e^{ib}}ᵀ` do (`HasVertexSymbols.comp`).

## References

* Supplement `S-eq:vertex-symbols`, `S-lem:naive-continuum`, `S-sec:symbols`; Core
  `def:differences`.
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

omit [NeZero N] in
/-- **The family of the adjoints of the maps of an analytic family is analytic**: the adjoint is a
real linear isometry of the operators. -/
theorem analyticAt_bareMapFamily_adjoint {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : Config N K → V →ₗ[ℝ] W} (hA : AnalyticAt ℝ (bareMapFamily hG A) 0) :
    AnalyticAt ℝ (bareMapFamily hG fun U ↦ (A U).adjoint) 0 := by
  set L := AddMonoidHom.toRealLinearMap
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := W)).toLinearEquiv.toAddMonoidHom
    ContinuousLinearMap.adjoint.isometry.continuous
  have h : bareMapFamily hG (fun U ↦ (A U).adjoint) = L ∘ bareMapFamily hG A :=
    funext fun _ ↦ LinearMap.adjoint_toContinuousLinearMap _
  rw [h]
  exact (L.analyticAt _).comp hA

end Family

/-! ### The families at `b = 0` -/

section Zero

/-- **The fibres of the covariant derivative at `U = 1` are its stencil symbol** (Core
`def:differences`): the complex extension of `D(1)`, the forward difference
`(Dλ)_μ(x) = λ(x + e_μ) - λ(x)` (`extend_covariantDerivative_one`), has on the labels of the tori
the symbol `f(p') = (e^{ip'_μ} - 1)_μ` (`scalarStencilSymbol_unitShift_d0Coeff`) of the stencil,
read at the one component of the `0`-forms. -/
theorem isTorusSymbolOf_blochFibre_extendHom_covariantDerivative_one
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun (K : ℕ+) q' (_ : Site K) ↦
      blochFibre (AddAction.FundamentalChart.self (Site K))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        (planeWave q') ((RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extendHom
          (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
          (covariantDerivative hG 1 (1 : Config N K))))
      fun p' _ ↦ stencilSymbol (unitShift 1)
        (fun r i' i ↦ d0Coeff r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)) p' ∘ₗ
          LinearMap.funLeft ℂ (G.lieCSubmodule hG) Prod.snd := by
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
the labels of the tori the symbol `f(p')^*` (`scalarStencilSymbol_unitShift_ds1Coeff`) of the
stencil, read at the one component of the `0`-forms. -/
theorem isTorusSymbolOf_blochFibre_extendHom_adjoint_covariantDerivative_one
    [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun (K : ℕ+) q' (_ : Site K) ↦
      blochFibre ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        (AddAction.FundamentalChart.self (Site K))
        (planeWave q') ((RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2).extendHom
          (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2)
          (covariantDerivative hG (1 : ℂ) (1 : Config N K)).adjoint))
      fun p' _ ↦ LinearMap.funLeft ℂ (G.lieCSubmodule hG) (fun d : Unit ↦ ((), d)) ∘ₗ
        stencilSymbol (unitShift (-1))
          (fun r i' i ↦ ds1Coeff r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)) p' := by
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

/-! ### The vertices -/

section Vertices

variable
  [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
  [IsModuleTopology ℂ ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
  [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
  [IsModuleTopology ℂ ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]

/-- **The vertices of the covariant derivative have symbols** (Supplement `S-eq:vertex-symbols`
and `S-lem:naive-continuum`: "The symbols `v¹` and `v²` are trigonometric polynomials in
`(ℓ/2, ξ/2)`"; Core `def:differences`): the vertices of first and second order of
`b ↦ D_{e^{ib}}`, from the `0`-forms to the `1`-forms, at the plane waves of `q` have, on the labels
of the tori, symbols in the momenta, independent of `K` (`HasVertexSymbols`).

`(D_U λ)_μ(x) = Ad(U_μ(x)) λ(x + e_μ) - λ(x)` and `U_μ(x) = e^{i b_μ(x)}`, so the parts of order
`1` and `2` in `b` are `Ad(e^{iX})` to first and second order at the bond `(μ, x)` times the
shift by `e_μ`: stencils modulated by the plane wave of `q`, whose fibres are products of
symbols at `p'` and `p' + p` (`blochFibre_stencilOp_comp_modulationOp_comp_stencilOp_planeWave`).

**Sorried**: the derivatives of `b ↦ Ad(e^{i b_μ(x)})` and the stencil form of the vertices are not
formalised. -/
theorem exists_hasVertexSymbols_bareCovariantDerivativeFamily :
    ∃ s₁ s₁' s₂, HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K _ ↦ bareCovariantDerivativeFamily hG (K := K)) s₁ s₁' s₂ := by
  have _ :=
    @blochFibre_stencilOp_comp_modulationOp_comp_stencilOp_planeWave.{0, 0, 0, 0, 0, 0, 0, 0}
  sorry

/-- **The vertices of the adjoint of the covariant derivative have symbols** (Supplement
`S-eq:vertex-symbols`, `S-lem:naive-continuum`; Core `def:differences`): the vertices of first and
second order of `b ↦ D_{e^{ib}}ᵀ`, from the `1`-forms to the `0`-forms, at the plane waves of `q`
have, on the labels of the tori, symbols in the momenta, independent of `K`
(`HasVertexSymbols`).  `(D_Uᵀ A)(x) = Σ_μ Ad(U_μ(x - e_μ))⁻¹ A_μ(x - e_μ) - A_μ(x)`
(`adjoint_covariantDerivative`), a stencil modulated by the plane wave to each order in `b`.

**Sorried**: as for `exists_hasVertexSymbols_bareCovariantDerivativeFamily`. -/
theorem exists_hasVertexSymbols_bareAdjointCovariantDerivativeFamily :
    ∃ s₁ s₁' s₂, HasVertexSymbols
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K _ ↦ bareAdjointCovariantDerivativeFamily hG (K := K))
      s₁ s₁' s₂ := by
  have _ :=
    @blochFibre_stencilOp_comp_modulationOp_comp_stencilOp_planeWave.{0, 0, 0, 0, 0, 0, 0, 0}
  sorry

/-- **The vertices of the ghost family have symbols if those of the covariant derivative and of
its adjoint do** (Supplement `S-eq:vertex-symbols`; `S-sec:symbols`, "Symbols"): the ghost family
is `b ↦ D_{e^{ib}}ᵀ D_{e^{ib}} + P₀` (`bareGhostFamily_eq`), whose vertices are
`D₁ᵀ D₀ + D₀ᵀ D₁` and `D₂ᵀ D₀ + D₁ᵀ D₁ + D₁ᵀ D₁ + D₀ᵀ D₂` in the polarised form
(`HasVertexSymbols.comp`, `HasVertexSymbols.add_const`), the factors at `b = 0` having the
stencil symbols of the differences. -/
theorem exists_hasVertexSymbols_bareGhostFamily_of
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    (hD : ∃ s₁ s₁' s₂, HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K _ ↦ bareCovariantDerivativeFamily hG (K := K)) s₁ s₁' s₂)
    (hDt : ∃ t₁ t₁' t₂, HasVertexSymbols
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K _ ↦ bareAdjointCovariantDerivativeFamily hG (K := K))
      t₁ t₁' t₂) :
    ∃ s₁ s₁' s₂, HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareGhostFamily hG (K := K) q) s₁ s₁' s₂ := by
  obtain ⟨s₁, s₁', s₂, hs⟩ := hD
  obtain ⟨t₁, t₁', t₂, ht⟩ := hDt
  -- the families are analytic at `b = 0`
  have hD₀ (K : ℕ+) : AnalyticAt ℝ (bareCovariantDerivativeFamily hG (K := K)) 0 :=
    analyticAt_toContinuousLinearMap_iff.2 fun f ↦ analyticAt_covariantDerivative_apply hG 1
      (fun σ w ↦ analyticAt_expField_apply hG 1 σ w 0) f
  have hf₀ : IsTorusSymbolOf {0} (fun (K : ℕ+) q' (_ : Site K) ↦
      blochFibre (AddAction.FundamentalChart.self (Site K))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (planeWave q')
        ((RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extendHom
          (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
          (bareCovariantDerivativeFamily hG (K := K) 0).toLinearMap)) _ :=
    (isTorusSymbolOf_blochFibre_extendHom_covariantDerivative_one hG).congr
      (fun K _ _ ↦ by rw [bareCovariantDerivativeFamily, bareMapFamily_zero]; rfl) fun _ _ ↦ rfl
  have hg₀ : IsTorusSymbolOf {0} (fun (K : ℕ+) q' (_ : Site K) ↦
      blochFibre ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        (AddAction.FundamentalChart.self (Site K)) (planeWave q')
        ((RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extendHom
          (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
          (bareAdjointCovariantDerivativeFamily hG (K := K) 0).toLinearMap)) _ :=
    (isTorusSymbolOf_blochFibre_extendHom_adjoint_covariantDerivative_one hG).congr
      (fun K _ _ ↦ by rw [bareAdjointCovariantDerivativeFamily, bareMapFamily_zero]; rfl)
      fun _ _ ↦ rfl
  have h := (hs.comp (fun K ↦ isComplexification_siteTranslationRep_id hG (K := K))
    (fun K ↦ isComplexification_bondTranslationRep_id hG (K := K))
    (fun K _ g ↦ .of_forall ((isTranslationCovariant_covariantDerivative hG
      (AddMonoidHom.id (Site K)) 1).bareMapFamily_translation hG g))
    (fun K _ ↦ (hD₀ K).contDiffAt)
    (fun K _ ↦ (analyticAt_bareMapFamily_adjoint hG (hD₀ K)).contDiffAt)
    hf₀ hg₀ ht).add_const fun K q ↦ LinearMap.toContinuousLinearMap
      ((siteTranslationRep (AddMonoidHom.id (Site K)) hG).realBlochProj (planeWave q)
        ((planeWave q).blochPair 0))
  have hfam : (fun (K : ℕ+) (q : Site K) ↦ bareGhostFamily hG q) = fun (K : ℕ+) (q : Site K) b ↦
      (bareAdjointCovariantDerivativeFamily hG b).comp (bareCovariantDerivativeFamily hG b) +
        LinearMap.toContinuousLinearMap ((siteTranslationRep (AddMonoidHom.id (Site K)) hG
          ).realBlochProj (planeWave q) ((planeWave q).blochPair 0)) :=
    funext fun _ ↦ funext fun q ↦ bareGhostFamily_eq hG q
  rw [hfam]
  exact ⟨_, _, _, h⟩

end Vertices

end CoreLean.WilsonLoop
