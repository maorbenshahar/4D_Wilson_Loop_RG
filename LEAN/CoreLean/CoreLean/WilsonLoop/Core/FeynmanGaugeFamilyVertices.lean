import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFamilies
import CoreLean.WilsonLoop.Core.HessianBondStencil
import CoreLean.WilsonLoop.Core.VertexCalculusAdd

/-!
# The vertices of the Feynman gauge family

Supplement `S-prop:bare-polarisation` (Step 2), `S-eq:vertex-symbols` and `S-lem:naive-continuum`
("Trigonometric polynomials"); `S-sec:symbols`, "Symbols".  The Feynman gauge family of the bare
functional is `b ↦ 𝐇(e^{ib}) + D_{e^{ib}} D_{e^{ib}}ᵀ + Q₀` (`cosetFeynmanGaugeOperator`), with
`Q₀` independent of `b` (`bareFeynmanGaugeFamily_eq`).  Its vertices are those of the level
Hessian, whose symbols are those of its bond-local stencil
(`hasVertexSymbols_bareLevelHessianFamily`), plus those of `D Dᵀ`, given by the Leibniz rules from
the vertices of `D` and `Dᵀ` (`IsVertexFamily.comp`); `Q₀` has no vertices
(`HasVertexSymbols.add_const`).

## Main statements

* `bareFeynmanGaugeFamily_eq`: the Feynman gauge family is `𝐇 + D Dᵀ + Q₀`.
* `hasVertexSymbols_bareFeynmanGaugeFamily_of`: the symbols of its vertices from those of `D` and
  `Dᵀ`.
* `hasVertexSymbols_bareFeynmanGaugeFamily`: its vertices have explicit symbols, trigonometric
  polynomials in the momenta.

## References

* Supplement `S-prop:bare-polarisation`, `S-eq:vertex-symbols`, `S-lem:naive-continuum`,
  `S-sec:symbols` ("Symbols").
-/

open Filter Function Representation CoreLean.MomentumSymbols
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The vertices -/

section Vertices

/-- **The Feynman gauge family is `b ↦ 𝐇(e^{ib}) + D_{e^{ib}} D_{e^{ib}}ᵀ + Q₀`**, the level
Hessian plus the composite of the families of the adjoint of the covariant derivative and of the
covariant derivative, plus the projection onto the coset of `ℤψ_q`, which does not depend on `b`
(`cosetFeynmanGaugeOperator`). -/
theorem bareFeynmanGaugeFamily_eq {K : ℕ} [NeZero K] (q : Site K) :
    bareFeynmanGaugeFamily hG q = fun b ↦
      bareLevelHessianFamily hG b +
          (bareCovariantDerivativeFamily hG b).comp (bareAdjointCovariantDerivativeFamily hG b) +
        LinearMap.toContinuousLinearMap ((bondTranslationRep (AddMonoidHom.id (Site K)) hG
          ).realBlochProj (planeWave q) ((planeWave q).blochPair 0)) := by
  funext b
  ext f
  rfl

/-- **The fibres of the Hessian at `U = 1` are its symbol** (Core `def:hessian`): on the labels
of the tori the fibres of the complex extension of `𝐇(1)` are `hessianSymbol` at the momenta
(`hasFibreSymbol_extend_levelHessian_one`), a stencil symbol, periodic and continuous. -/
theorem isTorusSymbolOf_blochFibre_extend_levelHessian_one
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun (K : ℕ+) q' (_ : Site K) ↦
      blochFibre ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (planeWave q')
        ((RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extend
          (levelHessian hG (1 : Config N K))))
      fun p' _ ↦ hessianSymbol hG p' := by
  have := IsModuleTopology.toContinuousAdd ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))
  refine HasFibreSymbol.isTorusSymbolOf (hasFibreSymbol_extend_levelHessian_one hG atTop)
    (fun ℓ hℓ p ↦ ?_) ?_
  · rw [hessianSymbol, hessianSymbol, stencilSymbol_add_of_mem_cubicLattice _ _ _ hℓ]
  · exact (continuous_stencilSymbol hessShift
      fun r i' i ↦ hessCoeff r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)).continuousOn

/-- **The family `b ↦ 𝐇(e^{ib})` is a vertex family** (`IsVertexFamily`): it is covariant under
the translations (`isTranslationCovariant_levelHessian`), of every class at `0`
(`contDiffAt_bareLevelHessianFamily`), its symbol at `0` is `hessianSymbol`
(`isTorusSymbolOf_blochFibre_extend_levelHessian_one`), and its vertices have the symbols of its
bond-local stencil (`hasVertexSymbols_bareLevelHessianFamily`). -/
theorem isVertexFamily_bareLevelHessianFamily
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsVertexFamily (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K _ ↦ bareLevelHessianFamily hG (K := K)) (hessianSymbol hG)
      (fun p' p ν X ↦ bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
        levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG)
        p' p ν X)
      (fun p' p μ X ↦ bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
        levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG)
        p' (-p) μ X)
      (fun p' p μ ν X ↦ bondStencilVertexSymbol₂ (LieSpace.realForm hG) (LieSpace.realForm hG)
        levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG)
        p' p μ ν X) :=
  isVertexFamily_bareFamily hG (fun K ↦ isComplexification_bondTranslationRep_id hG (K := K))
    (fun _ _ ↦ isTranslationCovariant_levelHessian hG _)
    (fun K _ ↦ contDiffAt_bareLevelHessianFamily hG K)
    (isTorusSymbolOf_blochFibre_extend_levelHessian_one hG)
    (hasVertexSymbols_bareLevelHessianFamily hG)

/-- **The Feynman gauge family is a vertex family, with the symbols of the Leibniz rules**
(Supplement `S-eq:vertex-symbols`, `S-eq:feynman-functional`; `S-sec:symbols`, "Symbols"): the
Feynman gauge family is `b ↦ 𝐇(e^{ib}) + D_{e^{ib}} D_{e^{ib}}ᵀ + Q₀` (`bareFeynmanGaugeFamily_eq`),
the sum of the vertex families of the level Hessian (`isVertexFamily_bareLevelHessianFamily`) and
of `D Dᵀ` (`IsVertexFamily.comp`), plus the constant `Q₀`, which has the symbol `0` off the coset
`ℤψ_q` (`IsVertexFamily.add`, `IsVertexFamily.add_const`).  Its symbol at `0` is the lattice
Laplacian `𝐇₀ + f f^* = s(p') · 1` (`hessianSymbol_add_forwardDifferenceSymbol_comp`).  If the
vertices of `b ↦ D_{e^{ib}}` and of `b ↦ D_{e^{ib}}ᵀ` have the symbols `s` and `t`, those of the
Feynman gauge family are those of the level Hessian (`hasVertexSymbols_bareLevelHessianFamily`)
plus
* `s₁(p', p) f(p')^* + f(p' + p) t₁(p', p)` at the plane waves;
* `s₁'(p', p) f(p')^* + f(p' - p) t₁'(p', p)` at the conjugate plane waves;
* `s₂(p', p) f(p')^* + s₁'(p' + p, p) t₁(p', p) + s₁(p' - p, p) t₁'(p', p) + f(p') t₂(p', p)`
  for the vertices of second order,

with `f` and `f^*` the symbols of the differences at `U = 1` (`forwardDifferenceSymbol`,
`backwardDifferenceSymbol`); `Q₀` has no vertices. -/
theorem isVertexFamily_bareFeynmanGaugeFamily_of
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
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
    IsVertexFamily (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q ↦ bareFeynmanGaugeFamily hG (K := K) q) (fun p' ↦ (Del0 p'.ofLp : ℂ) • 1)
      (fun p' p ν X ↦ bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
          levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG)
          p' p ν X +
        (s₁ p' p ν X ∘ₗ backwardDifferenceSymbol hG p' +
          forwardDifferenceSymbol hG (p' + p) ∘ₗ t₁ p' p ν X))
      (fun p' p μ X ↦ bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
          levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG)
          p' (-p) μ X +
        (s₁' p' p μ X ∘ₗ backwardDifferenceSymbol hG p' +
          forwardDifferenceSymbol hG (p' - p) ∘ₗ t₁' p' p μ X))
      (fun p' p μ ν X ↦ bondStencilVertexSymbol₂ (LieSpace.realForm hG) (LieSpace.realForm hG)
          levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG)
          p' p μ ν X +
        (s₂ p' p μ ν X ∘ₗ backwardDifferenceSymbol hG p' + s₁' (p' + p) p μ X ∘ₗ t₁ p' p ν X +
          s₁ (p' - p) p ν X ∘ₗ t₁' p' p μ X + forwardDifferenceSymbol hG p' ∘ₗ t₂ p' p μ ν X)) := by
  -- `𝐇 + D Dᵀ`, with the Leibniz rules for `D Dᵀ`, plus the constant `Q₀`
  have h := ((isVertexFamily_bareLevelHessianFamily hG).add
    ((isVertexFamily_bareCovariantDerivativeFamily_of hG hD).comp
      (isVertexFamily_bareAdjointCovariantDerivativeFamily_of hG hDt))).add_const
    (C := fun K q ↦ LinearMap.toContinuousLinearMap
      ((bondTranslationRep (AddMonoidHom.id (Site K)) hG).realBlochProj (planeWave q)
        ((planeWave q).blochPair 0)))
    (fun _ _ ↦ isIntertwiningMap_realBlochProj _ _ _)
    (isTorusSymbolOf_blochFibre_extendHom_of_comp_realBlochProj _ _ _ _
      (fun K ↦ isComplexification_bondTranslationRep_id hG (K := K))
      fun _ _ ↦ ((completeOrthogonalIdempotents_realBlochProj _ _).idem _).eq)
  rw [funext fun (K : ℕ+) ↦ funext (bareFeynmanGaugeFamily_eq hG (K := K))]
  exact h.congr_symbol_zero fun p' ↦ by
    rw [add_zero, hessianSymbol_add_forwardDifferenceSymbol_comp]

/-- **The vertices of the Feynman gauge family have the symbols of the Leibniz rules**
(`isVertexFamily_bareFeynmanGaugeFamily_of`). -/
theorem hasVertexSymbols_bareFeynmanGaugeFamily_of
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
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
    HasVertexSymbols (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareFeynmanGaugeFamily hG (K := K) q)
      (fun p' p ν X ↦ bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
          levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG)
          p' p ν X +
        (s₁ p' p ν X ∘ₗ backwardDifferenceSymbol hG p' +
          forwardDifferenceSymbol hG (p' + p) ∘ₗ t₁ p' p ν X))
      (fun p' p μ X ↦ bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
          levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG)
          p' (-p) μ X +
        (s₁' p' p μ X ∘ₗ backwardDifferenceSymbol hG p' +
          forwardDifferenceSymbol hG (p' - p) ∘ₗ t₁' p' p μ X))
      (fun p' p μ ν X ↦ bondStencilVertexSymbol₂ (LieSpace.realForm hG) (LieSpace.realForm hG)
          levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG)
          p' p μ ν X +
        (s₂ p' p μ ν X ∘ₗ backwardDifferenceSymbol hG p' + s₁' (p' + p) p μ X ∘ₗ t₁ p' p ν X +
          s₁ (p' - p) p ν X ∘ₗ t₁' p' p μ X + forwardDifferenceSymbol hG p' ∘ₗ t₂ p' p μ ν X)) :=
  (isVertexFamily_bareFeynmanGaugeFamily_of hG hD hDt).hasVertexSymbols

/-- **The vertices of the Feynman gauge family have explicit symbols** (Supplement
`S-eq:vertex-symbols` and `S-lem:naive-continuum`: "The symbols `v¹` and `v²` are trigonometric
polynomials"; `S-sec:symbols`, "Symbols"): `hasVertexSymbols_bareFeynmanGaugeFamily_of` with the
symbols of the vertices of `b ↦ D_{e^{ib}}` and `b ↦ D_{e^{ib}}ᵀ`
(`hasVertexSymbols_bareCovariantDerivativeFamily`,
`hasVertexSymbols_bareAdjointCovariantDerivativeFamily`): trigonometric polynomials in the momenta
with no singular points, independent of `K`. -/
theorem hasVertexSymbols_bareFeynmanGaugeFamily
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    HasVertexSymbols (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareFeynmanGaugeFamily hG (K := K) q)
      (fun p' p ν X ↦ bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
          levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG)
          p' p ν X +
        ((Complex.exp (Complex.I * (p' ν : ℂ)) •
          (LinearMap.single ℂ (fun _ : Fin 4 × Unit ↦ G.lieCSubmodule hG) (ν, ()) ∘ₗ
            extendAd hG X ∘ₗ LinearMap.proj ())) ∘ₗ backwardDifferenceSymbol hG p' +
          forwardDifferenceSymbol hG (p' + p) ∘ₗ
            (-(Complex.exp (-(Complex.I * ((p' ν + p ν : ℝ) : ℂ))) •
              (LinearMap.single ℂ (fun _ : Unit ↦ G.lieCSubmodule hG) () ∘ₗ extendAd hG X ∘ₗ
                LinearMap.proj (ν, ()))))))
      (fun p' p μ X ↦ bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
          levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG)
          p' (-p) μ X +
        ((Complex.exp (Complex.I * (p' μ : ℂ)) •
          (LinearMap.single ℂ (fun _ : Fin 4 × Unit ↦ G.lieCSubmodule hG) (μ, ()) ∘ₗ
            extendAd hG X ∘ₗ LinearMap.proj ())) ∘ₗ backwardDifferenceSymbol hG p' +
          forwardDifferenceSymbol hG (p' - p) ∘ₗ
            (-(Complex.exp (Complex.I * ((p μ - p' μ : ℝ) : ℂ)) •
              (LinearMap.single ℂ (fun _ : Unit ↦ G.lieCSubmodule hG) () ∘ₗ extendAd hG X ∘ₗ
                LinearMap.proj (μ, ()))))))
      (fun p' p μ ν X ↦ bondStencilVertexSymbol₂ (LieSpace.realForm hG) (LieSpace.realForm hG)
          levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG)
          p' p μ ν X +
        ((if μ = ν then Complex.exp (Complex.I * (p' μ : ℂ)) •
            (LinearMap.single ℂ (fun _ : Fin 4 × Unit ↦ G.lieCSubmodule hG) (μ, ()) ∘ₗ
              extendAd hG X ∘ₗ extendAd hG X ∘ₗ LinearMap.proj ()) else 0) ∘ₗ
            backwardDifferenceSymbol hG p' +
          (Complex.exp (Complex.I * ((p' + p) μ : ℂ)) •
            (LinearMap.single ℂ (fun _ : Fin 4 × Unit ↦ G.lieCSubmodule hG) (μ, ()) ∘ₗ
              extendAd hG X ∘ₗ LinearMap.proj ())) ∘ₗ
            (-(Complex.exp (-(Complex.I * ((p' ν + p ν : ℝ) : ℂ))) •
              (LinearMap.single ℂ (fun _ : Unit ↦ G.lieCSubmodule hG) () ∘ₗ extendAd hG X ∘ₗ
                LinearMap.proj (ν, ())))) +
          (Complex.exp (Complex.I * ((p' - p) ν : ℂ)) •
            (LinearMap.single ℂ (fun _ : Fin 4 × Unit ↦ G.lieCSubmodule hG) (ν, ()) ∘ₗ
              extendAd hG X ∘ₗ LinearMap.proj ())) ∘ₗ
            (-(Complex.exp (Complex.I * ((p μ - p' μ : ℝ) : ℂ)) •
              (LinearMap.single ℂ (fun _ : Unit ↦ G.lieCSubmodule hG) () ∘ₗ extendAd hG X ∘ₗ
                LinearMap.proj (μ, ())))) +
          forwardDifferenceSymbol hG p' ∘ₗ
            (if μ = ν then Complex.exp (-(Complex.I * (p' μ : ℂ))) •
              (LinearMap.single ℂ (fun _ : Unit ↦ G.lieCSubmodule hG) () ∘ₗ extendAd hG X ∘ₗ
                extendAd hG X ∘ₗ LinearMap.proj (μ, ())) else 0))) :=
  hasVertexSymbols_bareFeynmanGaugeFamily_of hG (hasVertexSymbols_bareCovariantDerivativeFamily hG)
    (hasVertexSymbols_bareAdjointCovariantDerivativeFamily hG)

end Vertices

end CoreLean.WilsonLoop
