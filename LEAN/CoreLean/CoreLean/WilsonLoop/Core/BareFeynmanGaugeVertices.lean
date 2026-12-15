import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFamilies
import CoreLean.WilsonLoop.Core.FeynmanGaugeFamilyVertices

/-!
# The vertices of the families of the bare functional through the Feynman gauge determinant

Supplement `S-prop:bare-polarisation`, Step 2, `S-eq:vertex-symbols`, `S-lem:naive-continuum` and
`S-sec:symbols` ("Symbols"): the vertices of first and second order of the Feynman gauge, ghost
and factor families of the bare functional (`Core/BareFeynmanGaugeFamilies.lean`) at the plane
waves of `q` have, on the labels of the tori, symbols in the momenta, independent of `K`
(`HasVertexSymbols`).  The families are built from `b ↦ D_{e^{ib}}`, `b ↦ D_{e^{ib}}ᵀ`, the level
Hessian `𝐇(e^{ib})` and the regularisations `Q₀`, `P₀` by composition, inversion and the addition
of constants, and the rules of the vertex families (`IsVertexFamily.comp`,
`IsVertexFamily.ringInverse`, `IsVertexFamily.add_const`) carry the symbols along:

* the ghost family `b ↦ D_{e^{ib}}ᵀ D_{e^{ib}} + P₀` and its inverses, from the vertices of
  `b ↦ D_{e^{ib}}` and `b ↦ D_{e^{ib}}ᵀ` (`hasVertexSymbols_bareCovariantDerivativeFamily`,
  `hasVertexSymbols_bareAdjointCovariantDerivativeFamily`) and the propagator `s(p')⁻¹`
  (`isTorusSymbolOf_bareGhostPropagator`);
* the factor family `b ↦ Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D + 1` (`bareFeynmanGaugeFactorFamily_eq`), from these
  and the vertices of the Schur Hessian family, whose symbol at `b = 0` is `0`
  (`𝐇̃_S(1) = 𝐇̃_S(1) Q₀`, `cosetSchurHessian_one_comp_realBlochProj`).

The vertices of the Feynman gauge family follow from the bond-local stencil form of `𝐇(e^{ib})`
(`hasVertexSymbols_bareLevelHessianFamily`, `Core.FeynmanGaugeFamilyVertices`).  One leaf is
**sorried**: the vertices of the Schur Hessian family.

## Main statements

* `exists_hasVertexSymbols_bareFeynmanGaugeFamily`: the vertices of the Feynman gauge family have
  symbols.
* `isVertexFamily_bareGhostFamily_of'`: the ghost family has the symbol `s(p') · 1` at `0`.
* `exists_hasVertexSymbols_bareGhostFamily`, `exists_isVertexFamily_ringInverse_bareGhostFamily`,
  `exists_hasVertexSymbols_ringInverse_bareGhostFamily`: the ghost family and its inverses.
* `isTorusSymbolOf_blochFibre_extend_cosetSchurHessian_one`: the Schur Hessian of the cosets has
  the symbol `0` at `U = 1`.
* `exists_hasVertexSymbols_bareSchurHessianFamily`: the vertices of the Schur Hessian family have
  symbols (**sorried**); `isVertexFamily_bareSchurHessianFamily_of`: then it is a vertex family.
* `exists_hasVertexSymbols_bareFeynmanGaugeFactorFamily_of`,
  `exists_hasVertexSymbols_bareFeynmanGaugeFactorFamily`: the vertices of the factor family have
  symbols, from those of the Schur Hessian family.

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-eq:vertex-symbols`,
  `S-lem:naive-continuum`, `S-sec:symbols` ("Cosets", "Symbols").
-/

open Filter Function Representation CoreLean.MomentumSymbols

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

attribute [local instance] AddAction.prodSnd

/-! ### The vertices

The planned proofs: the derivatives at `b = 0` along the plane wave `ψ_q` are `ψ_q`-twisted
(`Representation.IsTwistedIntertwiningMap.apply_of_mem_isotypic`).  The families
`b ↦ D_{e^{ib}}` and `b ↦ D_{e^{ib}}ᵀ` are bond-local stencils, whose vertices have explicit
symbols (`hasVertexSymbols_of_isBondLocalStencil`, `hasVertexSymbols_bareCovariantDerivativeFamily`,
`hasVertexSymbols_bareAdjointCovariantDerivativeFamily`); so is the level Hessian `𝐇(e^{ib})`,
with its slots on the bonds of the plaquettes through the site
(`isBondLocalStencil_bareLevelHessianFamily`, `hasVertexSymbols_bareLevelHessianFamily`).  The
derivatives of the products and of the inverses of the families are sums of products of them with
the operators at `b = 0`, which commute with the translations, so their symbols are built by the
composition of symbols along the shift `p' ↦ p' + p` (`IsTorusSymbolOf.map₂_shift`), the
inverses having the inverse symbols
(`isTorusSymbolOf_blochFibre_extend_ringInverse_add_realBlochProj`): this is the calculus of the
vertex families (`IsVertexFamily`, `Core.VertexFamily`), which proves the statements for the ghost
family and for the factor family from the vertices of `b ↦ D_{e^{ib}}`, `b ↦ D_{e^{ib}}ᵀ` and of
the Schur Hessian family.  What remains is the Schur Hessian family, from the vertices of `𝐇`. -/

/-- **The vertices of the Feynman gauge family have symbols** (Supplement `S-eq:vertex-symbols`
and `S-lem:naive-continuum`: "The symbols `v¹` and `v²` are trigonometric polynomials in
`(ℓ/2, ξ/2)`"; `S-sec:symbols`, "Symbols"): the vertices of first and second order of
`b ↦ 𝐇 + D Dᵀ + Q₀` at `e^{ib}` at the plane waves of `q` have, on the labels of the tori, symbols
in the momenta, independent of `K` (`HasVertexSymbols`).  `Q₀` does not depend on `b`, and the
parts of order `1` and `2` in `b` of `𝐇(e^{ib})` and `D_{e^{ib}}` are local and translation
covariant, sums of stencils modulated by the plane wave.  The explicit symbols, trigonometric
polynomials in the momenta, are those of `hasVertexSymbols_bareFeynmanGaugeFamily`: the vertices
of `𝐇` (`hasVertexSymbols_bareLevelHessianFamily`) plus those of `D Dᵀ` by the Leibniz rules. -/
theorem exists_hasVertexSymbols_bareFeynmanGaugeFamily
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    ∃ s₁ s₁' s₂, HasVertexSymbols
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareFeynmanGaugeFamily hG (K := K) q) s₁ s₁' s₂ := by
  -- The operators between the cells carry their topology of finite-dimensional spaces.
  let : TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ
    ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  let : TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ
    ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  exact ⟨_, _, _, hasVertexSymbols_bareFeynmanGaugeFamily hG⟩

/-- **The vertices of the ghost family have symbols** (Supplement `S-eq:vertex-symbols` and
`S-lem:naive-continuum`; `S-sec:symbols`, "Symbols"): the vertices of first and second order of
`b ↦ D_Uᵀ D_U + P₀` at `U = e^{ib}` at the plane waves of `q`, `D₁ᵀ D₀ + D₀ᵀ D₁` and
`D₂ᵀ D₀ + D₁ᵀ D₁ + D₁ᵀ D₁ + D₀ᵀ D₂` in the polarised form, have, on the labels of the tori,
symbols in the momenta, independent of `K` (`HasVertexSymbols`): the Leibniz rules for the
vertices (`HasVertexSymbols.comp`) reduce it to the vertices of `b ↦ D_{e^{ib}}` and
`b ↦ D_{e^{ib}}ᵀ` (`hasVertexSymbols_bareGhostFamily_of`). -/
theorem exists_hasVertexSymbols_bareGhostFamily
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))] :
    ∃ s₁ s₁' s₂, HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareGhostFamily hG (K := K) q) s₁ s₁' s₂ := by
  -- The operators between the cells carry their topology of finite-dimensional spaces.
  let : TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ
    ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  let : TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ
    ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  exact ⟨_, _, _, hasVertexSymbols_bareGhostFamily_of hG
    (hasVertexSymbols_bareCovariantDerivativeFamily hG)
    (hasVertexSymbols_bareAdjointCovariantDerivativeFamily hG)⟩

/-- **The ghost family is a vertex family with the symbol `s(p') · 1` at `0`**
(`isVertexFamily_bareGhostFamily_of`): `f(p')^* f(p') = s(p') · 1`
(`backwardDifferenceSymbol_comp_forwardDifferenceSymbol`). -/
theorem isVertexFamily_bareGhostFamily_of'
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
    IsVertexFamily (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q ↦ bareGhostFamily hG (K := K) q)
      (fun p' ↦ (Del0 p'.ofLp : ℂ) • 1)
      (fun p' p ν X ↦ t₁ p' p ν X ∘ₗ forwardDifferenceSymbol hG p' +
        backwardDifferenceSymbol hG (p' + p) ∘ₗ s₁ p' p ν X)
      (fun p' p μ X ↦ t₁' p' p μ X ∘ₗ forwardDifferenceSymbol hG p' +
        backwardDifferenceSymbol hG (p' - p) ∘ₗ s₁' p' p μ X)
      (fun p' p μ ν X ↦ t₂ p' p μ ν X ∘ₗ forwardDifferenceSymbol hG p' +
        t₁' (p' + p) p μ X ∘ₗ s₁ p' p ν X + t₁ (p' - p) p ν X ∘ₗ s₁' p' p μ X +
          backwardDifferenceSymbol hG p' ∘ₗ s₂ p' p μ ν X) := by
  simpa only [backwardDifferenceSymbol_comp_forwardDifferenceSymbol] using
    isVertexFamily_bareGhostFamily_of hG hD hDt

/-- **The Schur Hessian of the cosets has the symbol `0` at `U = 1`** (Supplement
`S-prop:bare-polarisation`, Step 2: `𝐇_S` vanishes at `U = 1`): `𝐇̃_S(1) = 𝐇̃_S(1) Q₀`
(`cosetSchurHessian_one_comp_realBlochProj`), so the fibres off `ℤψ_q` of its complex extension
vanish (`isTorusSymbolOf_blochFibre_extendHom_of_comp_realBlochProj`). -/
theorem isTorusSymbolOf_blochFibre_extend_cosetSchurHessian_one (S : Finset ℤ)
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf S (fun (K : ℕ+) q' (q : Site K) ↦
      blochFibre ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (planeWave q')
        ((RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extend
          (cosetSchurHessian hG (AddMonoidHom.id _) (planeWave q) (1 : Config N K))))
      fun _ _ ↦ 0 :=
  (isTorusSymbolOf_blochFibre_extendHom_of_comp_realBlochProj S _ _ _
    (fun K ↦ isComplexification_bondTranslationRep_id hG (K := K))
    fun _ _ ↦ cosetSchurHessian_one_comp_realBlochProj hG).congr
    (fun _ _ _ ↦ by rw [RealForm.extendHom_self]) fun _ _ ↦ rfl

/-- **The vertices of the Schur Hessian family have symbols** (Supplement
`S-prop:bare-polarisation`, Step 2: `𝐇_S = 𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇`, with the internal lines `h_⊥⁻¹` at
`p' ± p` in its vertices; `S-sec:symbols`, "Symbols"): the vertices of `b ↦ 𝐇̃_S(e^{ib})` at the
plane waves of `q` have, on the labels of the tori, symbols in the momenta (`HasVertexSymbols`).
At `b = 0` the symbol is `0` (`isTorusSymbolOf_blochFibre_extend_cosetSchurHessian_one`).

**Sorried**: `𝐇̃_S` is built from `𝐇`, the projection `Π̃ = D Γ̃⁻¹ Dᵀ` and the inverse of the
Feynman operator `Δ̃ = (1 - Π̃)ᵀ 𝐇 (1 - Π̃) + D Dᵀ + Q₀` (`cosetSchurHessian`), whose vertices have
symbols by the rules of the vertex families (`IsVertexFamily.comp`, `IsVertexFamily.ringInverse`,
`IsVertexFamily.add_const`).  The symbols at `U = 1` of `Π̃` and `Δ̃⁻¹` follow from the symbols of
the propagators (`isTorusSymbolOf_bareGhostPropagator`,
`isTorusSymbolOf_blochFibre_extend_ringInverse_add_realBlochProj_of_Del0`), and the vertices of `𝐇`
are those of its bond-local stencil (`hasVertexSymbols_bareLevelHessianFamily`); what is missing is
the identity of `Δ̃(1)` with the Feynman gauge operator at `U = 1`, which gives the symbol of
`Δ̃(1)⁻¹`, and the assembly. -/
theorem exists_hasVertexSymbols_bareSchurHessianFamily
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
 :
    ∃ s₁ s₁' s₂, HasVertexSymbols
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareSchurHessianFamily hG (K := K) q) s₁ s₁' s₂ := by
  -- The planned proof: the rules of the vertex families, from the vertices of `𝐇` (see "The
  -- vertices" above) and the symbols at `U = 1`.
  have _ := @IsVertexFamily.comp.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @IsVertexFamily.ringInverse.{0, 0, 0, 0, 0}
  have _ := @hasVertexSymbols_bareLevelHessianFamily
  sorry

/-- **The Schur Hessian family is a vertex family** (`IsVertexFamily`) if its vertices have the
symbols `h`: it is covariant under the translations (`isTranslationCovariant_cosetSchurHessian`),
analytic at `0` (`analyticAt_bareSchurHessianFamily`), and its symbol at `0` is `0`
(`isTorusSymbolOf_blochFibre_extend_cosetSchurHessian_one`). -/
theorem isVertexFamily_bareSchurHessianFamily_of
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    {h₁ h₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace hG →
      Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG)}
    {h₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace hG →
      Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG)}
    (hS : HasVertexSymbols (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareSchurHessianFamily hG (K := K) q) h₁ h₁' h₂) :
    IsVertexFamily (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q ↦ bareSchurHessianFamily hG (K := K) q) 0 h₁ h₁' h₂ :=
  isVertexFamily_bareFamily hG (fun K ↦ isComplexification_bondTranslationRep_id hG (K := K))
    (fun _ q ↦ isTranslationCovariant_cosetSchurHessian hG _ (planeWave q))
    (fun _ q ↦ (analyticAt_bareSchurHessianFamily hG q).contDiffAt)
    (isTorusSymbolOf_blochFibre_extend_cosetSchurHessian_one hG {0}) hS

/-- **The inverses of the ghost family are a vertex family** (Supplement
`S-prop:bare-polarisation`, Step 2: the vertices of `(Dᵀ D)⁻¹`): `b ↦ Γ̃(e^{ib})⁻¹` is a vertex
family with the propagator `s(p')⁻¹` as symbol at `0` (`isTorusSymbolOf_bareGhostPropagator`),
by the rule for the inverses (`IsVertexFamily.ringInverse`) from the ghost family
(`isVertexFamily_bareGhostFamily_of`). -/
theorem exists_isVertexFamily_ringInverse_bareGhostFamily
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))]
 :
    ∃ s₁ s₁' s₂, IsVertexFamily (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q b ↦ Ring.inverse (bareGhostFamily hG (K := K) q b))
      (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1) s₁ s₁' s₂ := by
  -- The operators between the cells carry their topology of finite-dimensional spaces.
  let : TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ
    ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  let : TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ
    ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  exact ⟨_, _, _, (isVertexFamily_bareGhostFamily_of hG
    (hasVertexSymbols_bareCovariantDerivativeFamily hG)
    (hasVertexSymbols_bareAdjointCovariantDerivativeFamily hG)).ringInverse
    (fun _ q ↦ isUnit_bareFamily_zero hG (isUnit_cosetGhostOperator_one hG _ (planeWave q)))
    (isTorusSymbolOf_bareGhostPropagator hG)⟩

/-- **The vertices of the inverses of the ghost family have symbols** (Supplement
`S-prop:bare-polarisation`, Step 2: the vertices of `(Dᵀ D)⁻¹`): the vertices of
`b ↦ Γ̃(e^{ib})⁻¹` at the plane waves of `q` have, on the labels of the tori, symbols in the
momenta (`HasVertexSymbols`, `exists_isVertexFamily_ringInverse_bareGhostFamily`). -/
theorem exists_hasVertexSymbols_ringInverse_bareGhostFamily
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))]
 :
    ∃ s₁ s₁' s₂, HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K q b ↦ Ring.inverse (bareGhostFamily hG (K := K) q b)) s₁ s₁' s₂ :=
  have ⟨_, _, _, h⟩ := exists_isVertexFamily_ringInverse_bareGhostFamily hG
  ⟨_, _, _, h.hasVertexSymbols⟩

/-- **The vertices of the factor family have the symbols of the Leibniz rules** (Supplement
`S-prop:bare-polarisation`, Step 2): the factor family is `b ↦ Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D + 1`
(`bareFeynmanGaugeFactorFamily_eq`), so its vertices have symbols by the rules of the vertex
families (`IsVertexFamily.comp`, `HasVertexSymbols.add_const`) if those of the Schur Hessian
family do: the other factors are the vertex families of `b ↦ D_{e^{ib}}`, `b ↦ D_{e^{ib}}ᵀ`
(`isVertexFamily_bareCovariantDerivativeFamily_of`,
`isVertexFamily_bareAdjointCovariantDerivativeFamily_of`) and `b ↦ Γ̃(e^{ib})⁻¹`
(`exists_isVertexFamily_ringInverse_bareGhostFamily`), with the symbols `f(p')`, `f(p')^*` and
`s(p')⁻¹` at `b = 0`, and the Schur Hessian family has the symbol `0` at `b = 0`
(`isVertexFamily_bareSchurHessianFamily_of`). -/
theorem exists_hasVertexSymbols_bareFeynmanGaugeFactorFamily_of
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    {h₁ h₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace hG →
      Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG)}
    {h₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace hG →
      Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG)}
    (hS : HasVertexSymbols (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareSchurHessianFamily hG (K := K) q) h₁ h₁' h₂) :
    ∃ s₁ s₁' s₂, HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareFeynmanGaugeFactorFamily hG (K := K) q) s₁ s₁' s₂ := by
  have vD := isVertexFamily_bareCovariantDerivativeFamily_of hG
    (hasVertexSymbols_bareCovariantDerivativeFamily hG)
  have vDt := isVertexFamily_bareAdjointCovariantDerivativeFamily_of hG
    (hasVertexSymbols_bareAdjointCovariantDerivativeFamily hG)
  have vS := isVertexFamily_bareSchurHessianFamily_of hG hS
  obtain ⟨_, _, _, vΓ⟩ := exists_isVertexFamily_ringInverse_bareGhostFamily hG
  rw [funext fun (K : ℕ+) ↦ funext (bareFeynmanGaugeFactorFamily_eq hG (K := K))]
  exact ⟨_, _, _, (vΓ.comp (vΓ.comp (vDt.comp (vS.comp vD)))).hasVertexSymbols.add_const
    fun _ _ ↦ 1⟩

/-- **The vertices of the factor family have symbols** (Supplement `S-prop:bare-polarisation`,
Step 2: the vertices of `1 + S_D 𝒲` are `S_D 𝒲₁ = S_D D₀ᵀ 𝐇₁ D₀` and the terms of `S_D 𝒲₂` and
`S_{D,1} 𝒲₁`, with `S_D = (Dᵀ D)⁻²` at `p' + p` and the internal lines `h_⊥⁻¹` at `p' ± p`):
on the labels of the tori they have symbols in the momenta, independent of `K`
(`HasVertexSymbols`), regular off `p' ≡ 0, ±p`; inverses, projections and Schur complements are
taken fibrewise (`S-sec:symbols`, "Symbols").

The rules of the vertex families reduce it to the vertices of the Schur Hessian family
(`exists_hasVertexSymbols_bareSchurHessianFamily`, **sorried**;
`exists_hasVertexSymbols_bareFeynmanGaugeFactorFamily_of`). -/
theorem exists_hasVertexSymbols_bareFeynmanGaugeFactorFamily
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))]
 :
    ∃ s₁ s₁' s₂, HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareFeynmanGaugeFactorFamily hG (K := K) q) s₁ s₁' s₂ := by
  -- The operators between the cells carry their topology of finite-dimensional spaces.
  let : TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ
    ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  let : TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ
    ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  let : TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG)) := moduleTopology ℂ _
  have : IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  obtain ⟨_, _, _, hS⟩ := exists_hasVertexSymbols_bareSchurHessianFamily hG
  exact exists_hasVertexSymbols_bareFeynmanGaugeFactorFamily_of hG hS

end CoreLean.WilsonLoop
