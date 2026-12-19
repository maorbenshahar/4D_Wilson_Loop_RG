import CoreLean.WilsonLoop.Core.LevelCosetCovariance
import CoreLean.WilsonLoop.Core.LevelTopSplitIntegrand
import CoreLean.WilsonLoop.Core.TowerPropagatorSymbol
import CoreLean.WilsonLoop.Core.VertexFamilyAdjoint
import CoreLean.WilsonLoop.Core.VertexFamilyConst

/-!
# The coarse gauge action of a level along the chain is a vertex family

Supplement `S-prop:top-level` (b)–(d), `S-eq:top-vertices`, `S-lem:top-taylor`; `S-sec:symbols`,
"Symbols".  Along the configuration `U(B)` in the Landau gauge of the top level of the chain
(`chainLandauConfig`), the coarse gauge action `D̄_j(U(B))` of the level `j ≤ n + 1` and its
transpose are families of the fields `B` of the top lattice (`levelGaugeActionFamily`,
`levelAdjointGaugeActionFamily`).  They are vertex families (`IsVertexFamilyAlong`) on the tori of
the chain: they complexify the translations of the forms of the level, are covariant near `B = 0`
(`eventually_isCovariantNear_chainConfigFamily`, from the covariance of `D̄_j` at every
configuration), analytic at `0` (`analyticAt_chainLevelGaugeAction_apply`), with the symbol `σ(p')`
of the gradient of the level at `0` (`levelGaugeSymbol`); the symbols of the vertices of `D̄_j` are
the input not yet in the library (`eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily`,
sorried: the Taylor coefficients of `U(B)`, `S-lem:top-taylor` (i)), and those of the transpose
follow by the adjoint rule (`IsVertexFamilyAlong.adjoint`).

By the rules of the vertex families, the Laplacian of the cosets `Γ₀(U(B)) = D̄_jᵀ D̄_j + P₀`
(`levelLaplacianFamily`) is a vertex family
(`eventually_exists_isVertexFamilyAlong_levelLaplacianFamily`), one of the three families of the
split of the top level.

## Main definitions

* `ZeroCouplingSetting.levelGaugeActionFamily`, `ZeroCouplingSetting.levelAdjointGaugeActionFamily`:
  `B ↦ D̄_j(U(B))` and `B ↦ D̄_j(U(B))ᵀ`.

## Main statements

* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily`,
  `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily`: they
  are vertex families on the tori of the chain.
* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelLaplacianFamily`: so is the
  Laplacian of the cosets, with the symbol `σ^* σ` at `0`.

## The gap (sorried)

* `ZeroCouplingSetting.eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily`: the
  symbols of the vertices of `D̄_j(U(B))`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:top-level` (b)–(d), `S-eq:top-vertices`,
  `S-lem:top-taylor`, `S-sec:symbols` ("Cosets", "Symbols").
-/

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### The families -/

/-- **The family of the coarse gauge action of the level `j`** (Supplement `S-prop:top-level` (d),
the operator `D̄_V` at `V = M^k(U(τ))`; `S-sec:symbols`, "Symbols"): `B ↦ D̄_j(U(B))`, along the
configuration `U(B)` in the Landau gauge (`chainLandauConfig`). -/
abbrev levelGaugeActionFamily (n m j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  configFamily (P.chainLandauConfig n m) (P.chainLevelGaugeAction n m · j)

/-- **The family of the transpose of the coarse gauge action of the level `j`** (Supplement
`S-prop:top-level` (d), `S-sec:symbols`, "Symbols"): `B ↦ D̄_j(U(B))ᵀ`. -/
abbrev levelAdjointGaugeActionFamily (n m j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) :=
  configFamily (P.chainLandauConfig n m) fun U ↦ (P.chainLevelGaugeAction n m U j).adjoint

/-! ### The gap -/

/-- **The vertices of `D̄_j(U(B))` have symbols along the chain** (Supplement `S-prop:top-level`
(b)–(d), `S-eq:top-vertices`, with the Taylor coefficients of `S-lem:top-taylor` (i);
`S-sec:symbols`, "Symbols"): in the regime, for every step `n + 1` and level `j ≤ n + 1`, the
vertices of first and second order of `B ↦ D̄_j(U(B))` at the plane waves of the labels have
fibres on the cells of `T^{(n+1)}` which are, on the tori of the chain of large side, functions of
the momenta alone, periodic and continuous off their singular points (`HasVertexSymbolsAlong`).
Those of the transpose follow by the adjoint rule
(`eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily`).

The planned proof: `D̄_j(V) = D_{M^j(V)}` at the spacing `L^j` is a bond-local stencil in the
logarithm of `M^j(V)` (`hasVertexSymbols_of_isBondLocalStencil`); the averaged configuration
`M^j(U(B))` is analytic in `B` with `M^j(U(0)) = 1`, and its derivatives at `0` are local and
translation covariant (`S-lem:top-taylor` (i): `A₁ = H_k B`), so their components at the plane
waves shift the quasi-momenta by `±p`.  This needs a chain rule which the library lacks: the
symbols of the vertices of a stencil composed with a covariant analytic map of `B`.

**Sorried**: the Taylor coefficients of `U(B)` along the chain, the symbols of their components,
and the chain rule are not formalised. -/
theorem eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerChart n m j hj)
        (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Site (P.levelSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m _ ↦ P.levelGaugeActionFamily n m j) s₁ s₁' s₂ := by
  sorry

/-! ### The vertex families -/

/-- **`D̄_j(U(B))` is a vertex family along the chain** (Supplement `S-sec:symbols`, "Symbols";
`S-prop:top-level` (d)): its symbol at `0` is the symbol `σ(p')` of the gradient of the level
(`levelGaugeSymbol`, `hasFibreSymbol_chainLevelGaugeAction_one`); it is analytic at `0`
(`analyticAt_chainLevelGaugeAction_apply`), covariant near `0` since `D̄_j` is covariant at every
configuration (`isTranslationCovariant_chainLevelGaugeAction`,
`eventually_isCovariantNear_chainConfigFamily`), and its vertices have symbols
(`eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily`). -/
theorem eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace) (Fin 4 → Fin (L ^ (n + 1 - j))) 𝔤ᶜ
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ,
        s.f₀ = P.levelGaugeSymbol n j ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerChart n m j hj)
          (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Site (P.levelSize n m j)))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m _ ↦ P.levelGaugeActionFamily n m j) s := by
  filter_upwards [eventually_isCovariantNear_chainConfigFamily,
    eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamily,
    eventually_analyticAt_chainLandauConfig] with P hcov hvert hA n j hj
  obtain ⟨s₁, s₁', s₂, hv⟩ := hvert n j hj
  refine ⟨⟨P.levelGaugeSymbol n j, s₁, s₁', s₂⟩, rfl,
    fun _ ↦ isComplexification_siteTranslationRep _ _,
    fun _ ↦ isComplexification_bondTranslationRep _ _, fun m _ ↦ ?_, fun m _ ↦ ?_, ?_, hv⟩
  · have h := hcov n m (P.isTranslationCovariant_chainLevelGaugeAction (AddMonoidHom.id _) hj)
    simp only [levelBondRep, levelSiteRep, AddMonoidHom.comp_id] at h
    exact h
  · exact (analyticAt_configFamily fun v ↦ analyticAt_chainLevelGaugeAction_apply
      (hA n m).2 (hA n m).1 hj v).contDiffAt
  · refine ((P.hasFibreSymbol_chainLevelGaugeAction_one n j hj).isTorusSymbolAlong
      (K := fun m ↦ (P.chainScales n m).cellNum (n + 1))
      (fun ℓ hℓ p ↦ P.levelGaugeSymbol_add_of_mem_cubicLattice n j p hℓ)
      (P.continuous_levelGaugeSymbol n j).continuousOn).congr (fun m q' q ↦ ?_) fun _ _ ↦ rfl
    simp only [complexChainLevelGaugeAction, coe_configFamily, (hA n m).1]

/-- **`D̄_j(U(B))ᵀ` is a vertex family along the chain** (Supplement `S-sec:symbols`, "Symbols";
`S-prop:top-level` (d)), with the symbol `σ(p')^*` at `0`: the transposes of the vertex family
`D̄_j(U(B))` (`eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily`), the translations
being unitary (`IsVertexFamilyAlong.adjoint`). -/
theorem eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ (Fin 4 → Fin (L ^ (n + 1 - j))) 𝔤ᶜ,
        s.f₀ = (fun p ↦ (cellForm (Fin 4 → Fin (L ^ (n + 1 - j)))).adjoint
          (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelGaugeSymbol n j p)) ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m j hj)
          (fun m ↦ P.towerChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ cellForm (Site (P.levelSize n m j)))
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m ↦ siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m _ ↦ P.levelAdjointGaugeActionFamily n m j) s := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily] with P hD n j hj
  obtain ⟨s, hs, hv⟩ := hD n j hj
  refine ⟨_, funext fun p ↦ ?_,
    hv.adjoint (fun _ ↦ isUnitary_siteTranslationRep) fun _ ↦ isUnitary_bondTranslationRep⟩
  rw [VertexSymbols.adjoint_f₀, hs]

/-- **The Laplacian of the cosets `Γ₀(U(B)) = D̄_jᵀ D̄_j + P₀` is a vertex family along the
chain** (Supplement `S-prop:top-level` (d), `S-sec:symbols`, "Symbols"), with the symbol
`σ(p')^* σ(p')` at `0` (`levelLaplacianSymbol`): `D̄_j(U(B))` and its transpose are vertex families
(`eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily`,
`eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily`), so is their composite
(`IsVertexFamilyAlong.comp`), and the projection `P₀` onto the coset `ℤp` keeps the symbols
(`IsVertexFamilyAlong.add_realBlochProj`). -/
theorem eventually_exists_isVertexFamilyAlong_levelLaplacianFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace) (Fin 4 → Fin (L ^ (n + 1 - j))) 𝔤ᶜ
          (Fin 4 → Fin (L ^ (n + 1 - j))) 𝔤ᶜ,
        s.f₀ = P.levelLaplacianSymbol n j ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerChart n m j hj)
          (fun m ↦ P.towerChart n m j hj) (fun m ↦ cellForm (Site (P.levelSize n m j)))
          (fun m ↦ cellForm (Site (P.levelSize n m j)))
          (fun m ↦ siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m ↦ siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m q ↦ P.levelLaplacianFamily n m q j) s := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily,
    eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily] with P hD hDa n j hj
  obtain ⟨s, hs, hv⟩ := hD n j hj
  obtain ⟨t, ht, hvt⟩ := hDa n j hj
  refine ⟨t.comp s, funext fun p ↦ ?_, ?_⟩
  · rw [VertexSymbols.comp_f₀, hs, ht]
    rfl
  convert (hvt.comp (U' := 𝔤ᶜ) hv).add_realBlochProj using 1
  funext m q b
  refine ContinuousLinearMap.coe_injective ?_
  simp only [levelLaplacianFamily, cosetLevelLaplacian, levelSiteRep, AddMonoidHom.comp_id,
    coe_configFamily, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.coe_toContinuousLinearMap]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
