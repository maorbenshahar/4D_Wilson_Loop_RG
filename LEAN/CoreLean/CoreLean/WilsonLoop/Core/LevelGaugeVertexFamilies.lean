import CoreLean.WilsonLoop.Core.LevelCosetCovariance
import CoreLean.WilsonLoop.Core.LevelTopSplitIntegrand
import CoreLean.WilsonLoop.Core.TowerPropagatorSymbol
import CoreLean.WilsonLoop.Core.VertexFamily
import CoreLean.WilsonLoop.Core.VertexFamilyIntegrand

/-!
# The coarse gauge action of a level along the chain is a vertex family

Supplement `S-prop:top-level` (b)–(d), `S-eq:top-vertices`, `S-lem:top-taylor`; `S-sec:symbols`,
"Symbols".  Along the configuration `U(B)` in the Landau gauge of the top level of the chain
(`chainLandauConfig`), the coarse gauge action `D̄_j(U(B))` of the level `j ≤ n + 1` and its
transpose are families of the fields `B` of the top lattice (`levelGaugeActionFamily`,
`levelAdjointGaugeActionFamily`).  They are vertex families (`IsVertexFamilyAlong`) on the tori of
the chain which admit the step: they complexify the translations of the forms of the level, are
covariant near `B = 0` (`eventually_isCovariantNear_levelGaugeActionFamilies`, from the
covariance of `D̄_j` at every configuration and of `U(B)`), analytic at `0`
(`analyticAt_chainLevelGaugeAction_apply`), with the symbol `σ(p')` of the gradient of the level
at `0` (`levelGaugeSymbol`) and its adjoint for the transpose; the symbols of their vertices are
the input not yet in the library
(`eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamilies`, sorried: the Taylor
coefficients of `U(B)`, `S-lem:top-taylor` (i)).

By the rules of the vertex families, the Laplacian of the cosets `Γ₀(U(B)) = D̄_jᵀ D̄_j + P₀`
(`levelLaplacianFamily`) is a vertex family, so its vertices have symbols along the chain
(`eventually_exists_hasVertexSymbolsAlong_levelLaplacianFamily`): this is the third family of the
split (`eventually_exists_hasVertexSymbolsAlong_levelSplitFamilies`).

## Main definitions

* `ZeroCouplingSetting.levelGaugeActionFamily`, `ZeroCouplingSetting.levelAdjointGaugeActionFamily`:
  `B ↦ D̄_j(U(B))` and `B ↦ D̄_j(U(B))ᵀ`.

## Main statements

* `HasVertexSymbolsAlong.of_comap`: symbols of the vertices on the tori of a set of indices in the
  filter are symbols along the filter.
* `ZeroCouplingSetting.eventually_isCovariantNear_levelGaugeActionFamilies`: the two families are
  covariant near `0`.
* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily`,
  `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily`: they
  are vertex families on the tori which admit the step.
* `ZeroCouplingSetting.eventually_exists_hasVertexSymbolsAlong_levelLaplacianFamily`: the vertices
  of the Laplacian of the cosets have symbols along the chain.

## The gap (sorried)

* `ZeroCouplingSetting.eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamilies`: the
  symbols of the vertices of `D̄_j(U(B))` and of its transpose.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:top-level` (b)–(d), `S-eq:top-vertices`,
  `S-lem:top-taylor`, `S-sec:symbols` ("Cosets", "Symbols").
-/

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Symbols of vertices read back on all the tori -/

section VertexOfComap

attribute [local instance] AddAction.prodSnd

variable {D D' E V' W' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] {α β : Type*} {l : Filter α} {K : α → ℕ}
  [∀ a, NeZero (K a)] {Y Y' V W : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a}
  {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
    (D → V') →ₗ[ℂ] (D' → W')}
  {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
    (D → V') →ₗ[ℂ] (D' → W')}

/-- **Symbols of the vertices on the tori of a set of indices in the filter are symbols along the
filter** (`IsTorusSymbolAlong.of_comap`): with `f = Subtype.val` for a predicate which holds
eventually, such as the tori of the chain which admit the step. -/
theorem HasVertexSymbolsAlong.of_comap {f : β → α} (hf : Set.range f ∈ l)
    (h : HasVertexSymbolsAlong (l.comap f) (fun b ↦ c (f b)) (fun b ↦ c' (f b))
      (fun b ↦ e (f b)) (fun b ↦ e' (f b)) (fun b ↦ A (f b)) s₁ s₁' s₂) :
    HasVertexSymbolsAlong l c c' e e' A s₁ s₁' s₂ where
  vertex ν X := (h.vertex ν X).of_comap hf
  vertex' μ X := (h.vertex' μ X).of_comap hf
  vertex₂ μ ν X := (h.vertex₂ μ ν X).of_comap hf

end VertexOfComap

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

/-- **The family of the coarse gauge action of the level `j`**: `B ↦ D̄_j(U(B))`, along the
configuration `U(B)` in the Landau gauge (`chainLandauConfig`). -/
abbrev levelGaugeActionFamily (n m j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  configFamily (P.chainLandauConfig n m) (P.chainLevelGaugeAction n m · j)

/-- **The family of the transpose of the coarse gauge action of the level `j`**:
`B ↦ D̄_j(U(B))ᵀ`. -/
abbrev levelAdjointGaugeActionFamily (n m j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) :=
  configFamily (P.chainLandauConfig n m) fun U ↦ (P.chainLevelGaugeAction n m U j).adjoint

/-! ### The gap -/

/-- **The vertices of `D̄_j(U(B))` and of its transpose have symbols along the chain**
(Supplement `S-prop:top-level` (b)–(d), `S-eq:top-vertices`, with the Taylor coefficients of
`S-lem:top-taylor` (i); `S-sec:symbols`, "Symbols"): in the regime, for every step `n + 1` and
level `j ≤ n + 1`, the vertices of first and second order of `B ↦ D̄_j(U(B))` and of
`B ↦ D̄_j(U(B))ᵀ` at the plane waves of the labels have fibres on the cells of `T^{(n+1)}` which
are, on the tori of the chain of large side, functions of the momenta alone, periodic and
continuous off their singular points (`HasVertexSymbolsAlong`).

The planned proof: `D̄_j(V) = D_{M^j(V)}` at the spacing `L^j` is a bond-local stencil in the
logarithm of `M^j(V)` (`hasVertexSymbols_of_isBondLocalStencil`); the averaged configuration
`M^j(U(B))` is analytic in `B` with `M^j(U(0)) = 1`, and its derivatives at `0` are local and
translation covariant (`S-lem:top-taylor` (i): `A₁ = H_k B`), so their components at the plane
waves shift the quasi-momenta by `±p`.

**Sorried**: the Taylor coefficients of `U(B)` along the chain and the symbols of their components
are not formalised. -/
theorem eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamilies
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      (∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerChart n m j hj)
        (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Site (P.levelSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m _ ↦ P.levelGaugeActionFamily n m j) s₁ s₁' s₂) ∧
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ P.towerChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m ↦ cellForm (Site (P.levelSize n m j)))
        (fun m _ ↦ P.levelAdjointGaugeActionFamily n m j) s₁ s₁' s₂ := by
  sorry

/-! ### Covariance -/

/-- **`D̄_j(U(B))` and its transpose are covariant near `B = 0`** under all the translations of
the top lattice (Supplement `S-lem:top-taylor` (i), `S-sec:symbols`, "Cosets"): `U` of a
translated field is the translate (`eventually_chainLandauConfig_translation`), and `D̄_j` is
covariant at every configuration (`isTranslationCovariant_chainLevelGaugeAction`), so is its
transpose (`IsTranslationCovariant.adjoint`). -/
theorem eventually_isCovariantNear_levelGaugeActionFamilies [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, j ≤ n + 1 →
      (translation ℝ (LieSpace G.lieInput_of_compactSpace) _ _).IsCovariantNear
          (siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (P.levelGaugeActionFamily n m j) 0 ∧
        (translation ℝ (LieSpace G.lieInput_of_compactSpace) _ _).IsCovariantNear
          (bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (P.levelAdjointGaugeActionFamily n m j) 0 := by
  filter_upwards [eventually_chainLandauConfig_translation] with P hP n m j hj
  have hc : ∀ g, ∀ᶠ B in nhds 0, P.chainLandauConfig n m
      (translation ℝ (LieSpace G.lieInput_of_compactSpace) _ _ g B) =
        StraightExtension.translate (P.chainLandauConfig n m B)
          (-((P.fineTranslationHom n m).comp (AddMonoidHom.id _)) g.toAdd) :=
    hP n m
  have hD := P.isTranslationCovariant_chainLevelGaugeAction (m := m) (AddMonoidHom.id _) hj
  have h₁ := hD.isCovariantNear_configFamily hc
  have h₂ := (hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep
    ).isCovariantNear_configFamily hc
  simp only [levelBondRep, levelSiteRep, AddMonoidHom.comp_id] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-! ### The vertex families -/

/-- **`D̄_j(U(B))` is a vertex family along the chain** (Supplement `S-sec:symbols`, "Symbols";
`S-prop:top-level` (d)), on the tori which admit the step: its symbol at `0` is the symbol
`σ(p')` of the gradient of the level (`levelGaugeSymbol`,
`hasFibreSymbol_chainLevelGaugeAction_one`); it is analytic at `0`
(`analyticAt_chainLevelGaugeAction_apply`), covariant
(`eventually_isCovariantNear_levelGaugeActionFamilies`), and its vertices have symbols
(`eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamilies`). -/
theorem eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace) (Fin 4 → Fin (L ^ (n + 1 - j))) 𝔤ᶜ
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ,
        s.f₀ = P.levelGaugeSymbol n j ∧
        IsVertexFamilyAlong ((atTop : Filter ℕ).comap Subtype.val)
          (fun a : {m // (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)} ↦
            P.towerChart n a.1 j hj)
          (fun a ↦ P.towerBondChart n a.1 j hj) (fun a ↦ cellForm (Site (P.levelSize n a.1 j)))
          (fun a ↦ cellForm (Fin 4 × Site (P.levelSize n a.1 j)))
          (fun a ↦ siteTranslationRep (P.towerTranslationHom n a.1 j) G.lieInput_of_compactSpace)
          (fun a ↦ bondTranslationRep (P.towerTranslationHom n a.1 j) G.lieInput_of_compactSpace)
          (fun a _ ↦ P.levelGaugeActionFamily n a.1 j) s := by
  filter_upwards [eventually_isCovariantNear_levelGaugeActionFamilies,
    eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamilies,
    eventually_analyticAt_chainLandauConfig] with P hcov hvert hA n j hj
  obtain ⟨s₁, s₁', s₂, hv⟩ := (hvert n j hj).1
  refine ⟨⟨P.levelGaugeSymbol n j, s₁, s₁', s₂⟩, rfl,
    fun _ ↦ isComplexification_siteTranslationRep _ _,
    fun _ ↦ isComplexification_bondTranslationRep _ _,
    fun a _ ↦ (hcov n a.1 j hj).1, fun a _ ↦ ?_, ?_, hv.comap Subtype.val⟩
  · exact (analyticAt_configFamily fun v ↦ analyticAt_chainLevelGaugeAction_apply
      (hA n a.1).2 (hA n a.1).1 hj v).contDiffAt
  · refine (((P.hasFibreSymbol_chainLevelGaugeAction_one n j hj).isTorusSymbolAlong
      (K := fun m ↦ (P.chainScales n m).cellNum (n + 1))
      (fun ℓ hℓ p ↦ P.levelGaugeSymbol_add_of_mem_cubicLattice n j p hℓ)
      (P.continuous_levelGaugeSymbol n j).continuousOn).comap Subtype.val).congr
      (fun a q' q ↦ ?_) fun _ _ ↦ rfl
    simp only [complexChainLevelGaugeAction, coe_configFamily, (hA n a.1).1]

/-- **`D̄_j(U(B))ᵀ` is a vertex family along the chain**, on the tori which admit the step: its
symbol at `0` is `σ(p')^*` (`hasFibreSymbol_adjoint_chainLevelGaugeAction_one`), as in
`eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily`. -/
theorem eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ (Fin 4 → Fin (L ^ (n + 1 - j))) 𝔤ᶜ,
        s.f₀ = (fun p ↦ (cellForm (Fin 4 → Fin (L ^ (n + 1 - j)))).adjoint
          (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelGaugeSymbol n j p)) ∧
        IsVertexFamilyAlong ((atTop : Filter ℕ).comap Subtype.val)
          (fun a : {m // (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)} ↦
            P.towerBondChart n a.1 j hj)
          (fun a ↦ P.towerChart n a.1 j hj) (fun a ↦ cellForm (Fin 4 × Site (P.levelSize n a.1 j)))
          (fun a ↦ cellForm (Site (P.levelSize n a.1 j)))
          (fun a ↦ bondTranslationRep (P.towerTranslationHom n a.1 j) G.lieInput_of_compactSpace)
          (fun a ↦ siteTranslationRep (P.towerTranslationHom n a.1 j) G.lieInput_of_compactSpace)
          (fun a _ ↦ P.levelAdjointGaugeActionFamily n a.1 j) s := by
  filter_upwards [eventually_isCovariantNear_levelGaugeActionFamilies,
    eventually_exists_hasVertexSymbolsAlong_levelGaugeActionFamilies,
    eventually_analyticAt_chainLandauConfig] with P hcov hvert hA n j hj
  obtain ⟨s₁, s₁', s₂, hv⟩ := (hvert n j hj).2
  refine ⟨⟨_, s₁, s₁', s₂⟩, rfl,
    fun _ ↦ isComplexification_bondTranslationRep _ _,
    fun _ ↦ isComplexification_siteTranslationRep _ _,
    fun a _ ↦ (hcov n a.1 j hj).2, fun a _ ↦ ?_, ?_, hv.comap Subtype.val⟩
  · exact (analyticAt_configFamily fun v ↦ AnalyticAt.linearMap_adjoint
      (fun w ↦ analyticAt_chainLevelGaugeAction_apply (hA n a.1).2 (hA n a.1).1 hj w) v).contDiffAt
  · refine (((P.hasFibreSymbol_adjoint_chainLevelGaugeAction_one n j hj).isTorusSymbolAlong
      (K := fun m ↦ (P.chainScales n m).cellNum (n + 1))
      (fun ℓ hℓ p ↦ by simp only [P.levelGaugeSymbol_add_of_mem_cubicLattice n j p hℓ])
      (P.continuous_adjoint_levelGaugeSymbol n j).continuousOn).comap Subtype.val).congr
      (fun a q' q ↦ ?_) fun _ _ ↦ rfl
    simp only [coe_configFamily, (hA n a.1).1]

/-- **The vertices of the Laplacian of the cosets `Γ₀(U(B)) = D̄_jᵀ D̄_j + P₀` have symbols along
the chain** (Supplement `S-prop:top-level` (d), `S-sec:symbols`, "Symbols"): `D̄_j(U(B))` and its
transpose are vertex families on the tori which admit the step
(`eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily`,
`eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily`), so is their composite
(`IsVertexFamilyAlong.comp`), and `P₀` commutes with the translations, with the fibre symbol `0`
off the coset `ℤp` (`isIntertwiningMap_realBlochProj`,
`blochFibre_extend_realBlochProj_blochPair_zero`, `IsVertexFamilyAlong.add_const`); all the
tori of the chain of large side admit the step (`HasVertexSymbolsAlong.of_comap`). -/
theorem eventually_exists_hasVertexSymbolsAlong_levelLaplacianFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerChart n m j hj)
        (fun m ↦ P.towerChart n m j hj) (fun m ↦ cellForm (Site (P.levelSize n m j)))
        (fun m ↦ cellForm (Site (P.levelSize n m j)))
        (fun m q ↦ P.levelLaplacianFamily n m q j) s₁ s₁' s₂ := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily,
    eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily] with P hD hDa n j hj
  obtain ⟨s, -, hs⟩ := hD n j hj
  obtain ⟨t, -, ht⟩ := hDa n j hj
  -- the projection `P₀` onto the coset, for the translations of the level
  set ρ := fun m ↦ siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace
  have hρ (m : ℕ) : P.levelSiteRep n m (AddMonoidHom.id _) j = ρ m := by
    rw [levelSiteRep, AddMonoidHom.comp_id]
  set C : ∀ a : {m // (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)},
      Site ((P.chainScales n a.1).cellNum (n + 1)) →
        LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n a.1 j)) →L[ℝ]
          LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n a.1 j)) :=
    fun a q ↦ LinearMap.toContinuousLinearMap
      ((ρ a.1).realBlochProj (planeWave q) ((planeWave q).blochPair 0))
  have hC (a : {m // (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)}) q :
      (ρ a.1).IsIntertwiningMap (ρ a.1) (C a q : _ →ₗ[ℝ] _) :=
    isIntertwiningMap_realBlochProj _ _ _
  have hc₀ : IsTorusSymbolAlong ((atTop : Filter ℕ).comap Subtype.val)
      (fun a : {m // (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)} ↦
        (P.chainScales n a.1).cellNum (n + 1)) {0}
      (fun a q' q ↦ blochFibre (P.towerChart n a.1 j hj) (P.towerChart n a.1 j hj)
        (planeWave q') ((cellForm (Site (P.levelSize n a.1 j))).extendHom
          (cellForm (Site (P.levelSize n a.1 j))) (C a q : _ →ₗ[ℝ] _))) fun _ _ ↦ 0 :=
    ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, continuousOn_const, .of_forall fun a q _ q' hq' ↦ by
      rw [show (C a q : _ →ₗ[ℝ] _) = (ρ a.1).realBlochProj (planeWave q)
        ((planeWave q).blochPair 0) from rfl, RealForm.extendHom_self]
      exact (blochFibre_extend_realBlochProj_blochPair_zero (c := P.towerChart n a.1 j hj)
        (isComplexification_siteTranslationRep (P.towerTranslationHom n a.1 j)
          G.lieInput_of_compactSpace) hq').symm⟩
  have hts := IsVertexFamilyAlong.comp (U' := 𝔤ᶜ) ht hs
  have hP := hts.add_const hC hc₀
  have e : (fun (a : {m // (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)}) q ↦
      P.levelLaplacianFamily n a.1 q j) =
      fun a q b ↦ (P.levelAdjointGaugeActionFamily n a.1 j b).comp
        (P.levelGaugeActionFamily n a.1 j b) + C a q := by
    funext a q b
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [levelLaplacianFamily, cosetLevelLaplacian, hρ, configFamily_apply,
      LinearMap.add_apply, LinearMap.comp_apply, C]
    rfl
  have hv := hP.hasVertexSymbols
  rw [← e] at hv
  exact ⟨_, _, _, hv.of_comap (f := Subtype.val) (by
    rw [Subtype.range_coe_subtype]
    exact Scales.eventually_admitsStep_torusChain (L := L) (hL := P.odd_L) (h3 := P.three_le_L)
      (n := n) (e := P.e))⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
