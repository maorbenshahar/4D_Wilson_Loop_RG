import CoreLean.WilsonLoop.Core.LevelGaugeVertexFamilies
import CoreLean.WilsonLoop.Core.LevelSplitFormSymbol
import CoreLean.WilsonLoop.Core.LevelTopSplitIntegrand
import CoreLean.WilsonLoop.Core.UniformInfiniteVolumeIntegrand
import CoreLean.WilsonLoop.Core.VertexFamilyIntegrand
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochComponent
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochTrace

/-!
# The symbol of the integrand of the split of the top level

Supplement `S-prop:top-level` (b)–(e), `S-eq:top-split`, and `S-sec:symbols` ("Symbols"): on the
tori `𝕋_m` of the chain for the step `k = n + 1`, the one-loop integrand of the split of the
functional of the top level (`levelSplitIntegrand`) has a symbol `𝓜_n(p', p)` along the chain,
and these symbols have singularities of degree at most `2` at `p' ≡ 0, ∓p`, with bounds uniform
in `n` on the compact sets of momenta `p ≢ 0`, `2p ≢ 0`.

The integrand is `½ 𝓜_{A₁} - ½ 𝓜_{A₂} - ½ 𝓜_{Γ₀}`, the combination of the one-loop integrands of
the three families of the split along the configuration `U(B)` in the Landau gauge, the transverse
form `A₁ = P_T Δ̃_k P_T + Q(1)` (`levelSplitFormFamily`), the transverse projection
`A₂ = P_T (1 - Q) P_T + Q(1)` (`levelSplitProjFamily`) and the Laplacian `Γ₀ = D̄_kᵀ D̄_k + P₀`
(`levelLaplacianFamily`), each with the inverse of its value at `B = 0` as the propagator.  Each
family is a vertex family along the chain (`IsVertexFamilyAlong`) whose symbol at `0` is
invertible at `p' ≢ 0`, so its integrand has the symbol of the trace formula
(`IsVertexFamilyAlong.isTorusSymbolAlong_blochFibreIntegrand_ringInverse`), and the symbols add
(`eventually_exists_isTorusSymbolAlong_levelSplitIntegrand`).  The statements are at every level
`j ≤ n + 1`; the top level is `j = n + 1`.

A vertex family has five parts: the complexifications of the translations, which are those of the
fields of the level (`isComplexification_bondTranslationRep`); the class `C²` at `0`, from the
analyticity of the operators along `U(B)` (`analyticAt_cosetLevelSplitForm_apply` etc.); the symbol
at `0`; the covariance near `0` under all the translations of `T^{(n+1)}`; and the symbols of the
vertices.  The symbols at `0` are those of the operators at `U = 1`: `σ(p)^* σ(p)` for `Γ₀(1)`
(`levelLaplacianSymbol`), `1` for `A₂(1)`, whose fibres are `(1 - R)³ + R = 1` off the coset `ℤp`
for the orthogonal projection `R` (`levelRangeProjSymbol_comp_self`), and
`(1 - R) δ (1 - R) + R` for `A₁(1)`, `δ` the symbol of the transverse form `Δ̃_j(1)`.  The
transverse form is analytic only on the tori which admit the step, where the averages of the
levels at `U = 1` are onto; so the vertex families are stated on these tori
(`ChainStepIndex`, along `Filter.comap Subtype.val atTop`), and read back on all the tori of the
chain (`IsTorusSymbolAlong.of_comap`).

## Main definitions

* `ZeroCouplingSetting.ChainStepIndex P n`: the tori of the chain for the step `n + 1` which admit
  the step.

## Main statements

* `ZeroCouplingSetting.isTorusSymbolAlong_blochFibre_extend_cosetLevelLaplacian_one`,
  `ZeroCouplingSetting.isTorusSymbolAlong_blochFibre_extend_cosetLevelSplitProj_one`: the symbols
  `σ^*σ` of `Γ₀(1)` and `1` of `A₂(1)`.
* `ZeroCouplingSetting.exists_isTorusSymbolAlong_cosetLevelSplitForm_one`: the symbol
  `(1 - R) δ (1 - R) + R` of `A₁(1) = P_T Δ̃_j(1) P_T + Q(1)`, invertible off `p ≡ 0`
  (`S-prop:top-level` (c): `γ'₀ |p̂|² ≤ Δ⁰(p)`), from that of the covariance `S̃_j(1)`
  (`Core/LevelSplitFormSymbol.lean`).
* `ZeroCouplingSetting.eventually_isCovariantNear_levelSplitFamilies`: the three families are
  covariant near `0` under all the translations of `T^{(n+1)}` (`S-lem:top-taylor` (i): `U(τ)`
  "commutes with the translations of `T^{(k)}`"; `Core/LevelCosetCovariance.lean`).
* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelLaplacianFamily`,
  `eventually_exists_isVertexFamilyAlong_levelSplitProjFamily`,
  `eventually_exists_isVertexFamilyAlong_levelSplitFormFamily`: the three families are vertex
  families on the tori of the chain which admit the step.
* `ZeroCouplingSetting.eventually_exists_isTorusSymbolAlong_levelSplitIntegrand`: the integrand of
  the split has a symbol along the chain.

## The gaps (sorried)

* `eventually_exists_hasVertexSymbolsAlong_levelSplitFormProjFamilies`: the symbols of the vertices
  of the transverse form and of the transverse projection along the chain (`S-prop:top-level`
  (b), (c), `S-lem:top-taylor`); those of the Laplacian of the cosets are
  `eventually_exists_hasVertexSymbolsAlong_levelLaplacianFamily`
  (`Core/LevelGaugeVertexFamilies.lean`), which rests on the sorried symbols of the vertices of
  `D̄_j(U(B))`.
* `eventually_isUniformInfiniteVolumeIntegrand_of_isTorusSymbolAlong_levelSplitIntegrand`: the
  bounds of `S-prop:top-level` (c)–(e) on every symbol of the integrand of the top level.

## References

* Supplement `S-prop:top-level` (a)–(e), `S-eq:top-split`, `S-eq:top-vertices`,
  `S-lem:top-taylor`, `S-sec:symbols` ("Symbols").
-/

open Filter Representation
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### The symbols at `U = 1` -/

section One

variable (P : ZeroCouplingSetting G L)

/-- **The symbol of the Laplacian of the cosets at `U = 1`** (Supplement `S-sec:symbols`,
"Symbols"): along the chain, the fibre of the complex extension of
`Γ₀(1) = D̄_j(1)ᵀ D̄_j(1) + P₀` (`cosetLevelLaplacian`) at the plane wave of a label `q' ∉ ℤq` is
eventually `σ(p')^* σ(p')` (`levelLaplacianSymbol`): that of `D̄_j(1)ᵀ D̄_j(1)`
(`hasFibreSymbol_adjoint_comp_chainLevelGaugeAction_one`), the projection `P₀` onto the coset
`ℤp` vanishing on the fibre (`blochFibre_extend_realBlochProj_blochPair_zero`). -/
theorem isTorusSymbolAlong_blochFibre_extend_cosetLevelLaplacian_one (n j : ℕ) (hj : j ≤ n + 1) :
    IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' q ↦ blochFibre (P.towerChart n m j hj) (P.towerChart n m j hj) (planeWave q')
        ((cellForm (Site (P.levelSize n m j))).extend
          (P.cosetLevelLaplacian n m (AddMonoidHom.id _) (planeWave q) 1 j)))
      fun p' _ ↦ P.levelLaplacianSymbol n j p' where
  periodic_left ℓ hℓ p' _ := P.levelLaplacianSymbol_add_of_mem_cubicLattice n j p' hℓ
  periodic_right _ _ _ _ := rfl
  continuousOn :=
    ((P.continuous_levelLaplacianSymbol n j).comp continuous_fst).continuousOn
  eventually_apply_torusMomentum := by
    filter_upwards [P.hasFibreSymbol_adjoint_comp_chainLevelGaugeAction_one n j hj]
      with m hm q _ q' hq'
    have h₀ := blochFibre_extend_realBlochProj_blochPair_zero (P.towerChart n m j hj)
      (ρ := P.levelSiteRep n m (AddMonoidHom.id _) j) (e := cellForm (Site (P.levelSize n m j)))
      (isComplexification_siteTranslationRep (P.towerTranslationHom n m j) _) hq'
    rw [cosetLevelLaplacian, RealForm.extend_add, blochFibre_add, h₀, add_zero, hm q']
    rfl

/-- **The symbol of the transverse projection of the split at `U = 1` is `1`** (Supplement
`S-prop:top-level` (a): `Π_V → P_T` as `B → 0`, so that `P_T Π_V P_T` is the identity of `T₀` at
`B = 0`): along the chain, the fibre of the complex extension of
`A₂(1) = P_T (1 - Q(1)) P_T + Q(1)` (`cosetLevelSplitProj`) at the plane wave of a label `q' ∉ ℤq`
is eventually `1`.  The fibre of `Q(1)` is the orthogonal projection `R(p')`
(`isTorusSymbolAlong_blochFibre_extend_cosetLevelRangeProj_one`, `levelRangeProjSymbol_comp_self`),
`Q(1)` commutes with all the translations (`isIntertwiningMap_cosetLevelRangeProj_one`), so that
the fibre of `A₂(1)` is `(1 - R)³ + R = 1`. -/
theorem isTorusSymbolAlong_blochFibre_extend_cosetLevelSplitProj_one (n j : ℕ) (hj : j ≤ n + 1) :
    IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' q ↦ blochFibre (P.towerBondChart n m j hj) (P.towerBondChart n m j hj)
        (planeWave q') ((cellForm (Fin 4 × Site (P.levelSize n m j))).extend
          (P.cosetLevelSplitProj n m (AddMonoidHom.id _) (planeWave q) 1 j)))
      fun _ _ ↦ 1 where
  periodic_left _ _ _ _ := rfl
  periodic_right _ _ _ _ := rfl
  continuousOn := continuousOn_const
  eventually_apply_torusMomentum := by
    filter_upwards [(P.isTorusSymbolAlong_blochFibre_extend_cosetLevelRangeProj_one n j
      hj).eventually_apply_torusMomentum] with m hm q hq q' hq'
    set Q := P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 j
    set e := cellForm (Fin 4 × Site (P.levelSize n m j))
    set c := P.towerBondChart n m j hj
    set R := P.levelRangeProjSymbol n j (torusMomentum q')
    have hQ : (translation ℂ 𝔤ᶜ _ _).IsIntertwiningMap (translation ℂ 𝔤ᶜ _ _) (e.extend Q) :=
      (isComplexification_bondTranslationRep _ _).isIntertwiningMap_extend
        (isIntertwiningMap_cosetLevelRangeProj_one (AddMonoidHom.id _) (planeWave q) hj)
    have hT : (translation ℂ 𝔤ᶜ _ _).IsIntertwiningMap (translation ℂ 𝔤ᶜ _ _) (1 - e.extend Q) :=
      ((translation ℂ 𝔤ᶜ _ _).isIntertwiningMap_id).sub hQ
    have hR : blochFibre c c (planeWave q') (1 - e.extend Q) = 1 - R := by
      rw [blochFibre_sub, Module.End.one_eq_id, blochFibre_id, ← hm q hq q' hq']
      rfl
    have hRR : (1 - R) * (1 - R) = 1 - R := by
      rw [sub_mul, one_mul, mul_sub, mul_one, Module.End.mul_eq_comp,
        P.levelRangeProjSymbol_comp_self, sub_self, sub_zero]
    have hext : e.extend (P.cosetLevelSplitProj n m (AddMonoidHom.id _) (planeWave q) 1 j) =
        (1 - e.extend Q) * ((1 - e.extend Q) * (1 - e.extend Q)) + e.extend Q := by
      simp only [cosetLevelSplitProj, ← RealForm.extendAlgHom_apply, ← Module.End.mul_eq_comp,
        map_add, map_mul, map_sub, map_one, Q]
    simp only [hext, blochFibre_add, Module.End.mul_eq_comp]
    rw [(hT.comp hT).blochFibre_comp, hT.blochFibre_comp, hR, ← hm q hq q' hq',
      ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
    change 1 = (1 - R) * ((1 - R) * (1 - R)) + R
    rw [hRR, hRR, sub_add_cancel]

end One

/-! ### The covariance of the families -/

/-- **The families of the split are covariant under the translations of the top lattice**
(Supplement `S-lem:top-taylor` (i): `A(τ)`, `J(τ)` and `B_k(τB)` "commute with the translations
of `T^{(k)}`"; `S-sec:symbols`, "Symbols"): in the regime, on every torus of the chain for the step
`n + 1`, at every level `j ≤ n + 1` and every label `q` of `T^{(n+1)}`, the transverse form, the
transverse projection and the Laplacian of the split (`levelSplitFormFamily`,
`levelSplitProjFamily`, `levelLaplacianFamily`) are covariant near `B = 0` under all the
translations of the fields `B`: `A(τ_a B) = ρ(a) A(B) ρ(a)⁻¹`, `ρ` the translations `ψ_j` of
`T^{(n+1)}` on the fields of the level `j`.  The configuration in the Landau gauge of a
translated field is the translate of the configuration (`eventually_chainLandauConfig_translation`,
from `levelLandauConfig_translate`), and the operators of the levels and of their cosets are
covariant at every configuration (`isTranslationCovariant_cosetLevelSplitForm`,
`isTranslationCovariant_cosetLevelSplitProj`, `isTranslationCovariant_cosetLevelLaplacian`), the
projections `P₀` onto the cosets `ℤp` and `Q(1)` commuting with all the translations
(`isIntertwiningMap_realBlochProj`, `IsTranslationCovariant.isIntertwiningMap_apply_one`); so the
families along `U(B)` are covariant (`IsTranslationCovariant.isCovariantNear_configFamily`). -/
theorem eventually_isCovariantNear_levelSplitFamilies [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, j ≤ n + 1 →
      ∀ q : Site ((P.chainScales n m).cellNum (n + 1)),
        (translation ℝ (LieSpace G.lieInput_of_compactSpace) _ _).IsCovariantNear
          (bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (P.levelSplitFormFamily n m q j) 0 ∧
        (translation ℝ (LieSpace G.lieInput_of_compactSpace) _ _).IsCovariantNear
          (bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (P.levelSplitProjFamily n m q j) 0 ∧
        (translation ℝ (LieSpace G.lieInput_of_compactSpace) _ _).IsCovariantNear
          (siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (P.levelLaplacianFamily n m q j) 0 := by
  filter_upwards [eventually_chainLandauConfig_translation] with P hP n m j hj q
  have hc : ∀ g, ∀ᶠ B in nhds 0, P.chainLandauConfig n m
      (translation ℝ (LieSpace G.lieInput_of_compactSpace) _ _ g B) =
        StraightExtension.translate (P.chainLandauConfig n m B)
          (-((P.fineTranslationHom n m).comp (AddMonoidHom.id _)) g.toAdd) :=
    hP n m
  have h₁ := (P.isTranslationCovariant_cosetLevelSplitForm (AddMonoidHom.id _) (planeWave q)
    hj).isCovariantNear_configFamily hc
  have h₂ := (P.isTranslationCovariant_cosetLevelSplitProj (AddMonoidHom.id _) (planeWave q)
    hj).isCovariantNear_configFamily hc
  have h₃ := (P.isTranslationCovariant_cosetLevelLaplacian (AddMonoidHom.id _) (planeWave q)
    hj).isCovariantNear_configFamily hc
  simp only [levelBondRep, levelSiteRep, AddMonoidHom.comp_id] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

/-! ### The gaps -/

/-- **The vertices of the transverse form and of the transverse projection of the split have
symbols along the chain** (Supplement `S-prop:top-level` (b), (c), `S-eq:top-vertices`, with the
Taylor coefficients of `S-lem:top-taylor`; `S-sec:symbols`, "Symbols"): in the regime, for every
step `n + 1` and level `j ≤ n + 1`, the vertices of first and second order of the transverse form
and of the transverse projection of the split (`levelSplitFormFamily`, `levelSplitProjFamily`) at
the plane waves of the labels `q` have fibres on the cells of `T^{(n+1)}` which are, on the tori
of the chain of large side, functions `s₁(p', p)`, `s₁'(p', p)`, `s₂(p', p)` of the momenta alone,
periodic and continuous off their singular points (`HasVertexSymbolsAlong`).

The planned proof, as for the Laplacian of the cosets
(`eventually_exists_hasVertexSymbolsAlong_levelLaplacianFamily`): the families of `Q_j(U(B))`, of
its transpose and of the Feynman operator of the cosets are vertex families, and the covariance
`S̃_j = Q_j Δ̃⁻¹ Q_jᵀ`, the ghost operator, the projection `Q` and the transverse form `Δ̃_j` are
built from them by the rules of the vertex families (`IsVertexFamilyAlong.comp`,
`IsVertexFamilyAlong.ringInverse`, `IsVertexFamilyAlong.add_const`), with the symbols at `U = 1`
of `Core/LevelSplitFormSymbol.lean`.

**Sorried**: the vertex families of `Q_j(U(B))` and of the Feynman operator of the cosets, and their
assembly. -/
theorem eventually_exists_hasVertexSymbolsAlong_levelSplitFormProjFamilies
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      (∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m q ↦ P.levelSplitFormFamily n m q j) s₁ s₁' s₂) ∧
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m q ↦ P.levelSplitProjFamily n m q j) s₁ s₁' s₂ := by
  have _ := @AddAction.FundamentalChart.ofFree.{0, 0}
  have _ := @Representation.IsIntertwiningMap.blochFibre_comp.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @ZeroCouplingSetting.exists_hasFibreSymbol_chainLevelStep_one
  have _ := @ZeroCouplingSetting.exists_hasFibreSymbol_chainGaugeInvariantHessian_one
  have _ := @ZeroCouplingSetting.exists_hasFibreSymbol_adjoint_chainLevelStep_one
  have _ := @ZeroCouplingSetting.isIntertwiningMap_extendHom_chainLevelStep_one.{0}
  have _ := @ZeroCouplingSetting.isIntertwiningMap_extendHom_chainLevelGaugeAction_one.{0}
  have _ := @ZeroCouplingSetting.isIntertwiningMap_extend_chainGaugeInvariantHessian_one.{0}
  have _ := @ZeroCouplingSetting.isIntertwiningMap_translation_complexChainLevelStep_one
  have _ := @ZeroCouplingSetting.isIntertwiningMap_translation_complexChainGaugeInvariantHessian_one
  have _ := @HasFibreSymbol.comp.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @HasFibreSymbol.add.{0, 0, 0, 0, 0, 0, 0}
  have _ := @HasFibreSymbol.smul.{0, 0, 0, 0, 0, 0, 0}
  have _ := @HasFibreSymbol.ringInverse.{0, 0, 0, 0}
  have _ := @continuous_kernelSymbol.{0, 0, 0, 0}
  have _ := @Representation.IsKerIntertwining.blochComponent_of_ne.{0, 0, 0, 0, 0, 0, 0}
  have _ := @IsVertexFamilyAlong.comp.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  sorry

/-- **The vertices of the families of the split have symbols along the chain** (Supplement
`S-prop:top-level` (b)–(d), `S-eq:top-vertices`, with the Taylor coefficients of
`S-lem:top-taylor`; `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local
operators the fibre of each operator at `U = 1` is its infinite-volume symbol"): in the regime,
for every step `n + 1` and level `j ≤ n + 1`, the vertices of first and second order of the
transverse form, of the transverse projection and of the Laplacian of the split
(`levelSplitFormFamily`, `levelSplitProjFamily`, `levelLaplacianFamily`) at the plane waves of
the labels `q` have fibres on the cells of `T^{(n+1)}` which are, on the tori of the chain of
large side, functions `s₁(p', p)`, `s₁'(p', p)`, `s₂(p', p)` of the momenta alone, periodic and
continuous off their singular points (`HasVertexSymbolsAlong`): the Laplacian of the cosets by the
rules of the vertex families from `D̄_j(U(B))` and its transpose
(`eventually_exists_hasVertexSymbolsAlong_levelLaplacianFamily`), the transverse form and
projection from those of `Q_j(U(B))` and the Feynman operator
(`eventually_exists_hasVertexSymbolsAlong_levelSplitFormProjFamilies`). -/
theorem eventually_exists_hasVertexSymbolsAlong_levelSplitFamilies [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      (∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m q ↦ P.levelSplitFormFamily n m q j) s₁ s₁' s₂) ∧
      (∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m q ↦ P.levelSplitProjFamily n m q j) s₁ s₁' s₂) ∧
      (∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerChart n m j hj)
        (fun m ↦ P.towerChart n m j hj) (fun m ↦ cellForm (Site (P.levelSize n m j)))
        (fun m ↦ cellForm (Site (P.levelSize n m j)))
        (fun m q ↦ P.levelLaplacianFamily n m q j) s₁ s₁' s₂) := by
  filter_upwards [eventually_exists_hasVertexSymbolsAlong_levelSplitFormProjFamilies,
    eventually_exists_hasVertexSymbolsAlong_levelLaplacianFamily] with P h₁ h₂ n j hj
  exact ⟨(h₁ n j hj).1, (h₁ n j hj).2, h₂ n j hj⟩

/-- **The transverse form of the split at `U = 1` has a symbol, invertible off `p ≡ 0`**
(Supplement `S-prop:top-level` (c): "`Δ⁰` is the minimal form `Δ_k` … on transverse fields …
so `γ'₀ |p̂|² ≤ Δ⁰(p) ≤ γ'₁ |p̂|²`"; `S-sec:symbols`, "Symbols"): for every setting, every step
`n + 1` and level `j ≤ n + 1`, the fibres of the complex extension of
`A₁(1) = P_T Δ̃_j(1) P_T + Q(1)` (`cosetLevelSplitForm` at `U = 1`) at the plane waves of the
labels `q' ∉ ℤq` are, on the tori of the chain of large side, a function `f(p')` of the momentum
alone, periodic and continuous off `p' ≡ 0`, and `f(p')` is invertible at `p' ≢ 0`.

With `R(p)` the symbol of `Q(1)` (`levelRangeProjSymbol`), the orthogonal projection onto the
range of the symbol `σ(p)` of `D̄_j(1)`, `f = (1 - R) δ (1 - R) + R` (`levelSplitFormSymbol`) for
the symbol `δ = a - a σ (σ^* a σ)⁻¹ σ^* a` of `Δ̃_j(1)`, `a = s⁻¹` and `s` the symbol of the
covariance `S̃_j(1)` of the cosets (`exists_isTorusSymbolAlong_cosetLevelCovariance_one`,
`isTorusSymbolAlong_blochFibre_extend_cosetLevelSplitForm_one`); `s(p)` is positive definite at
`p ≢ 0`, so `f(p)` is invertible there (`isUnit_levelSplitFormSymbol`); the averages `Q_j(1)` are
onto on every torus (`ZeroCouplingSetting.surjective_seqComp_chainLevelStep_one`). -/
theorem exists_isTorusSymbolAlong_cosetLevelSplitForm_one (P : ZeroCouplingSetting G L)
    (n j : ℕ) (hj : j ≤ n + 1) :
    ∃ f : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
        (fun m q' q ↦ blochFibre (P.towerBondChart n m j hj) (P.towerBondChart n m j hj)
          (planeWave q') ((cellForm (Fin 4 × Site (P.levelSize n m j))).extend
            (P.cosetLevelSplitForm n m (AddMonoidHom.id _) (planeWave q) 1 j)))
        (fun p' _ ↦ f p') ∧
      ∀ p, 0 < momentumDist p → IsUnit (f p) := by
  obtain ⟨s, hs, hpos⟩ := P.exists_isTorusSymbolAlong_cosetLevelCovariance_one n j hj
  exact ⟨_, P.isTorusSymbolAlong_blochFibre_extend_cosetLevelSplitForm_one n j hj hs hpos,
    fun p hp ↦ P.isUnit_levelSplitFormSymbol n j hp (hpos p hp)⟩

/-- **The bounds of the integrand of the split** (Supplement `S-prop:top-level` (c)–(e):
`S-eq:top-integral`, "the singular points `0` and `∓p₀` … are separated because `p₀ ≠ 0`; at each
the singularity has the degree `2`", and "the constants `C` of (b)–(d) do not depend on `p₀`",
nor on `k`): in the regime, every family `𝓜_n` of symbols along the chain of the integrands of
the split of the top levels (`levelSplitIntegrand` at the level `n + 1`) is a family of integrands
of `S-lem:infinite-volume` with singularities of degree at most `2` at `p' ≡ 0, ∓p`, with bounds
uniform in `n` on the compact sets of momenta `p ≢ 0`, `2p ≢ 0`.

The statement is about every symbol: a symbol is determined off its singular points by the
family, the momenta of the tori of the chain being dense (as for all the tori,
`IsTorusSymbolOf.eqOn`).  Each `𝓜_n` is asked for its own bounds on the compact sets of momenta
`p ≢ 0`, which may contain points with `2p ≡ 0`, beyond the source's (e): they are expected to
hold there too (tentative, until this theorem is proved), since the vertices `S-eq:top-vertices`
are bounded with constants independent of `p₀`, each term of the integrand being singular at
only two of the points `0, ∓p`, separated since `p ≢ 0`, and the symbols of the vertices read the
components of the plane waves `e^{±ip·x}` separately.

**Sorried**: the bounds `S-eq:top-vertices` of the vertices are not formalised. -/
theorem eventually_isUniformInfiniteVolumeIntegrand_of_isTorusSymbolAlong_levelSplitIntegrand
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L,
      ∀ M : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
        (∀ n, IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {-1, 0, 1}
          (fun m q' q ↦ P.levelSplitIntegrand n m q (n + 1) (planeWave q')) (M n)) →
        IsUniformInfiniteVolumeIntegrand {-1, 0, 1} 2
          {p | 0 < momentumDist p ∧ 0 < momentumDist (2 • p)} M := by
  have _ := @inv_smul_sum_not_mem_zmultiples_planeWave_eq_torusMean
  have _ := @IsInfiniteVolumeIntegrand.of_pair_rpow.{0, 0}
  sorry

/-! ### The vertex families of the split -/

/-- **The tori of the chain for the step `n + 1` which admit the step**: the indices `m` with
`(P.chainScales n m).AdmitsStep (L^e) (n + 1)`, all `m` large enough
(`Scales.eventually_admitsStep_torusChain`), on which the averages of the levels at `U = 1` are
onto and the families of the split are analytic at `B = 0`. -/
abbrev ChainStepIndex (P : ZeroCouplingSetting G L) (n : ℕ) : Type :=
  {m : ℕ // (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)}

/-- **The family of the Laplacian of the cosets is a vertex family along the chain** (Supplement
`S-sec:symbols`, "Symbols"; `S-prop:top-level` (d)), on the tori which admit the step: its symbol
at `0` is `σ(p')^* σ(p')` (`levelLaplacianSymbol`,
`isTorusSymbolAlong_blochFibre_extend_cosetLevelLaplacian_one`), invertible at `p' ≢ 0`
(`isUnit_levelLaplacianSymbol`); it is analytic at `0` (`analyticAt_cosetLevelLaplacian_apply`),
covariant (`eventually_isCovariantNear_levelSplitFamilies`), and its vertices have symbols
(`eventually_exists_hasVertexSymbolsAlong_levelSplitFamilies`). -/
theorem eventually_exists_isVertexFamilyAlong_levelLaplacianFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace) (Fin 4 → Fin (L ^ (n + 1 - j))) 𝔤ᶜ
          (Fin 4 → Fin (L ^ (n + 1 - j))) 𝔤ᶜ,
        s.f₀ = P.levelLaplacianSymbol n j ∧
        IsVertexFamilyAlong ((atTop : Filter ℕ).comap Subtype.val)
          (fun a : P.ChainStepIndex n ↦ P.towerChart n a.1 j hj)
          (fun a ↦ P.towerChart n a.1 j hj) (fun a ↦ cellForm (Site (P.levelSize n a.1 j)))
          (fun a ↦ cellForm (Site (P.levelSize n a.1 j)))
          (fun a ↦ siteTranslationRep (P.towerTranslationHom n a.1 j) G.lieInput_of_compactSpace)
          (fun a ↦ siteTranslationRep (P.towerTranslationHom n a.1 j) G.lieInput_of_compactSpace)
          (fun a q ↦ P.levelLaplacianFamily n a.1 q j) s := by
  filter_upwards [eventually_isCovariantNear_levelSplitFamilies,
    eventually_exists_hasVertexSymbolsAlong_levelSplitFamilies,
    eventually_analyticAt_chainLandauConfig] with P hcov hvert hA n j hj
  obtain ⟨s₁, s₁', s₂, hv⟩ := (hvert n j hj).2.2
  refine ⟨⟨P.levelLaplacianSymbol n j, s₁, s₁', s₂⟩, rfl,
    fun _ ↦ isComplexification_siteTranslationRep _ _,
    fun _ ↦ isComplexification_siteTranslationRep _ _,
    fun a q ↦ (hcov n a.1 j hj q).2.2, fun a q ↦ ?_, ?_, hv.comap Subtype.val⟩
  · exact (analyticAt_configFamily fun v ↦ analyticAt_cosetLevelLaplacian_apply
      (AddMonoidHom.id _) (planeWave q) (hA n a.1).2 (hA n a.1).1 hj v).contDiffAt
  · refine ((P.isTorusSymbolAlong_blochFibre_extend_cosetLevelLaplacian_one n j hj).comap
      Subtype.val).congr (fun a q' q ↦ ?_) fun _ _ ↦ rfl
    simp only [RealForm.extendHom_self, coe_configFamily, (hA n a.1).1]

/-- **The family of the transverse projection of the split is a vertex family along the chain**
(Supplement `S-prop:top-level` (a), (d)), on the tori which admit the step: its symbol at `0` is
`1` (`isTorusSymbolAlong_blochFibre_extend_cosetLevelSplitProj_one`); it is analytic at `0`
(`analyticAt_cosetLevelSplitProj_apply`), covariant
(`eventually_isCovariantNear_levelSplitFamilies`), and its vertices have symbols
(`eventually_exists_hasVertexSymbolsAlong_levelSplitFamilies`). -/
theorem eventually_exists_isVertexFamilyAlong_levelSplitProjFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ,
        s.f₀ = 1 ∧
        IsVertexFamilyAlong ((atTop : Filter ℕ).comap Subtype.val)
          (fun a : P.ChainStepIndex n ↦ P.towerBondChart n a.1 j hj)
          (fun a ↦ P.towerBondChart n a.1 j hj)
          (fun a ↦ cellForm (Fin 4 × Site (P.levelSize n a.1 j)))
          (fun a ↦ cellForm (Fin 4 × Site (P.levelSize n a.1 j)))
          (fun a ↦ bondTranslationRep (P.towerTranslationHom n a.1 j) G.lieInput_of_compactSpace)
          (fun a ↦ bondTranslationRep (P.towerTranslationHom n a.1 j) G.lieInput_of_compactSpace)
          (fun a q ↦ P.levelSplitProjFamily n a.1 q j) s := by
  filter_upwards [eventually_isCovariantNear_levelSplitFamilies,
    eventually_exists_hasVertexSymbolsAlong_levelSplitFamilies,
    eventually_analyticAt_chainLandauConfig] with P hcov hvert hA n j hj
  obtain ⟨s₁, s₁', s₂, hv⟩ := (hvert n j hj).2.1
  refine ⟨⟨1, s₁, s₁', s₂⟩, rfl,
    fun _ ↦ isComplexification_bondTranslationRep _ _,
    fun _ ↦ isComplexification_bondTranslationRep _ _,
    fun a q ↦ (hcov n a.1 j hj q).2.1, fun a q ↦ ?_, ?_, hv.comap Subtype.val⟩
  · exact (analyticAt_configFamily fun v ↦ analyticAt_cosetLevelSplitProj_apply
      (AddMonoidHom.id _) (planeWave q) (hA n a.1).2 (hA n a.1).1 hj v).contDiffAt
  · refine ((P.isTorusSymbolAlong_blochFibre_extend_cosetLevelSplitProj_one n j hj).comap
      Subtype.val).congr (fun a q' q ↦ ?_) fun _ _ ↦ rfl
    simp only [RealForm.extendHom_self, coe_configFamily, (hA n a.1).1]

/-- **The family of the transverse form of the split is a vertex family along the chain**
(Supplement `S-prop:top-level` (b), (c)), on the tori which admit the step: its symbol at `0` is
that of
`A₁(1) = P_T Δ̃_j(1) P_T + Q(1)`, invertible at `p' ≢ 0`
(`exists_isTorusSymbolAlong_cosetLevelSplitForm_one`); it is analytic at `0`
(`analyticAt_cosetLevelSplitForm_apply`), covariant
(`eventually_isCovariantNear_levelSplitFamilies`), and its vertices have symbols
(`eventually_exists_hasVertexSymbolsAlong_levelSplitFamilies`). -/
theorem eventually_exists_isVertexFamilyAlong_levelSplitFormFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ,
        (∀ p, 0 < momentumDist p → IsUnit (s.f₀ p)) ∧
        IsVertexFamilyAlong ((atTop : Filter ℕ).comap Subtype.val)
          (fun a : P.ChainStepIndex n ↦ P.towerBondChart n a.1 j hj)
          (fun a ↦ P.towerBondChart n a.1 j hj)
          (fun a ↦ cellForm (Fin 4 × Site (P.levelSize n a.1 j)))
          (fun a ↦ cellForm (Fin 4 × Site (P.levelSize n a.1 j)))
          (fun a ↦ bondTranslationRep (P.towerTranslationHom n a.1 j) G.lieInput_of_compactSpace)
          (fun a ↦ bondTranslationRep (P.towerTranslationHom n a.1 j) G.lieInput_of_compactSpace)
          (fun a q ↦ P.levelSplitFormFamily n a.1 q j) s := by
  filter_upwards [eventually_isCovariantNear_levelSplitFamilies,
    eventually_exists_hasVertexSymbolsAlong_levelSplitFamilies,
    eventually_analyticAt_chainLandauConfig]
    with P hcov hvert hA n j hj
  obtain ⟨s₁, s₁', s₂, hv⟩ := (hvert n j hj).1
  obtain ⟨f, hf, hfu⟩ := P.exists_isTorusSymbolAlong_cosetLevelSplitForm_one n j hj
  refine ⟨⟨f, s₁, s₁', s₂⟩, hfu,
    fun _ ↦ isComplexification_bondTranslationRep _ _,
    fun _ ↦ isComplexification_bondTranslationRep _ _,
    fun a q ↦ (hcov n a.1 j hj q).1, fun a q ↦ ?_, ?_, hv.comap Subtype.val⟩
  · exact (analyticAt_configFamily fun v ↦ analyticAt_cosetLevelSplitForm_apply
      (AddMonoidHom.id _) (planeWave q) (hA n a.1).2 (hA n a.1).1 hj v).contDiffAt
  · refine (hf.comap Subtype.val).congr (fun a q' q ↦ ?_) fun _ _ ↦ rfl
    simp only [RealForm.extendHom_self, coe_configFamily, (hA n a.1).1]

/-! ### The symbol of the integrand -/

/-- **The integrand of the split has a symbol along the chain** (Supplement `S-sec:symbols`,
"Symbols": "the second-order coefficient in `t` of each quantity of this section, restricted to
`X_𝒪`, is `Σ_{p' ∈ 𝒪 ∪ (-𝒪)} 𝓜(p', p)`, where `𝓜` is the one-loop integrand of its Bloch form
… For `N` larger than the ranges of the local operators the fibre of each operator at `U = 1` is
its infinite-volume symbol"; `S-eq:top-split`): in the regime, for every step `n + 1` and level
`j ≤ n + 1`, the one-loop integrand of the split (`levelSplitIntegrand`) has a symbol `𝓜(p', p)`
along the chain (`IsTorusSymbolAlong`), with the singular points `p' ≡ 0, ∓p`.

The three families of the split are vertex families on the tori which admit the step
(`eventually_exists_isVertexFamilyAlong_levelSplitFormFamily` and its companions), invertible at
`0` there (`isUnit_cosetLevelSplitForm_one` etc.), with symbols at `0` invertible off `p' ≡ 0`;
so their integrands have the symbols of the trace formula
(`IsVertexFamilyAlong.isTorusSymbolAlong_blochFibreIntegrand_ringInverse`), which add, and all
the tori of the chain of large side admit the step (`IsTorusSymbolAlong.of_comap`). -/
theorem eventually_exists_isTorusSymbolAlong_levelSplitIntegrand [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, j ≤ n + 1 →
      ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
        IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {-1, 0, 1}
          (fun m q' q ↦ P.levelSplitIntegrand n m q j (planeWave q')) M := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelSplitFormFamily,
    eventually_exists_isVertexFamilyAlong_levelSplitProjFamily,
    eventually_exists_isVertexFamilyAlong_levelLaplacianFamily,
    eventually_analyticAt_chainLandauConfig]
    with P h₁ h₂ h₃ hA n j hj
  obtain ⟨s₁, hs₁, hv₁⟩ := h₁ n j hj
  obtain ⟨s₂, hs₂, hv₂⟩ := h₂ n j hj
  obtain ⟨s₃, hs₃, hv₃⟩ := h₃ n j hj
  -- the three families are invertible at `0` on the tori which admit the step
  have hU₁ : ∀ᶠ a in (atTop : Filter ℕ).comap Subtype.val, ∀ q,
      IsUnit (P.levelSplitFormFamily n (a : P.ChainStepIndex n).1 q j 0) :=
    .of_forall fun a q ↦ isUnit_configFamily_iff.2 <| by
      rw [(hA n a.1).1]
      exact isUnit_cosetLevelSplitForm_one _ _ hj
  have hU₂ : ∀ᶠ a in (atTop : Filter ℕ).comap Subtype.val, ∀ q,
      IsUnit (P.levelSplitProjFamily n (a : P.ChainStepIndex n).1 q j 0) :=
    .of_forall fun a q ↦ isUnit_configFamily_iff.2 <| by
      rw [(hA n a.1).1]
      exact isUnit_cosetLevelSplitProj_one _ _ hj
  have hU₃ : ∀ᶠ a in (atTop : Filter ℕ).comap Subtype.val, ∀ q,
      IsUnit (P.levelLaplacianFamily n (a : P.ChainStepIndex n).1 q j 0) :=
    .of_forall fun a q ↦ isUnit_configFamily_iff.2 <| by
      rw [(hA n a.1).1]
      exact isUnit_cosetLevelLaplacian_one _ _ hj
  have i₁ := hv₁.isTorusSymbolAlong_blochFibreIntegrand_ringInverse hU₁ hs₁
  have i₂ := hv₂.isTorusSymbolAlong_blochFibreIntegrand_ringInverse hU₂ (by
    rw [hs₂]
    exact fun _ _ ↦ isUnit_one)
  have i₃ := hv₃.isTorusSymbolAlong_blochFibreIntegrand_ringInverse hU₃ (by
    rw [hs₃]
    exact fun _ hp ↦ P.isUnit_levelLaplacianSymbol n j hp)
  exact ⟨_, IsTorusSymbolAlong.of_comap (by
    rw [Subtype.range_coe_subtype]
    exact Scales.eventually_admitsStep_torusChain (L := L) (hL := P.odd_L) (h3 := P.three_le_L)
      (n := n) (e := P.e))
    (((i₁.const_smul (1 / 2 : ℝ)).add (i₂.const_smul (-1 / 2 : ℝ))).add
      (i₃.const_smul (-1 / 2 : ℝ)))⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
