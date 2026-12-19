import CoreLean.WilsonLoop.Core.LevelSplitVertexFamilies
import CoreLean.WilsonLoop.Core.LevelTopSplitIntegrand
import CoreLean.WilsonLoop.Core.UniformInfiniteVolumeIntegrand
import CoreLean.WilsonLoop.Core.VertexFamilyIntegrand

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

The three families are vertex families by the rules of the vertex families
(`Core/LevelGaugeVertexFamilies.lean`, `Core/LevelSplitVertexFamilies.lean`), from the families
of `D̄_j(U(B))`, `Q_j(U(B))` and the Feynman operator of the cosets
(`Core/LevelCovarianceVertexFamilies.lean`), whose vertices have symbols by the sorried leaves
there.  Their symbols at `0` are those of the operators at `U = 1`: `σ(p)^* σ(p)` for `Γ₀(1)`
(`levelLaplacianSymbol`), `1` for `A₂(1)`, and `(1 - R) δ (1 - R) + R` for `A₁(1)`, `δ` the symbol
of the transverse form `Δ̃_j(1)`.

## Main statements

* `ZeroCouplingSetting.isTorusSymbolAlong_blochFibre_extend_cosetLevelLaplacian_one`: the symbol
  `σ^*σ` of `Γ₀(1)`.
* `ZeroCouplingSetting.eventually_exists_isTorusSymbolAlong_levelSplitIntegrand`: the integrand of
  the split has a symbol along the chain.

## The gap (sorried)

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

end One

/-! ### The gap -/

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

/-! ### The symbol of the integrand -/

/-- **The integrand of the split has a symbol along the chain** (Supplement `S-sec:symbols`,
"Symbols": "the second-order coefficient in `t` of each quantity of this section, restricted to
`X_𝒪`, is `Σ_{p' ∈ 𝒪 ∪ (-𝒪)} 𝓜(p', p)`, where `𝓜` is the one-loop integrand of its Bloch form
… For `N` larger than the ranges of the local operators the fibre of each operator at `U = 1` is
its infinite-volume symbol"; `S-eq:top-split`): in the regime, for every step `n + 1` and level
`j ≤ n + 1`, the one-loop integrand of the split (`levelSplitIntegrand`) has a symbol `𝓜(p', p)`
along the chain (`IsTorusSymbolAlong`), with the singular points `p' ≡ 0, ∓p`.

The three families of the split are vertex families along the chain
(`eventually_exists_isVertexFamilyAlong_levelSplitFormFamily`,
`eventually_exists_isVertexFamilyAlong_levelSplitProjFamily`,
`eventually_exists_isVertexFamilyAlong_levelLaplacianFamily`), invertible at `0`
(`isUnit_cosetLevelSplitForm_one` etc.), with symbols at `0` invertible off `p' ≡ 0`; so their
integrands have the symbols of the trace formula
(`IsVertexFamilyAlong.isTorusSymbolAlong_blochFibreIntegrand_ringInverse`), which add. -/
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
  -- the three families are invertible at `0`
  have hU₁ : ∀ᶠ m in atTop, ∀ q, IsUnit (P.levelSplitFormFamily n m q j 0) :=
    .of_forall fun m q ↦ isUnit_configFamily_iff.2 <| by
      rw [(hA n m).1]
      exact isUnit_cosetLevelSplitForm_one _ _ hj
  have hU₂ : ∀ᶠ m in atTop, ∀ q, IsUnit (P.levelSplitProjFamily n m q j 0) :=
    .of_forall fun m q ↦ isUnit_configFamily_iff.2 <| by
      rw [(hA n m).1]
      exact isUnit_cosetLevelSplitProj_one _ _ hj
  have hU₃ : ∀ᶠ m in atTop, ∀ q, IsUnit (P.levelLaplacianFamily n m q j 0) :=
    .of_forall fun m q ↦ isUnit_configFamily_iff.2 <| by
      rw [(hA n m).1]
      exact isUnit_cosetLevelLaplacian_one _ _ hj
  have i₁ := hv₁.isTorusSymbolAlong_blochFibreIntegrand_ringInverse hU₁ hs₁
  have i₂ := hv₂.isTorusSymbolAlong_blochFibreIntegrand_ringInverse hU₂ (by
    rw [hs₂]
    exact fun _ _ ↦ isUnit_one)
  have i₃ := hv₃.isTorusSymbolAlong_blochFibreIntegrand_ringInverse hU₃ (by
    rw [hs₃]
    exact fun _ hp ↦ P.isUnit_levelLaplacianSymbol n j hp)
  exact ⟨_, ((i₁.const_smul (1 / 2 : ℝ)).add (i₂.const_smul (-1 / 2 : ℝ))).add
    (i₃.const_smul (-1 / 2 : ℝ))⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
