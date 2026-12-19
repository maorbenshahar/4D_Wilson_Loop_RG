import CoreLean.WilsonLoop.Core.CurrentWindowLimit
import CoreLean.WilsonLoop.Core.LevelCovarianceVertexFamilies

/-!
# The symbol of the integrand of the terms of the current along the chain

Supplement `S-sec:symbols` ("Symbols": "for `N` larger than the ranges of the local operators the
fibre of each operator at `U = 1` is its infinite-volume symbol, because inverses, projections,
and Schur complements are taken fibrewise") and `S-prop:one-loop-window`, Step 2 (the omitted
points avoid "the singular points of the integrands of the level, where these integrands are
therefore bounded"): on the tori `𝕋_m` of the chain for the step `n + 1`, the one-loop integrand
`levelCurrentFibreIntegrand` of the term `𝒥^{(j)}` of the current has a symbol `𝓜(p', p)` along
the chain (`IsTorusSymbolAlong`), with the singular points `p' ≡ 0, ∓p`.  So at fixed momenta
`(p', p)` off these points the integrand is eventually the number `𝓜(p', p)`, and in particular
bounded (`IsTorusSymbolAlong.eventually_norm_le`).

The integrand is `𝓜_{Z^{(j)}} - 𝓜_{j+1} + 𝓜_j`, the integrand of the normalisation of the step
minus those of the functionals of the levels `j + 1` and `j` (`levelFibreIntegrand`), each a
combination of the one-loop integrands of the covariance and ghost families of the cosets of its
level (`levelCovarianceFamily`, `levelGhostFamily`) with the inverses of their values at `B = 0`
as propagators.  Both families are vertex families along the chain
(`eventually_exists_isVertexFamilyAlong_levelCovarianceFamily`,
`eventually_exists_isVertexFamilyAlong_levelGhostFamily`, `Core/LevelCovarianceVertexFamilies.lean`)
with symbols at `0` invertible off `p ≡ 0`, so their integrands have the symbols of the trace
formula (`IsVertexFamilyAlong.isTorusSymbolAlong_blochFibreIntegrand_ringInverse`), which add.

## Main statements

* `IsTorusSymbolAlong.eventually_norm_le`: a family with a symbol is eventually bounded at fixed
  regular momenta.
* `ZeroCouplingSetting.eventually_exists_isTorusSymbolAlong_levelFibreIntegrand`: the integrand of
  the functional of a level has a symbol along the chain.
* `ZeroCouplingSetting.eventually_exists_isTorusSymbolAlong_levelCurrentFibreIntegrand`: **the
  integrand of the term of the current has a symbol along the chain**.
* `ZeroCouplingSetting.eventually_exists_norm_levelCurrentFibreIntegrand_le`: **it is bounded at
  fixed momenta off its singular points**, on the tori of large side.

## The gap (sorried)

* `eventually_exists_isTorusSymbolAlong_levelNormalisationFibreIntegrand`: the symbol of the
  integrand of the normalisation of a step.

## References

* Supplement `S-sec:symbols` ("Cosets", "Symbols"), `S-eq:two-brackets`, `S-eq:current-term`,
  `S-prop:one-loop-window` (Step 2), `S-prop:current-terms`.
-/

open Filter Representation
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### A family with a symbol is bounded at fixed regular momenta -/

namespace IsTorusSymbolAlong

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] {α : Type*} {l : Filter α} {K : α → ℕ}
  [∀ a, NeZero (K a)] {S : Finset ℤ} {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
  {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}

omit [∀ a, NeZero (K a)] in
/-- **A family with a symbol is eventually bounded at fixed momenta** (Supplement `S-sec:symbols`,
"Symbols": the integrands "whose symbols do not depend on `K`"): if `M` is a symbol of `g` along
`l`, then at the momenta `x`, `y` of labels `q ≠ 0` and `q' ∉ ℤq`, eventually `‖g_a(q', q)‖` is
the number `‖M(y, x)‖`. -/
theorem eventually_norm_le (h : IsTorusSymbolAlong l K S g M) (x y : EuclideanSpace ℝ ι) :
    ∀ᶠ a in l, ∀ q q' : ι → ZMod (K a), q ≠ 0 → q' ∉ AddSubgroup.zmultiples q →
      torusMomentum q = x → torusMomentum q' = y → ‖g a q' q‖ ≤ ‖M y x‖ := by
  filter_upwards [h.eventually_apply_torusMomentum] with a ha q q' hq hq' hx hy
  rw [← ha q hq q' hq', hx, hy]

end IsTorusSymbolAlong

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-! ### The gap -/

/-- **The integrand of the normalisation of a step has a symbol along the chain** (Supplement
`S-sec:symbols`, "Symbols", for `log Z^{(j)}` in the form `-log det (L q) - ½ log det Γ + const`
of [WL] `eq:gaussian-normalisation`): in the regime, for every step `n + 1` and level `j ≤ n`, the
one-loop integrand of the normalisation of the step `j + 1` (`levelNormalisationFibreIntegrand`)
has a symbol `𝓜(p', p)` along the chain, with the singular points `p' ≡ 0, ∓p`.

The planned proof is that of the functionals of the levels
(`eventually_exists_isTorusSymbolAlong_levelFibreIntegrand`): the map of the central bonds and the
form `Γ` of the level along `U(B)` (`levelCentralOperator`, `levelGammaOperator`) are vertex
families along the chain, whose values at `U = 1` have invertible symbols; their integrands have
the symbols of the trace formula.

**Sorried**: the symbols of the operators of the unit lattice along the chain are not formalised. -/
theorem eventually_exists_isTorusSymbolAlong_levelNormalisationFibreIntegrand
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
        IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {-1, 0, 1}
          (fun m q' q ↦ P.levelNormalisationFibreIntegrand n m q j (planeWave q')) M := by
  have _ := @IsVertexFamilyAlong.isTorusSymbolAlong_blochFibreIntegrand_ringInverse.{0, 0, 0, 0,
    0, 0}
  sorry

/-! ### The symbols of the integrands -/

/-- **The integrand of the functional of a level has a symbol along the chain** (Supplement
`S-sec:symbols`, "Symbols"; `S-eq:two-brackets`): in the regime, for every step `n + 1` and level
`j ≤ n + 1`, the one-loop integrand of the functional of the level (`levelFibreIntegrand`) has a
symbol `𝓜(p', p)` along the chain, with the singular points `p' ≡ 0, ∓p`.

The covariance and the ghost families of the cosets are vertex families along the chain
(`eventually_exists_isVertexFamilyAlong_levelCovarianceFamily`,
`eventually_exists_isVertexFamilyAlong_levelGhostFamily`), invertible at `0`
(`isUnit_cosetLevelCovariance_one`, `isUnit_cosetLevelGhostOperator_one`), with symbols at `0`
invertible off `p ≡ 0`; so their integrands have the symbols of the trace formula
(`IsVertexFamilyAlong.isTorusSymbolAlong_blochFibreIntegrand_ringInverse`), which add. -/
theorem eventually_exists_isTorusSymbolAlong_levelFibreIntegrand [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, j ≤ n + 1 →
      ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
        IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {-1, 0, 1}
          (fun m q' q ↦ P.levelFibreIntegrand n m q j (planeWave q')) M := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelCovarianceFamily,
    eventually_exists_isVertexFamilyAlong_levelGhostFamily,
    eventually_analyticAt_chainLandauConfig] with P h₁ h₂ hA n j hj
  obtain ⟨s₁, hs₁, hv₁⟩ := h₁ n j hj
  obtain ⟨s₂, hs₂, hv₂⟩ := h₂ n j hj
  have hU₁ : ∀ᶠ m in atTop, ∀ q, IsUnit (P.levelCovarianceFamily n m q j 0) :=
    .of_forall fun m q ↦ isUnit_configFamily_iff.2 <| by
      rw [(hA n m).1]
      exact isUnit_cosetLevelCovariance_one _ _ hj
  have hU₂ : ∀ᶠ m in atTop, ∀ q, IsUnit (P.levelGhostFamily n m q j 0) :=
    .of_forall fun m q ↦ isUnit_configFamily_iff.2 <| by
      rw [(hA n m).1]
      exact isUnit_cosetLevelGhostOperator_one _ _ hj
  have i₁ := hv₁.isTorusSymbolAlong_blochFibreIntegrand_ringInverse hU₁
    fun p hp ↦ (hs₁ p hp).isUnit
  have i₂ := hv₂.isTorusSymbolAlong_blochFibreIntegrand_ringInverse hU₂ hs₂
  exact ⟨_, (i₁.const_smul (-1 / 2 : ℝ)).add (i₂.const_smul (-1 / 2 : ℝ))⟩

/-- **The integrand of the term of the current has a symbol along the chain** (Supplement
`S-sec:symbols`, "Symbols", for `𝒥^{(j)}_𝒪 = log Z^{(j)}_𝒪 - (F_{j+1,𝒪} - F_{j,𝒪})`,
`S-eq:current-term`): in the regime, for every step `n + 1` and level `j ≤ n`, the one-loop
integrand of the term of the current (`levelCurrentFibreIntegrand`) has a symbol `𝓜(p', p)` along
the chain, with the singular points `p' ≡ 0, ∓p`: the symbols of the integrands of the
normalisation (`eventually_exists_isTorusSymbolAlong_levelNormalisationFibreIntegrand`) and of the
functionals of the levels `j + 1` and `j`
(`eventually_exists_isTorusSymbolAlong_levelFibreIntegrand`) combine. -/
theorem eventually_exists_isTorusSymbolAlong_levelCurrentFibreIntegrand
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
        IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {-1, 0, 1}
          (fun m q' q ↦ P.levelCurrentFibreIntegrand n m q j (planeWave q')) M := by
  filter_upwards [eventually_exists_isTorusSymbolAlong_levelNormalisationFibreIntegrand,
    eventually_exists_isTorusSymbolAlong_levelFibreIntegrand] with P hZ hF n j
  obtain ⟨M₀, h₀⟩ := hZ n j
  obtain ⟨M₁, h₁⟩ := hF n (j + 1) (by omega)
  obtain ⟨M₂, h₂⟩ := hF n j (by omega)
  exact ⟨_, (h₀.sub h₁).add h₂⟩

open scoped Matrix.Norms.L2Operator in
/-- **The integrand of the term of the current is bounded at fixed momenta off its singular
points** (Supplement `S-prop:one-loop-window`, Step 2: the omitted points avoid "the singular
points of the integrands of the level, where these integrands are therefore bounded";
`S-sec:symbols`, "Symbols"): in the regime, for every step `n + 1`, level `j ≤ n` and momenta `x`,
`y`, there is a bound `C` of the integrand `levelCurrentFibreIntegrand` on the tori `𝕋_m` of the
chain of the step `n + 1`, `m` large, at every label `θ ≠ 0` of `T^{(n+1)}` of momentum `x` and
every character `ψ_s` of momentum `y`, `s ∉ ℤθ`: the value at `(y, x)` of its symbol along the
chain (`eventually_exists_isTorusSymbolAlong_levelCurrentFibreIntegrand`,
`IsTorusSymbolAlong.eventually_norm_le`). -/
theorem eventually_exists_norm_levelCurrentFibreIntegrand_le [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∀ x y : EuclideanSpace ℝ (Fin 4), ∃ C : ℝ, ∀ᶠ m in atTop,
        ∀ θ s : Site ((P.chainScales n m).cellNum (n + 1)), θ ≠ 0 →
          s ∉ AddSubgroup.zmultiples θ → torusMomentum θ = x → torusMomentum s = y →
            ‖P.levelCurrentFibreIntegrand n m θ j (planeWave s)‖ ≤ C := by
  filter_upwards [eventually_exists_isTorusSymbolAlong_levelCurrentFibreIntegrand]
    with P hM n j x y
  obtain ⟨M, hM⟩ := hM n j
  exact ⟨_, hM.eventually_norm_le x y⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
