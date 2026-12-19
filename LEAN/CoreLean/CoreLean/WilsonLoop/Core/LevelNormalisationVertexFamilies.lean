import CoreLean.WilsonLoop.Core.LevelCoordinateCharts
import CoreLean.WilsonLoop.Core.VertexFamilyIntegrand

/-!
# The map of the central bonds and the form `Γ` of a step are vertex families

Supplement `S-sec:symbols` ("Cosets", "Symbols"), for the normalisation `Z^{(j)}` of the step
`j + 1` in the form `-log det (L q) - ½ log det Γ + const` of [WL] `eq:gaussian-normalisation`: on
the tori `𝕋_m` of the chain for the step `n + 1` which admit the step, the map of the central
bonds `B ↦ L q(U(B))` and the form `B ↦ Γ(U(B))` of the level along the configuration `U(B)` in the
Landau gauge (`levelCentralOperator`, `levelGammaOperator`) are vertex families
(`IsVertexFamilyAlong`), read on the charts of the bonds `𝖼(𝕋)` and of the star bonds `𝖻^*(𝕋)`
by the cells of the top lattice (`levelCoarseChart`, `levelStarChart`).

The families are analytic at `B = 0` only on the tori which admit the step
(`eventually_analyticAt_levelCentralOperator`, `eventually_analyticAt_levelGammaOperator`), so the
vertex families are indexed by these tori (`ZeroCouplingSetting.StepTorus`), along the pull-back
of `atTop` (`ZeroCouplingSetting.range_val_stepTorus_mem_atTop`); the symbols they give are read
back on all the tori by `IsTorusSymbolAlong.of_comap`.

Their symbols at `B = 0` are invertible at every momentum:

* the map of the central bonds at `U = 1` is `L q(1) = L⁻³ · 1`
  (`eventually_levelCentralOperator_zero`), with the constant symbol `L⁻³`
  (`isTorusSymbolAlong_blochFibre_extend_smul_one`);
* the form `Γ(1)` is coercive (Supplement `S-lem:coercive-step`,
  `exists_mul_sq_le_inner_levelGammaOperator_zero`), so its symbol is invertible
  (the sorried leaf `eventually_exists_isTorusSymbolAlong_levelGammaOperator_zero`).

So the one-loop integrand of the normalisation (`levelNormalisationFibreIntegrand`) has a symbol
along the chain, by the trace formula
(`IsVertexFamilyAlong.isTorusSymbolAlong_blochFibreIntegrand_ringInverse`):
`eventually_exists_isTorusSymbolAlong_levelNormalisationFibreIntegrand`.

## Main definitions

* `ZeroCouplingSetting.StepTorus P n`: the tori of the chain for the step `n + 1` which admit the
  step.

## Main statements

* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelCentralOperator`: **`L q(U(B))`
  is a vertex family**, with the symbol `L⁻³` at `0`.
* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelGammaOperator`: **`Γ(U(B))` is
  a vertex family**, with a symbol at `0` invertible off `p' ≡ 0`.
* `ZeroCouplingSetting.eventually_exists_isTorusSymbolAlong_levelNormalisationFibreIntegrand`:
  **the integrand of the normalisation of a step has a symbol along the chain**.

## The gaps (sorried)

* `eventually_isCovariantNear_levelCentralOperator`,
  `eventually_isCovariantNear_levelGammaOperator`: the families are covariant near `B = 0` under
  the translations of the top lattice.
* `eventually_exists_hasVertexSymbolsAlong_levelCentralOperator`,
  `eventually_exists_hasVertexSymbolsAlong_levelGammaOperator`: their vertices have symbols.
* `eventually_exists_isTorusSymbolAlong_levelGammaOperator_zero`: the fibres of `Γ(1)` have a
  symbol, invertible off `p' ≡ 0`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets", "Symbols"),
  `S-lem:coercive-step`, `S-prop:current-terms`, `S-eq:two-brackets`.
* [WL] `eq:gaussian-normalisation`; Core `def:unit-form`, `thm:unit-lattice`.
-/

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped LevelAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### The tori which admit the step -/

/-- **The tori of the chain for the step `n + 1` which admit the step**, the indices of the
vertex families of the operators of the steps, which are analytic in the field only there. -/
abbrev StepTorus (n : ℕ) : Type :=
  {m : ℕ // (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)}

/-- **Eventually every torus of the chain admits the step**
(`Scales.eventually_admitsStep_torusChain`): the tori which admit the step are a set of the filter
`atTop`. -/
theorem range_val_stepTorus_mem_atTop (n : ℕ) :
    Set.range (Subtype.val : P.StepTorus n → ℕ) ∈ (atTop : Filter ℕ) := by
  rw [Subtype.range_coe_subtype]
  exact Scales.eventually_admitsStep_torusChain

/-! ### The gaps -/

/-- **The map of the central bonds is covariant near `B = 0`** (Supplement `S-sec:symbols`,
"Cosets": "every operator above is a translation-covariant function of the background"): in the
regime, on the tori which admit the step `n + 1`, for every level `j ≤ n`,
`L q(U(τ_g B)) = ρ(g) L q(U(B)) ρ(g)⁻¹` for `B` near `0`, `τ` the translations of the fields of the
top lattice and `ρ` those of the bonds `𝖼(𝕋)` (`levelCoarseRep`).

The planned proof: near `B = 0`, `U(τ_g B)` is the translate of `U(B)` by the lift of `g`
(`eventually_chainLandauConfig_translation`), a gauge field with values in `G`
(`eventually_isGField_levelLandauConfig`), whose data are the translates of those at `U(B)`
(`config_torusUnitData_act`, `unitForm_torusUnitData_liftTranslation`), and the maps of the central
bonds of data so related are conjugate by the translation of the bonds
(`UnitFormData.centralMap_lieFormPullbackL2_translation`,
`CoordinateSets.coarseRep_eq_lieFormPullbackL2`).

**Sorried.** -/
theorem eventually_isCovariantNear_levelCentralOperator [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j : Fin (n + 1),
        (translation ℝ (LieSpace G.lieInput_of_compactSpace)
          (Site ((P.chainScales n m).cellNum (n + 1)))
          (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsCovariantNear
          (P.levelCoarseRep n m j j.is_le (P.levelTranslationHom n m j))
          (P.levelCoarseRep n m j j.is_le (P.levelTranslationHom n m j))
          (P.levelCentralOperator n m j) 0 := by
  sorry

/-- **The form `Γ` of a step is covariant near `B = 0`** (Supplement `S-sec:symbols`, "Cosets"): in
the regime, on the tori which admit the step `n + 1`, for every level `j ≤ n`,
`Γ(U(τ_g B)) = ρ(g) Γ(U(B)) ρ(g)⁻¹` for `B` near `0`, `ρ` the translations of the star bonds
(`levelStarRep`).

The planned proof is that of `eventually_isCovariantNear_levelCentralOperator`, with the forms `Γ`
of data related by a translation conjugate by the translation of the star bonds
(`UnitFormData.starGammaOf_lieFormPullbackL2`, `CoordinateSets.starRep_eq_lieFormPullbackL2`).

**Sorried.** -/
theorem eventually_isCovariantNear_levelGammaOperator [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j : Fin (n + 1),
        (translation ℝ (LieSpace G.lieInput_of_compactSpace)
          (Site ((P.chainScales n m).cellNum (n + 1)))
          (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsCovariantNear
          (P.levelStarRep n m j j.is_le (P.levelTranslationHom n m j))
          (P.levelStarRep n m j j.is_le (P.levelTranslationHom n m j))
          (P.levelGammaOperator n m j) 0 := by
  sorry

/-- **The vertices of the map of the central bonds have symbols along the chain** (Supplement
`S-sec:symbols`, "Symbols"; Core `lem:unit-average-bond`(i): `L q_c` is a local analytic function
of the average `V = M^{j}(U)` near `1`): in the regime, for every step `n + 1` and level `j ≤ n`,
the vertices of first and second order of `B ↦ L q(U(B))` at the plane waves of the labels have
fibres on the cells of `T^{(n+1)}` (`levelCoarseChart`) which are, on the tori of the chain of
large side, functions of the momenta alone, periodic and continuous off their singular points
(`HasVertexSymbolsAlong`).

The planned proof, as for the averages
(`eventually_exists_hasVertexSymbolsAlong_levelAverageFamily`): `L q(V)` is a local operator of
the logarithm of the averaged configuration, so the chain rule for the symbols of the vertices
(`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`) applies, with the symbols of the Taylor
coefficients of the averages (`HasTaylorSymbolsAlong`).

**Sorried.** -/
theorem eventually_exists_hasVertexSymbolsAlong_levelCentralOperator [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.levelCoarseChart n m j j.is_le)
        (fun m ↦ P.levelCoarseChart n m j j.is_le)
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).coarse)
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).coarse)
        (fun m _ ↦ P.levelCentralOperator n m j) s₁ s₁' s₂ := by
  -- planned: the chain rule for `L q(V)` along the averaged configuration
  have _ := @HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp.{0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0}
  sorry

/-- **The vertices of the form `Γ` of a step have symbols along the chain** (Supplement
`S-sec:symbols`, "Symbols"; Core `thm:unit-lattice`(iii): the form of the unit lattice is a local
analytic function of the configuration near `1`): in the regime, for every step `n + 1` and level
`j ≤ n`, the vertices of first and second order of `B ↦ Γ(U(B))` at the plane waves of the labels
have fibres on the cells of `T^{(n+1)}` (`levelStarChart`) which are, on the tori of the chain of
large side, functions of the momenta alone, periodic and continuous off their singular points
(`HasVertexSymbolsAlong`).

The planned proof is that of `eventually_exists_hasVertexSymbolsAlong_levelCentralOperator`, for
`Γ = C^* Δ^{(j)} C` with the local operators `C` and `Δ^{(j)}` of the averaged configuration.

**Sorried.** -/
theorem eventually_exists_hasVertexSymbolsAlong_levelGammaOperator [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.levelStarChart n m j j.is_le)
        (fun m ↦ P.levelStarChart n m j j.is_le)
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).starBonds)
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).starBonds)
        (fun m _ ↦ P.levelGammaOperator n m j) s₁ s₁' s₂ := by
  -- planned: the chain rule for `Γ(V)` along the averaged configuration
  have _ := @HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp.{0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0}
  sorry

/-- **The form `Γ(1)` of a step has a symbol along the chain, invertible off `p' ≡ 0`** (Supplement
`S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local operators the fibre of
each operator at `U = 1` is its infinite-volume symbol"; `S-lem:coercive-step`): in the regime, for
every step `n + 1` and level `j ≤ n`, the fibres on the cells of `T^{(n+1)}` (`levelStarChart`) of
the complex extension of `Γ` at `B = 0`, where `U(0) = 1`, at the plane waves of the labels
`q' ∉ ℤq`, are on the tori of the chain of large side a function `g₀(p')` of the momentum alone,
periodic and continuous off `p' ≡ 0`, and `g₀(p')` is invertible there.

The planned proof: `Γ(1) = C(1)^* Δ^{(j)}(1) C(1)` is a local operator commuting with the
translations of `T^{(j+1)}`, whose fibres are trigonometric polynomials of the momentum once the
torus is larger than its range (the symbols of `Δ^{(j)}(1)`, as `levelFeynmanSymbol` for the
Feynman operator); and `Γ(1)` is coercive uniformly in the torus,
`γ₀ ‖v‖² ≤ ⟪v, Γ(1) v⟫` (`exists_mul_sq_le_inner_levelGammaOperator_zero`), so its fibres are
coercive (`⟨blochWave v, Γ blochWave v⟩ = |T^{(n+1)}| ⟨v, g₀ v⟩`), and by the density of the
momenta of the labels and the continuity of `g₀` so is `g₀(p')` at every `p' ≢ 0`.

**Sorried.** -/
theorem eventually_exists_isTorusSymbolAlong_levelGammaOperator_zero [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ g₀ : EuclideanSpace ℝ (Fin 4) →
          Module.End ℂ ({d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) //
            ¬IsCentralCellBond L _ d} → 𝔤ᶜ),
        IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
          (fun m q' _ ↦ blochFibre (P.levelStarChart n m j j.is_le)
            (P.levelStarChart n m j j.is_le) (planeWave q')
            ((cellForm (P.levelSets n m j j.is_le).starBonds).extend
              (P.levelGammaOperator n m j 0 : _ →ₗ[ℝ] _)))
          (fun p' _ ↦ g₀ p') ∧
        ∀ p, 0 < momentumDist p → IsUnit (g₀ p) := by
  -- planned: the coercivity of `Γ(1)`, uniform in the torus, passed to the fibres
  have _ := @ZeroCouplingSetting.exists_mul_sq_le_inner_levelGammaOperator_zero
  sorry

/-! ### The vertex families -/

/-- **The map of the central bonds `L q(U(B))` is a vertex family along the chain** (Supplement
`S-sec:symbols`, "Symbols"), on the tori which admit the step, with the constant symbol `L⁻³` at
`0`: it is covariant near `0` (`eventually_isCovariantNear_levelCentralOperator`), analytic at `0`
(`eventually_analyticAt_levelCentralOperator`), `L⁻³ · 1` at `0`
(`eventually_levelCentralOperator_zero`), whose fibres are `L⁻³ · 1`, and its vertices have
symbols (`eventually_exists_hasVertexSymbolsAlong_levelCentralOperator`). -/
theorem eventually_exists_isVertexFamilyAlong_levelCentralOperator [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n - j)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n - j)))) 𝔤ᶜ,
        (∀ p, IsUnit (s.f₀ p)) ∧
        IsVertexFamilyAlong (atTop.comap Subtype.val)
          (K := fun a : P.StepTorus n ↦ (P.chainScales n a).cellNum (n + 1))
          (fun a ↦ P.levelCoarseChart n a j j.is_le) (fun a ↦ P.levelCoarseChart n a j j.is_le)
          (fun a ↦ cellForm (P.levelSets n a j j.is_le).coarse)
          (fun a ↦ cellForm (P.levelSets n a j j.is_le).coarse)
          (fun a ↦ P.levelCoarseRep n a j j.is_le (P.levelTranslationHom n a j))
          (fun a ↦ P.levelCoarseRep n a j j.is_le (P.levelTranslationHom n a j))
          (fun a _ ↦ P.levelCentralOperator n a j) s := by
  filter_upwards [eventually_isCovariantNear_levelCentralOperator,
    eventually_analyticAt_levelCentralOperator, eventually_levelCentralOperator_zero,
    eventually_exists_hasVertexSymbolsAlong_levelCentralOperator] with P hcov han h0 hv n j
  obtain ⟨s₁, s₁', s₂, hv⟩ := hv n j
  have hL : ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 <|
    inv_ne_zero (pow_ne_zero 3 (Nat.cast_ne_zero.2 P.odd_L.pos.ne'))
  refine ⟨⟨fun _ ↦ ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) • 1, s₁, s₁', s₂⟩, fun _ ↦ ?_, ?_⟩
  · rw [← Algebra.algebraMap_eq_smul_one]
    exact (Units.mk0 _ hL).isUnit.map _
  exact
    { isComplexification_left := fun a ↦ (P.levelSets n a j j.is_le).isComplexification_coarseRep
        (P.isTranslationInvariant_levelSets n a j j.is_le) (P.levelTranslationHom n a j)
        G.lieInput_of_compactSpace
      isComplexification_right := fun a ↦ (P.levelSets n a j j.is_le).isComplexification_coarseRep
        (P.isTranslationInvariant_levelSets n a j j.is_le) (P.levelTranslationHom n a j)
        G.lieInput_of_compactSpace
      isCovariantNear := fun a _ ↦ hcov n a a.2 j
      contDiffAt := fun a _ ↦ (han n a a.2 j).contDiffAt
      symbol_zero := (IsTorusSymbolAlong.const {0} _).congr (fun a q' _ ↦ by
        simp only [h0 n a a.2 j, RealForm.extendHom_self, ContinuousLinearMap.toLinearMap_smul,
          ContinuousLinearMap.toLinearMap_one, RealForm.extend_smul, Module.End.one_eq_id,
          RealForm.extend_id, blochFibre_smul, blochFibre_id]
        rfl) fun _ _ ↦ rfl
      hasVertexSymbols := hv.comap Subtype.val }

/-- **The form `Γ(U(B))` of a step is a vertex family along the chain** (Supplement
`S-sec:symbols`, "Symbols"), on the tori which admit the step, with a symbol at `0` invertible off
`p' ≡ 0`: it is covariant near `0` (`eventually_isCovariantNear_levelGammaOperator`), analytic at
`0` (`eventually_analyticAt_levelGammaOperator`), its value at `0` has a symbol invertible off
`p' ≡ 0` (`eventually_exists_isTorusSymbolAlong_levelGammaOperator_zero`), and its vertices have
symbols (`eventually_exists_hasVertexSymbolsAlong_levelGammaOperator`). -/
theorem eventually_exists_isVertexFamilyAlong_levelGammaOperator [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) // ¬IsCentralCellBond L _ d} 𝔤ᶜ
          {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) // ¬IsCentralCellBond L _ d} 𝔤ᶜ,
        (∀ p, 0 < momentumDist p → IsUnit (s.f₀ p)) ∧
        IsVertexFamilyAlong (atTop.comap Subtype.val)
          (K := fun a : P.StepTorus n ↦ (P.chainScales n a).cellNum (n + 1))
          (fun a ↦ P.levelStarChart n a j j.is_le) (fun a ↦ P.levelStarChart n a j j.is_le)
          (fun a ↦ cellForm (P.levelSets n a j j.is_le).starBonds)
          (fun a ↦ cellForm (P.levelSets n a j j.is_le).starBonds)
          (fun a ↦ P.levelStarRep n a j j.is_le (P.levelTranslationHom n a j))
          (fun a ↦ P.levelStarRep n a j j.is_le (P.levelTranslationHom n a j))
          (fun a _ ↦ P.levelGammaOperator n a j) s := by
  filter_upwards [eventually_isCovariantNear_levelGammaOperator,
    eventually_analyticAt_levelGammaOperator,
    eventually_exists_isTorusSymbolAlong_levelGammaOperator_zero,
    eventually_exists_hasVertexSymbolsAlong_levelGammaOperator] with P hcov han h0 hv n j
  obtain ⟨s₁, s₁', s₂, hv⟩ := hv n j
  obtain ⟨g₀, hg₀, hu⟩ := h0 n j
  exact ⟨⟨g₀, s₁, s₁', s₂⟩, hu,
    { isComplexification_left := fun a ↦ (P.levelSets n a j j.is_le).isComplexification_starRep
        (P.isTranslationInvariant_levelSets n a j j.is_le) (P.levelTranslationHom n a j)
        G.lieInput_of_compactSpace
      isComplexification_right := fun a ↦ (P.levelSets n a j j.is_le).isComplexification_starRep
        (P.isTranslationInvariant_levelSets n a j j.is_le) (P.levelTranslationHom n a j)
        G.lieInput_of_compactSpace
      isCovariantNear := fun a _ ↦ hcov n a a.2 j
      contDiffAt := fun a _ ↦ (han n a a.2 j).contDiffAt
      symbol_zero := by simpa only [RealForm.extendHom_self] using hg₀.comap Subtype.val
      hasVertexSymbols := hv.comap Subtype.val }⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
