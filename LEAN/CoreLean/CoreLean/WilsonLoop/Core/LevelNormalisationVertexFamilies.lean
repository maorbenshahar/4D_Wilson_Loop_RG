import CoreLean.WilsonLoop.Core.LevelNormalisationCovariance
import CoreLean.WilsonLoop.Core.LevelNormalisationVertices
import CoreLean.WilsonLoop.Core.TorusSymbolUnique
import CoreLean.WilsonLoop.Core.VertexFamilyIntegrand
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochCoercive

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

They are covariant near `B = 0` (`eventually_isCovariantNear_levelCentralOperator`,
`eventually_isCovariantNear_levelGammaOperator`, `Core/LevelNormalisationCovariance.lean`) and
their vertices have symbols (`eventually_exists_hasVertexSymbolsAlong_levelCentralOperator`,
`eventually_exists_hasVertexSymbolsAlong_levelGammaOperator`,
`Core/LevelNormalisationVertices.lean`).  Their symbols at `B = 0` are invertible off `p' ≡ 0`:

* the map of the central bonds at `U = 1` is `L q(1) = L⁻³ · 1`
  (`eventually_levelCentralOperator_zero`), with the constant symbol `L⁻³`
  (`IsTorusSymbolAlong.const`, `blochFibre_smul`, `blochFibre_id`), invertible at every momentum;
* the form `Γ(1)` is coercive (Supplement `S-lem:coercive-step`,
  `exists_mul_sq_le_inner_levelGammaOperator_zero`), so its symbol is coercive off `p' ≡ 0`,
  uniformly, hence invertible with a bounded inverse
  (`exists_isTorusSymbolAlong_levelGammaOperator_zero`).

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

## The gap (sorried)

* `eventually_exists_isTorusSymbolAlong_blochFibre_levelGammaOperator_zero`: the fibres of `Γ(1)`
  have a symbol; it is coercive off `p' ≡ 0` by the coercivity of `Γ(1)`
  (`exists_isTorusSymbolAlong_levelGammaOperator_zero`).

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

/-- The extended inner product of `PiLp 2 (D → 𝔤)` on the `𝔤^c`-valued functions on `D`. -/
local notation "cellInner" D => RealForm.sesqExtend (cellForm D)
  (innerₗ (PiLp 2 fun _ : D ↦ LieSpace G.lieInput_of_compactSpace))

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

/-! ### The symbol of `Γ(1)` -/

/-- **The fibres of the form `Γ(1)` of a step have a symbol along the chain** (Supplement
`S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local operators the fibre of
each operator at `U = 1` is its infinite-volume symbol"): in the regime, for every step `n + 1` and
level `j ≤ n`, the fibres on the cells of `T^{(n+1)}` (`levelStarChart`) of the complex extension
of `Γ` at `B = 0`, where `U(0) = 1`, at the plane waves of the labels `q' ∉ ℤq`, are on the tori of
the chain of large side a function `g₀(p')` of the momentum alone, periodic and continuous off
`p' ≡ 0`.

The planned proof: `Γ(1) = C(1)^* Δ^{(j)}(1) C(1)` is formed from local operators commuting with
the translations of `T^{(j+1)}` and from inverses of operators of the old sequence at `U = 1`, whose
symbols are those of the free theory (as `levelFeynmanSymbol` for the Feynman operator); the
symbols of composites and inverses are the composites and inverses of the symbols.

**Sorried.** -/
theorem eventually_exists_isTorusSymbolAlong_blochFibre_levelGammaOperator_zero
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ g₀ : EuclideanSpace ℝ (Fin 4) →
          Module.End ℂ ({d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) //
            ¬IsCentralCellBond L _ d} → 𝔤ᶜ),
        IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
          (fun m q' _ ↦ blochFibre (P.levelStarChart n m j j.is_le)
            (P.levelStarChart n m j j.is_le) (planeWave q')
            ((cellForm (P.levelSets n m j j.is_le).starBonds).extend
              (P.levelGammaOperator n m j 0 : _ →ₗ[ℝ] _)))
          (fun p' _ ↦ g₀ p') := by
  sorry

/-- **The form `Γ(1)` of a step has a symbol along the chain, coercive off `p' ≡ 0` uniformly**
(Supplement `S-sec:symbols`, "Symbols"; `S-lem:coercive-step`): there is `γ₀ > 0` such that in the
regime, for every step `n + 1` and level `j ≤ n`, the fibres on the cells of `T^{(n+1)}`
(`levelStarChart`) of the complex extension of `Γ` at `B = 0` have a symbol `g₀(p')` along the chain
(`eventually_exists_isTorusSymbolAlong_blochFibre_levelGammaOperator_zero`), and `g₀(p')` is
coercive with the constant `γ₀` at every `p' ≢ 0`: `γ₀ b(w, w) ≤ Re b(g₀(p') w, w)` for the
extended inner product `b` of `PiLp 2 (D → 𝔤)`.  So `g₀(p')` is invertible, with
`‖g₀(p')⁻¹‖ ≤ γ₀⁻¹` (`RealForm.isUnit_of_mul_re_sesqExtend_le`,
`RealForm.sq_mul_re_sesqExtend_ringInverse_le`).

`Γ(1)` is coercive uniformly in the torus, `γ₀ ‖v‖² ≤ ⟪v, Γ(1) v⟫`
(`exists_mul_sq_le_inner_levelGammaOperator_zero`), and commutes with the translations
(`eventually_isCovariantNear_levelGammaOperator`), so its fibres are coercive with the same
constant (`Representation.mul_re_sesqExtend_le_re_sesqExtend_blochFibre_extend`); coercivity is a
closed condition, so it passes to the symbol off its singular points
(`IsTorusSymbolAlong.mapsTo_torusSymbolRegularSet`). -/
theorem exists_isTorusSymbolAlong_levelGammaOperator_zero [ConnectedSpace G.carrier] :
    ∃ γ₀ > (0 : ℝ), ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ g₀ : EuclideanSpace ℝ (Fin 4) →
          Module.End ℂ ({d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) //
            ¬IsCentralCellBond L (L ^ (n + 1 - j)) d} → 𝔤ᶜ),
        IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
          (fun m q' _ ↦ blochFibre (P.levelStarChart n m j j.is_le)
            (P.levelStarChart n m j j.is_le) (planeWave q')
            ((cellForm (P.levelSets n m j j.is_le).starBonds).extend
              (P.levelGammaOperator n m j 0 : _ →ₗ[ℝ] _)))
          (fun p' _ ↦ g₀ p') ∧
        ∀ p, 0 < momentumDist p → ∀ w,
          γ₀ * ((cellInner {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) //
              ¬IsCentralCellBond L (L ^ (n + 1 - j)) d}) w w).re ≤
            ((cellInner {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) //
              ¬IsCentralCellBond L (L ^ (n + 1 - j)) d}) (g₀ p w) w).re := by
  obtain ⟨γ₀, hγ₀, hcoer⟩ := exists_mul_sq_le_inner_levelGammaOperator_zero (G := G) (L := L)
  refine ⟨γ₀, hγ₀, ?_⟩
  filter_upwards [eventually_exists_isTorusSymbolAlong_blochFibre_levelGammaOperator_zero, hcoer,
    eventually_isCovariantNear_levelGammaOperator] with P hs hcoer hcov n j
  obtain ⟨g₀, hg₀⟩ := hs n j
  refine ⟨g₀, hg₀, fun p hp ↦ ?_⟩
  -- the coercive operators of the cell, a closed set
  set e₀ := LieSpace.realForm G.lieInput_of_compactSpace
  set b := cellInner {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) //
      ¬IsCentralCellBond L (L ^ (n + 1 - j)) d}
  set C : Set (Module.End ℂ ({d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) //
      ¬IsCentralCellBond L (L ^ (n + 1 - j)) d} → 𝔤ᶜ)) :=
    {A | ∀ w, γ₀ * (b w w).re ≤ (b (A w) w).re}
  have hC : IsClosed C := by
    simp only [C, Set.ofPred_forall]
    refine isClosed_iInter fun w ↦ isClosed_le continuous_const ?_
    exact Complex.continuous_re.comp (IsModuleTopology.continuous_of_linearMap
      (b.flip w ∘ₗ LinearMap.applyₗ w))
  -- the fibres at the labels are coercive on the tori which admit the step
  have hmem := hg₀.mapsTo_torusSymbolRegularSet (P.tendsto_chainScales_cellNum n (n + 1)) hC <| by
    filter_upwards [Scales.eventually_admitsStep_torusChain (L := L) (hL := P.odd_L)
      (h3 := P.three_le_L) (n := n) (e := P.e)] with m (hm : (P.chainScales n m).AdmitsStep _ _)
      q _ q' _
    have hS := ((P.levelSets n m j j.is_le).isComplexification_starRep
      (P.isTranslationInvariant_levelSets n m j j.is_le) (P.levelTranslationHom n m j)
      G.lieInput_of_compactSpace).isIntertwiningMap_extend
        (hcov n m hm j).isIntertwiningMap_apply_zero
    exact mul_re_sesqExtend_le_re_sesqExtend_blochFibre_extend (P.levelStarChart n m j j.is_le) e₀
      hS (hcoer n m hm j) _
  -- the momentum `p` with the external momentum `(π, …, π)` is regular
  have hπ : 0 < momentumDist (WithLp.toLp 2 fun _ : Fin 4 ↦ Real.pi) :=
    momentumDist_toLp_pos_iff.2 fun h ↦ Real.Angle.pi_ne_zero (congrFun h 0)
  exact hmem (x := (p, WithLp.toLp 2 fun _ ↦ Real.pi)) ⟨hπ, by simpa using hp⟩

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
`p' ≡ 0` (`exists_isTorusSymbolAlong_levelGammaOperator_zero`), and its vertices have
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
  obtain ⟨γ₀, hγ₀, h0⟩ := exists_isTorusSymbolAlong_levelGammaOperator_zero (G := G) (L := L)
  filter_upwards [eventually_isCovariantNear_levelGammaOperator,
    eventually_analyticAt_levelGammaOperator, h0,
    eventually_exists_hasVertexSymbolsAlong_levelGammaOperator] with P hcov han h0 hv n j
  obtain ⟨s₁, s₁', s₂, hv⟩ := hv n j
  obtain ⟨g₀, hg₀, hc⟩ := h0 n j
  exact ⟨⟨g₀, s₁, s₁', s₂⟩,
    fun p hp ↦ RealForm.isUnit_of_mul_re_sesqExtend_le _ hγ₀ (hc p hp),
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
