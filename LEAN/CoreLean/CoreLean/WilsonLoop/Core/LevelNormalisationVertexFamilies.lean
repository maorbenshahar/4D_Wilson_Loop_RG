import CoreLean.WilsonLoop.Core.BlockFormInverseCompression
import CoreLean.WilsonLoop.Core.FibreSymbolCoercive
import CoreLean.WilsonLoop.Core.LevelBlockOperatorOne
import CoreLean.WilsonLoop.Core.LevelNormalisationCovariance
import CoreLean.WilsonLoop.Core.LevelNormalisationVertices
import CoreLean.WilsonLoop.Core.LieCCompression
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
`Core/LevelNormalisationVertices.lean`).  Their symbols at `B = 0` are invertible at every
momentum, `p' ≡ 0` included:

* the map of the central bonds at `U = 1` is `L q(1) = L⁻³ · 1`
  (`eventually_levelCentralOperator_zero`), with the constant symbol `L⁻³`
  (`IsTorusSymbolAlong.const`, `blochFibre_smul`, `blochFibre_id`), invertible at every momentum;
* the form `Γ(1)` is coercive (Supplement `S-lem:coercive-step`,
  `exists_mul_sq_le_inner_levelGammaOperator_zero`), and its symbol is continuous on the whole
  torus (`eventually_exists_hasFibreSymbol_extend_levelGammaOperator_zero`), so the symbol is
  coercive at every momentum, uniformly, hence invertible with a bounded inverse
  (`exists_isTorusSymbolAlong_levelGammaOperator_zero`,
  `HasFibreSymbol.mul_re_sesqExtend_le_re_sesqExtend_apply`).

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
* `ZeroCouplingSetting.exists_isTorusSymbolAlong_levelGammaOperator_zero`: **the symbol of `Γ(1)`
  has no singular point and is coercive at every momentum, uniformly**.
* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelGammaOperator`: **`Γ(U(B))` is
  a vertex family**, with a symbol at `0` invertible at every momentum.
* `ZeroCouplingSetting.eventually_exists_isTorusSymbolAlong_levelNormalisationFibreIntegrand`:
  **the integrand of the normalisation of a step has a symbol along the chain**.

## The gap (sorried)

* `eventually_exists_hasFibreSymbol_extend_levelGammaOperator_zero`: the fibres of `Γ(1)` at all
  the labels have a symbol, continuous and periodic on the whole torus; it is coercive by the
  coercivity of `Γ(1)` (`exists_isTorusSymbolAlong_levelGammaOperator_zero`).

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets", "Symbols"),
  `S-lem:coercive-step`, `S-prop:current-terms`, `S-eq:two-brackets`.
* [WL] `eq:gaussian-normalisation`; Core `def:unit-form`, `thm:unit-lattice`.
-/

open Filter Representation
open scoped Real Topology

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

/-- **The fibres of the form `Γ(1)` of a step have a continuous symbol along the chain**
(Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local operators the
fibre of each operator at `U = 1` is its infinite-volume symbol"; `S-lem:coercive-step`: the symbol
of `C^{(j)}(1)` is bounded with a bounded derivative): in the regime, for every step `n + 1` and
level `j ≤ n`, the fibres on the cells of `T^{(n+1)}` (`levelStarChart`) of the complex extension
of `Γ` at `B = 0`, where `U(0) = 1`, at the plane waves of all the labels, are on the tori of the
chain of large side a function `g₀(p')` of the momentum alone (`HasFibreSymbol`), continuous and
periodic on the whole torus, `p' ≡ 0` included.

The planned proof: `Γ(1) = C(1)^* Δ^{(j)}(1) C(1)` is formed from local operators commuting with
the translations of `T^{(n+1)}` (the averages `Q`, `Q'`, the derivatives `D`, the Hessian, the
embedding of the unit lattice into the layers, `𝐆^{(2)}`, `C`), whose fibres are eventually the
symbols of kernels of finite range (`HasLimitKernel.hasFibreSymbol`), and from inverses of operators
of the old sequence at `U = 1` (`G'`, `(Q' G'² Q'^*)⁻¹`, `G₁ = G`, `(Q G Q^*)⁻¹`), which are
coercive uniformly in the torus, constant fields included, so that their symbols are invertible
on the whole torus with continuous inverses (`HasFibreSymbol.ringInverse_extend_of_coercive`,
`HasFibreSymbol.continuous_ringInverse_of_coercive`); the symbols of composites and inverses are
the composites and inverses of the symbols (`HasFibreSymbol.comp`, `HasFibreSymbol.ringInverse`).
The current vanishes at `U = 1`, so the term of the current of `Δ^{(j)}(1)` does too.

**Sorried.** -/
theorem eventually_exists_hasFibreSymbol_extend_levelGammaOperator_zero
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ g₀ : EuclideanSpace ℝ (Fin 4) →
          Module.End ℂ ({d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) //
            ¬IsCentralCellBond L (L ^ (n + 1 - j)) d} → 𝔤ᶜ),
        Continuous g₀ ∧
        MomentumPeriodic g₀ ∧
        HasFibreSymbol atTop (fun m ↦ P.levelStarChart n m j j.is_le)
          (fun m ↦ P.levelStarChart n m j j.is_le)
          (fun m ↦ (cellForm (P.levelSets n m j j.is_le).starBonds).extend
            (P.levelGammaOperator n m j 0 : _ →ₗ[ℝ] _)) g₀ := by
  -- the rules for the inverses of the coercive operators of the old sequence
  have _ := @HasFibreSymbol.ringInverse_extend_of_coercive.{0, 0, 0, 0, 0}
  have _ := @HasFibreSymbol.continuous_ringInverse_of_coercive.{0, 0, 0, 0, 0}
  -- the operators of the old sequence on the torus: the compressed inverses are the inverses of
  -- the compressions to the `𝔤`- and `𝔤^c`-valued fields
  have _ := @GaugeGroup.LieSpace.compressL2_cinv_piFun.{0}
  have _ := @GaugeGroup.LieSpace.compressLieC_Rop_piFun.{0, 0}
  have _ := @GaugeGroup.LieSpace.compressLieC_Hop_piFun.{0, 0}
  have _ := @SequenceOperators.cinv_piF1_univ
  -- the operators of the old sequence at `U = 1` preserve the `𝔤`-valued fields, so that at the
  -- current `0` the real compression of `(Q G_1 Q^*)⁻¹` is `(Q_ℝ (Δ_𝖺)_ℝ⁻¹ Q^*_ℝ)⁻¹`; next, these
  -- real operators are identified with the operators of the levels at `U = 1`
  have _ := @PairConcrete.Data.compressL2_blockFormInverse_one
  have _ := @PairConcrete.Data.compressLieC_blockFormInverse
  -- the old sequence of the step `p` on the torus is full of the order `p`: its averages are
  -- those of the levels, `Q_ℝ = L^{-2p} Q̃_{p-1}(1) ⋯ Q̃_0(1)` and `Q^*_ℝ = (a_p / a_0)⁴ Q_ℝᵀ`, and
  -- in the same way `Q'_ℝ = L^{-2p} P̃_{p-1}(1) ⋯ P̃_0(1)` and `Q'^*_ℝ = (a_p / a_0)⁴ Q'_ℝᵀ`
  have _ := @WilsonLoop.DomainSeq.isFull_oldSeq_torus
  have _ := @Lattices.SeqDom.IsFull.compressL2_Qseq_one
  have _ := @Lattices.SeqDom.IsFull.compressL2_QseqStar_one
  have _ := @Lattices.SeqDom.IsFull.compressL2_Qpseq_one
  have _ := @Lattices.SeqDom.IsFull.compressL2_QpseqStar_one
  -- so the real operators of the old sequence at `U = 1` are composites of the operators of the
  -- levels at `U = 1`: `Δ'_𝖺 = a₀⁻² DᵀD + 𝖺_p a_p⁻² P̃ᵀP̃`, `R = 1 - G'P̃ᵀ(P̃G'²P̃ᵀ)⁻¹P̃G'` and
  -- `Δ_𝖺 = a₀⁻² 𝐇 + a₀⁻² D R Dᵀ + 𝖺 a_p⁻² Q̃ᵀQ̃`
  have _ := @SequenceOperators.compressL2_Gp_one
  have _ := @Lattices.SeqDom.IsFull.compressL2_DeltaP_one_eq_levels
  have _ := @Lattices.SeqDom.IsFull.compressL2_Rs_one_eq_levels
  have _ := @Lattices.SeqDom.IsFull.compressL2_DeltaA_one_eq_levels
  -- and the operator `(Q G_1 Q^*)⁻¹ - 𝖺` of the first term of `eq:unit-form` of the level `j` at
  -- `U = 1` is `(Q̃ (Δ_𝖺)_ℝ⁻¹ Q̃ᵀ)⁻¹ - a_j⁻²` on the bonds of `T^{(j)}`
  have _ := @Lattices.SeqDom.IsFull.compressL2_blockOperator_one
  have _ := @compressL2_blockOperator_levelUnitData_one
  sorry

/-- **The form `Γ(1)` of a step has a symbol along the chain, coercive on the whole torus
uniformly** (Supplement `S-sec:symbols`, "Symbols"; the proof of `S-prop:one-loop-window`: "the
forms `C^{(j)}(1)^{-1}` are invertible on the whole torus by Lemma `S-lem:coercive-step`"): there
is `γ₀ > 0` such that in the regime, for every step `n + 1` and level `j ≤ n`, the fibres on the
cells of `T^{(n+1)}` (`levelStarChart`) of the complex extension of `Γ` at `B = 0` have a symbol
`g₀(p')` along the chain with no singular point, and `g₀(p')` is coercive with the constant `γ₀`
at every momentum: `γ₀ b(w, w) ≤ Re b(g₀(p') w, w)` for the extended inner product `b` of
`PiLp 2 (D → 𝔤)`.  So `g₀(p')` is invertible, with `‖g₀(p')⁻¹‖ ≤ γ₀⁻¹`
(`RealForm.isUnit_of_mul_re_sesqExtend_le`, `RealForm.sq_mul_re_sesqExtend_ringInverse_le`).

The symbol is continuous and periodic
(`eventually_exists_hasFibreSymbol_extend_levelGammaOperator_zero`), so it is a symbol on the
labels with no singular point (`HasFibreSymbol.isTorusSymbolAlong_of_continuous`).  `Γ(1)` is
coercive uniformly in the torus, `γ₀ ‖v‖² ≤ ⟪v, Γ(1) v⟫`
(`exists_mul_sq_le_inner_levelGammaOperator_zero`), and commutes with the translations
(`eventually_isCovariantNear_levelGammaOperator`), so its symbol is coercive with the same constant
(`HasFibreSymbol.mul_re_sesqExtend_le_re_sesqExtend_apply`). -/
theorem exists_isTorusSymbolAlong_levelGammaOperator_zero [ConnectedSpace G.carrier] :
    ∃ γ₀ > (0 : ℝ), ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ g₀ : EuclideanSpace ℝ (Fin 4) →
          Module.End ℂ ({d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) //
            ¬IsCentralCellBond L (L ^ (n + 1 - j)) d} → 𝔤ᶜ),
        IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) ∅
          (fun m q' _ ↦ blochFibre (P.levelStarChart n m j j.is_le)
            (P.levelStarChart n m j j.is_le) (planeWave q')
            ((cellForm (P.levelSets n m j j.is_le).starBonds).extend
              (P.levelGammaOperator n m j 0 : _ →ₗ[ℝ] _)))
          (fun p' _ ↦ g₀ p') ∧
        ∀ p w,
          γ₀ * ((cellInner {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) //
              ¬IsCentralCellBond L (L ^ (n + 1 - j)) d}) w w).re ≤
            ((cellInner {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) //
              ¬IsCentralCellBond L (L ^ (n + 1 - j)) d}) (g₀ p w) w).re := by
  obtain ⟨γ₀, hγ₀, hcoer⟩ := exists_mul_sq_le_inner_levelGammaOperator_zero (G := G) (L := L)
  refine ⟨γ₀, hγ₀, ?_⟩
  filter_upwards [eventually_exists_hasFibreSymbol_extend_levelGammaOperator_zero, hcoer,
    eventually_isCovariantNear_levelGammaOperator] with P hs hcoer hcov n j
  obtain ⟨g₀, hc, hper, hg₀⟩ := hs n j
  -- on the tori which admit the step, `Γ(1)` is coercive and commutes with the translations
  have hstep := Scales.eventually_admitsStep_torusChain (L := L) (hL := P.odd_L)
    (h3 := P.three_le_L) (n := n) (e := P.e)
  have hS : ∀ᶠ m in atTop, (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (P.levelSets n m j j.is_le).starBonds).IsIntertwiningMap
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (P.levelSets n m j j.is_le).starBonds)
      ((cellForm (P.levelSets n m j j.is_le).starBonds).extend
        (P.levelGammaOperator n m j 0 : _ →ₗ[ℝ] _)) := by
    filter_upwards [hstep] with m (hm : (P.chainScales n m).AdmitsStep _ _)
    exact ((P.levelSets n m j j.is_le).isComplexification_starRep
      (P.isTranslationInvariant_levelSets n m j j.is_le) (P.levelTranslationHom n m j)
      G.lieInput_of_compactSpace).isIntertwiningMap_extend
        (hcov n m hm j).isIntertwiningMap_apply_zero
  refine ⟨g₀, hg₀.isTorusSymbolAlong_of_continuous hc hper, fun p ↦
    hg₀.mul_re_sesqExtend_le_re_sesqExtend_apply _ (P.tendsto_chainScales_cellNum n (n + 1)) hc
      hper hS ?_ p⟩
  filter_upwards [hstep] with m hm
  exact hcoer n m hm j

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
      isCovariantNear := .of_forall fun a _ ↦ hcov n a a.2 j
      contDiffAt := .of_forall fun a _ ↦ (han n a a.2 j).contDiffAt
      symbol_zero := (IsTorusSymbolAlong.const {0} _).congr (fun a q' _ ↦ by
        simp only [h0 n a a.2 j, RealForm.extendHom_self, ContinuousLinearMap.toLinearMap_smul,
          ContinuousLinearMap.toLinearMap_one, RealForm.extend_smul, Module.End.one_eq_id,
          RealForm.extend_id, blochFibre_smul, blochFibre_id]
        rfl) fun _ _ ↦ rfl
      hasVertexSymbols := hv.comap Subtype.val }

/-- **The form `Γ(U(B))` of a step is a vertex family along the chain** (Supplement
`S-sec:symbols`, "Symbols"), on the tori which admit the step, with a symbol at `0` invertible at
every momentum: it is covariant near `0` (`eventually_isCovariantNear_levelGammaOperator`),
analytic at `0` (`eventually_analyticAt_levelGammaOperator`), its value at `0` has a symbol with
no singular point, coercive at every momentum
(`exists_isTorusSymbolAlong_levelGammaOperator_zero`), and its vertices have symbols
(`eventually_exists_hasVertexSymbolsAlong_levelGammaOperator`). -/
theorem eventually_exists_isVertexFamilyAlong_levelGammaOperator [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) // ¬IsCentralCellBond L _ d} 𝔤ᶜ
          {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) // ¬IsCentralCellBond L _ d} 𝔤ᶜ,
        (∀ p, IsUnit (s.f₀ p)) ∧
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
    fun p ↦ RealForm.isUnit_of_mul_re_sesqExtend_le _ hγ₀ (hc p),
    { isComplexification_left := fun a ↦ (P.levelSets n a j j.is_le).isComplexification_starRep
        (P.isTranslationInvariant_levelSets n a j j.is_le) (P.levelTranslationHom n a j)
        G.lieInput_of_compactSpace
      isComplexification_right := fun a ↦ (P.levelSets n a j j.is_le).isComplexification_starRep
        (P.isTranslationInvariant_levelSets n a j j.is_le) (P.levelTranslationHom n a j)
        G.lieInput_of_compactSpace
      isCovariantNear := .of_forall fun a _ ↦ hcov n a a.2 j
      contDiffAt := .of_forall fun a _ ↦ (han n a a.2 j).contDiffAt
      symbol_zero := by
        simpa only [RealForm.extendHom_self] using
          (hg₀.mono (Finset.empty_subset {0})).comap Subtype.val
      hasVertexSymbols := hv.comap Subtype.val }⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
