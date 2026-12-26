module

public import CoreLean.WilsonLoop.Core.CompressedDrazinReal
public import CoreLean.WilsonLoop.Core.LevelDeltaAOnePositive
public import CoreLean.WilsonLoop.Core.LevelFormLandauOperator
public import CoreLean.WilsonLoop.Core.LevelLinearSetting
public import CoreLean.WilsonLoop.Core.LevelOperatorsChainOne
public import CoreLean.WilsonLoop.Core.SequenceOperatorsNearOne
public import CoreLean.WilsonLoop.Core.StepBlockOperatorRealForm
public import CoreLean.WilsonLoop.Core.StepForm
public import CoreLean.WilsonLoop.Core.WindowIdentity

/-!
# The block operator of a step at the current `0` in the operators of the chain

The first term of the form `Δ^{(k)}(U, 0)` of the step `j + 1` at the current `0` (Supplement
`S-prop:current-terms`(b), `S-eq:step-form`; `stepUnitForm`) is `⟨B, ((Q G₁ Q^*)⁻¹ - 𝖺) B⟩`, with
`G₁ = G₁(U, 0) = (h + D R D^* + 𝖺 Q^*Q)⁻¹` (`PairConcrete.Data.stepG1`, `S-eq:g-one-inverse`) and
the block operator `PairConcrete.blockOperatorOf`.  On the `𝔤`-valued `ℓ²` functions on the bonds of
the layer `T^{(j)}`, in the units of the levels, it is `a₀⁻²` times the operator
`(Q̃ Δ_𝖺(U)⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` of the chain (`levelBlockOperator`), with
`Δ_𝖺(U) = h(U) + D̄₀ R(U) D̄₀ᵀ + L^{-2j} Q̃ᵀQ̃` (`levelDeltaA`), `Q̃ = Q̃_{j-1}(U) ⋯ Q̃_0(U)` and
`P̃ = P̃_{j-1}(U) ⋯ P̃_0(U)` the composites of the steps and of the coarse gauge averages.  This
is an algebraic identity: no minimum enters.  At `U = 1` it is
`compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne`.

The identity is the composite of three facts:

* the averages of the old sequence are `L^{-2j}` times the composites of the steps of the chain,
  where the steps preserve `𝔤` (`Lattices.SeqDom.IsFull.compressL2_Qseq_eq_seqComp`,
  `Lattices.SeqDom.IsFull.compressL2_Qpseq_eq_seqComp`), which they do near `U = 1`
  (`MultiscaleAverages.eventually_Qstep_Mpow_mem_lie_expField`,
  `MultiscaleAverages.eventually_QpStep_Mpow_mem_lie_expField`);
* `G₁(U, 0)⁻¹ = h + D R D^* + 𝖺 Q^*Q` has the real form `a₀⁻² Δ_𝖺(U)`
  (`PairConcrete.Data.piF1_gaugeInvariantHessian_valForm1L2`,
  `Lattices.SeqDom.IsFull.compressL2_Rs_eq`, `Lattices.SeqDom.IsFull.compressL2_constraintOp`);
* the compressed inverses `G₁(U, 0)` and `(Q G₁ Q^*)⁻¹` have the inverse real forms
  (`GaugeGroup.LieSpace.cdrazin_piF1_valForm1L2`, `GaugeGroup.LieSpace.cdrazin_piFun_valL2`).

The operator `levelBlockOperator` is the form `Δ_j` of the level (`levelForm`) only where the
operators of the level are a linear gauge setting (Supplement `S-eq:linear-setting`;
`IsLinearGaugeSetting.levelForm_eq_blockFormInverse_sub`): on the Bloch blocks of the cosets
`𝒪 ≠ ℤp` (`eventually_levelBlochForm_eq_blochBlockMap_levelBlockOperator_windowConfig`).  On the
whole torus `levelForm` need not be the minimum it is meant to be, `h(U)` not being known to be
nonnegative modulo the gauge directions on the coset `ℤp`.

## Implementation notes

Tentative point of the source: Supplement `S-prop:current-terms`(b) applies
`S-lem:top-representation` on the whole torus ("the argument of Lemma `lem:top-representation`
gives `⟨B', Δ^{(k)}(U, 0) B'⟩ = ⟨B', Δ_k B'⟩ + 𝐆^{(2)}(B')`"), but the hypotheses
`S-eq:linear-setting` of the lemma fail at `U = 1` on the coset `ℤp`.  Here the identity is stated
on the whole torus in the algebraic form, and identified with `Δ_j` on the blocks `𝒪 ≠ ℤp`, where
the source uses it (`S-prop:current-terms`(b), "on each coset `𝒪 ≠ ℤp`").

## Main definitions

* `ZeroCouplingSetting.levelDeltaA`, `ZeroCouplingSetting.levelBlockOperator`: `Δ_𝖺(U)` and
  `(Q̃ Δ_𝖺(U)⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` of the level `j` at `U` in the operators of the chain;
  `levelDeltaAOne`, `levelBlockOperatorOne` at `U = 1`.

## Main statements

* `ZeroCouplingSetting.eventually_compressL2_blockOperatorOf_stepG1_zero_windowConfig`:
  **`(Q G₁(U, 0) Q^*)⁻¹ - 𝖺 = a₀⁻² levelBlockOperator(U)`** on the bonds of `T^{(j)}`, near `B = 0`
  at the fields of the window (sorried).
* `ZeroCouplingSetting.eventually_levelBlochForm_eq_blochBlockMap_levelBlockOperator_windowConfig`:
  on the blocks `𝒪 ≠ ℤp`, `Δ_{j,O}` is the block of `levelBlockOperator(U)` (sorried).

## References

* Supplement `S-lem:top-representation`, `S-prop:current-terms`(b), `S-eq:step-form`,
  `S-eq:g-one-inverse`, `S-eq:linear-setting`; Core `def:operators`(iv),
  `def:landau-operators`(iv), `eq:unit-form`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.GaugeGroup.LieSpace Filter Topology
open Representation SequenceOperators MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The Lie input of the compact group. -/
local notation "hG" => G.lieInput_of_compactSpace

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **`Δ_𝖺(U) = h(U) + D̄₀ R(U) D̄₀ᵀ + L^{-2j} Q̃ᵀQ̃` of the level `j` at `U`, in the units of the
levels** (Core `def:operators`(iv)), in the operators of the chain, with `𝖺 = 1`, the gauge
invariant Hessian `h(U)`, the coarse gauge action `D̄₀(U)` of the level `0` and the composites
`Q̃ = Q̃_{j-1}(U) ⋯ Q̃_0(U)`, `P̃ = P̃_{j-1}(U) ⋯ P̃_0(U)`: `levelDeltaAOne` at `U = 1`
(`levelDeltaA_one`). -/
def levelDeltaA (n m j : ℕ) (U : Config N (P.chainScales n m).size) :
    Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (P.levelSize n m 0))) :=
  landauOperator (P.chainGaugeInvariantHessian n m U) (P.chainLevelGaugeAction n m U 0)
    (seqComp (P.chainLevelStep n m U) j) (seqComp (P.chainLevelGaugeAverage n m U) j)
    (aseq 1 L j / (L : ℝ) ^ (2 * j)) ((L : ℝ) ^ (2 * j))⁻¹

/-- **The block operator `(Q̃ Δ_𝖺(U)⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` of the level `j` at `U`, in the units of
the levels** (Core `eq:unit-form`; `LinearMap.blockFormInverse`), in the operators of the chain:
`a₀⁻²` times it is `(Q G₁(U, 0) Q^*)⁻¹ - 𝖺`
(`eventually_compressL2_blockOperatorOf_stepG1_zero_windowConfig`), and on the blocks of the cosets
`𝒪 ≠ ℤp` it is the form `Δ_j` of the level
(`eventually_levelBlochForm_eq_blochBlockMap_levelBlockOperator_windowConfig`).
`levelBlockOperatorOne` at `U = 1` (`levelBlockOperator_one`). -/
def levelBlockOperator (n m j : ℕ) (U : Config N (P.chainScales n m).size) :
    Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (P.levelSize n m j))) :=
  LinearMap.blockFormInverse (P.levelDeltaA n m j U) (seqComp (P.chainLevelStep n m U) j) -
    ((L : ℝ) ^ (2 * j))⁻¹ • LinearMap.id

theorem levelDeltaA_one (n m j : ℕ) : P.levelDeltaA n m j 1 = P.levelDeltaAOne n m j :=
  rfl

theorem levelBlockOperator_one (n m j : ℕ) :
    P.levelBlockOperator n m j 1 = P.levelBlockOperatorOne n m j :=
  rfl

variable {P}

/-- **The block operator of the step at the current `0` in the operators of the chain**
(Supplement `S-lem:top-representation`, `S-prop:current-terms`(b), the first term of
`Δ^{(k)}(U, 0)`): in the regime, on every torus of the chain, at every level `j ≤ n` and every label
`q` of `T^{(n+1)}`, near `B = 0` at `U = U(B)` (`windowConfig`) the operator
`(Q G₁(U, 0) Q^*)⁻¹ - 𝖺` of the old sequence of the level (`PairConcrete.blockOperatorOf` at
`PairConcrete.Data.stepG1` at the current `0`), compressed to the `𝔤`-valued `ℓ²` functions on the
bonds of the layer `T^{(j)}`, is `a₀⁻² (Q̃ Δ_𝖺(U)⁻¹ Q̃ᵀ)⁻¹ - a₀⁻² L^{-2j}` (`levelBlockOperator`).

This is an identity of operators, with no minimum: at `U = 1` it is
`compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne`.  For `U ≠ 1` the averages of
the old sequence are the composites of the steps of the chain
(`Lattices.SeqDom.IsFull.compressL2_Qseq_eq_seqComp`,
`Lattices.SeqDom.IsFull.compressL2_Qpseq_eq_seqComp`), whose steps preserve `𝔤` near `U = 1`
(`MultiscaleAverages.eventually_Qstep_Mpow_mem_lie_expField`,
`MultiscaleAverages.eventually_QpStep_Mpow_mem_lie_expField`), and on a full sequence
`(Q T^♯ Q^*)⁻¹ - 𝖺` is `(Q̃ T_ℝ⁻¹ Q̃ᵀ)⁻¹ - 𝖺 a_j^{-2}` for every operator `T` with an invertible
real form `T_ℝ` (`Lattices.SeqDom.IsFull.compressL2_blockOperatorOf_cdrazin`), here
`T = G₁(U, 0)⁻¹` with `T_ℝ = a₀⁻² Δ_𝖺(U)`. -/
theorem eventually_compressL2_blockOperatorOf_stepG1_zero_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))), ∀ᶠ B in 𝓝 0,
          compressL2 hG
              ((PairConcrete.blockOperatorOf hG (P.levelSeq n m j hj)
                  (P.levelUnitData n m j hj (P.windowConfig n m q B)).pair
                  ((P.levelUnitData n m j hj (P.windowConfig n m q B)).pair.stepG1
                    hG 0)).restrictScalars ℝ) =
            ((P.isFull_levelSeq n m j hj).lbondL2 hG).symm.toLinearEquiv.conj
              (((P.chainScales n m).spacing 0 ^ 2)⁻¹ •
                P.levelBlockOperator n m j (P.windowConfig n m q B)) := by
  -- at `U = 1`
  have _ := @compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne
  -- the average of the old sequence is the composite of the steps of the chain
  have _ := @Lattices.SeqDom.IsFull.compressL2_Qseq_eq_seqComp
  have _ := @seqComp_levelStep
  have _ := @Lattices.SeqDom.IsFull.compressL2_Qpseq_eq_seqComp
  -- near `U = 1` the steps and the block averages preserve `𝔤`
  have _ := @MultiscaleAverages.eventually_Qstep_Mpow_mem_lie_expField
  have _ := @MultiscaleAverages.eventually_QpStep_Mpow_mem_lie_expField
  -- `(Q T^♯ Q^*)⁻¹ - 𝖺 = (Q̃ T_ℝ⁻¹ Q̃ᵀ)⁻¹ - 𝖺 a_j^{-2}` for `T = G₁(U, 0)⁻¹`, with the averages of
  -- the levels the composites of the steps of the chain
  have _ := @Lattices.SeqDom.IsFull.compressL2_blockOperatorOf_cdrazin
  have _ := @Lattices.SeqDom.IsFull.bondAverageL2_eq_seqComp
  have _ := @Lattices.SeqDom.IsFull.siteAverageL2_eq_seqComp
  -- the compressed inverses `G₁(U, 0)` and `(Q G₁ Q^*)⁻¹` have the inverse real forms
  have _ := @GaugeGroup.LieSpace.cdrazin_piF1_valForm1L2
  have _ := @GaugeGroup.LieSpace.cdrazin_piFun_valL2.{0}
  have _ := @Lattices.SeqDom.IsFull.compressL2_QseqStar_eq
  -- `G₁(U, 0)⁻¹ = a₀⁻² (h + D R Dᵀ + b Q̃ᵀQ̃)`
  have _ := @PairConcrete.Data.piF1_gaugeInvariantHessian_valForm1L2
  have _ := @Lattices.SeqDom.IsFull.compressL2_Rs_eq
  have _ := @Lattices.SeqDom.IsFull.compressL2_constraintMul
  have _ := @Lattices.SeqDom.IsFull.compressL2_constraintOp
  sorry

/-- **On the blocks of the cosets `𝒪 ≠ ℤp` the block operator of the level is its form**
(Supplement `S-lem:top-representation`, `S-sec:symbols` "Cosets"): in the regime, near `B = 0` at
`U = U(B)`, the form `Δ_{j,O}` of the level on the block `O` (`levelBlochForm`) is the block of
`(Q̃ Δ_𝖺(U)⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` (`levelBlockOperator`).  On the block the operators of the level are
a linear gauge setting (`S-eq:linear-setting`; `eventually_isLinearGaugeSetting_chainLandauConfig`),
where the form of the level is `(Q̃ T⁻¹ Q̃ᵀ)⁻¹ - b` for every Landau operator `T`
(`IsLinearGaugeSetting.levelForm_eq_blockFormInverse_sub`).  The operators intertwine the
translations of the kernel of the plane wave, and `Δ_𝖺(U)` and `Q̃ Δ_𝖺(U)⁻¹ Q̃ᵀ` are invertible on
the whole torus near `U = 1`, being positive at `U = 1` (`inner_levelDeltaAOne_pos`); so the block
of `(Q̃ Δ_𝖺(U)⁻¹ Q̃ᵀ)⁻¹` is that of the blocks
(`Representation.IsKerIntertwining.blochBlockMap_blockFormInverse`). -/
theorem eventually_levelBlochForm_eq_blochBlockMap_levelBlockOperator_windowConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (_ : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0,
            P.levelBlochForm n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O =
              blochBlockMap (bondTranslationRep (P.towerTranslationHom n m j) hG)
                (bondTranslationRep (P.towerTranslationHom n m j) hG) (planeWave q)
                (P.levelBlockOperator n m j (P.windowConfig n m q B)) O := by
  have _ := @IsLinearGaugeSetting.levelForm_eq_blockFormInverse_sub.{0, 0, 0, 0}
  have _ := @eventually_isLinearGaugeSetting_chainLandauConfig.{0}
  have _ := @Representation.IsKerIntertwining.blochBlockMap_blockFormInverse.{0, 0, 0}
  have _ := @inner_levelDeltaAOne_pos
  sorry

end ZeroCouplingSetting

end CoreLean.WilsonLoop
