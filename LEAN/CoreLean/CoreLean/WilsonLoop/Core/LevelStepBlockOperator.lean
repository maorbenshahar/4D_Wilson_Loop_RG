module

public import CoreLean.WilsonLoop.Core.LevelFormLandauOperator
public import CoreLean.WilsonLoop.Core.LevelOperatorsChainOne
public import CoreLean.WilsonLoop.Core.StepForm
public import CoreLean.WilsonLoop.Core.WindowIdentity

/-!
# The block operator of a step at the current `0` is the form of the level

The first term of the form `Δ^{(k)}(U, 0)` of the step `j + 1` at the current `0` (Supplement
`S-prop:current-terms`(b), `S-eq:step-form`; `stepUnitForm`) is `⟨B, ((Q G₁ Q^*)⁻¹ - 𝖺) B⟩`, with
`G₁ = G₁(U, 0) = (h + D R D^* + 𝖺 Q^*Q)⁻¹` (`PairConcrete.Data.stepG1`, `S-eq:g-one-inverse`) and
the block operator `PairConcrete.blockOperatorOf`.  By the top representation (Supplement
`S-lem:top-representation`) this operator is the form `Δ_j` of the level: on the `𝔤`-valued `ℓ²`
functions on the bonds of the layer `T^{(j)}`, read in the units of the levels, it is
`a₀⁻² Δ_j(U)`, with `Δ_j(U)` the form of the level (`levelForm`) of the gauge invariant Hessian
`h(U)`, the composite `Q̃_{j-1}(U) ⋯ Q̃_0(U)` of the steps and the coarse gauge action `D̄_j(U)` of
the chain.

The identity is the composite of four facts:

* the operators of the old sequence of the level preserve `𝔤` near `U = 1`, so that the real
  compression of `(Q G₁ Q^*)⁻¹` is `(Q_ℝ (G₁⁻¹)_ℝ⁻¹ Q^*_ℝ)⁻¹`, as at `U = 1`
  (`PairConcrete.Data.compressL2_blockFormInverse_one`);
* the average of the old sequence is `L^{-2j}` times the composite of the steps of the chain
  (`Lattices.SeqDom.IsFull.compressL2_Qseq_eq_seqComp`, where the steps preserve `𝔤`), and its
  transpose `L^{2j}` times the real transpose (`Lattices.SeqDom.IsFull.compressL2_QseqStar_eq`);
* `G₁(U, 0)⁻¹ = h + D R D^* + 𝖺 Q^*Q` is `a₀⁻²` times the Landau operator `landauOperator` of the
  level with the constant `b = L^{-2j}` (`PairConcrete.Data.piF1_gaugeInvariantHessian_valForm1L2`,
  `Lattices.SeqDom.IsFull.compressL2_Rs_eq`, `Lattices.SeqDom.IsFull.compressL2_constraintOp`,
  `Lattices.SeqDom.IsFull.compressL2_constraintMul`);
* `(Q̃ T⁻¹ Q̃ᵀ)⁻¹ - b = Δ_j` for the Landau operator `T` of a linear gauge setting
  (`IsLinearGaugeSetting.levelForm_eq_blockFormInverse_sub`, `S-lem:top-representation`).

At `U = 1` the first three are
`compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne`.

## Main statements

* `ZeroCouplingSetting.eventually_compressL2_blockOperatorOf_stepG1_zero_windowConfig`:
  **`(Q G₁(U, 0) Q^*)⁻¹ - 𝖺 = a₀⁻² Δ_j(U)`** on the bonds of `T^{(j)}`, near `B = 0` at the fields
  of the window (sorried).

## References

* Supplement `S-lem:top-representation`, `S-prop:current-terms`(b), `S-eq:step-form`,
  `S-eq:g-one-inverse`; Core `def:landau-operators`(iv), `eq:unit-form`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.GaugeGroup.LieSpace Filter Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The Lie input of the compact group. -/
local notation "hG" => G.lieInput_of_compactSpace

namespace ZeroCouplingSetting

/-- **The block operator of the step at the current `0` is `a₀⁻²` times the form of the level**
(Supplement `S-lem:top-representation`, `S-prop:current-terms`(b): "`⟨B', Δ^{(k)}(U, 0) B'⟩ =
⟨B', Δ_k B'⟩ + 𝐆^{(2)}(B')`", its first term): in the regime, on every torus of the chain, at
every level `j ≤ n` and every label `q` of `T^{(n+1)}`, near `B = 0` at `U = U(B)` (`windowConfig`)
the operator `(Q G₁(U, 0) Q^*)⁻¹ - 𝖺` of the old sequence of the level (`blockOperatorOf` at
`PairConcrete.Data.stepG1` at the current `0`), compressed to the `𝔤`-valued `ℓ²` functions on the
bonds of the layer `T^{(j)}`, is `a₀⁻² Δ_j(U)`, with `Δ_j(U)` the form of the level (`levelForm`)
of `h(U)`, of the composite `Q̃_{j-1}(U) ⋯ Q̃_0(U)` of the steps and of `D̄_j(U)`.

At `U = 1` this is `compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne` with
`levelBlockOperatorOne = Δ_j(1)` (`IsLinearGaugeSetting.levelForm_eq_blockFormInverse_sub`).
For `U ≠ 1` the average `Q(U)` of the old sequence is the composite of the steps of the chain
(`Lattices.SeqDom.IsFull.compressL2_Qseq_eq_seqComp`) where they preserve `𝔤`, which they do near
`U = 1` (`exists_Qseq_oldSeq_mem_lie_of_regularField`). -/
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
                levelForm (P.chainGaugeInvariantHessian n m (P.windowConfig n m q B))
                  (seqComp (P.chainLevelStep n m (P.windowConfig n m q B)) j)
                  (P.chainLevelGaugeAction n m (P.windowConfig n m q B) j)) := by
  -- at `U = 1`
  have _ := @compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne
  -- `Δ_j = (Q̃ T⁻¹ Q̃ᵀ)⁻¹ - b`
  have _ := @IsLinearGaugeSetting.levelForm_eq_blockFormInverse_sub.{0, 0, 0, 0}
  -- the average of the old sequence is the composite of the steps of the chain
  have _ := @Lattices.SeqDom.IsFull.compressL2_Qseq_eq_seqComp
  have _ := @seqComp_levelStep
  have _ := @Lattices.SeqDom.IsFull.compressL2_QseqStar_eq
  -- `G₁(U, 0)⁻¹ = a₀⁻² (h + D R Dᵀ + b Q̃ᵀQ̃)`
  have _ := @PairConcrete.Data.piF1_gaugeInvariantHessian_valForm1L2
  have _ := @Lattices.SeqDom.IsFull.compressL2_Rs_eq
  have _ := @Lattices.SeqDom.IsFull.compressL2_constraintMul
  have _ := @Lattices.SeqDom.IsFull.compressL2_constraintOp
  sorry

end ZeroCouplingSetting

end CoreLean.WilsonLoop
