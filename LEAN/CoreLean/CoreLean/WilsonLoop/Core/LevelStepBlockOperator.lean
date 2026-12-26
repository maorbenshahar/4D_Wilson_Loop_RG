module

public import CoreLean.WilsonLoop.Core.CompressedDrazinReal
public import CoreLean.WilsonLoop.Core.LevelDeltaAOnePositive
public import CoreLean.WilsonLoop.Core.LevelFormLandauOperator
public import CoreLean.WilsonLoop.Core.LevelLinearSetting
public import CoreLean.WilsonLoop.Core.LevelOperatorsChainOne
public import CoreLean.WilsonLoop.Core.SequenceOperatorsNearOne
public import CoreLean.WilsonLoop.Core.StepBlockOperatorRealForm
public import CoreLean.WilsonLoop.Core.StepForm
public import CoreLean.WilsonLoop.Core.StepG1RealForm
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
  (`MultiscaleAverages.eventually_Qstep_Mpow_mem_lie_nhds_one`,
  `MultiscaleAverages.eventually_QpStep_Mpow_mem_lie_nhds_one`), so near `B = 0` at the fields of
  the window (`eventually_preservesLie_levelUnitData_windowConfig`);
* `G₁(U, 0)⁻¹ = h + D R D^* + 𝖺 Q^*Q` has the real form `a₀⁻² Δ_𝖺(U)`
  (`Lattices.SeqDom.IsFull.piFun_stepG1Inv_zero_valL2`);
* on a full sequence `(Q T^♯ Q^*)⁻¹ - 𝖺` is `(Q̃ T_ℝ⁻¹ Q̃ᵀ)⁻¹ - 𝖺 a_j^{-2}` for an operator `T`
  with an invertible real form `T_ℝ` such that `Q̃ T_ℝ⁻¹ Q̃ᵀ` is invertible
  (`Lattices.SeqDom.IsFull.compressL2_blockOperatorOf_cdrazin`).

The invertibility of `Δ_𝖺(U)` and of `Q̃ Δ_𝖺(U)⁻¹ Q̃ᵀ` near `B = 0` is the named sorried
`eventually_isUnit_levelDeltaA_windowConfig`: it is not a consequence of that at `U = 1` by
continuity, the gauge invariant Hessian `h(U)` being discontinuous at `U = 1`.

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
  at the fields of the window.
* `ZeroCouplingSetting.eventually_preservesLie_levelUnitData_windowConfig`: near `B = 0` the
  field of the level is a `G`-field with transports, and its steps and block averages preserve `𝔤`.
* `ZeroCouplingSetting.eventually_isUnit_levelDeltaA_windowConfig`: `Δ_𝖺(U)` and
  `Q̃ Δ_𝖺(U)⁻¹ Q̃ᵀ` are invertible near `B = 0` (sorried).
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

/-! ### The step at `U(B)` near `B = 0` -/

open SequenceAverages in
/-- **At `U(B)`, `B` near `0`, the averages of the old sequence of a level preserve `𝔤`** (Core
`def:operators`(i), `eq:block-average`, `prop:relative-average`(i), `lem:average-domain`(ii)): in
the regime, on every torus of the chain, at every level `j ≤ n` and every label `q` of
`T^{(n+1)}`, for `B` near `0` the configuration `U` of the pair of the level at `U(B)`
(`windowConfig`) has its values in `G`, the transports of its averages lie in `G`, and the steps
`Q(M^i(U))` and the block averages `Q'(M^i(U))`, `i < j`, preserve the `𝔤`-valued forms.  `U(B)`
tends to `1` (`eventually_tendsto_chainLandauConfig`), near which these hold
(`SequenceOperators.eventually_hasTransportsIn_nhds_one`,
`MultiscaleAverages.eventually_Qstep_Mpow_mem_lie_nhds_one`,
`MultiscaleAverages.eventually_QpStep_Mpow_mem_lie_nhds_one`). -/
theorem eventually_preservesLie_levelUnitData_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))), ∀ᶠ B in 𝓝 0,
          LatticeKappa.IsGField G (P.levelUnitData n m j hj (P.windowConfig n m q B)).pair.U ∧
          HasTransportsIn G (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU
            (P.levelUnitData n m j hj (P.windowConfig n m q B)).pair.U ∧
          StepsPreserveLie G (hS (P.levelSeq n m j hj)) (P.levelSeq n m j hj).mT
            (P.levelSeq n m j hj).k (Average.InBall P.r) Average.logU
            (P.levelUnitData n m j hj (P.windowConfig n m q B)).pair.U j ∧
          BlockAveragesPreserveLie G (hS (P.levelSeq n m j hj)) (P.levelSeq n m j hj).mT
            (P.levelSeq n m j hj).k (Average.InBall P.r) Average.logU
            (P.levelUnitData n m j hj (P.windowConfig n m q B)).pair.U j := by
  filter_upwards [eventually_tendsto_chainLandauConfig] with P hT n m j hj q
  have hw : Tendsto (planeWaveAverage (LieSpace hG) q) (𝓝 0) (𝓝 0) := by
    simpa using (planeWaveAverage (LieSpace hG) q).continuous.tendsto 0
  have ht : Tendsto (fun B ↦ (P.windowConfig n m q B).cast (P.size_eq_N0_levelSeq n m j hj))
      (𝓝 0) (𝓝 1) :=
    ((Config.continuous_cast (P.size_eq_N0_levelSeq n m j hj)).tendsto' 1 1
      (Config.cast_one _)).comp ((hT n m).comp hw)
  have hk := (P.isFull_levelSeq n m j hj).le_k
  filter_upwards [hw.eventually (P.eventually_isGField_chainLandauConfig n m),
    ht.eventually (eventually_hasTransportsIn_nhds_one P.isLogRadius (P.levelSeq n m j hj)),
    ht.eventually (eventually_Qstep_Mpow_mem_lie_nhds_one hG P.isLogRadius
      fun _ hi ↦ (P.chainScales n m).four_mul_blockRadius_add_four_le_nn hi),
    ht.eventually (eventually_QpStep_Mpow_mem_lie_nhds_one hG P.isLogRadius _ _ _)]
    with B hV hTr hQ hQp
  have hV' := (LatticeKappa.isGField_cast (P.size_eq_N0_levelSeq n m j hj)).2 hV
  exact ⟨hV', hTr hV', fun i hi ↦ hQ hV' i (hi.trans_le hk),
    fun i hi ↦ hQp hV' i (hi.trans_le hk)⟩

/-- **`Δ_𝖺(U(B))` and `Q̃ Δ_𝖺(U(B))⁻¹ Q̃ᵀ` are invertible for `B` near `0`** (Core
`def:operators`(iv), `def:landau-operators`(iv); the invertibility of `G₁(U, 0)⁻¹` and of
`Q G₁(U, 0) Q^*` that Supplement `S-prop:current-terms`(b) uses through `S-lem:top-representation`):
in the regime, on every torus of the chain, at every level `j ≤ n` and every label `q`.

At `B = 0` both are invertible: `Δ_𝖺(1) = levelDeltaAOne` is positive definite
(`isUnit_levelDeltaAOne`, `isPositive_levelDeltaAOne`) and `Q̃(1)` is onto
(`LinearMap.IsPositive.isUnit_averageCovariance`).

**Why this is not a continuity argument.**  `Δ_𝖺(U) = h(U) + D R Dᵀ + L^{-2j} Q̃ᵀQ̃` is built on the
gauge invariant Hessian `h(U) = (1 - Π_D) 𝐇 (1 - Π_D)`, with `Π_D` the projection onto the range of
`D_U`.  The kernel of `D_U` is that of the covariantly constant `0`-forms: the constants at `U = 1`,
in general `0` for `U ≠ 1` near `1` (non-abelian holonomies have no common fixed vector).  So the
rank of `D_U` jumps at `U = 1`, `Π_D` and `h(U)` are not continuous there, and `Δ_𝖺(U(B))` need not
tend to `Δ_𝖺(1)` as `B → 0`.  The invertibility near `0` has to come from the structure of
`Δ_𝖺` (e.g. a lower bound on `(1 - Π_D)` modulo the constants, where `L^{-2j} Q̃ᵀQ̃` is positive),
not from that at `0` alone.  Upstream's operators with the Hessian `𝐇` in place of `h`
(`levelLandauPrecision`) are continuous, and invertible near `1` by continuity. -/
theorem eventually_isUnit_levelDeltaA_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (_ : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))), ∀ᶠ B in 𝓝 0,
          IsUnit (P.levelDeltaA n m j (P.windowConfig n m q B)) ∧
            IsUnit ((P.levelDeltaA n m j (P.windowConfig n m q B)).averageCovariance
              (seqComp (P.chainLevelStep n m (P.windowConfig n m q B)) j)) := by
  -- at `B = 0`
  have _ := @levelDeltaA_one
  have _ := @isUnit_levelDeltaAOne
  have _ := @LinearMap.IsPositive.isUnit_averageCovariance.{0, 0, 0}
  sorry

/-- **The block operator of the step at the current `0` in the operators of the chain**
(Supplement `S-lem:top-representation`, `S-prop:current-terms`(b), the first term of
`Δ^{(k)}(U, 0)`): in the regime, on every torus of the chain, at every level `j ≤ n` and every label
`q` of `T^{(n+1)}`, near `B = 0` at `U = U(B)` (`windowConfig`) the operator
`(Q G₁(U, 0) Q^*)⁻¹ - 𝖺` of the old sequence of the level (`PairConcrete.blockOperatorOf` at
`PairConcrete.Data.stepG1` at the current `0`), compressed to the `𝔤`-valued `ℓ²` functions on the
bonds of the layer `T^{(j)}`, is `a₀⁻² (Q̃ Δ_𝖺(U)⁻¹ Q̃ᵀ)⁻¹ - a₀⁻² L^{-2j}` (`levelBlockOperator`).

This is an identity of operators, with no minimum: at `U = 1` it is
`compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne`.  `G₁(U, 0)⁻¹` has the real
form `a₀⁻² Δ_𝖺(U)` (`Lattices.SeqDom.IsFull.piFun_stepG1Inv_zero_valL2`), with the averages of the
levels the composites of the steps of the chain where these preserve `𝔤`
(`Lattices.SeqDom.IsFull.bondAverageL2_eq_seqComp`,
`Lattices.SeqDom.IsFull.siteAverageL2_eq_seqComp`), which they do near `B = 0`
(`eventually_preservesLie_levelUnitData_windowConfig`); on a full sequence `(Q T^♯ Q^*)⁻¹ - 𝖺` is
`(Q̃ T_ℝ⁻¹ Q̃ᵀ)⁻¹ - 𝖺 a_j^{-2}` for every operator `T` with an invertible real form `T_ℝ` such that
`Q̃ T_ℝ⁻¹ Q̃ᵀ` is invertible (`Lattices.SeqDom.IsFull.compressL2_blockOperatorOf_cdrazin`), here
near `B = 0` (`eventually_isUnit_levelDeltaA_windowConfig`). -/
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
  filter_upwards [eventually_preservesLie_levelUnitData_windowConfig,
    eventually_isUnit_levelDeltaA_windowConfig] with P hL hu n m j hj q
  filter_upwards [hL n m j hj q, hu n m j hj q] with B ⟨hV, hT, hQ, hQp⟩ ⟨hu₁, hu₂⟩
  set U := P.windowConfig n m q B
  set d := (P.levelUnitData n m j hj U).pair
  set S := P.levelSeq n m j hj
  have h := P.isFull_levelSeq n m j hj
  have hc : ((P.chainScales n m).spacing 0 ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 ((P.chainScales n m).spacing_pos 0).ne')
  have hQ' : StepsPreserveLie G (SequenceAverages.hS S) S.mT S.k d.inN d.log d.U j := hQ
  have hQp' : BlockAveragesPreserveLie G (SequenceAverages.hS S) S.mT S.k d.inN d.log d.U j := hQp
  -- the real form of `G₁(U, 0)⁻¹` is `a₀⁻² Δ_𝖺(U)`
  have hTr := h.piFun_stepG1Inv_zero_valL2 hG rfl hV hT (h.preservesLie_Qseq hQ')
  rw [h.bondAverageL2_eq_seqComp hG hQ', h.siteAverageL2_eq_seqComp hG hQp', a0_levelSeq] at hTr
  have he : landauOperator (gaugeInvariantHessian hG d.U) (covariantDerivative hG 1 d.U)
      (seqComp (levelStep hG (SequenceAverages.hS S) S.mT S.k d.inN d.log d.U) j)
      (seqComp (levelGaugeAverage hG (SequenceAverages.hS S) S.mT S.k d.inN d.log d.U) j)
      (aseq d.aa S.L j / (S.L : ℝ) ^ (2 * j)) (d.aa / (S.L : ℝ) ^ (2 * j)) =
        P.levelDeltaA n m j U := by
    rw [levelDeltaA, chainLevelGaugeAction, levelGaugeAction_zero, ← one_div]
    rfl
  erw [he] at hTr
  have hu₁' : IsUnit (((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaA n m j U) :=
    hu₁.smul (Units.mk0 _ hc)
  have hu₂' : IsUnit ((((P.chainScales n m).spacing 0 ^ 2)⁻¹ •
      P.levelDeltaA n m j U).averageCovariance (seqComp (P.chainLevelStep n m U) j)) := by
    rw [LinearMap.averageCovariance_smul hc]
    exact hu₂.smul (Units.mk0 _ (inv_ne_zero hc))
  refine (h.compressL2_blockOperatorOf_cdrazin hG hTr hu₁' hQ' hu₂').trans ?_
  have hs : d.aa / Lattices.sp S.L S.k j ^ 2 =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ * ((L : ℝ) ^ (2 * j))⁻¹ := by
    rw [sp_levelSeq, ← P.inv_chainScales_spacing_sq n m j]
    exact one_div _
  rw [levelBlockOperator, smul_sub, smul_smul, ← hs,
    ← LinearMap.blockFormInverse_smul hc]
  rfl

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
