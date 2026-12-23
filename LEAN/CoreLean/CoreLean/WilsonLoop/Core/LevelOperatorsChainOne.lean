import CoreLean.WilsonLoop.Core.FullSeqLayerEmbed
import CoreLean.WilsonLoop.Core.LandauOperatorPositive
import CoreLean.WilsonLoop.Core.LandauSystemOne
import CoreLean.WilsonLoop.Core.LevelBlockOperatorOne
import CoreLean.WilsonLoop.Core.LevelUnitLattice

/-!
# The operators of a level at `U = 1` in the operators of the chain

The old sequence of the level `j ≤ n` on the torus `𝕋_m` of the chain for the step `n + 1`
(`ZeroCouplingSetting.levelSeq`) has the scales of the chain: its block radius, its numbers of
scales and its lattices `T^{(i)}` are those of the chain (`levelSize`), definitionally.  Its fine
configuration `1` is the configuration `1` of the fine lattice of the chain read on `T^{(0)}`
(`towerConfig_one`).  So at `U = 1` its operators are those of the chain:

* the steps `Q̃_i(1)` and the coarse gauge averages `P̃_i(1)` of the levels are `chainLevelStep`
  and `chainLevelGaugeAverage` at `1` (`levelStep_levelSeq_one`, `levelGaugeAverage_levelSeq_one`);
* the covariant derivative `D_1` at the spacing `1` is the coarse gauge action `D̄_0(1)` of the
  level `0` (`covariantDerivative_levelSeq_one`), and the Hessian `𝐇(1)` is the gauge invariant
  Hessian `h(1)` of the chain (`levelHessian_levelSeq_one`, `gaugeInvariantHessian_one`);
* its spacings `a_i` are the spacings of the chain (`a0_levelSeq`, `sp_levelSeq`).

The steps, the averages and the operators are treated on every old sequence of the order `j` on the
torus which is full of the order `j` (`compressL2_DeltaA_oldSeq_one`). Besides the old sequences of
the levels `j ≤ n` these are the torus sequences `chainSeq` of all the orders `j ≤ n + 1`, the order
`n + 1` of the top level included.

This writes the operators `Δ'_𝖺(1)`, `R(1)`, `Δ_𝖺(1)` of Core `def:operators` on the old sequence
of the level `j`, and the block operator `(Q G_1 Q^*)⁻¹ - 𝖺` of Core `eq:unit-form`, in the
operators of the chain at `U = 1`: `levelDeltaPOne`, `levelROne`, `levelDeltaAOne`,
`levelBlockOperatorOne`, whose fibre symbols are composites of the symbols of the chain.  These
are written in the units of the levels, in which `a₀ = 1` and `a_i = L^i`: the operators of the
old sequence, in the absolute units of the chain (`a₀ = L^{-k}`), are `a₀⁻²` times them
(`chainScales_spacing_sq`), and `R(1)` does not depend on the units.

## Main definitions

* `ZeroCouplingSetting.levelDeltaPOne`, `ZeroCouplingSetting.levelROne`,
  `ZeroCouplingSetting.levelDeltaAOne`, `ZeroCouplingSetting.levelBlockOperatorOne`: the operators
  `D̄_0ᵀD̄_0 + 𝖺_j L^{-2j} P̃ᵀP̃`, `1 - G'P̃ᵀ(P̃G'²P̃ᵀ)⁻¹P̃G'`,
  `h + D̄_0 R D̄_0ᵀ + L^{-2j} Q̃ᵀQ̃` and `(Q̃ Δ⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` of the chain at `U = 1` in the
  units of the levels, with `Q̃ = Q̃_{j-1}(1) ⋯ Q̃_0(1)` and `P̃ = P̃_{j-1}(1) ⋯ P̃_0(1)`; the
  first three are the abstract operators `constraintLaplacian`, `landauProjection` and
  `landauOperator` of these maps (`Core/LandauOperatorPositive.lean`).
* `ZeroCouplingSetting.chainSeq`: the torus sequence of the order `j`, `levelSeq` for `j ≤ n`
  (`ZeroCouplingSetting.levelSeq_eq_chainSeq`).

## Main statements

* `ZeroCouplingSetting.towerConfig_one`, `levelStep_levelSeq_one`,
  `levelGaugeAverage_levelSeq_one`, `covariantDerivative_levelSeq_one`, `levelHessian_levelSeq_one`,
  `a0_levelSeq`, `sp_levelSeq`: the identifications of the old sequence of a level with the chain.
* `ZeroCouplingSetting.compressL2_DeltaP_levelSeq_one`, `compressL2_Rs_levelSeq_one`,
  `compressL2_DeltaA_levelSeq_one`: `Δ'_𝖺(1)`, `R(1)` and `Δ_𝖺(1)` of the level are
  `a₀⁻² levelDeltaPOne`, `levelROne` and `a₀⁻² levelDeltaAOne`; `compressL2_DeltaP_oldSeq_one`,
  `compressL2_Rs_oldSeq_one`, `compressL2_DeltaA_oldSeq_one`: the same on every full old sequence.
* `ZeroCouplingSetting.projL2_levelUnitData_embed_valForm1L2`: the embedding of the unit lattice
  of the level into the layer `T^{(j)}` is `a_j⁻¹` times `levelUnitForm1L2` read on the bonds.
* `ZeroCouplingSetting.chainScales_spacing_sq`: `a_i² = L^{2i} a₀²`, the change of units;
  `ZeroCouplingSetting.chainScales_spacing_eq`: `a_j` does not depend on the torus of the chain.
* `ZeroCouplingSetting.compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne`: the
  block operator of the level at `U = 1` is `a₀⁻² levelBlockOperatorOne` read on the bonds of the
  layer.

## References

* Core `def:operators`, `def:landau-operators`(ii), (iv), `def:unit-form`, `eq:unit-form`;
  Supplement `S-sec:symbols` ("The operators", "Symbols"), `S-eq:hessian-difference`.
-/

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.GaugeGroup.LieSpace Lattices PairConcrete
  SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The Lie input of the compact group. -/
local notation "hG" => G.lieInput_of_compactSpace

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms. -/
local notation "curryF" n => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The old sequence of a level is the chain -/

/-- **The configuration `1` of the fine lattice of the chain is `1` on `T^{(0)}`.** -/
@[simp]
theorem towerConfig_one (n m : ℕ) : P.towerConfig n m 1 = 1 :=
  Config.cast_one _

/-- **The torus sequence of the order `j`** on the torus `𝕋_m` of the chain for the step `n + 1`:
the old sequence of the order `j` of the sequence `𝕋 = Ω_1 = ⋯ = Ω_{n+1}`. For `j ≤ n` it is the
old sequence of the level `j` (`levelSeq_eq_chainSeq`); the order `n + 1` is that of the top level,
where it is the torus sequence `chainTorus` itself, as for every `j > n + 1`. -/
abbrev chainSeq (n m j : ℕ) : SeqDom :=
  RetainedUnit.oldSeq (P.chainTorus n m).toSeqDom j

/-- The torus sequence of the order `j ≤ n + 1` is full of the order `j`. -/
theorem isFull_chainSeq {n j : ℕ} (hj : j ≤ n + 1) (m : ℕ) : (P.chainSeq n m j).IsFull j :=
  DomainSeq.isFull_oldSeq_torus _ hj

/-- **The old sequence of the level `j ≤ n` is the torus sequence of the order `j`**: both have the
domains `Ω_i = 𝕋` for `i ≤ j` and `∅` after. The equality is not definitional. -/
theorem levelSeq_eq_chainSeq (n m j : ℕ) (hj : j ≤ n) :
    P.levelSeq n m j hj = P.chainSeq n m j := by
  unfold levelSeq chainSeq RetainedUnit.oldSeq
  congr 1
  funext i
  exact ite_congr rfl (fun hi ↦ congrArg (P.chainScales n m).toTorus
    ((ite_eq_left (hi.trans j.le_succ)).trans
      (ite_eq_left (hi.trans (hj.trans n.le_succ))).symm)) fun _ ↦ rfl

section OldSeq

variable {n m j : ℕ} (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R)

/-- **The steps of the levels of an old sequence on the torus of the chain at `1` are those of the
chain** (`chainLevelStep`): the sequence has the scales of the chain. -/
theorem levelStep_oldSeq_one :
    levelStep hG (hS (RetainedUnit.oldSeq D.toSeqDom j)) (RetainedUnit.oldSeq D.toSeqDom j).mT
      (RetainedUnit.oldSeq D.toSeqDom j).k (Average.InBall P.r) Average.logU 1 =
      P.chainLevelStep n m 1 :=
  congrArg (levelStep hG _ _ _ _ _) (P.towerConfig_one n m).symm

/-- **The coarse gauge averages of the levels of an old sequence on the torus of the chain at `1`
are those of the chain** (`chainLevelGaugeAverage`). -/
theorem levelGaugeAverage_oldSeq_one :
    levelGaugeAverage hG (hS (RetainedUnit.oldSeq D.toSeqDom j))
      (RetainedUnit.oldSeq D.toSeqDom j).mT (RetainedUnit.oldSeq D.toSeqDom j).k
      (Average.InBall P.r) Average.logU 1 = P.chainLevelGaugeAverage n m 1 :=
  congrArg (levelGaugeAverage hG _ _ _ _ _) (P.towerConfig_one n m).symm

end OldSeq

/-- **The steps of the levels of the old sequence of the level `j` at `1` are those of the chain**
(`levelStep_oldSeq_one`). -/
theorem levelStep_levelSeq_one (n m j : ℕ) (hj : j ≤ n) :
    levelStep hG (hS (P.levelSeq n m j hj)) (P.levelSeq n m j hj).mT (P.levelSeq n m j hj).k
      (Average.InBall P.r) Average.logU 1 = P.chainLevelStep n m 1 :=
  P.levelStep_oldSeq_one (P.levelTorus n m j hj)

/-- **The coarse gauge averages of the levels of the old sequence of the level `j` at `1` are those
of the chain** (`levelGaugeAverage_oldSeq_one`). -/
theorem levelGaugeAverage_levelSeq_one (n m j : ℕ) (hj : j ≤ n) :
    levelGaugeAverage hG (hS (P.levelSeq n m j hj)) (P.levelSeq n m j hj).mT
      (P.levelSeq n m j hj).k (Average.InBall P.r) Average.logU 1 =
      P.chainLevelGaugeAverage n m 1 :=
  P.levelGaugeAverage_oldSeq_one (P.levelTorus n m j hj)

/-- **The covariant derivative `D_1` at the spacing `1` of the fine lattice of the old sequence of
a level at `1` is the coarse gauge action `D̄_0(1)` of the chain** (`levelGaugeAction_zero`). -/
theorem covariantDerivative_levelSeq_one (n m j : ℕ) (hj : j ≤ n) :
    covariantDerivative hG 1 (1 : Config N (SequenceAverages.N0 (P.levelSeq n m j hj))) =
      P.chainLevelGaugeAction n m 1 0 := by
  rw [chainLevelGaugeAction, levelGaugeAction_zero, towerConfig_one]
  rfl

/-- **The Hessian `𝐇(1)` of the fine lattice of the old sequence of a level is the gauge invariant
Hessian `h(1)` of the chain** (Supplement `S-eq:hessian-difference`: the current of `1` vanishes,
`gaugeInvariantHessian_one`). -/
theorem levelHessian_levelSeq_one (n m j : ℕ) (hj : j ≤ n) :
    levelHessian hG (1 : Config N (SequenceAverages.N0 (P.levelSeq n m j hj))) =
      P.chainGaugeInvariantHessian n m 1 := by
  rw [chainGaugeInvariantHessian, towerConfig_one, gaugeInvariantHessian_one]
  rfl

/-- **The fine spacing `a₀` of the old sequence of a level is that of the chain.** -/
theorem a0_levelSeq (n m j : ℕ) (hj : j ≤ n) :
    a0 (P.levelSeq n m j hj) = (P.chainScales n m).spacing 0 :=
  (P.levelTorus n m j hj).a0_toSeqDom

/-- **The spacings `a_i` of the old sequence of a level are those of the chain.** -/
theorem sp_levelSeq (n m j : ℕ) (hj : j ≤ n) (i : ℕ) :
    sp (P.levelSeq n m j hj).L (P.levelSeq n m j hj).k i = (P.chainScales n m).spacing i :=
  (P.levelTorus n m j hj).sp_toSeqDom i

/-- **The embedding of the unit lattice of the level `j` into the layers of its old sequence is
`a_j⁻¹` times the transport to `T^{(j)}` read on the bonds of the layer** (Core `def:unit-form`),
on the `𝔤`-valued `ℓ²` forms: `levelUnitForm1L2` followed by the isometry of the bonds of the
full sequence (`Lattices.SeqDom.IsFull.projL2_layerEmbed_valForm1L2`). -/
theorem projL2_levelUnitData_embed_valForm1L2 (n m j : ℕ) (hj : j ≤ n)
    (U : Config N (P.chainScales n m).size) :
    projL2 hG (LBond (P.levelSeq n m j hj)) ∘ₗ
        (P.levelUnitData n m j hj U).embed.restrictScalars ℝ ∘ₗ
        valForm1L2 hG ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)) =
      ((P.chainScales n m).spacing j)⁻¹ •
        (((P.isFull_levelSeq n m j hj).lbondL2 hG).symm.toLinearEquiv.toLinearMap ∘ₗ
          (P.levelUnitForm1L2 n m j hj).toLinearEquiv.toLinearMap) := by
  rw [← P.sp_levelSeq n m j hj]
  exact (P.isFull_levelSeq n m j hj).projL2_layerEmbed_valForm1L2 _ hG

/-! ### The units of the levels -/

/-- **The spacings of the chain in the units of the levels** (Core `def:sequence`: `a_i = L^i a₀`):
`a_i² = L^{2i} a₀²`, the rescaling from the absolute units, in which `a₀ = L^{-k}`, to the units
of the levels, in which `a₀ = 1` and `a_i = L^i` (`Scales.spacing_eq_pow_mul`). -/
theorem chainScales_spacing_sq (n m i : ℕ) :
    (P.chainScales n m).spacing i ^ 2 = (L : ℝ) ^ (2 * i) * (P.chainScales n m).spacing 0 ^ 2 := by
  rw [Scales.spacing_eq_pow_mul, mul_pow, ← pow_mul, mul_comm i 2, chainScales_L]

/-- **The spacings of the levels are the same on every torus of the chain** (Core `eq:spacings`:
`a_j = L^{j-k}`): every torus has the block size `L` and `k = n + 1`. -/
theorem chainScales_spacing_eq (n m m' j : ℕ) :
    (P.chainScales n m).spacing j = (P.chainScales n m').spacing j := by
  rw [Scales.spacing, Scales.spacing, chainScales_L, chainScales_L, chainScales_k, chainScales_k]

/-- The inverse squares of the spacings in the units of the levels:
`a_i⁻² = a₀⁻² L^{-2i}` (`chainScales_spacing_sq`). -/
theorem inv_chainScales_spacing_sq (n m i : ℕ) :
    ((P.chainScales n m).spacing i ^ 2)⁻¹ =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ * ((L : ℝ) ^ (2 * i))⁻¹ := by
  rw [chainScales_spacing_sq, mul_inv, mul_comm]

/-! ### The operators of a level in the operators of the chain -/

/-- **`Δ'_𝖺(1) = D̄_0ᵀD̄_0 + 𝖺_j L^{-2j} P̃ᵀP̃` of the level `j` in the units of the levels** (Core
`def:operators`(ii)) in the operators of the chain at `U = 1`, with `𝖺 = 1`, the coarse gauge
action `D̄_0(1)` of the level `0` and the composite `P̃ = P̃_{j-1}(1) ⋯ P̃_0(1)` of the coarse gauge
averages, `D̄_0ᵀD̄_0` being the Laplacian `chainLaplacianOne`: `a₀⁻²` times it is `Δ'_𝖺(1)`
(`compressL2_DeltaP_levelSeq_one`). -/
def levelDeltaPOne (n m j : ℕ) : Module.End ℝ (LieSpace.L2 hG (Site (P.levelSize n m 0))) :=
  constraintLaplacian (P.chainLevelGaugeAction n m 1 0) (seqComp (P.chainLevelGaugeAverage n m 1) j)
    (aseq 1 L j / (L : ℝ) ^ (2 * j))

/-- **`R(1) = 1 - G'P̃ᵀ(P̃G'²P̃ᵀ)⁻¹P̃G'` of the level `j`** (Core `def:operators`(iii)) in the
operators of the chain at `U = 1`, with `G' = Δ'_𝖺(1)⁻¹` in the units of the levels
(`levelDeltaPOne`); `R` does not depend on the units
(`LinearMap.ringInverse_smul_comp_adjoint_comp_ringInverse_averageInverseSq_smul`). -/
def levelROne (n m j : ℕ) : Module.End ℝ (LieSpace.L2 hG (Site (P.levelSize n m 0))) :=
  landauProjection (P.chainLevelGaugeAction n m 1 0) (seqComp (P.chainLevelGaugeAverage n m 1) j)
    (aseq 1 L j / (L : ℝ) ^ (2 * j))

/-- **`Δ_𝖺(1) = h(1) + D̄_0 R(1) D̄_0ᵀ + L^{-2j} Q̃ᵀQ̃` of the level `j` in the units of the
levels** (Core `def:operators`(iv)) in the operators of the chain at `U = 1`, with `𝖺 = 1`, the
gauge invariant Hessian `h(1) = 𝐇(1)`, `R(1)` (`levelROne`) and the composite
`Q̃ = Q̃_{j-1}(1) ⋯ Q̃_0(1)` of the steps: `a₀⁻²` times it is `Δ_𝖺(1)`
(`compressL2_DeltaA_levelSeq_one`). -/
def levelDeltaAOne (n m j : ℕ) :
    Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (P.levelSize n m 0))) :=
  landauOperator (P.chainGaugeInvariantHessian n m 1) (P.chainLevelGaugeAction n m 1 0)
    (seqComp (P.chainLevelStep n m 1) j) (seqComp (P.chainLevelGaugeAverage n m 1) j)
    (aseq 1 L j / (L : ℝ) ^ (2 * j)) ((L : ℝ) ^ (2 * j))⁻¹

/-- **The block operator `(Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` of the level `j` in the units of the
levels** (Core `eq:unit-form`; `LinearMap.blockFormInverse`) in the operators of the chain at
`U = 1`, on the bonds of `T^{(j)}`, with `Δ_𝖺(1)` the operator `levelDeltaAOne` and
`Q̃ = Q̃_{j-1}(1) ⋯ Q̃_0(1)`:
`a₀⁻²` times it is `(Q G_1 Q^*)⁻¹ - 𝖺`
(`compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne`). -/
def levelBlockOperatorOne (n m j : ℕ) :
    Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (P.levelSize n m j))) :=
  LinearMap.blockFormInverse (P.levelDeltaAOne n m j) (seqComp (P.chainLevelStep n m 1) j) -
    ((L : ℝ) ^ (2 * j))⁻¹ • LinearMap.id

section OldSeq

variable {n m j : ℕ} (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R)
  (h : (RetainedUnit.oldSeq D.toSeqDom j).IsFull j)

include h

/-- **`Δ'_𝖺(1)` of a full old sequence of the order `j` on the torus of the chain is `a₀⁻²` times
`levelDeltaPOne`** (Core `def:operators`(ii);
`Lattices.SeqDom.IsFull.compressL2_DeltaP_one_eq_levels`, `inv_chainScales_spacing_sq`). -/
theorem compressL2_DeltaP_oldSeq_one :
    compressL2 hG ((DeltaP (RetainedUnit.oldSeq D.toSeqDom j) (Average.InBall P.r) Average.logU 1
      1).restrictScalars ℝ) =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaPOne n m j := by
  rw [h.compressL2_DeltaP_one_eq_levels hG Average.logU_one,
    show covariantDerivative hG 1 (1 : Config N (SequenceAverages.N0
      (RetainedUnit.oldSeq D.toSeqDom j))) = _ from
        P.covariantDerivative_levelSeq_one n m 0 n.zero_le,
    levelGaugeAverage_oldSeq_one, show a0 (RetainedUnit.oldSeq D.toSeqDom j) = _ from D.a0_toSeqDom,
    show sp (RetainedUnit.oldSeq D.toSeqDom j).L (RetainedUnit.oldSeq D.toSeqDom j).k j = _ from
      D.sp_toSeqDom j,
    levelDeltaPOne, constraintLaplacian, smul_add, smul_smul]
  congr 2
  rw [div_eq_mul_inv, P.inv_chainScales_spacing_sq n m j, div_eq_mul_inv,
    RCLike.ofReal_real_eq_id, id]
  change aseq 1 L j * _ = _
  ring

/-- **`R(1)` of a full old sequence of the order `j` on the torus of the chain is `levelROne`**
(Core `def:operators`(iii); `Lattices.SeqDom.IsFull.compressL2_Rs_one_eq_levels`): the scaling
`a₀⁻²` of `Δ'_𝖺(1)` drops out
(`LinearMap.ringInverse_smul_comp_adjoint_comp_ringInverse_averageInverseSq_smul`). -/
theorem compressL2_Rs_oldSeq_one :
    compressL2 hG ((Rs (RetainedUnit.oldSeq D.toSeqDom j) hG (Average.InBall P.r) Average.logU 1 1
      Set.univ).restrictScalars ℝ) = P.levelROne n m j := by
  rw [h.compressL2_Rs_one_eq_levels hG Average.logU_one, levelGaugeAverage_oldSeq_one,
    P.compressL2_DeltaP_oldSeq_one D h]
  exact congrArg (LinearMap.id - ·)
    (LinearMap.ringInverse_smul_comp_adjoint_comp_ringInverse_averageInverseSq_smul
      (inv_ne_zero (pow_ne_zero 2 ((P.chainScales n m).spacing_pos 0).ne')) _ _)

/-- **`Δ_𝖺(1)` of a full old sequence of the order `j` on the torus of the chain is `a₀⁻²` times
`levelDeltaAOne`** (Core `def:operators`(iv);
`Lattices.SeqDom.IsFull.compressL2_DeltaA_one_eq_levels`, `inv_chainScales_spacing_sq`), the
`1`-forms read through the currying. -/
theorem compressL2_DeltaA_oldSeq_one :
    compressL2 hG (((curryF (SequenceAverages.N0 (RetainedUnit.oldSeq D.toSeqDom j))).symm.conj
      (DeltaA (RetainedUnit.oldSeq D.toSeqDom j) hG (Average.InBall P.r) Average.logU 1 1 Set.univ
        (aC_ne _))).restrictScalars ℝ) =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaAOne n m j := by
  rw [h.compressL2_DeltaA_one_eq_levels hG Average.logU_one, P.compressL2_Rs_oldSeq_one D h,
    show covariantDerivative hG 1 (1 : Config N (SequenceAverages.N0
      (RetainedUnit.oldSeq D.toSeqDom j))) = _ from
        P.covariantDerivative_levelSeq_one n m 0 n.zero_le,
    show levelHessian hG (1 : Config N (SequenceAverages.N0 (RetainedUnit.oldSeq D.toSeqDom j))) = _
      from P.levelHessian_levelSeq_one n m 0 n.zero_le,
    levelStep_oldSeq_one, show a0 (RetainedUnit.oldSeq D.toSeqDom j) = _ from D.a0_toSeqDom,
    show sp (RetainedUnit.oldSeq D.toSeqDom j).L (RetainedUnit.oldSeq D.toSeqDom j).k j = _ from
      D.sp_toSeqDom j,
    one_div, P.inv_chainScales_spacing_sq n m j,
    levelDeltaAOne, landauOperator, smul_add, smul_add, smul_smul]
  rfl

end OldSeq

/-- **`Δ'_𝖺(1)` of the old sequence of the level `j` is `a₀⁻²` times `levelDeltaPOne`** (Core
`def:operators`(ii); `compressL2_DeltaP_oldSeq_one`). -/
theorem compressL2_DeltaP_levelSeq_one (n m j : ℕ) (hj : j ≤ n) :
    compressL2 hG ((DeltaP (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU 1
      1).restrictScalars ℝ) =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaPOne n m j :=
  P.compressL2_DeltaP_oldSeq_one _ (P.isFull_levelSeq n m j hj)

/-- **`R(1)` of the old sequence of the level `j` is `levelROne`** (Core `def:operators`(iii);
`compressL2_Rs_oldSeq_one`). -/
theorem compressL2_Rs_levelSeq_one (n m j : ℕ) (hj : j ≤ n) :
    compressL2 hG ((Rs (P.levelSeq n m j hj) hG (Average.InBall P.r) Average.logU 1 1
      Set.univ).restrictScalars ℝ) = P.levelROne n m j :=
  P.compressL2_Rs_oldSeq_one _ (P.isFull_levelSeq n m j hj)

/-- **`Δ_𝖺(1)` of the old sequence of the level `j` is `a₀⁻²` times `levelDeltaAOne`** (Core
`def:operators`(iv); `compressL2_DeltaA_oldSeq_one`), the `1`-forms read through the currying. -/
theorem compressL2_DeltaA_levelSeq_one (n m j : ℕ) (hj : j ≤ n) :
    compressL2 hG (((curryF (SequenceAverages.N0 (P.levelSeq n m j hj))).symm.conj
      (DeltaA (P.levelSeq n m j hj) hG (Average.InBall P.r) Average.logU 1 1 Set.univ
        (aC_ne _))).restrictScalars ℝ) =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaAOne n m j :=
  P.compressL2_DeltaA_oldSeq_one _ (P.isFull_levelSeq n m j hj)

/-- **The block operator `(Q G_1 Q^*)⁻¹ - 𝖺` of the level `j` at `U = 1` is `a₀⁻²` times
`levelBlockOperatorOne`** (Core `eq:unit-form`), read on the bonds of the layer `T^{(j)}`
(`lbondL2`): `compressL2_blockOperator_levelUnitData_one`, with the operators of the old sequence
written in the operators of the chain in the units of the levels
(`compressL2_DeltaA_levelSeq_one`, `levelStep_levelSeq_one`, `inv_chainScales_spacing_sq`). -/
theorem compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne (n m j : ℕ)
    (hj : j ≤ n) :
    compressL2 hG ((blockOperator hG (P.levelSeq n m j hj)
        (P.levelUnitData n m j hj 1).pair).restrictScalars ℝ) =
      ((P.isFull_levelSeq n m j hj).lbondL2 hG).symm.toLinearEquiv.conj
        (((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelBlockOperatorOne n m j) := by
  rw [compressL2_blockOperator_levelUnitData_one, levelStep_levelSeq_one, sp_levelSeq,
    P.inv_chainScales_spacing_sq n m j, P.compressL2_DeltaA_levelSeq_one n m j hj,
    levelBlockOperatorOne, smul_sub, smul_smul]
  exact congrArg (fun T ↦ LinearEquiv.conj _ (T - _)) (LinearMap.blockFormInverse_smul
    (inv_ne_zero (pow_ne_zero 2 ((P.chainScales n m).spacing_pos 0).ne')) _ _)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
