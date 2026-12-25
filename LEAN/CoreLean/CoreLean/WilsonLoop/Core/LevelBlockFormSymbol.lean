module

public import CoreLean.WilsonLoop.Core.FibreSymbolSubtype
public import CoreLean.WilsonLoop.Core.FullSeqReFormOperator
public import CoreLean.WilsonLoop.Core.LevelBlockOperatorSymbol
public import CoreLean.WilsonLoop.Core.LevelCoordinateCharts
public import CoreLean.WilsonLoop.Core.LevelDeltaAOnePositive
public import CoreLean.WilsonLoop.Core.LevelFormOperators
public import CoreLean.WilsonLoop.Core.LevelOperatorsChainOne

/-!
# The symbol of the first term of the form of a level at `U = 1`

The first term `⟨B, ((Q G_1 Q^*)⁻¹ - 𝖺) B'⟩` of the form of the unit lattice of the level `j`
(Core `eq:unit-form`, `UnitFormData.unitFormBlock`) has at `U = 1` the operator
`M_block(1) = L^{2j} U⁻¹ B̃ U` on the `𝔤`-valued `ℓ²` `1`-forms of the unit lattice
(`levelReFormOperatorAt_unitFormBlock_one`), with `B̃ = (Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` the block
operator of the level in the units of the levels (`levelBlockOperatorOne`) and `U` the reading of
the unit lattice as `T^{(j)}` (`levelUnitForm1L2`).  On the full old sequence of the level the
pairing of the layers is `a_j⁴` times the scalar product, the embedding of the unit lattice is
`a_j⁻¹ U` (`Lattices.SeqDom.IsFull.inner_reFormL2Operator_compl₁₂_layerEmbed`), and
`(Q G_1 Q^*)⁻¹ - 𝖺` is `a₀⁻² B̃`
(`compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne`); the factor is
`a_j² a₀⁻² = L^{2j}` (`chainScales_spacing_sq`), and `B̃` is symmetric
(`isSymmetric_levelBlockOperatorOne`).

The chart of the bonds of the unit lattice is the chart of the bonds of `T^{(j)}` read along the
equality of the sizes (`levelBondChart_eq_map_towerBondChart`), and `U` is that reading, so the
fibres of `M_block(1)` are `L^{2j}` times those of `B̃` (`hasFibreSymbol_map_iff`,
`RealForm.piLp_extend_conj_piLpCongrLeft`): its symbol is continuous and periodic with that of `B̃`
(`exists_hasFibreSymbol_levelBlockOperatorOne`).

## Main statements

* `ZeroCouplingSetting.levelReFormOperatorAt_unitFormBlock_one`: `M_block(1) = L^{2j} U⁻¹ B̃ U`;
  `ZeroCouplingSetting.isSymmetric_levelReFormOperatorAt_unitFormBlock_one`: it is symmetric.
* `ZeroCouplingSetting.exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormBlock_one`: the
  fibres of `M_block(1)` on the cells of `T^{(n+1)}` have a continuous periodic symbol along the
  chain.

## References

* Core `def:unit-form`, `eq:unit-form`; Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols`
  ("Symbols").
-/

@[expose] public section

open Filter AddAction

open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

namespace ZeroCouplingSetting

open scoped LevelAction TowerAction LinearMap.ModuleTopology

variable (P : ZeroCouplingSetting G L)

/-- **`M_block(1) = L^{2j} U⁻¹ B̃ U`** (Core `eq:unit-form` at `U = 1`): the operator of the real
part of the first term `⟨B, ((Q G_1 Q^*)⁻¹ - 𝖺) B'⟩` of the form of the level `j` at the trivial
configuration is `L^{2j}` times the block operator `B̃ = (Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` of the level
in the units of the levels (`levelBlockOperatorOne`), read on the unit lattice
(`levelUnitForm1L2`).  The pairing of the layers of the full old sequence is `a_j⁴` times the scalar
product and the embedding is `a_j⁻¹ U`
(`Lattices.SeqDom.IsFull.inner_reFormL2Operator_compl₁₂_layerEmbed`), `(Q G_1 Q^*)⁻¹ - 𝖺` is
`a₀⁻² B̃` (`compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne`), `B̃` is symmetric
(`isSymmetric_levelBlockOperatorOne`) and `a_j² = L^{2j} a₀²` (`chainScales_spacing_sq`). -/
theorem levelReFormOperatorAt_unitFormBlock_one (n m j : ℕ) (hj : j ≤ n) :
    P.levelReFormOperatorAt (unitFormBlock G.lieInput_of_compactSpace) n m j hj 1 =
      ((L : ℝ) ^ (2 * j)) •
        (P.levelUnitForm1L2 n m j hj).symm.toLinearEquiv.conj (P.levelBlockOperatorOne n m j) := by
  refine LinearMap.ext fun f ↦ ext_inner_right ℝ fun f' ↦ ?_
  rw [levelReFormOperatorAt_def, levelUnitDataAt, Config.cast_one]
  refine ((P.isFull_levelSeq n m j hj).inner_reFormL2Operator_compl₁₂_layerEmbed
    G.lieInput_of_compactSpace (P.levelSize_eq_L_mul_cellNum n m j hj)
    (PairConcrete.blockOperator G.lieInput_of_compactSpace (P.levelSeq n m j hj)
      (P.levelUnitData n m j hj 1).pair) f f').trans ?_
  rw [P.compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne n m j hj,
    P.sp_levelSeq n m j hj, P.chainScales_spacing_sq n m j]
  have hR : ⟪(((L : ℝ) ^ (2 * j)) • (P.levelUnitForm1L2 n m j hj).symm.toLinearEquiv.conj
      (P.levelBlockOperatorOne n m j)) f, f'⟫ = (L : ℝ) ^ (2 * j) *
        ⟪P.levelUnitForm1L2 n m j hj f,
          P.levelBlockOperatorOne n m j (P.levelUnitForm1L2 n m j hj f')⟫ := by
    rw [LinearMap.smul_apply, real_inner_smul_left, LinearEquiv.conj_apply_apply]
    simp only [LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.toLinearEquiv_symm,
      LinearEquiv.symm_symm]
    exact congrArg _ (((P.levelUnitForm1L2 n m j hj).symm.inner_map_eq_flip _ _).trans
      (P.isSymmetric_levelBlockOperatorOne (by omega) _ _))
  -- the change of units of the bonds of the layer, in which `(Q G_1 Q^*)⁻¹ - 𝖺` is `a₀⁻² B̃`
  have key {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
      [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (K : Module.End ℝ F) (c a : ℝ) (ha : a ≠ 0)
      (x y : F) : c * a * ⟪e.symm x, e.symm.toLinearEquiv.conj (a⁻¹ • K) (e.symm y)⟫ =
        c * ⟪x, K y⟫ := by
    simp only [LinearEquiv.conj_apply_apply, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm, LinearMap.smul_apply,
      map_smul, LinearIsometryEquiv.apply_symm_apply, real_inner_smul_right]
    field_simp
    exact congrArg _ (e.symm.inner_map_map _ _)
  exact (key _ _ _ _ (pow_ne_zero 2 ((P.chainScales n m).spacing_pos 0).ne') _ _).trans hR.symm

/-- **`M_block(1)` is symmetric**: it is `L^{2j} U⁻¹ B̃ U` with `B̃` symmetric
(`levelReFormOperatorAt_unitFormBlock_one`, `isSymmetric_levelBlockOperatorOne`). -/
theorem isSymmetric_levelReFormOperatorAt_unitFormBlock_one (n m j : ℕ) (hj : j ≤ n) :
    LinearMap.IsSymmetric
      (P.levelReFormOperatorAt (unitFormBlock G.lieInput_of_compactSpace) n m j hj 1) := by
  -- `LinearMap.isSymmetric_linearIsometryEquiv_conj_iff` times out (at `whnf`) when applied
  -- directly to the concrete spaces of the level; on abstract spaces `LinearEquiv.conj` unfolds
  -- to its composite at once
  have key {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
      [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) {K : Module.End ℝ F} (hK : K.IsSymmetric) :
      (e.symm.toLinearEquiv.conj K).IsSymmetric :=
    (LinearMap.isSymmetric_linearIsometryEquiv_conj_iff K e.symm).2 hK
  rw [P.levelReFormOperatorAt_unitFormBlock_one n m j hj]
  exact .smul (conj_trivial _)
    (key (P.levelUnitForm1L2 n m j hj) (P.isSymmetric_levelBlockOperatorOne (by omega)))

/-- **The fibres of `M_block(1)` have a continuous symbol along the chain** (Supplement
`S-sec:symbols`, "Symbols"; Core `eq:unit-form`): for every step `n + 1` and level `j ≤ n`, the
fibres on the cells of `T^{(n+1)}` (`levelBondChart`) of the complex extension of the operator of
the first term of the form of the level at `U = 1` are on the tori of the chain of large side a
function of the momentum alone, continuous and periodic: `L^{2j}` times the symbol of the block
operator `B̃` of the level (`levelReFormOperatorAt_unitFormBlock_one`,
`exists_hasFibreSymbol_levelBlockOperatorOne`), the chart of the bonds being that of `T^{(j)}` read
along the equality of the sizes (`levelBondChart_eq_map_towerBondChart`). -/
theorem exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormBlock_one (n j : ℕ)
    (hj : j ≤ n) :
    ∃ g : EuclideanSpace ℝ (Fin 4) →
        Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      Continuous g ∧ MomentumPeriodic g ∧
      HasFibreSymbol atTop (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelFineSize n m j))).extend
          (P.levelReFormOperatorAt (unitFormBlock G.lieInput_of_compactSpace) n m j hj 1)) g := by
  obtain ⟨g, hg, hgp, -, hs⟩ := P.exists_hasFibreSymbol_levelBlockOperatorOne n j hj
  refine ⟨fun p ↦ ((L : ℂ) ^ (2 * j)) • g p, hg.const_smul ((L : ℂ) ^ (2 * j)), hgp.comp _, ?_⟩
  rw [show (fun m ↦ P.levelBondChart n m j hj) = _ from
    funext fun m ↦ P.levelBondChart_eq_map_towerBondChart n m j hj, hasFibreSymbol_map_iff]
  have key (m : ℕ) :
      LinearMap.funLeft ℂ 𝔤ᶜ (Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)) ∘ₗ
      (cellForm (Fin 4 × Site (P.levelFineSize n m j))).extend
        (P.levelReFormOperatorAt (unitFormBlock G.lieInput_of_compactSpace) n m j hj 1) ∘ₗ
      LinearMap.funLeft ℂ 𝔤ᶜ (Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)).symm =
        ((L : ℂ) ^ (2 * j)) • (cellForm (Fin 4 × Site (P.levelSize n m j))).extend
          (P.levelBlockOperatorOne n m j) := by
    rw [levelReFormOperatorAt_unitFormBlock_one, RealForm.extend_smul]
    simp only [levelUnitForm1L2, castForm1L2, LinearIsometryEquiv.piLpCongrLeft_symm,
      RealForm.piLp_extend_conj_piLpCongrLeft, LinearMap.comp_smul, LinearMap.smul_comp,
      ← LinearMap.comp_assoc, ← LinearMap.funLeft_comp]
    simp only [LinearMap.comp_assoc, ← LinearMap.funLeft_comp, Site.bondCastEquiv_symm,
      ← Equiv.coe_trans, Site.bondCastEquiv_trans, Site.bondCastEquiv_rfl, Equiv.coe_refl]
    push_cast
    rfl
  simp only [key]
  exact hs.smul _

end ZeroCouplingSetting

end CoreLean.WilsonLoop
