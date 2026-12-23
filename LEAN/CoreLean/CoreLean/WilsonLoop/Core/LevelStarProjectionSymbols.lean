import CoreLean.WilsonLoop.Core.ExpFieldChart
import CoreLean.WilsonLoop.Core.FibreSymbolSubtype
import CoreLean.WilsonLoop.Core.LevelCurrents
import CoreLean.WilsonLoop.Core.LevelStarProjectionStencil
import CoreLean.WilsonLoop.Core.StencilBlochVertices
import CoreLean.WilsonLoop.Core.UnitMapsAnalytic

/-!
# The symbols of the bare star projection

## Main statements

* `exists_hasFibreSymbol_extend_lieFormProj_levelUnitData_one` gives the fibre symbol
  at the trivial configuration by extending the star fields by zero.
* `exists_hasBlochVertexSymbolsAlong_lieFormProj` gives the symbols of both orders of
  vertices using the stencil of `isDecimatedBondLocalStencil_lieFormProj`.

## Implementation notes

The reference torus is chosen once for each level. The matrix entries of the projection
there are analytic at zero, so the decimated stencil gives symbols along the whole chain.

## References

Core `def:unit-average`(iii), `lem:unit-average-bond`, `thm:unit-lattice`(iii) and
Supplement `S-sec:symbols`, `S-eq:vertex-symbols`.
-/

open Filter
open scoped Matrix.Norms.L2Operator LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (n j : ℕ) (hj : j ≤ n)

local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-- **The fibre symbol of the star projection** at the trivial configuration (Supplement
`S-sec:symbols`, Core `def:unit-average`(iii)) is the full bond symbol after extension by
zero on the cell. -/
theorem exists_hasFibreSymbol_extend_lieFormProj_levelUnitData_one :
    ∃ g : EuclideanSpace ℝ (Fin 4) →
        ({d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) // ¬IsCentralCellBond L _ d} → 𝔤ᶜ) →ₗ[ℂ]
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      Continuous g ∧ MomentumPeriodic g ∧
      HasFibreSymbol atTop (fun m ↦ P.levelStarChart n m j hj) (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ (cellForm (P.levelSets n m j hj).starBonds).extendHom
          (cellForm (Fin 4 × Site (P.levelFineSize n m j)))
          (lieFormProj G.lieInput_of_compactSpace (P.levelUnitData n m j hj 1).proj
            (P.levelSets n m j hj).starBonds)) g := by
  obtain ⟨g, hg, hper, h⟩ := P.exists_hasFibreSymbol_extend_bondProj_levelUnitData_one n j hj
  let E := Function.ExtendByZero.linearMap ℂ 𝔤ᶜ
    (Subtype.val : {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) // ¬IsCentralCellBond L _ d} → _)
  let C := LinearMap.lcomp ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) E
  refine ⟨C ∘ g, C.continuous_of_finiteDimensional.comp hg, hper.comp C, ?_⟩
  have key (m : ℕ) : (cellForm (P.levelSets n m j hj).starBonds).extendHom
      (cellForm (Fin 4 × Site (P.levelFineSize n m j)))
      (lieFormProj G.lieInput_of_compactSpace (P.levelUnitData n m j hj 1).proj
        (P.levelSets n m j hj).starBonds) =
      (cellForm (Fin 4 × Site (P.levelFineSize n m j))).extend
        ((P.levelUnitData n m j hj 1).bondProj G.lieInput_of_compactSpace) ∘ₗ
          Function.ExtendByZero.linearMap ℂ 𝔤ᶜ Subtype.val := by
    rw [UnitFormData.lieFormProj_proj, RealForm.extendHom_comp
      (e' := cellForm (Fin 4 × Site (P.levelFineSize n m j))), RealForm.extendHom_self]
    congr 1
    exact (RealForm.piLp_extendHom_withLpMap _ _ 2
      (Function.ExtendByZero.linearMap ℝ _ Subtype.val)).trans
        (RealForm.pi_extendHom_extendByZero _ _)
  simp only [key]
  exact h.comp_extendByZero_subtype

/-- Analyticity of the bare projection restricted to any input bonds of a level
(Core `lem:unit-average-bond`(i), `thm:unit-lattice`(iii)), for use on the reference torus. -/
private theorem analyticAt_bare_lieFormProj (m : ℕ)
    (T : Finset (Fin 4 × Site (P.levelFineSize n m j))) :
    AnalyticAt ℝ (bareMapFamily G.lieInput_of_compactSpace fun U ↦
      lieFormProj G.lieInput_of_compactSpace (P.levelUnitDataAt n m j hj U).proj T) 0 := by
  unfold bareMapFamily
  refine analyticAt_toContinuousLinearMap_iff.2 fun f ↦ ?_
  simp only [lieFormProj_apply, LieSpace.compressForm1L2, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, UnitFormData.proj_apply, levelUnitDataAt_eq, levelUnitData_r,
    levelUnitData_sets, levelUnitData_config_eq_unitConfig, Config.cast_cast]
  refine ((LieSpace.projForm1L2 G.lieInput_of_compactSpace
    (P.levelFineSize n m j)).toContinuousLinearMap.analyticAt _).comp ?_
  exact analyticAt_unitProj_unitConfig (P.chainScales n m).odd_L
    ((P.chainScales n m).two_le_cellNum _) P.isLogRadius.pos P.isLogRadius.lt_one.le
    (Nat.le_succ_of_le hj) ((analyticFamilyAt_expField G.lieInput_of_compactSpace 1 0).cast
      (P.levelSize_zero_eq_N0_levelSeq n m j hj))
    (by rw [expField_zero, GField.toConfig_one, Config.cast_one]) _ _

/-- **The first and mixed second vertices of the bare star projection have symbols**
(Supplement `S-sec:symbols`, `S-eq:vertex-symbols`). Choose a reference torus containing
both the box of the input star field and the larger box of the fine configuration. -/
theorem exists_hasBlochVertexSymbolsAlong_lieFormProj :
    ∃ g₁ g₁' g₁₀ g₂, HasBlochVertexSymbolsAlong atTop
      (fun m ↦ P.levelStarChart n m j hj) (fun m ↦ P.levelBondChart n m j hj)
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ cellForm (P.levelSets n m j hj).starBonds)
      (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
        LieSpace.realForm G.lieInput_of_compactSpace)
      (fun m _ ↦ bareMapFamily G.lieInput_of_compactSpace fun U ↦
        lieFormProj G.lieInput_of_compactSpace (P.levelUnitDataAt n m j hj U).proj
          (P.levelSets n m j hj).starBonds) g₁ g₁' g₁₀ g₂ := by
  have : NeZero L := ⟨P.odd_L.pos.ne'⟩
  let R := L ^ (n + 1 - j) + L + (3 * (L / 2) + 1)
  have hK := P.tendsto_chainScales_cellNum n (n + 1)
  have hN : Tendsto (fun m ↦ P.levelSize n m 0) atTop atTop := by
    simpa only [Scales.cellNum_eq_nn (Nat.zero_le _)] using P.tendsto_chainScales_cellNum n 0
  obtain ⟨m', hc, hf⟩ := ((hK.eventually_gt_atTop (2 * (R + L ^ (n + 1 - j)))).and
    (hN.eventually_gt_atTop (2 * GridMaps.radL ((L - 1) / 2) j R))).exists
  have hS := P.isDecimatedBondLocalStencil_lieFormProj hj le_rfl hc hf
  refine ⟨_, _, _, _, hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil
    (s := 1) (s' := 1) (L₀ := 1) (L := L ^ (n + 1))
    (ι₀ := fun _ ↦ id) (ι := fun m ↦ P.towerTranslationHom n m 0)
    hK (fun _ ↦ one_mul _) (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m 0 (Nat.zero_le _))
    (fun _ ↦ AddAction.FundamentalChart.isAffineIntOver_refl _)
    (fun _ ↦ AddAction.FundamentalChart.isAffineIntOver_refl _)
    (fun m ↦ (P.towerChart_isAffineIntChart n m 0 _).prodSnd_isAffineIntOver _)
    ?_ ?_ ?_ (.of_forall fun m _ ↦ hS m) _ _ _⟩
  · exact .of_forall fun _ z ↦ by simp
  · exact .of_forall fun _ z ↦ P.towerTranslationHom_intCast (Nat.zero_le _) z
  · exact contDiffAt_referenceStencilCoeff _ _
      (P.analyticAt_bare_lieFormProj n j hj m' _).contDiffAt

end CoreLean.WilsonLoop.ZeroCouplingSetting
