import CoreLean.WilsonLoop.Core.BlockFormInverseCompression
import CoreLean.WilsonLoop.Core.FibreSymbolSubtype
import CoreLean.WilsonLoop.Core.LevelBlockFormSymbol
import CoreLean.WilsonLoop.Core.LevelCoordinateCharts
import CoreLean.WilsonLoop.Core.LevelFormOperators
import CoreLean.WilsonLoop.Core.LevelGaugeFormSymbol
import CoreLean.WilsonLoop.Core.LieCCompression
import CoreLean.WilsonLoop.Core.UnitAverageNearOne
import CoreLean.WilsonLoop.Core.UnitAverageTransfer
import CoreLean.WilsonLoop.Core.UnitBondGammaTranslation

/-!
# The symbol of the form `Γ(1)` of a step

Supplement `S-sec:symbols`, "Symbols": at `U = 1` the fibres of the local operators of a step are
their infinite-volume symbols.  The form `Γ(1) = C(1)^* Δ^{(j)}(1) C(1)` of the level `j` acts on
the `𝔤`-valued functions on the star bonds `𝖻^*(𝕋)` (`UnitFormData.starGamma`), and it is the
compression to the star bonds of the same operator on all the bonds of the fine lattice
`L · T^{(j+1)}` of the step (`UnitFormData.bondGamma`, `UnitFormData.piLp_extend_starGamma`,
`LinearMap.piCompress`).  The bonds are charted by the cells of the top lattice `T^{(n+1)}`
(`levelBondChart`), and the star bonds are the bonds which are not central, read on
the cells (`levelStarChart`).  So the symbol of `Γ(1)` on the star bonds is the compression of the
symbol on all the bonds (`HasFibreSymbol.piCompress`), continuous and periodic with it:
`exists_hasFibreSymbol_extend_starGamma_levelUnitData_one`.

## Main statements

* `ZeroCouplingSetting.isInvariant_levelUnitData_one`: at `U = 1` the data of a level are invariant
  under all the translations of the block lattice.
* `ZeroCouplingSetting.isIntertwiningMap_bondGamma_levelUnitData_one`,
  `ZeroCouplingSetting.isIntertwiningMap_extend_bondGamma_levelUnitData_one`: `Γ(1)` on all the
  bonds, and its complex extension, commute with the translations of `T^{(n+1)}`.
* `ZeroCouplingSetting.bondGamma_levelUnitData_one`: `Γ(1)` on all the bonds is `C_ℝᵀ M_Δ(1) C_ℝ`;
  `ZeroCouplingSetting.levelFormOperatorAt_one`: `M_Δ(1) = ½(M + Mᵀ)` with
  `M = M_block(1) + M_gauge(1)`, the term of the current vanishing.
* `ZeroCouplingSetting.exists_hasFibreSymbol_extend_starGamma_levelUnitData_one`: the fibres of
  `Γ(1)` on the star bonds have a continuous periodic symbol along the chain.

## The gap (sorried)

* `ZeroCouplingSetting.exists_hasFibreSymbol_extend_bondGamma_levelUnitData_one`: the fibres of
  `Γ(1)` on all the bonds have a continuous periodic symbol along the chain.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:coercive-step`.
* Core (`BALABAN_CORE.tex`) `def:unit-form`, `def:unit-walks`(iii).
-/

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped LevelAction LinearMap.ModuleTopology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### `Γ(1)` on all the bonds commutes with the translations -/

/-- **At `U = 1` the data of a level are invariant under all the translations of the block
lattice** (Supplement `S-sec:symbols`, "Cosets"; Core `lem:permuted-grid-maps`,
`def:grid-maps`(iii); `isInvariant_torusUnitData_liftTranslation`): the configuration `1` is fixed
by the lifts of the translations. -/
theorem isInvariant_levelUnitData_one (n m j : ℕ) (hj : j ≤ n)
    (b : Site ((P.chainScales n m).cellNum (j + 1))) :
    (P.levelUnitData n m j hj 1).IsInvariant G.lieInput_of_compactSpace
      (LatticeSymm.translation b) :=
  isInvariant_torusUnitData_liftTranslation G.lieInput_of_compactSpace P.isLogRadius
    (fun _ _ ↦ G.carrier.one_mem) (funext fun _ ↦ funext fun _ ↦ Config.val_one _)

/-- **`Γ(1)` on all the bonds commutes with the translations of the top lattice** (Supplement
`S-sec:symbols`, "Cosets"): the translations `a +ᵥ (μ, x) = (μ, L ψ a + x)` of `T^{(n+1)}` on the
bonds of the fine lattice of a step (`levelFineSiteHom`) are translations by `L` times
translations of the block lattice, under which the data at `U = 1` are invariant
(`isInvariant_levelUnitData_one`, `UnitFormData.bondGamma_commute_bondTranslationRep`). -/
theorem isIntertwiningMap_bondGamma_levelUnitData_one (n m j : ℕ) (hj : j ≤ n) :
    (bondTranslationRep (P.levelFineSiteHom n m j) G.lieInput_of_compactSpace).IsIntertwiningMap
      (bondTranslationRep (P.levelFineSiteHom n m j) G.lieInput_of_compactSpace)
      ((P.levelUnitData n m j hj 1).bondGamma G.lieInput_of_compactSpace) :=
  Representation.isIntertwiningMap_iff_commute.2 fun _ ↦
    UnitFormData.bondGamma_commute_bondTranslationRep (P.isTranslationInvariant_levelSets n m j hj)
      (P.chainScales n m).odd_L (P.isInvariant_levelUnitData_one n m j hj _) _ rfl

/-- **The complex extension of `Γ(1)` on all the bonds commutes with the translations of the top
lattice** (`isIntertwiningMap_bondGamma_levelUnitData_one`,
`RealForm.IsComplexification.isIntertwiningMap_extend`).  This is the commutation hypothesis
that `HasFibreSymbol.comp`, `HasFibreSymbol.ringInverse` and the uniqueness of symbols require of
their operators. -/
theorem isIntertwiningMap_extend_bondGamma_levelUnitData_one (n m j : ℕ) (hj : j ≤ n) :
    (Representation.translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)))
      ).IsIntertwiningMap
      (Representation.translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))))
      ((cellForm (Fin 4 × Site ((P.chainScales n m).L *
          (P.chainScales n m).cellNum (j + 1)))).extend
        ((P.levelUnitData n m j hj 1).bondGamma G.lieInput_of_compactSpace)) :=
  (RealForm.isComplexification_translationL2 _ _
    (LieSpace.realForm G.lieInput_of_compactSpace)).isIntertwiningMap_extend
    (P.isIntertwiningMap_bondGamma_levelUnitData_one n m j hj)

/-! ### `Γ(1) = C_ℝᵀ M_Δ(1) C_ℝ` -/

/-- **At `U = 1` the average of the data of a level is real and invertible** on its coarse bonds
(`isRealUnitAverage_one`): the average is `1` (`config_levelUnitData_one`). -/
theorem isRealUnitAverage_levelUnitData_one (n m j : ℕ) (hj : j ≤ n) :
    IsRealUnitAverage G P.r (P.chainScales n m).L (P.levelUnitData n m j hj 1).config
      (P.levelSets n m j hj).coarse := by
  rw [P.config_levelUnitData_one n m j hj]
  exact isRealUnitAverage_one G.lieInput_of_compactSpace P.isLogRadius (P.chainScales n m).odd_L
    ((P.chainScales n m).two_le_cellNum _) _

/-- **`Γ(1)` on all the bonds is `C_ℝᵀ M_Δ(1) C_ℝ`** (Core `def:unit-walks`(iii),
`Γ = C^* Δ^{(j)} C`): at `U = 1` the average of the data is real
(`isRealUnitAverage_levelUnitData_one`), so that `Γ(1)` is the operator `M_Δ(1)` of
`Re Δ^{(j)}(1)` (`levelFormOperatorAt`) between the projection `C_ℝ` and its transpose
(`UnitFormData.bondGamma_eq_adjoint_comp`). -/
theorem bondGamma_levelUnitData_one (n m j : ℕ) (hj : j ≤ n) :
    (P.levelUnitData n m j hj 1).bondGamma G.lieInput_of_compactSpace =
      ((P.levelUnitData n m j hj 1).bondProj G.lieInput_of_compactSpace).adjoint ∘ₗ
        P.levelFormOperatorAt n m j hj 1 ∘ₗ
          (P.levelUnitData n m j hj 1).bondProj G.lieInput_of_compactSpace := by
  rw [UnitFormData.bondGamma_eq_adjoint_comp _ (P.isRealUnitAverage_levelUnitData_one n m j hj),
    levelFormOperatorAt, levelReFormOperatorAt_def, levelUnitDataAt, Config.cast_one]

/-- **`M_Δ(1) = ½(M + Mᵀ)` with `M = M_block(1) + M_gauge(1)`** (Core `def:unit-form`(ii),
`eq:unit-form`; Supplement `S-prop:current-terms`(c)): the operator of the form of the step at
`U = 1` is the symmetrisation of the operator of the sum of its terms
(`levelReFormOperatorAt_unitForm`, `levelReFormOperatorAt_unitFormSum`), in which the term of the
current vanishes (`levelReFormOperatorAt_unitFormCurrent_one`).  The symbol of `Γ(1)` is therefore
read from the symbols of the first and the third terms, `⟨B, ((Q G_1 Q^*)^{-1} - 𝖺) B⟩` and
`𝐆^{(2)}(B)`, and of `C`. -/
theorem levelFormOperatorAt_one (n m j : ℕ) (hj : j ≤ n) :
    P.levelFormOperatorAt n m j hj 1 = (2 : ℝ)⁻¹ •
      ((P.levelReFormOperatorAt (unitFormBlock G.lieInput_of_compactSpace) n m j hj 1 +
          P.levelReFormOperatorAt unitFormGauge n m j hj 1) +
        (P.levelReFormOperatorAt (unitFormBlock G.lieInput_of_compactSpace) n m j hj 1 +
          P.levelReFormOperatorAt unitFormGauge n m j hj 1).adjoint) := by
  rw [levelReFormOperatorAt_unitForm, levelReFormOperatorAt_unitFormSum]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    P.levelReFormOperatorAt_unitFormCurrent_one n m j hj, smul_zero, sub_zero]

/-! ### The symbol of `Γ(1)` -/

/-- **The fibres of the form `Γ(1)` of a step on all the bonds have a continuous symbol along the
chain** (Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local
operators the fibre of each operator at `U = 1` is its infinite-volume symbol"): for every step
`n + 1` and level `j ≤ n`, the fibres on the cells of `T^{(n+1)}` (`levelBondChart`) of the
complex extension of `Γ(1) = C(1)^* Δ^{(j)}(1) C(1)` on all the bonds of the fine lattice
(`UnitFormData.bondGamma`), at the plane waves of all the labels, are on the tori of the chain of
large side a function `g(p')` of the momentum alone (`HasFibreSymbol`), continuous and periodic on
the whole torus, `p' ≡ 0` included.

`Γ(1)` on all the bonds commutes with the translations of `T^{(n+1)}`
(`isIntertwiningMap_extend_bondGamma_levelUnitData_one`).  The planned proof: on all the bonds
there is no boundary, and `Γ(1)` is formed from local operators commuting with the translations of
`T^{(n+1)}` (the averages `Q`, `Q'`, the derivatives `D`, the
Hessian, the embedding of the unit lattice into the layers, `𝐆^{(2)}`, the projection
`C = 1 - H(L Q)`), whose fibres are eventually the symbols of kernels of finite range
(`HasLimitKernel.hasFibreSymbol`), and from inverses of operators of the old sequence at `U = 1`
(`G'`, `(Q' G'² Q'^*)⁻¹`, `G₁ = G`, `(Q G Q^*)⁻¹`), which are invertible on every torus and whose
symbols are invertible at every momentum, constant fields included (the symbol of `Δ_𝖺(1)` is
positive definite, `exists_hasFibreSymbol_levelDeltaAOne`), so that the inverse symbols are
continuous on the whole torus (`ContinuousOn.moduleEnd_ringInverse`); the symbols of composites,
adjoints and inverses are the composites, adjoints and inverses of the symbols
(`HasFibreSymbol.comp`, `HasFibreSymbol.adjoint`, `HasFibreSymbol.ringInverse`).
The current vanishes at `U = 1` (`levelUnitData_one_pair`), so the term of the current of
`Δ^{(j)}(1)` does too.  The operator of the first term `(Q G_1 Q^*)⁻¹ - 𝖺` of `eq:unit-form` is
`L^{2j}` times the block operator `levelBlockOperatorOne` of the chain in the units of the levels
(`levelReFormOperatorAt_unitFormBlock_one`), with a continuous periodic symbol
(`exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormBlock_one`).  The operator of the
gauge-fixing term `𝐆^{(2)}(1)` is `Aᵀ A` (`levelReFormOperatorAt_unitFormGauge_one`), with the
continuous periodic symbol `σ(p)^* σ(p)`
(`exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormGauge_one`).

**Sorried.** -/
theorem exists_hasFibreSymbol_extend_bondGamma_levelUnitData_one (n j : ℕ) (hj : j ≤ n) :
    ∃ g : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      Continuous g ∧ MomentumPeriodic g ∧
      HasFibreSymbol atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ (cellForm (Fin 4 × Site ((P.chainScales n m).L *
            (P.chainScales n m).cellNum (j + 1)))).extend
          ((P.levelUnitData n m j hj 1).bondGamma G.lieInput_of_compactSpace)) g := by
  -- the operators of the old sequence on the torus: the compressed inverses are the inverses of
  -- the compressions to the `𝔤`- and `𝔤^c`-valued fields
  have _ := @GaugeGroup.LieSpace.compressL2_cinv_piFun.{0}
  have _ := @GaugeGroup.LieSpace.compressLieC_Rop_piFun.{0, 0}
  have _ := @GaugeGroup.LieSpace.compressLieC_Hop_piFun.{0, 0}
  have _ := @SequenceOperators.cinv_piF1_univ
  -- the operators of the old sequence at `U = 1` preserve the `𝔤`-valued fields, so that at the
  -- current `0` the real compression of `(Q G_1 Q^*)⁻¹` is `(Q_ℝ (Δ_𝖺)_ℝ⁻¹ Q^*_ℝ)⁻¹`
  have _ := @PairConcrete.Data.compressL2_blockFormInverse_one
  have _ := @PairConcrete.Data.compressLieC_blockFormInverse
  -- the operator of the first term of `eq:unit-form` at `U = 1` is `M_block(1) = L^{2j} U⁻¹ B̃ U`,
  -- `B̃ = (Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` the block operator of the level in the units of the
  -- levels, symmetric, whose fibres have a continuous periodic symbol
  have _ := P.levelReFormOperatorAt_unitFormBlock_one
  have _ := P.exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormBlock_one n j hj
  -- the operator of the gauge-fixing term at `U = 1` is `M_gauge(1) = Aᵀ A`, whose fibres have the
  -- continuous periodic symbol `σ(p)^* σ(p)`
  have _ := P.levelReFormOperatorAt_unitFormGauge_one
  have _ := P.exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormGauge_one n j hj
  -- `Γ(1)` on all the bonds commutes with the translations of `T^{(n+1)}`, as the operators of
  -- `HasFibreSymbol.comp`, `HasFibreSymbol.ringInverse` and of the uniqueness of symbols must
  have _ := fun m ↦ P.isIntertwiningMap_extend_bondGamma_levelUnitData_one n m j hj
  -- `Γ(1) = C_ℝᵀ M_Δ(1) C_ℝ` with `M_Δ(1) = ½(M + Mᵀ)`, `M = M_block(1) + M_gauge(1)`: the current
  -- vanishes at `U = 1`, and the symbol is that of the two terms between the symbol of `C` and its
  -- adjoint
  have _ := fun m ↦ P.bondGamma_levelUnitData_one n m j hj
  have _ := fun m ↦ P.levelFormOperatorAt_one n m j hj
  -- the projection `C(1) = 1 - L³ ι_{b₀} L Q̃(1)` (`unitQc_one`, `coarse_levelSets`): `Q̃(1)` at a
  -- bond is one function of the form on the box of the bond, the same on every torus, so `C(1)` is
  -- a decimated linear stencil in the charts of the level, whose fibres have a continuous periodic
  -- symbol
  have _ := @unitQ_apply_eq_of_forall_inR
  have _ := @exists_hasFibreSymbol_funLeft_comp_stencilOp.{0, 0, 0, 0, 0, 0, 0, 0, 0}
  sorry

/-- **The fibres of the form `Γ(1)` of a step on the star bonds have a continuous symbol along the
chain** (Supplement `S-sec:symbols`, "Symbols"): for every step `n + 1` and level `j ≤ n`, the
fibres on the cells of `T^{(n+1)}` (`levelStarChart`) of the complex extension of `Γ(1)` on the
star bonds (`UnitFormData.starGamma`) are on the tori of the chain of large side a function `g₀(p')`
of the momentum alone, continuous and periodic on the whole torus, `p' ≡ 0` included: the
compression to the bonds which are not central of the symbol of `Γ(1)` on all the bonds
(`exists_hasFibreSymbol_extend_bondGamma_levelUnitData_one`, `UnitFormData.piLp_extend_starGamma`,
`HasFibreSymbol.piCompress`). -/
theorem exists_hasFibreSymbol_extend_starGamma_levelUnitData_one (n j : ℕ) (hj : j ≤ n) :
    ∃ g₀ : EuclideanSpace ℝ (Fin 4) →
        Module.End ℂ ({d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) //
          ¬IsCentralCellBond L (L ^ (n + 1 - j)) d} → 𝔤ᶜ),
      Continuous g₀ ∧ MomentumPeriodic g₀ ∧
      HasFibreSymbol atTop (fun m ↦ P.levelStarChart n m j hj) (fun m ↦ P.levelStarChart n m j hj)
        (fun m ↦ (cellForm (P.levelSets n m j hj).starBonds).extend
          ((P.levelUnitData n m j hj 1).starGamma G.lieInput_of_compactSpace)) g₀ := by
  obtain ⟨g, hg, hgp, hs⟩ := P.exists_hasFibreSymbol_extend_bondGamma_levelUnitData_one n j hj
  let C := LinearMap.piCompress ℂ 𝔤ᶜ 𝔤ᶜ
    (Subtype.val : {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) //
      ¬IsCentralCellBond L (L ^ (n + 1 - j)) d} → _)
    (Subtype.val : {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) //
      ¬IsCentralCellBond L (L ^ (n + 1 - j)) d} → _)
  refine ⟨C ∘ g, C.continuous_of_finiteDimensional.comp hg, hgp.comp C, ?_⟩
  have key : ∀ m, (cellForm (P.levelSets n m j hj).starBonds).extend
      ((P.levelUnitData n m j hj 1).starGamma G.lieInput_of_compactSpace) =
        LinearMap.piCompress ℂ 𝔤ᶜ 𝔤ᶜ Subtype.val Subtype.val
          ((cellForm (Fin 4 × Site ((P.chainScales n m).L *
            (P.chainScales n m).cellNum (j + 1)))).extend
              ((P.levelUnitData n m j hj 1).bondGamma G.lieInput_of_compactSpace)) := fun m ↦
    (P.levelUnitData n m j hj 1).piLp_extend_starGamma _
  simp only [key]
  exact hs.piCompress

end ZeroCouplingSetting

end CoreLean.WilsonLoop
