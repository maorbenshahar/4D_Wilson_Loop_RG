import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
import CoreLean.WilsonLoop.Core.TowerFibres

/-!
# The fibres of the transposes of the operators of the levels

Supplement `S-sec:symbols`, "Symbols": the fibres at `U = 1` of the operators of the levels are
their infinite-volume symbols, and the symbol of a transpose is the conjugate transpose of the
symbol.  The transposes `D̄_j(1)ᵀ`, `Q̃_j(1)ᵀ` of the coarse gauge action and of the step commute
with the translations of `T^{(n+1)}`, as their complex extensions do; so along the chain the
transpose `Q̃_j(1)ᵀ` has the adjoint of the symbol of `Q̃_j(1)` for the extended inner products of
the cells (`RealForm.adjoint`, `HasFibreSymbol.adjoint`).  For `D̄_j(1)`, whose symbol is explicit,
see `Core/TowerGradientSymbol.lean`.

## Main statements

* `ZeroCouplingSetting.isIntertwiningMap_translation_complexAdjointChainLevelGaugeAction_one`,
  `ZeroCouplingSetting.isIntertwiningMap_translation_complexAdjointChainLevelStep_one`: the
  extensions of the transposes commute with the translations of `T^{(n+1)}`.
* `ZeroCouplingSetting.exists_hasFibreSymbol_adjoint_chainLevelStep_one`: the symbol of `Q̃_j(1)ᵀ`
  is the adjoint of the symbol of `Q̃_j(1)`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets", "Symbols").
-/

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-! ### The transposes commute with the translations -/

section Translations

variable {n m : ℕ}

/-- **The complex extension of `D̄_j(1)ᵀ` commutes with the translations of `T^{(n+1)}`**: the
transpose of an operator commuting with unitary translations commutes with them
(`IsIntertwiningMap.adjoint`), and so does its complex extension. -/
theorem isIntertwiningMap_translation_complexAdjointChainLevelGaugeAction_one {j : ℕ}
    (hj : j ≤ n + 1) :
    (translation ℂ (G.lieCSubmodule G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m j))).IsIntertwiningMap
      (translation ℂ (G.lieCSubmodule G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1))) (Site (P.levelSize n m j)))
      ((cellForm (Fin 4 × Site (P.levelSize n m j))).extendHom (cellForm (Site (P.levelSize n m j)))
        (P.chainLevelGaugeAction n m 1 j).adjoint) :=
  (isComplexification_bondTranslationRep _ _).isIntertwiningMap_extendHom
    (isComplexification_siteTranslationRep _ _)
    ((P.isIntertwiningMap_chainLevelGaugeAction_one (AddMonoidHom.id _) hj).adjoint
      isUnitary_siteTranslationRep isUnitary_bondTranslationRep)

/-- **The complex extension of `Q̃_j(1)ᵀ` commutes with the translations of `T^{(n+1)}`.** -/
theorem isIntertwiningMap_translation_complexAdjointChainLevelStep_one {j : ℕ} (hj : j ≤ n) :
    (translation ℂ (G.lieCSubmodule G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m (j + 1)))).IsIntertwiningMap
      (translation ℂ (G.lieCSubmodule G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1))) (Fin 4 × Site (P.levelSize n m j)))
      ((cellForm (Fin 4 × Site (P.levelSize n m (j + 1)))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m j))) (P.chainLevelStep n m 1 j).adjoint) :=
  (isComplexification_bondTranslationRep _ _).isIntertwiningMap_extendHom
    (isComplexification_bondTranslationRep _ _)
    ((P.isIntertwiningMap_chainLevelStep_one (AddMonoidHom.id _) hj).adjoint
      isUnitary_bondTranslationRep isUnitary_bondTranslationRep)

end Translations

/-! ### Their symbols -/

/-- **The fibres of `Q̃_j(1)ᵀ` do not depend on the torus** (Supplement `S-sec:symbols`,
"Symbols"): the adjoint of the symbol of `Q̃_j(1)` (`exists_hasFibreSymbol_chainLevelStep_one`,
`HasFibreSymbol.adjoint`). -/
theorem exists_hasFibreSymbol_adjoint_chainLevelStep_one (n j : ℕ) (hj : j ≤ n) :
    ∃ (S : Finset (Fin 4 → ℤ)) (κ : (Fin 4 → ℤ) → _), (∀ k ∉ S, κ k = 0) ∧
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m j (by omega))
        (fun m ↦ P.towerBondChart n m (j + 1) (by omega))
        (fun m ↦ P.complexChainLevelStep n m 1 j) (kernelSymbol S κ) ∧
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m (j + 1) (by omega))
        (fun m ↦ P.towerBondChart n m j (by omega))
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m (j + 1)))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m j))) (P.chainLevelStep n m 1 j).adjoint)
        fun p ↦ (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))).adjoint
          (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (j + 1)))))) (kernelSymbol S κ p) := by
  obtain ⟨S, κ, hS, h⟩ := P.exists_hasFibreSymbol_chainLevelStep_one n j hj
  exact ⟨S, κ, hS, h, h.adjoint _ _
    (.of_forall fun _ ↦ P.isIntertwiningMap_translation_complexChainLevelStep_one hj)
    (.of_forall fun _ ↦ P.isIntertwiningMap_translation_complexAdjointChainLevelStep_one hj)⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
