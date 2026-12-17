import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
import CoreLean.WilsonLoop.Core.TowerFibres

/-!
# The fibres of the transposes of the operators of the levels

Supplement `S-sec:symbols`, "Symbols": the fibres at `U = 1` of the operators of the levels are
their infinite-volume symbols, and the symbol of a transpose is the conjugate transpose of the
symbol.  Along the chain, the complex extension of the coarse gauge action `D̄_j(1)` has the fibre
symbol `s(p)` of a kernel of finite range (`exists_hasFibreSymbol_chainLevelGaugeAction_one`);
so its transpose `D̄_j(1)ᵀ` has the symbol `s(p)^*`, the adjoint for the extended inner products
of the cells (`RealForm.adjoint`, `HasFibreSymbol.adjoint`), and the Laplacian `D̄_j(1)ᵀ D̄_j(1)`
of the `0`-forms of the level, the operator of the cosets `Γ₀(1) = D̄_jᵀ D̄_j + P₀` off the coset
`ℤp` (`cosetLevelLaplacian`), has the symbol `s(p)^* s(p)`.  Likewise the transpose `Q̃_j(1)ᵀ` of
the step has the adjoint of the symbol of `Q̃_j(1)`.

## Main statements

* `ZeroCouplingSetting.isIntertwiningMap_translation_complexAdjointChainLevelGaugeAction_one`,
  `ZeroCouplingSetting.isIntertwiningMap_translation_complexAdjointChainLevelStep_one`: the
  extensions of the transposes commute with the translations of `T^{(n+1)}`.
* `ZeroCouplingSetting.exists_hasFibreSymbol_adjoint_chainLevelGaugeAction_one`,
  `ZeroCouplingSetting.exists_hasFibreSymbol_adjoint_chainLevelStep_one`: their symbols are the
  adjoints of the symbols.
* `ZeroCouplingSetting.exists_hasFibreSymbol_adjoint_comp_chainLevelGaugeAction_one`: the symbol
  of `D̄_j(1)ᵀ D̄_j(1)` is `s(p)^* s(p)`.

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

/-- **The fibres of `D̄_j(1)ᵀ` do not depend on the torus** (Supplement `S-sec:symbols`,
"Symbols"): along the chain, the fibre of the complex extension of the transpose of the coarse
gauge action at the plane wave of a label `q` is eventually `s(p)^*`, the adjoint of the symbol
`s = Σ_{k ∈ S} e^{ip·k} κ(k)` of `D̄_j(1)` (`exists_hasFibreSymbol_chainLevelGaugeAction_one`) for
the extended inner products of the cells (`HasFibreSymbol.adjoint`). -/
theorem exists_hasFibreSymbol_adjoint_chainLevelGaugeAction_one (n j : ℕ) (hj : j ≤ n + 1) :
    ∃ (S : Finset (Fin 4 → ℤ)) (κ : (Fin 4 → ℤ) → _), (∀ k ∉ S, κ k = 0) ∧
      HasFibreSymbol atTop (fun m ↦ P.towerChart n m j hj) (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ P.complexChainLevelGaugeAction n m 1 j) (kernelSymbol S κ) ∧
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ P.towerChart n m j hj)
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m j))).extendHom
          (cellForm (Site (P.levelSize n m j))) (P.chainLevelGaugeAction n m 1 j).adjoint)
        fun p ↦ (cellForm (Fin 4 → Fin (L ^ (n + 1 - j)))).adjoint
          (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (kernelSymbol S κ p) := by
  obtain ⟨S, κ, hS, h⟩ := P.exists_hasFibreSymbol_chainLevelGaugeAction_one n j hj
  exact ⟨S, κ, hS, h, h.adjoint _ _
    (.of_forall fun _ ↦ P.isIntertwiningMap_translation_complexChainLevelGaugeAction_one hj)
    (.of_forall fun _ ↦ P.isIntertwiningMap_translation_complexAdjointChainLevelGaugeAction_one hj)⟩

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

/-- **The fibres of the Laplacian `D̄_j(1)ᵀ D̄_j(1)` of the level do not depend on the torus**
(Supplement `S-sec:symbols`, "Symbols"; the operator `Γ₀(1) = D̄_jᵀ D̄_j + P₀` of the cosets off the
coset `ℤp`, `cosetLevelLaplacian`): its complex extension has the symbol `s(p)^* s(p)`, `s` the
symbol of `D̄_j(1)` (`exists_hasFibreSymbol_adjoint_chainLevelGaugeAction_one`,
`HasFibreSymbol.comp`). -/
theorem exists_hasFibreSymbol_adjoint_comp_chainLevelGaugeAction_one (n j : ℕ)
    (hj : j ≤ n + 1) :
    ∃ (S : Finset (Fin 4 → ℤ)) (κ : (Fin 4 → ℤ) → _), (∀ k ∉ S, κ k = 0) ∧
      HasFibreSymbol atTop (fun m ↦ P.towerChart n m j hj) (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ P.complexChainLevelGaugeAction n m 1 j) (kernelSymbol S κ) ∧
      HasFibreSymbol atTop (fun m ↦ P.towerChart n m j hj) (fun m ↦ P.towerChart n m j hj)
        (fun m ↦ (cellForm (Site (P.levelSize n m j))).extend
          ((P.chainLevelGaugeAction n m 1 j).adjoint ∘ₗ P.chainLevelGaugeAction n m 1 j))
        fun p ↦ (cellForm (Fin 4 → Fin (L ^ (n + 1 - j)))).adjoint
            (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (kernelSymbol S κ p) ∘ₗ
          kernelSymbol S κ p := by
  obtain ⟨S, κ, hS, h, h'⟩ := P.exists_hasFibreSymbol_adjoint_chainLevelGaugeAction_one n j hj
  refine ⟨S, κ, hS, h, ?_⟩
  simpa only [← RealForm.extendHom_comp, RealForm.extendHom_self,
    complexChainLevelGaugeAction] using h.comp h'
    (.of_forall fun _ ↦ P.isIntertwiningMap_translation_complexChainLevelGaugeAction_one hj)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
