import CoreLean.WilsonLoop.Core.LevelLinearSetting
import CoreLean.WilsonLoop.Core.OneLoopCosets
import CoreLean.WilsonLoop.Core.TowerFibresAdjoint

/-!
# The symbol of the averages of the levels at `U = 1`

Supplement `S-sec:symbols` ("Symbols"), `S-eq:linear-setting`: at `U = 1` the `j`-fold average
`Q_j(1) = Q̃_{j-1}(1) ⋯ Q̃_0(1)` of the chain (`seqComp` of `chainLevelStep`) commutes with the
translations of the top lattice, and so does its transpose; their fibres at the plane waves, read
on the cells of `T^{(n+1)}`, do not depend on the torus.  The symbol of `Q_j(1)` is the composite
`q(p) = σ_{j-1}(p) ⋯ σ_0(p)` of the symbols of the steps
(`exists_hasFibreSymbol_chainLevelStep_one`, `HasFibreSymbol.comp`), a continuous and periodic
function of the momentum (`exists_hasFibreSymbol_seqComp_chainLevelStep_one`); that of `Q_j(1)ᵀ`
is its adjoint (`HasFibreSymbol.adjoint`).

The symbol `q(p)` is onto at every momentum: the face spread is a right inverse of `Q(1)`
(`MultiscaleAverages.Qstep_one_faceSpread`, whence `surjective_seqComp_chainLevelStep_one` on every
torus) built from translates of one stencil, so its symbol is a right inverse of `q(p)` at the
momenta of the tori, hence at every momentum by continuity.  This is the remaining gap of the file
(`surjective_of_hasFibreSymbol_seqComp_chainLevelStep_one`).

## Main statements

* `ZeroCouplingSetting.isIntertwiningMap_translation_complexSeqComp_chainLevelStep_one`,
  `ZeroCouplingSetting.isIntertwiningMap_translation_complexAdjointSeqComp_chainLevelStep_one`: the
  complex extensions of `Q_j(1)` and `Q_j(1)ᵀ` commute with the translations of `T^{(n+1)}`.
* `ZeroCouplingSetting.exists_hasFibreSymbol_seqComp_chainLevelStep_one`: `Q_j(1)` has a
  continuous periodic symbol along the chain.
* `ZeroCouplingSetting.surjective_of_hasFibreSymbol_seqComp_chainLevelStep_one` (sorried): such a
  symbol is onto at every momentum.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:linear-setting`.
* Core `prop:momentum-space`(i).
-/

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### The averages commute with the translations -/

section Translations

variable {n m : ℕ}

/-- **`Q_j(1)` commutes with the translations of `T^{(n+1)}`**, `j ≤ n + 1`: the composite of
steps which do (`isIntertwiningMap_chainLevelStep_one`, `isIntertwiningMap_seqComp`). -/
theorem isIntertwiningMap_seqComp_chainLevelStep_one {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelBondRep n m (AddMonoidHom.id _) 0).IsIntertwiningMap
      (P.levelBondRep n m (AddMonoidHom.id _) j) (seqComp (P.chainLevelStep n m 1) j) :=
  isIntertwiningMap_seqComp (ρ := fun i ↦ P.levelBondRep n m (AddMonoidHom.id _) i)
    fun _ _ ↦ P.isIntertwiningMap_chainLevelStep_one _ (by omega)

/-- **The complex extension of `Q_j(1)` commutes with the translations of `T^{(n+1)}`**
(`isIntertwiningMap_seqComp_chainLevelStep_one`). -/
theorem isIntertwiningMap_translation_complexSeqComp_chainLevelStep_one {j : ℕ}
    (hj : j ≤ n + 1) :
    (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0))).IsIntertwiningMap
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m j)))
      ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m j))) (seqComp (P.chainLevelStep n m 1) j)) :=
  (isComplexification_bondTranslationRep _ _).isIntertwiningMap_extendHom
    (isComplexification_bondTranslationRep _ _) (P.isIntertwiningMap_seqComp_chainLevelStep_one hj)

/-- **The complex extension of `Q_j(1)ᵀ` commutes with the translations of `T^{(n+1)}`.** -/
theorem isIntertwiningMap_translation_complexAdjointSeqComp_chainLevelStep_one {j : ℕ}
    (hj : j ≤ n + 1) :
    (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m j))).IsIntertwiningMap
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0)))
      ((cellForm (Fin 4 × Site (P.levelSize n m j))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (seqComp (P.chainLevelStep n m 1) j).adjoint) :=
  (isComplexification_bondTranslationRep _ _).isIntertwiningMap_extendHom
    (isComplexification_bondTranslationRep _ _)
    ((P.isIntertwiningMap_seqComp_chainLevelStep_one hj).adjoint isUnitary_bondTranslationRep
      isUnitary_bondTranslationRep)

end Translations

/-! ### The symbol of the averages -/

/-- **The `j`-fold average `Q_j(1)` has a symbol along the chain** (Supplement `S-sec:symbols`,
"Symbols": at `U = 1` the fibre of each operator is its infinite-volume symbol), for every
`j ≤ n + 1`: the fibres of its complex extension at the plane waves, from the cells of the bonds
of the fine lattice to those of the level `j`, are eventually `q(p)` at the momenta, with `q`
continuous and periodic modulo `2πℤ^4`.  It is the composite of the symbols of the steps
(`exists_hasFibreSymbol_chainLevelStep_one`), which commute with the translations
(`HasFibreSymbol.comp`). -/
theorem exists_hasFibreSymbol_seqComp_chainLevelStep_one (n : ℕ) :
    ∀ (j : ℕ) (hj : j ≤ n + 1), ∃ q : EuclideanSpace ℝ (Fin 4) →
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m j))) (seqComp (P.chainLevelStep n m 1) j))
        q ∧
      Continuous q ∧ ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, q (p + ℓ) = q p
  | 0, _ => ⟨fun _ ↦ LinearMap.id, by
      simpa only [seqComp_zero, RealForm.extendHom_self, RealForm.extend_id] using
        HasFibreSymbol.id atTop fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _),
      continuous_const, fun _ _ _ ↦ rfl⟩
  | j + 1, hj => by
    obtain ⟨q, hq, hc, hper⟩ := exists_hasFibreSymbol_seqComp_chainLevelStep_one n j (by omega)
    obtain ⟨S, κ, -, h⟩ := P.exists_hasFibreSymbol_chainLevelStep_one n j (by omega)
    refine ⟨fun p ↦ kernelSymbol S κ p ∘ₗ q p, ?_, ?_, fun ℓ hℓ p ↦ ?_⟩
    · have := hq.comp h (.of_forall fun _ ↦
        P.isIntertwiningMap_translation_complexSeqComp_chainLevelStep_one (by omega))
      simpa only [seqComp_succ, RealForm.extendHom_comp _
        (cellForm (Fin 4 × Site (P.levelSize _ _ j)))] using this
    · have := IsModuleTopology.toContinuousAdd ℂ
        ((Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ]
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (j + 1)))) → 𝔤ᶜ))
      have := IsModuleTopology.toContinuousSMul ℂ
        ((Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ]
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (j + 1)))) → 𝔤ᶜ))
      exact LinearMap.continuous_uncurry_comp.comp ((continuous_kernelSymbol S κ).prodMk hc)
    · simp only [hper ℓ hℓ, kernelSymbol_add_of_mem_cubicLattice _ _ _ hℓ]

/-- **The symbol of `Q_j(1)` is onto at every momentum** (Supplement `S-eq:linear-setting`, "`Q` is
onto", read on the symbols; the step from `surjective_seqComp_chainLevelStep_one` to the symbols):
a continuous symbol `q` of `Q_j(1)` along the chain, periodic modulo `2πℤ^4`, is onto at every `p`.
The fibres fix a symbol only at the momenta of the tori, in the zone `[-π, π]^4`; these are dense
there as the tori grow, so continuity and periodicity pin `q` down everywhere.  Without the
periodicity the statement fails: a continuous `q` may vanish far outside the zone.

The expected proof: the face spread `F` is a right inverse of `Q(1)` on every torus
(`MultiscaleAverages.Qstep_one_faceSpread`), built from translates of one stencil, so that it has
a symbol `r`, with `q(p) r(p) = 1` at the momenta of the tori of the chain (`HasFibreSymbol.comp`);
these momenta are dense as the tori grow, and both sides are continuous, so `q(p) r(p) = 1` at
every `p`.  Checked numerically on a two-dimensional analogue of the definitions.

**Sorried**: the symbol of the face spread is not formalised. -/
theorem surjective_of_hasFibreSymbol_seqComp_chainLevelStep_one (n j : ℕ) (hj : j ≤ n + 1)
    {q : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    (hq : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ (RealForm.piLp (fun _ ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2).extendHom
        (RealForm.piLp (fun _ ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2)
        (seqComp (P.chainLevelStep n m 1) j)) q)
    (hc : Continuous q)
    (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, q (p + ℓ) = q p)
    (p : EuclideanSpace ℝ (Fin 4)) : Function.Surjective (q p) := by
  have _ := @surjective_seqComp_chainLevelStep_one
  sorry

end ZeroCouplingSetting

end CoreLean.WilsonLoop
