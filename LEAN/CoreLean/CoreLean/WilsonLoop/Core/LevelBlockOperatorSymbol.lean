import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
import CoreLean.WilsonLoop.Core.FibreSymbolUnique
import CoreLean.WilsonLoop.Core.LevelDeltaAOneSymbol
import CoreLean.WilsonLoop.Core.LevelOperatorsChainOne
import CoreLean.WilsonLoop.Core.TowerAverageSymbol
import CoreLean.WilsonLoop.Core.TowerFibres
import CoreLean.WilsonLoop.Core.TowerGaugeAverageSymbol
import CoreLean.WilsonLoop.Core.TowerGradientSymbol
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.EndRingInverse

/-!
# The symbol of the block operator of a level at `U = 1`

Supplement `S-sec:symbols` ("Symbols"), Core `eq:unit-form`: at `U = 1` the block operator
`(Q G_1 Q^*)⁻¹ - 𝖺` of the level `j` is, read on the bonds of `T^{(j)}` and in the units of the
levels, the operator `(Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` of the chain
(`ZeroCouplingSetting.levelBlockOperatorOne`,
`ZeroCouplingSetting.compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne`).  It is
formed from the operators of the chain at `U = 1`, which commute with the translations of the top
lattice `T^{(n+1)}` and whose fibres are the symbols of kernels of finite range, and from the
inverses of operators whose symbols are invertible at every momentum; so its fibres on the cells
of `T^{(n+1)}` have a continuous periodic symbol (`exists_hasFibreSymbol_levelBlockOperatorOne`).

## Main statements

* `ZeroCouplingSetting.exists_hasFibreSymbol_levelBlockOperatorOne`: the fibres of the complex
  extension of `levelBlockOperatorOne` on the cells of `T^{(n+1)}` have a continuous symbol,
  periodic modulo `2πℤ⁴`, along the chain.  **Sorried.**

## References

* Supplement `S-sec:symbols` ("The operators", "Symbols"), `S-lem:coercive-step`.
* Core `def:operators`, `eq:unit-form`, `thm:propagators`, `thm:landau-operators`(iii).
-/

open Filter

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

/-- **The block operator of the level `j` at `U = 1` has a continuous symbol along the chain**
(Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local operators the
fibre of each operator at `U = 1` is its infinite-volume symbol"; Core `eq:unit-form`): for every
step `n + 1` and level `j ≤ n`, the fibres on the cells of `T^{(n+1)}` (`towerBondChart`) of the
complex extension of `(Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` (`levelBlockOperatorOne`) are, on the tori of
the chain of large side, a function `g(p)` of the momentum alone (`HasFibreSymbol`), continuous
and periodic on the whole torus, `p ≡ 0` included.

The planned proof: the operators of the chain at `U = 1` have the symbols of kernels of finite
range: the steps `Q̃_i(1)` and their composite `Q̃` (`exists_hasFibreSymbol_chainLevelStep_one`,
`exists_hasFibreSymbol_seqComp_chainLevelStep_one`), the coarse gauge averages `P̃_i(1)`
(`exists_hasFibreSymbol_chainLevelGaugeAverage_one`, `exists_hasFibreSymbol_seqComp`), the coarse
gauge action `D̄_0(1)` (`hasFibreSymbol_chainLevelGaugeAction_one`) and the Hessian `h(1)`
(`exists_hasFibreSymbol_chainGaugeInvariantHessian_one`), with their transposes
(`HasFibreSymbol.adjoint`); sums and composites have the sums and composites of the symbols.  The
operators `Δ'_𝖺(1) = D̄_0ᵀD̄_0 + 𝖺_j L^{-2j} P̃ᵀP̃` (`levelDeltaPOne`), `P̃ G'² P̃ᵀ`,
`Δ_𝖺(1) = h(1) + D̄_0 R(1) D̄_0ᵀ + L^{-2j} Q̃ᵀQ̃` (`levelDeltaAOne`) and `Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ` are
invertible on every torus (`isUnit_levelDeltaPOne`,
`isUnit_comp_ringInverse_comp_ringInverse_comp_adjoint`, `isUnit_levelDeltaAOne`, and `Q̃` is
onto), so the fibres of their inverses are the inverses of their symbols
(`HasFibreSymbol.ringInverse`).  The symbol of `Δ_𝖺(1)` is positive definite at every momentum
(`exists_hasFibreSymbol_levelDeltaAOne`); with the symbol of `Q̃` onto at every momentum (`Q̃` has
a right inverse with a symbol, the lift of Supplement `S-sec:symbols`, "Cosets", and the identity
passes to the symbols, `HasFibreSymbol.surjective_of_comp_eq_id`), `Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ` has an
invertible symbol at every momentum, so the inverse symbols are continuous on the whole torus
(`ContinuousOn.moduleEnd_ringInverse`).

The statement needs no hypothesis on the setting: at `U = 1` the operators depend on `L` alone,
and the inverses exist on every torus by a kernel argument (`isUnit_levelDeltaPOne`,
`isSymmetricProjection_levelROne`, `inner_levelDeltaAOne_pos`):
* `Δ'_𝖺(1) = DᵀD + 𝖺_j L^{-2j} P̃ᵀP̃` is positive with kernel `ker D ∩ ker P̃ = 0`, the
  constants not being averaged to `0`.
* `P̃G'²P̃ᵀ` is invertible, as `P̃P̃ᵀ = 1`.
* If `⟪A, Δ_𝖺(1) A⟫ = 0`, then `h(1)A = 0`, so `A = Dλ + c` with `c` constant.  Then
  `Q̃A = D̄_j P̃λ + Q̃c = 0` gives `c = 0` (a constant form is orthogonal to the exact ones) and
  `P̃λ = κ` constant.  With `μ = λ - κ'` in `ker P̃`, `Δ'_𝖺 μ = DᵀDλ`, and `R` is the projection
  onto `Δ'_𝖺(ker P̃)`, so `R DᵀDλ = 0` gives `Dλ = 0`, that is `A = 0`.
* `Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ` is invertible, as `Q̃` is onto.

**Sorried.** -/
theorem exists_hasFibreSymbol_levelBlockOperatorOne (n j : ℕ) (hj : j ≤ n) :
    ∃ g : EuclideanSpace ℝ (Fin 4) →
        Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      Continuous g ∧ MomentumPeriodic g ∧
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m j (by omega))
        (fun m ↦ P.towerBondChart n m j (by omega))
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m j))).extend
          (P.levelBlockOperatorOne n m j)) g := by
  -- the symbols of the operators of the chain at `U = 1`
  have _ := @exists_hasFibreSymbol_chainLevelStep_one
  have _ := @exists_hasFibreSymbol_seqComp_chainLevelStep_one
  have _ := @exists_hasFibreSymbol_chainLevelGaugeAverage_one
  have _ := @exists_hasFibreSymbol_seqComp.{0, 0, 0, 0, 0}
  have _ := @hasFibreSymbol_chainLevelGaugeAction_one
  have _ := @exists_hasFibreSymbol_chainGaugeInvariantHessian_one
  have _ := @HasFibreSymbol.adjoint.{0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @HasFibreSymbol.comp.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @HasFibreSymbol.add.{0, 0, 0, 0, 0, 0, 0}
  have _ := @HasFibreSymbol.smul.{0, 0, 0, 0, 0, 0, 0}
  have _ := @HasFibreSymbol.sub.{0, 0, 0, 0, 0, 0, 0}
  -- the inverses: the symbol of `Δ_𝖺(1)` is positive definite at every momentum
  have _ := @exists_hasFibreSymbol_levelDeltaAOne
  have _ := @HasFibreSymbol.ringInverse.{0, 0, 0, 0}
  have _ := @HasFibreSymbol.surjective_of_comp_eq_id.{0, 0, 0, 0, 0, 0, 0}
  have _ := @ContinuousOn.moduleEnd_ringInverse.{0, 0, 0}
  sorry

end ZeroCouplingSetting

end CoreLean.WilsonLoop
