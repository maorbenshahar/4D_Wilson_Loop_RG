import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
import CoreLean.WilsonLoop.Core.LevelDeltaAOnePositive
import CoreLean.WilsonLoop.Core.TowerAverageSymbol
import CoreLean.WilsonLoop.Core.TowerFibres
import CoreLean.WilsonLoop.Core.TowerGaugeAverageSymbol
import CoreLean.WilsonLoop.Core.TowerGradientSymbol
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPosDef

/-!
# The symbol of `Δ_𝖺(1)` of a level

Supplement `S-sec:symbols` ("The operators", "Symbols"), Core `def:operators`,
`thm:propagators`(i): at `U = 1` the operator `Δ_𝖺(1) = h(1) + D R(1) Dᵀ + L^{-2j} Q_jᵀQ_j` of the
level `j` (`ZeroCouplingSetting.levelDeltaAOne`, in the units of the levels) is formed from
operators of the chain whose fibres on the cells of the top lattice `T^{(n+1)}` are the symbols of
kernels of finite range, and from the inverses of `Δ'_𝖺(1)` and `P_j G'² P_jᵀ`.  So its fibres
have a continuous periodic symbol, which is positive definite at every momentum
(`exists_hasFibreSymbol_levelDeltaAOne`).

## Main statements

* `ZeroCouplingSetting.exists_hasFibreSymbol_levelDeltaAOne`: the fibres of the complex extension
  of `Δ_𝖺(1)` have a continuous periodic symbol, positive definite at every momentum.
  **Sorried.**

## References

* Supplement `S-sec:symbols` ("The operators", "Symbols", "Cosets").
* Core `def:operators`, `thm:propagators`(i).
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

/-- **The symbol of `Δ_𝖺(1)` of the level `j` is continuous and positive definite at every
momentum** (Supplement `S-sec:symbols`, "Symbols": "inverses ... are taken fibrewise"; Core
`thm:propagators`(i) at `U = 1`): for every step `n + 1` and level `j ≤ n + 1`, the fibres on the
cells of `T^{(n+1)}` (`towerBondChart`) of the complex extension of
`Δ_𝖺(1) = h(1) + D R(1) Dᵀ + L^{-2j} Q_jᵀQ_j` (`levelDeltaAOne`) are, on the tori of the chain of
large side, a function `g(p)` of the momentum alone (`HasFibreSymbol`), continuous and periodic
on the whole torus, and `g(p)` is positive definite (`RealForm.IsPosDef`, so invertible) at every
momentum `p`, `p ≡ 0` included.

The planned proof.  The operators `h(1)`, `D = D̄_0(1)`, `P_j(1)`, `Q_j(1)` have the symbols of
kernels of finite range (`exists_hasFibreSymbol_chainGaugeInvariantHessian_one`,
`hasFibreSymbol_chainLevelGaugeAction_one`, `exists_hasFibreSymbol_seqComp`,
`exists_hasFibreSymbol_chainLevelGaugeAverage_one`,
`exists_hasFibreSymbol_seqComp_chainLevelStep_one`), and so do their transposes, sums and
composites (`HasFibreSymbol.adjoint`, `.add`, `.smul`, `.comp`).  The inverses `G' = Δ'_𝖺(1)⁻¹`
and `(P_j G'² P_jᵀ)⁻¹` have the inverse symbols (`HasFibreSymbol.ringInverse`), the operators
being invertible on every torus (`isUnit_levelDeltaPOne`,
`isUnit_comp_ringInverse_comp_ringInverse_comp_adjoint`).  These inverse symbols are continuous
where the symbols are invertible (`ContinuousOn.moduleEnd_ringInverse`), which is everywhere:

* off `p ≡ 0` the symbols form a setting of the Landau operators (`IsLandauGaugeSetting`, over
  `ℂ`, for the inner product of the complexified fibre, `RealForm.WithInner`, whose adjoint is
  `RealForm.adjoint` by `RealForm.linearMap_adjoint_arrowCongr`; the transport
  `LinearEquiv.conj` commutes with `Ring.inverse`, `map_ringInverse`).  The identities `h ≥ 0`,
  `h D = 0`, `Q D = D̄ P`, `P P^* = 1` hold on the tori (`isLandauGaugeSetting_one`), hence on
  their fibres, and they are closed conditions, which pass from the fibres to the symbol
  (`HasFibreSymbol.apply_mem_of_isClosed`).  The kernels of `D(p)` and `D̄(p)` are `0`, and a
  harmonic form of the symbol, `h(p)k = 0` and `D(p)^*k = 0`, vanishes, a closed twisted `1`-form
  being a gradient off the periods (Supplement `S-sec:symbols`, "Cosets").  So
  `IsLandauGaugeSetting.inner_landauOperator_pos` over `ℂ` makes `g(p)` positive definite in
  the order `ComplexOrder`, which is `RealForm.IsPosDef` (`RealForm.isPosDef_iff`);
* at `p ≡ 0` by periodicity and the momentum-`0` fibre: the symbol is that at `p = 0`, the fibre
  of `Δ_𝖺(1)` at the momentum `0` of every torus, the restriction of a positive definite operator
  of the torus (`inner_levelDeltaAOne_pos`) to the constant-momentum fibre.

The positivity on every torus holds for every setting and needs no hypothesis
(`inner_levelDeltaAOne_pos`); the symbol at the momenta which are not those of a torus is not
determined by it, which is why the conditions on the kernels are needed at every `p`.

**Sorried.** -/
theorem exists_hasFibreSymbol_levelDeltaAOne (n j : ℕ) (hj : j ≤ n + 1) :
    ∃ g : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ),
      Continuous g ∧ MomentumPeriodic g ∧
      (∀ p, (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).IsPosDef (g p)) ∧
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extend
          (P.levelDeltaAOne n m j)) g := by
  -- the setting of the Landau operators at `U = 1`, and the operators invertible on every torus
  have _ := @isLandauGaugeSetting_one
  have _ := @isUnit_levelDeltaPOne
  have _ := @isSymmetricProjection_levelROne
  have _ := @isUnit_levelDeltaAOne
  -- the inner product of the complexified fibres, its adjoint and positive definiteness
  have _ := fun T ↦ (cellForm (Fin 4 → Fin (L ^ (n + 1)))).linearMap_adjoint_arrowCongr
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))) T
  have _ := fun A ↦ (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).isPosDef_iff (A := A)
  sorry

end ZeroCouplingSetting

end CoreLean.WilsonLoop
