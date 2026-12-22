import CoreLean.WilsonLoop.Core.FibreSymbolLandau
import CoreLean.WilsonLoop.Core.LandauSystemOne
import CoreLean.WilsonLoop.Core.LevelDeltaAOnePositive
import CoreLean.WilsonLoop.Core.TowerFeynmanSymbol

/-!
# The symbol of `Δ_𝖺(1)` of a level

Supplement `S-sec:symbols` ("The operators", "Symbols"), Core `def:operators`,
`thm:propagators`(i): at `U = 1` the operator `Δ_𝖺(1) = h(1) + D R(1) Dᵀ + L^{-2j} Q_jᵀQ_j` of the
level `j` (`ZeroCouplingSetting.levelDeltaAOne`, in the units of the levels) is formed from
operators of the chain whose fibres on the cells of the top lattice `T^{(n+1)}` are the symbols of
kernels of finite range, and from the inverses of `Δ'_𝖺(1)` and `P_j G'² P_jᵀ`.  So its fibres
have a continuous periodic symbol, `Δ_𝖺` of the symbols, which is positive definite at every
momentum (`exists_hasFibreSymbol_levelDeltaAOne`): the symbols form a setting of the Landau
operators at every momentum (`isLandauGaugeSetting_levelSymbols`).

## Main statements

* `ZeroCouplingSetting.isLandauGaugeSetting_levelSymbols`: the symbols of `D̄_0(1)`, `h(1)`,
  `Q_j(1)`, `P_j(1)`, `D̄_j(1)` form a setting of the Landau operators at every momentum; at
  `p ≡ 0` through `ZeroCouplingSetting.isLandauGaugeSetting_levelSymbols_zero`, whose conditions
  on the kernels (`ZeroCouplingSetting.eq_zero_of_harmonic_levelSymbols_zero`,
  `ZeroCouplingSetting.ker_levelGaugeSymbol_le_map_ker_levelSymbols_zero`,
  `ZeroCouplingSetting.eq_zero_of_levelGaugeSymbol_eq_zero_of_levelSymbols_zero`) are
  **sorried**.
* `ZeroCouplingSetting.exists_hasFibreSymbol_levelDeltaAOne`: the fibres of the complex extension
  of `Δ_𝖺(1)` have a continuous periodic symbol, positive definite at every momentum.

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
local notation "cellForm " D:max =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### The symbols form a setting of the Landau operators -/

/-- **At the momentum `0` a harmonic form of the symbols vanishes** (Core `thm:propagators`(i) at
`U = 1`; Supplement `S-sec:symbols`, "Cosets"): for symbols `h`, `Q` of `h(1)`, `Q_j(1)` along the
chain, a field `k` of the cell with `h(0) k = 0` and `D̄_0(0)^* k = 0` whose image `Q(0) k` lies in
the range of `D̄_j(0)` vanishes.  The momentum `0` is a momentum of every torus, so `h(0)`, `Q(0)`
are the fibres of the operators at the plane wave `1`: the operators restricted to the fields
invariant under the translations of the top lattice, the fields of the cell torus
`(ℤ/L^{n+1})^4`; the condition holds on every torus (`isLandauGaugeSetting_one`) and restricts to
the invariant fields.

**Sorried**: the fibre at the momentum `0` as the restriction to the invariant fields is not yet
formalised. -/
theorem eq_zero_of_harmonic_levelSymbols_zero (n j : ℕ) (hj : j ≤ n + 1)
    {sh : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ)}
    {sQ : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    (hh : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.complexChainGaugeInvariantHessian n m 1) sh)
    (hQ : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m j))) (seqComp (P.chainLevelStep n m 1) j)) sQ)
    (k : Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) (hk : sh 0 k = 0)
    (hDk : (cellForm (Fin 4 → Fin (L ^ (n + 1)))).adjoint
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))) (P.levelGaugeSymbol n 0 0) k = 0)
    (hQk : sQ 0 k ∈ LinearMap.range (P.levelGaugeSymbol n j 0)) : k = 0 :=
  sorry

/-- **At the momentum `0` the kernel of `D̄_j(0)` lies in `P(0)(ker D̄_0(0))`** (Core
`thm:propagators`(i) at `U = 1`; Supplement `S-sec:symbols`, "Cosets"), for a symbol `P` of
`P_j(1)` along the chain: the condition holds on every torus (`isLandauGaugeSetting_one`) and
passes to the fields invariant under the translations, the fibres at the plane wave `1`, by
averaging over the translations a field of `ker D̄_0` which witnesses it.

**Sorried**: the fibre at the momentum `0` as the restriction to the invariant fields is not yet
formalised. -/
theorem ker_levelGaugeSymbol_le_map_ker_levelSymbols_zero (n j : ℕ) (hj : j ≤ n + 1)
    {sP : EuclideanSpace ℝ (Fin 4) → ((Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    (hP : HasFibreSymbol atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerChart n m j hj)
      (fun m ↦ (cellForm (Site (P.levelSize n m 0))).extendHom
        (cellForm (Site (P.levelSize n m j))) (seqComp (P.chainLevelGaugeAverage n m 1) j)) sP) :
    LinearMap.ker (P.levelGaugeSymbol n j 0) ≤
      (LinearMap.ker (P.levelGaugeSymbol n 0 0)).map (sP 0) :=
  sorry

/-- **At the momentum `0`, `D̄_0(0)` and `P(0)` have no common kernel** (Core
`thm:propagators`(i) at `U = 1`; Supplement `S-sec:symbols`, "Cosets"), for a symbol `P` of
`P_j(1)` along the chain: the condition holds on every torus (`isLandauGaugeSetting_one`) and
restricts to the fields invariant under the translations, the fibres at the plane wave `1`.
Unlike at `p ≢ 0`, `D̄_0(0)` is not injective: its kernel is the constants.

**Sorried**: the fibre at the momentum `0` as the restriction to the invariant fields is not yet
formalised. -/
theorem eq_zero_of_levelGaugeSymbol_eq_zero_of_levelSymbols_zero (n j : ℕ) (hj : j ≤ n + 1)
    {sP : EuclideanSpace ℝ (Fin 4) → ((Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    (hP : HasFibreSymbol atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerChart n m j hj)
      (fun m ↦ (cellForm (Site (P.levelSize n m 0))).extendHom
        (cellForm (Site (P.levelSize n m j))) (seqComp (P.chainLevelGaugeAverage n m 1) j)) sP)
    (y : (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) (hDy : P.levelGaugeSymbol n 0 0 y = 0)
    (hPy : sP 0 y = 0) : y = 0 :=
  sorry

/-- **At the momentum `0` the symbols form a setting of the Landau operators** (Core
`thm:propagators`(i) at `U = 1`; Supplement `S-sec:symbols`, "Cosets"): for symbols `h`, `Q`, `P`
of `h(1)`, `Q_j(1)`, `P_j(1)` along the chain, if their values at `p = 0` together with those
`D̄_0(0)`, `D̄_j(0)` of the gradients satisfy the identities of a setting
(`RealForm.IsLinearGaugeIdentities`; in `isLandauGaugeSetting_levelSymbols` they do, by
`HasFibreSymbol.isLinearGaugeIdentities`), they form a setting (`RealForm.IsLandauGaugeSetting`).
The conditions on the kernels are `eq_zero_of_harmonic_levelSymbols_zero`,
`ker_levelGaugeSymbol_le_map_ker_levelSymbols_zero` and
`eq_zero_of_levelGaugeSymbol_eq_zero_of_levelSymbols_zero`. -/
theorem isLandauGaugeSetting_levelSymbols_zero (n j : ℕ) (hj : j ≤ n + 1)
    {sh : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ)}
    {sQ : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    {sP : EuclideanSpace ℝ (Fin 4) → ((Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    (hh : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.complexChainGaugeInvariantHessian n m 1) sh)
    (hQ : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m j))) (seqComp (P.chainLevelStep n m 1) j)) sQ)
    (hP : HasFibreSymbol atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerChart n m j hj)
      (fun m ↦ (cellForm (Site (P.levelSize n m 0))).extendHom
        (cellForm (Site (P.levelSize n m j))) (seqComp (P.chainLevelGaugeAverage n m 1) j)) sP)
    (hI : (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).IsLinearGaugeIdentities
      (cellForm (Fin 4 → Fin (L ^ (n + 1)))) (cellForm (Fin 4 → Fin (L ^ (n + 1 - j))))
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelGaugeSymbol n 0 0) (sh 0)
      (sQ 0) (sP 0) (P.levelGaugeSymbol n j 0)) :
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).IsLandauGaugeSetting
      (cellForm (Fin 4 → Fin (L ^ (n + 1)))) (cellForm (Fin 4 → Fin (L ^ (n + 1 - j))))
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelGaugeSymbol n 0 0) (sh 0)
      (sQ 0) (sP 0) (P.levelGaugeSymbol n j 0) :=
  RealForm.isLandauGaugeSetting_of_isLinearGaugeIdentities hI
    (P.eq_zero_of_harmonic_levelSymbols_zero n j hj hh hQ)
    (P.ker_levelGaugeSymbol_le_map_ker_levelSymbols_zero n j hj hP)
    (P.eq_zero_of_levelGaugeSymbol_eq_zero_of_levelSymbols_zero n j hj hP)

/-- **The symbols of the level `j` form a setting of the Landau operators at every momentum**
(Core `thm:propagators`(i) at `U = 1`; Supplement `S-sec:symbols`, "Symbols", "Cosets"): for
continuous periodic symbols `h`, `Q`, `P` of `h(1)`, `Q_j(1)`, `P_j(1)` along the chain, and the
symbols `D̄_0`, `D̄_j` of the gradients (`levelGaugeSymbol`), the maps `D̄_0(p)`, `h(p)`, `Q(p)`,
`P(p)`, `D̄_j(p)` of the complexified fields of the cells form a setting
(`RealForm.IsLandauGaugeSetting`).

* The identities hold on every torus (`isLandauGaugeSetting_one`) and pass to the symbols
  (`HasFibreSymbol.isLinearGaugeIdentities`).
* At `p ≢ 0` the gradients `D̄_0(p)`, `D̄_j(p)` are injective (`levelGaugeSymbol_injective`), and a
  harmonic form, `h(p)k = 0` and `D̄_0(p)^*k = 0`, vanishes: `h(p) + D̄_0(p)D̄_0(p)^*` is the
  Laplacian of the components (`add_comp_adjoint_levelGaugeSymbol_eq_levelFeynmanSymbol`), positive
  definite there (`isPosDef_levelFeynmanSymbol`).
* At `p ≡ 0` the symbols are those at `0` (periodicity), the fibres at the momentum `0`
  (`isLandauGaugeSetting_levelSymbols_zero`, whose conditions on the kernels are sorried). -/
theorem isLandauGaugeSetting_levelSymbols (n j : ℕ) (hj : j ≤ n + 1)
    {sh : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ)}
    {sQ : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    {sP : EuclideanSpace ℝ (Fin 4) → ((Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    (hh : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.complexChainGaugeInvariantHessian n m 1) sh)
    (hQ : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m j))) (seqComp (P.chainLevelStep n m 1) j)) sQ)
    (hP : HasFibreSymbol atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerChart n m j hj)
      (fun m ↦ (cellForm (Site (P.levelSize n m 0))).extendHom
        (cellForm (Site (P.levelSize n m j))) (seqComp (P.chainLevelGaugeAverage n m 1) j)) sP)
    (hhc : Continuous sh) (hQc : Continuous sQ) (hPc : Continuous sP)
    (hhp : MomentumPeriodic sh) (hQp : MomentumPeriodic sQ) (hPp : MomentumPeriodic sP)
    (p : EuclideanSpace ℝ (Fin 4)) :
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).IsLandauGaugeSetting
      (cellForm (Fin 4 → Fin (L ^ (n + 1)))) (cellForm (Fin 4 → Fin (L ^ (n + 1 - j))))
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelGaugeSymbol n 0 p) (sh p)
      (sQ p) (sP p) (P.levelGaugeSymbol n j p) := by
  have hK := P.tendsto_chainScales_cellNum n (n + 1)
  have hD := P.hasFibreSymbol_chainLevelGaugeAction_one n 0 (Nat.zero_le _)
  have hDp : MomentumPeriodic (P.levelGaugeSymbol n 0) := fun ℓ hℓ q ↦
    P.levelGaugeSymbol_add_of_mem_cubicLattice n 0 q hℓ
  have hDbp : MomentumPeriodic (P.levelGaugeSymbol n j) := fun ℓ hℓ q ↦
    P.levelGaugeSymbol_add_of_mem_cubicLattice n j q hℓ
  -- the identities, at every momentum
  have hI := HasFibreSymbol.isLinearGaugeIdentities (LieSpace.realForm G.lieInput_of_compactSpace)
    hK (.of_forall fun m ↦ (P.isLandauGaugeSetting_one (m := m) hj).toIsLinearGaugeIdentities)
    (.of_forall fun _ ↦ P.isIntertwiningMap_chainGaugeInvariantHessian_one (AddMonoidHom.id _))
    (.of_forall fun _ ↦ P.isIntertwiningMap_chainLevelGaugeAction_one (AddMonoidHom.id _)
      (Nat.zero_le _))
    (.of_forall fun _ ↦ P.isIntertwiningMap_seqComp_chainLevelGaugeAverage_one hj) hh hD hQ hP
    (P.hasFibreSymbol_chainLevelGaugeAction_one n j hj) hhc (P.continuous_levelGaugeSymbol n 0)
    hQc hPc (P.continuous_levelGaugeSymbol n j) hhp hDp hQp hPp hDbp
  by_cases hp : p ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi
  · -- at `p ≡ 0`, the symbols at `0`
    have h0 {β : Type} {s : EuclideanSpace ℝ (Fin 4) → β} (hs : MomentumPeriodic s) :
        s p = s 0 := by
      simpa only [zero_add] using hs p hp 0
    rw [h0 hhp, h0 hQp, h0 hPp, h0 hDp, h0 hDbp]
    exact P.isLandauGaugeSetting_levelSymbols_zero n j hj hh hQ hP (hI 0)
  -- off `p ≡ 0` the gradients are injective, and a harmonic form vanishes: `h(p) + D(p) D(p)^*`
  -- is the Laplacian of the components, positive definite
  refine RealForm.isLandauGaugeSetting_of_isLinearGaugeIdentities (hI p) (fun k hk hk' _ ↦ ?_)
    (by rw [LinearMap.ker_eq_bot.2 (P.levelGaugeSymbol_injective n j hp)]; exact bot_le)
    fun y hy _ ↦ (injective_iff_map_eq_zero _).1 (P.levelGaugeSymbol_injective n 0 hp) y hy
  refine (P.isPosDef_levelFeynmanSymbol n (momentumDist_pos_iff.2 hp)).injective ?_
  rw [← P.add_comp_adjoint_levelGaugeSymbol_eq_levelFeynmanSymbol n hh hhc hhp p,
    LinearMap.add_apply, LinearMap.comp_apply, hk, hk', map_zero, zero_add, map_zero]

/-! ### The symbol of `Δ_𝖺(1)` -/

/-- **The symbol of `Δ_𝖺(1)` of the level `j` is continuous and positive definite at every
momentum** (Supplement `S-sec:symbols`, "Symbols": "inverses ... are taken fibrewise"; Core
`thm:propagators`(i) at `U = 1`): for every step `n + 1` and level `j ≤ n + 1`, the fibres on the
cells of `T^{(n+1)}` (`towerBondChart`) of the complex extension of
`Δ_𝖺(1) = h(1) + D R(1) Dᵀ + L^{-2j} Q_jᵀQ_j` (`levelDeltaAOne`) are, on the tori of the chain of
large side, a function `g(p)` of the momentum alone (`HasFibreSymbol`), continuous and periodic
on the whole torus, and `g(p)` is positive definite (`RealForm.IsPosDef`, so invertible) at every
momentum `p`, `p ≡ 0` included.

The symbol is `Δ_𝖺` of the symbols (`RealForm.landauOperator`): `h(1)`, `D = D̄_0(1)`, `Q_j(1)`,
`P_j(1)` have the symbols of kernels of finite range
(`exists_hasFibreSymbol_chainGaugeInvariantHessian_one`,
`hasFibreSymbol_chainLevelGaugeAction_one`, `exists_hasFibreSymbol_seqComp_chainLevelStep_one`,
`exists_hasFibreSymbol_seqComp_chainLevelGaugeAverage_one`), and the inverses of `Δ'_𝖺(1)` and
`P_j G'² P_jᵀ`, invertible on every torus (`isUnit_levelDeltaPOne`,
`isUnit_comp_ringInverse_comp_ringInverse_comp_adjoint`), have the inverse symbols
(`HasFibreSymbol.realFormLandauOperator`).  At every momentum the symbols form a setting of the
Landau operators (`isLandauGaugeSetting_levelSymbols`, whose case `p ≡ 0` rests on sorried
conditions on the kernels), so the inverses of the symbols are taken at units, continuously
(`RealForm.continuous_landauOperator`), and `g(p)` is positive definite
(`RealForm.isPosDef_landauOperator`).

The positivity on every torus (`inner_levelDeltaAOne_pos`) does not determine the symbol at the
momenta which are not those of a torus, which is why the conditions on the kernels are needed at
every `p`. -/
theorem exists_hasFibreSymbol_levelDeltaAOne (n j : ℕ) (hj : j ≤ n + 1) :
    ∃ g : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ),
      Continuous g ∧ MomentumPeriodic g ∧
      (∀ p, (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).IsPosDef (g p)) ∧
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extend
          (P.levelDeltaAOne n m j)) g := by
  set e₀ := LieSpace.realForm G.lieInput_of_compactSpace
  obtain ⟨S, κ, -, hh⟩ := P.exists_hasFibreSymbol_chainGaugeInvariantHessian_one n
  obtain ⟨sQ, hQ, hQc, hQp, -⟩ := P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n j hj
  obtain ⟨sP, hP, hPc, hPp⟩ := P.exists_hasFibreSymbol_seqComp_chainLevelGaugeAverage_one n j hj
  have hhc := continuous_kernelSymbol (V := 𝔤ᶜ) (W := 𝔤ᶜ) S κ
  have hhp : MomentumPeriodic (kernelSymbol (V := 𝔤ᶜ) (W := 𝔤ᶜ) S κ) := fun ℓ hℓ p ↦
    kernelSymbol_add_of_mem_cubicLattice S κ p hℓ
  have hS := P.isLandauGaugeSetting_levelSymbols n j hj hh hQ hP hhc hQc hPc hhp hQp hPp
  have ha := P.aseq_div_L_pow_pos j
  have hb : 0 < ((L : ℝ) ^ (2 * j))⁻¹ := inv_pos.2 (P.L_pow_pos _)
  refine ⟨_, RealForm.continuous_landauOperator hhc (P.continuous_levelGaugeSymbol n 0) hQc hPc
    (fun p ↦ RealForm.isUnit_constraintLaplacian (hS p) ha)
    (fun p ↦ RealForm.isUnit_comp_ringInverse_comp_ringInverse_comp_adjoint (hS p) ha) _,
    fun ℓ hℓ p ↦ ?_, fun p ↦ RealForm.isPosDef_landauOperator (hS p) ha hb, ?_⟩
  · simp only [hhp ℓ hℓ p, P.levelGaugeSymbol_add_of_mem_cubicLattice n 0 p hℓ, hQp ℓ hℓ p,
      hPp ℓ hℓ p]
  -- the symbol of `Δ_𝖺(1)`, by the symbols of the operators
  convert HasFibreSymbol.realFormLandauOperator e₀ hh
    (P.hasFibreSymbol_chainLevelGaugeAction_one n 0 (Nat.zero_le _)) hQ hP
    (.of_forall fun _ ↦ P.isIntertwiningMap_translation_complexChainLevelGaugeAction_one
      (Nat.zero_le _))
    (.of_forall fun _ ↦ P.isIntertwiningMap_translation_complexSeqComp_chainLevelStep_one hj)
    (.of_forall fun _ ↦
      (P.isIntertwiningMap_seqComp_chainLevelGaugeAverage_one hj).extendHom_translationL2 e₀ e₀)
    (.of_forall fun m ↦ by
      rw [← RealForm.extend_constraintLaplacian, ← RealForm.extendAlgHom_apply]
      exact (P.isUnit_levelDeltaPOne n m j).map _)
    (.of_forall fun m ↦ by
      rw [← RealForm.extend_comp_ringInverse_comp_ringInverse_comp_adjoint,
        ← RealForm.extendAlgHom_apply]
      exact (isUnit_comp_ringInverse_comp_ringInverse_comp_adjoint (P.isUnit_levelDeltaPOne n m j)
        (P.isLandauGaugeSetting_one (m := m) hj).surjective_P).map _) _ using 2 with m
  exact RealForm.extend_landauOperator _ _ _ _ _ _ _ _ _ _

end ZeroCouplingSetting

end CoreLean.WilsonLoop
