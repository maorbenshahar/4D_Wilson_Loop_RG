import CoreLean.WilsonLoop.Core.LandauLogCoordinates

/-!
# The Taylor symbols of the logarithmic coordinates of the levels

Supplement `S-lem:top-taylor` (i) (the coefficients `B_{k,1} = Q_kH_kB - dΛ_kB` and `B_{k,2}` of
`B_k(τB)`), `S-prop:top-level` (d), `S-sec:symbols` ("Symbols"): the Taylor coefficients of the
logarithmic coordinates `Φ_j(B) = (1/i) log M^j(U(B))` of the averaged configurations of the
levels (`chainLevelLogField`) have symbols at every level `j ≤ n + 1` of the chain
(`eventually_exists_hasTaylorSymbolsAlong_chainLevelLogField`).

The coordinates of the levels are those of the fine lattice transported by the averages: near
`0`, `Φ_j = F_j ∘ Φ` with `F_j(z) = (1/i) log M^j(e^{iz})`, where `U(B) = e^{iΦ(B)}`
(`eventually_towerConfig_chainLandauConfig_eq_expField`).  So the symbols of the Taylor
coefficients of `Φ_j` come from those of `Φ = Φ_0`
(`eventually_exists_hasTaylorSymbolsAlong_chainLogField`, the statement at the fine lattice)
through the derivatives of the averages at the trivial background
(`exists_hasTaylorCellSymbolsAlong_chainLevelLogField`, **sorried** above the level `0`).

## Main statements

* `ZeroCouplingSetting.exists_hasTaylorCellSymbolsAlong_chainLevelLogField`: the symbols of the
  Taylor coefficients of `Φ` give those of the values on a cell of the coefficients of `Φ_j`
  (**sorried** for `j ≥ 1`; the identity at `j = 0`).
* `ZeroCouplingSetting.eventually_exists_hasTaylorCellSymbolsAlong_chainLevelLogField`,
  `ZeroCouplingSetting.eventually_exists_hasTaylorSymbolsAlong_chainLevelLogField`: the Taylor
  coefficients of `Φ_j` have symbols, at every level.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:top-taylor` (i), `S-prop:top-level` (d),
  `S-sec:symbols`; Core `lem:average`, `prop:relative-average`(iii).
-/

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-- **The Taylor symbols of `Φ` give those of the coordinates `Φ_j` of the levels** (Supplement
`S-lem:top-taylor` (i): `B_k(τB)` is holomorphic and commutes with the translations of `T^{(k)}`,
its coefficient of first order is `B_{k,1} = Q_kH_kB - dΛ_kB`; `S-prop:top-level` (d);
`S-sec:symbols`, "Symbols"): for a step `n + 1` and a level `j ≤ n + 1`, if the Taylor
coefficients of the logarithm `Φ` of `U(B)` on the fine lattice have the symbols `φ₁`, `φ₁'`,
`φ₂` (`HasTaylorSymbolsAlong`), `Φ` is equivariant under the translations of the top lattice, real
analytic at `0` with `Φ(0) = 0`, and `U(B) = e^{iΦ(B)}` near `0` on the large tori, then the values
on a cell of the Taylor coefficients of `Φ_j` have symbols (`HasTaylorCellSymbolsAlong`).

At `j = 0`, `Φ_0 = Φ` (`chainLevelLogField_zero_eq`) and the symbols are `φ₁`, `φ₁'`, `φ₂`.

**Sorried** for `j ≥ 1`.  The planned proof: near `0`, `Φ_j = F_j ∘ Φ` with
`F_j(z) = (1/i) log M^j(e^{iz})`, the logarithmic coordinates of the averages of the configurations
`e^{iz}` of the fine lattice, a translation-equivariant analytic map with `F_j(0) = 0`.  By the
chain rule for Taylor coefficients the coefficients of `Φ_j` are `DF_j(0)` at those of `Φ`, plus
`D²F_j(0)` at the pairs of the coefficients of first order and `DF_j(0)` at the coefficient of
second order of `Φ`.  At the trivial background `DF_j(0)` is the linearised average `Q_j` of the
straight averages over the centred blocks (Supplement `S-sec:symbols` (iii)), and `D²F_j(0)` is
local; both are finite composites of translation-covariant local maps, whose fibres at the Bloch
waves are trigonometric polynomials in the momenta.  (Expected, not yet checked: the term
`-dΛ_kB` of `B_{k,1}` comes from the site factors of the relative averages, `S-sec:symbols`
(ii).)  Not yet in the library: the symbols of the derivatives of the averages at the trivial
background on the Bloch waves, and the chain rule for the symbols of the Taylor coefficients of
composites (a Taylor analogue of `HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`). -/
theorem exists_hasTaylorCellSymbolsAlong_chainLevelLogField {n j : ℕ} (hj : j ≤ n + 1)
    {φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace G.lieInput_of_compactSpace →
      Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ}
    {φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace G.lieInput_of_compactSpace →
      Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ}
    (hT : HasTaylorSymbolsAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
            LieSpace.realForm G.lieInput_of_compactSpace) (P.chainLogField n) φ₁ φ₁' φ₂)
    (he : ∀ m, (translation ℝ (LieSpace G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsEquivariantNear
      (translation ℝ (LieSpace G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1))) (Fin 4 × Site (P.levelSize n m 0)))
      (P.chainLogField n m) 0)
    (han : ∀ m, AnalyticAt ℝ (P.chainLogField n m) 0) (h0 : ∀ m, P.chainLogField n m 0 = 0)
    (hid : ∀ᶠ m in atTop, ∀ᶠ B in 𝓝 0, P.towerConfig n m (P.chainLandauConfig n m B) =
      (expField G.lieInput_of_compactSpace 1 (P.chainLogField n m B)).toConfig) :
    ∃ (ψ₁ ψ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)
      (ψ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      HasTaylorCellSymbolsAlong atTop (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m j) ↦
          LieSpace.realForm G.lieInput_of_compactSpace)
        (fun m ↦ P.chainLevelLogField n m j) ψ₁ ψ₁' ψ₂ := by
  rcases j with _ | j
  · exact ⟨φ₁, φ₁', φ₂, hT.toHasTaylorCellSymbolsAlong⟩
  · sorry

/-- **The values on a cell of the Taylor coefficients of `Φ_j` have symbols** (Supplement
`S-lem:top-taylor` (i), `S-prop:top-level` (d); `S-sec:symbols`, "Symbols"): in the regime, for
every step `n + 1` and level `j ≤ n + 1`, from the symbols of the Taylor coefficients of `Φ`
(`eventually_exists_hasTaylorSymbolsAlong_chainLogField`), its equivariance, analyticity and
`Φ(0) = 0`, and `U(B) = e^{iΦ(B)}` near `0`
(`exists_hasTaylorCellSymbolsAlong_chainLevelLogField`). -/
theorem eventually_exists_hasTaylorCellSymbolsAlong_chainLevelLogField
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ (φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)
        (φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
        HasTaylorCellSymbolsAlong atTop (fun m ↦ P.towerBondChart n m j hj)
          (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m j) ↦
            LieSpace.realForm G.lieInput_of_compactSpace)
          (fun m ↦ P.chainLevelLogField n m j) φ₁ φ₁' φ₂ := by
  filter_upwards [eventually_exists_hasTaylorSymbolsAlong_chainLogField,
    eventually_isEquivariantNear_chainLogField, eventually_analyticAt_chainLandauConfig,
    eventually_towerConfig_chainLandauConfig_eq_expField] with P hT he han hid n j hj
  obtain ⟨φ₁, φ₁', φ₂, hT⟩ := hT n
  exact P.exists_hasTaylorCellSymbolsAlong_chainLevelLogField hj hT (he n)
    (fun m ↦ P.analyticAt_chainLogField (han n m).1 (han n m).2)
    (fun m ↦ P.chainLogField_zero (han n m).1) (hid n)

/-- **The Taylor coefficients of `Φ_j` have symbols** (Supplement `S-lem:top-taylor` (i)): the
coefficients at the plane waves are Bloch waves, `Φ_j` being equivariant
(`eventually_isEquivariantNear_chainLevelLogField`, `HasTaylorSymbolsAlong.of_isEquivariantNear`),
and their values on a cell have symbols
(`eventually_exists_hasTaylorCellSymbolsAlong_chainLevelLogField`). -/
theorem eventually_exists_hasTaylorSymbolsAlong_chainLevelLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ (φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)
        (φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
        HasTaylorSymbolsAlong atTop (fun m ↦ P.towerBondChart n m j hj)
          (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m j) ↦
            LieSpace.realForm G.lieInput_of_compactSpace)
          (fun m ↦ P.chainLevelLogField n m j) φ₁ φ₁' φ₂ := by
  filter_upwards [eventually_exists_hasTaylorCellSymbolsAlong_chainLevelLogField,
    eventually_isEquivariantNear_chainLevelLogField] with P hT he n j hj
  obtain ⟨φ₁, φ₁', φ₂, h⟩ := hT n j hj
  exact ⟨φ₁, φ₁', φ₂, HasTaylorSymbolsAlong.of_isEquivariantNear (fun _ _ _ ↦ rfl)
    (fun m ↦ he n m j hj) h⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
