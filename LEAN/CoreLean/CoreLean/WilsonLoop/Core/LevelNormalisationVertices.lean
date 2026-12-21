import CoreLean.WilsonLoop.Core.BlochVertexAdjoint
import CoreLean.WilsonLoop.Core.LevelBlockOperators
import CoreLean.WilsonLoop.Core.LevelCoordinateCharts
import CoreLean.WilsonLoop.Core.LevelLogTaylorSymbols
import CoreLean.WilsonLoop.Core.StarGammaFactor
import CoreLean.WilsonLoop.Core.StencilBlochVertices
import CoreLean.WilsonLoop.Core.UnitCentralMapStencil
import CoreLean.WilsonLoop.GaugeGroup.LieComplexificationConj

/-!
# The vertices of the operators of the normalisation of a step

Supplement `S-sec:symbols` ("Symbols", `S-eq:vertex-symbols`), for the normalisation `Z^{(j)}` of
the step `j + 1` in the form `-log det (L q) - ½ log det Γ + const` of [WL]
`eq:gaussian-normalisation`: the vertices of the map of the central bonds `B ↦ L q(U(B))` and of
the form `B ↦ Γ(U(B))` along the configuration `U(B)` in the Landau gauge (`levelCentralOperator`,
`levelGammaOperator`) have symbols along the chain, by the chain rule for the symbols of the
vertices (`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`) from the symbols of the Taylor
coefficients of the logarithmic coordinates and the symbols of the vertices of the bare maps at the
Bloch waves of the top lattice.

* The map of the central bonds is a function of the averaged configuration `V = M^j(U)` of the
  level `j` alone (`levelCentralOperator_eq_configFamily`): `ν ↦ (L q_c(V) ν(c))_c`
  (`unitCentralMap`, `levelCentralMapAt`), analytic at `V = 1` (`analyticAt_unitCentralMap`), so
  `L q(U(B)) = L q(e^{iΦ_j(B)})` with the logarithm `Φ_j` of `M^j(U(B))`, and the chain rule along
  the averaged configurations (`hasVertexSymbolsAlong_chainLevelConfigFamily`) applies.
* The form `Γ = C^* Δ^{(j)} C` is not a function of `M^j(U)` alone: the form `Δ^{(j)}` of the unit
  lattice reads the pair `(U, J(U))` through the operators `G_1`, `H_1` of the old sequence, which
  depend on all the averages `M^i(U)`, `i ≤ j`, and on the current `J(U)` of the fine
  configuration.  It is a function of the fine configuration (`levelGammaOperator_eq_configFamily`,
  `levelGammaAt`), so the chain rule along the logarithm `Φ` of `U(B)` applies, the bare map
  `z ↦ Γ(e^{iz})` being analytic at `0` on the tori which admit the step
  (`eventually_analyticAt_bareMapFamily_levelGammaAt`).

## Main definitions

* `ZeroCouplingSetting.levelCentralMapAt`, `ZeroCouplingSetting.levelGammaAt`: the map of the
  central bonds at a configuration of `T^{(j)}`, and the form `Γ` at a fine configuration.
* `ZeroCouplingSetting.levelUnitDataAt`: the data of the step at a fine configuration.

## Main statements

* `ZeroCouplingSetting.levelGammaAt_eq_adjoint_comp`: `Γ = Cᵀ M_Δ C` at a fine configuration
  where the average of the data is real, `M_Δ` the operator of `Re Δ`.
* `ZeroCouplingSetting.exists_hasBlochVertexSymbolsAlong_bareLevelCentralMap`: the vertices of the
  bare map `z ↦ L q(e^{iz})` at the Bloch waves have symbols: it is a decimated bond-local stencil.
* `ZeroCouplingSetting.eventually_exists_hasVertexSymbolsAlong_levelCentralOperator`,
  `ZeroCouplingSetting.eventually_exists_hasVertexSymbolsAlong_levelGammaOperator`: **the vertices
  of `L q(U(B))` and of `Γ(U(B))` have symbols along the chain**.

## The gap (sorried)

* `ZeroCouplingSetting.eventually_exists_hasBlochVertexSymbolsAlong_bareLevelGamma`: the vertices
  of the bare form `z ↦ Γ(e^{iz})` at the Bloch waves have symbols.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
  `S-lem:top-taylor`.
* [WL] `eq:gaussian-normalisation`; Core `lem:unit-average-bond`, `def:unit-form`,
  `thm:unit-lattice`.
-/

open Filter Representation
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ZeroCouplingSetting

attribute [local instance] AddAction.prodSnd

open scoped TowerAction LevelAction LinearMap.ModuleTopology

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### The operators as functions of the configurations -/

/-- **The map of the central bonds of the step `j + 1` at a configuration `V` of `T^{(j)}`**: the
map of the central bonds (`unitCentralMap`) at `V`, read on the unit lattice of `T^{(j+1)}`
(`levelSize_eq_L_mul_cellNum`), on the `ℓ²` functions on the bonds `𝖼(𝕋)`.  The map of the central
bonds of the data of the step at `U` is its value at the averaged configuration `M^j(U)`
(`levelCentralOperator_eq_configFamily`). -/
def levelCentralMapAt (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m j)) :
    Module.End ℝ (PiLp 2 fun _ : (P.levelSets n m j hj).coarse ↦
      LieSpace G.lieInput_of_compactSpace) :=
  unitCentralMap G.lieInput_of_compactSpace P.r (P.chainScales n m).L
    (V.cast (P.levelSize_eq_L_mul_cellNum n m j hj)) (P.levelSets n m j hj).coarse

/-- **The map of the central bonds of a step is a function of the averaged configuration**: the
data of the step at `U` have the average `M^j(U)` (`levelUnitData_config`), so `L q(U(B))` is
`levelCentralMapAt` at `M^j(U(B))` (`chainLevelConfig`). -/
theorem levelCentralOperator_eq_configFamily (n m : ℕ) (j : Fin (n + 1)) :
    P.levelCentralOperator n m j = configFamily (P.chainLandauConfig n m)
      fun U ↦ P.levelCentralMapAt n m j j.is_le (P.chainLevelConfig n m U j) :=
  rfl

/-- **The data of the step `j + 1` at a fine configuration `V`**, read on the lattice `T^{(0)}`
of the tower: the data of the step (`levelUnitData`) at `V` read on the fine lattice of the torus
(`levelUnitDataAt_towerConfig`). -/
def levelUnitDataAt (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    UnitFormData N (P.chainScales n m).L ((P.chainScales n m).cellNum (j + 1)) :=
  P.levelUnitData n m j hj (V.cast (P.chainScales n m).size_eq_nn.symm)

theorem levelUnitDataAt_eq (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    P.levelUnitDataAt n m j hj V =
      P.levelUnitData n m j hj (V.cast (P.chainScales n m).size_eq_nn.symm) :=
  rfl

/-- The data at a configuration of the fine lattice of the chain read on `T^{(0)}` are the data of
the step at it. -/
@[simp]
theorem levelUnitDataAt_towerConfig (n m j : ℕ) (hj : j ≤ n)
    (U : Config N (P.chainScales n m).size) :
    P.levelUnitDataAt n m j hj (P.towerConfig n m U) = P.levelUnitData n m j hj U := by
  rw [levelUnitDataAt, towerConfig, Config.cast_cast, Config.cast_rfl]

/-- **The form `Γ` of the step `j + 1` at a fine configuration `V`**, read on the lattice `T^{(0)}`
of the tower: the form `Γ` of the data of the step at `V`, read on the fine lattice of the torus
(`UnitFormData.starGamma`, `levelUnitData`).  The form `Γ` of the step along `U(B)` is its value at
the fine configuration `U(B)` (`levelGammaOperator_eq_configFamily`). -/
def levelGammaAt (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦
      LieSpace G.lieInput_of_compactSpace) :=
  (P.levelUnitDataAt n m j hj V).starGamma G.lieInput_of_compactSpace

/-- The form `Γ` at a configuration of the fine lattice of the chain read on `T^{(0)}` is the form
of the data of the step at it. -/
@[simp]
theorem levelGammaAt_towerConfig (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.chainScales n m).size) :
    P.levelGammaAt n m j hj (P.towerConfig n m U) =
      (P.levelUnitData n m j hj U).starGamma G.lieInput_of_compactSpace := by
  change (P.levelUnitData n m j hj ((P.towerConfig n m U).cast _)).starGamma _ = _
  rw [towerConfig, Config.cast_cast, Config.cast_rfl]

/-- **The form `Γ` of a step is a function of the fine configuration** (`levelGammaAt`, read on
the lattice `T^{(0)}` of the tower, `towerConfig`). -/
theorem levelGammaOperator_eq_configFamily (n m : ℕ) (j : Fin (n + 1)) :
    P.levelGammaOperator n m j = configFamily (P.chainLandauConfig n m)
      fun U ↦ P.levelGammaAt n m j j.is_le (P.towerConfig n m U) := by
  funext B
  rw [configFamily, levelGammaAt_towerConfig]
  rfl

/-- **The form `Γ` of a step at a fine configuration is `Cᵀ M_Δ C`** (Core `def:unit-walks`(iii),
`Γ = C^* Δ^{(j)} C`) where the average of the data of the step is real and invertible: the map `C`
of the star bonds of the data (`lieFormProj`), the operator of the real part of the form `Δ^{(j)}`
of the unit lattice on the `𝔤`-valued `ℓ²` `1`-forms of `T^{(j)}` (`reFormL2Operator`), and the
transpose of `C` (`UnitFormData.starGamma_eq_adjoint_comp`).  It writes the bare form
`z ↦ Γ(e^{iz})` as a composite of families of maps of `ℓ²` spaces of fields, to which the rules of
the symbols of the vertices of composites and transposes apply. -/
theorem levelGammaAt_eq_adjoint_comp (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0))
    (hV : IsRealUnitAverage G P.r (P.chainScales n m).L (P.levelUnitDataAt n m j hj V).config
      (P.levelSets n m j hj).coarse) :
    P.levelGammaAt n m j hj V =
      (lieFormProj G.lieInput_of_compactSpace (P.levelUnitDataAt n m j hj V).proj
          (P.levelSets n m j hj).starBonds).adjoint ∘ₗ
        reFormL2Operator G.lieInput_of_compactSpace
          (unitForm G.lieInput_of_compactSpace (P.levelUnitDataAt n m j hj V)) ∘ₗ
        lieFormProj G.lieInput_of_compactSpace (P.levelUnitDataAt n m j hj V).proj
          (P.levelSets n m j hj).starBonds :=
  UnitFormData.starGamma_eq_adjoint_comp G.lieInput_of_compactSpace _ hV

/-! ### The bare maps -/

/-- **The bare map of the central bonds is analytic at `0`** (`analyticAt_unitCentralMap`): the
configurations `e^{iz}` of `T^{(j)}` are real analytic in `z` (`analyticAt_expField_apply`), `1` at
`z = 0`. -/
theorem analyticAt_bareMapFamily_levelCentralMapAt (n m j : ℕ) (hj : j ≤ n) :
    AnalyticAt ℝ (bareMapFamily G.lieInput_of_compactSpace (P.levelCentralMapAt n m j hj)) 0 :=
  analyticAt_unitCentralMap (V := fun z ↦ ((expField G.lieInput_of_compactSpace 1 z).toConfig).cast
      (P.levelSize_eq_L_mul_cellNum n m j hj)) P.isLogRadius.pos P.isLogRadius.lt_one.le
    (P.chainScales n m).odd_L (fun σ w ↦ by
      simp only [Config.cast_apply]
      exact analyticAt_expField_apply _ 1 σ _ 0)
    (by rw [expField_zero, GField.toConfig_one, Config.cast_one]) _

/-- **The bare form `Γ` is analytic at `0` on the tori which admit the step**
(`eventually_analyticAt_starGamma_levelUnitData`): the configurations `e^{iz}` of the fine lattice
have their values in `G`, are real analytic in `z` (`analyticAt_expField_apply`), and are `1` at
`z = 0`. -/
theorem eventually_analyticAt_bareMapFamily_levelGammaAt [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n), ∀ᶠ m in atTop,
      AnalyticAt ℝ (bareMapFamily G.lieInput_of_compactSpace (P.levelGammaAt n m j hj)) 0 := by
  filter_upwards [eventually_analyticAt_starGamma_levelUnitData] with P hΓ n j hj
  filter_upwards [Scales.eventually_admitsStep_torusChain (L := L) (hL := P.odd_L)
    (h3 := P.three_le_L) (n := n) (e := P.e)] with m hm
  exact hΓ n m hm j hj (fun z ↦ ((expField G.lieInput_of_compactSpace 1 z).toConfig).cast
      (P.chainScales n m).size_eq_nn.symm) 0
    (Eventually.of_forall fun z σ w ↦ by
      simp only [Config.cast_apply]
      exact (expField G.lieInput_of_compactSpace 1 z _ _).2)
    (by rw [expField_zero, GField.toConfig_one, Config.cast_one])
    (fun σ w ↦ by
      simp only [Config.cast_apply]
      exact analyticAt_expField_apply _ 1 σ _ 0)

/-! ### The symbols of the vertices of the bare map of the central bonds -/

/-- **The vertices of the bare map of the central bonds at the Bloch waves of the top lattice have
symbols** (Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local
operators the fibre of each operator at `U = 1` is its infinite-volume symbol";
`S-eq:vertex-symbols`): for every step `n + 1` and level `j ≤ n`, the family of the maps of the
central bonds `L q(e^{iz})` at the configurations `e^{iz}` of the lattice `T^{(j)}`
(`bareMapFamily`, `levelCentralMapAt`), read in the chart of the bonds `𝖼(𝕋)` of `T^{(j+1)}`
(`levelCoarseChart`) and in that of the bonds of `T^{(j)}` (`towerBondChart`) by the cells of
`T^{(n+1)}`, has symbols of its vertices at the Bloch waves (`HasBlochVertexSymbolsAlong`).

The proof is that of the steps `Q̃(e^{iz})` of the averages: `L q_c(V)` at the bond `c` of
`T^{(j+1)}` is the derivative of the logarithm of the relative average over the block of the
central bond of `c` (Core `lem:unit-average-bond`), a function of the configuration on the bonds of
the box of that block alone, the same function on all the tori of at least two blocks per side
(`unitQcLie_eq_unitCentralCoeff`).  So `z ↦ L q(e^{iz})`, read in the chart of `𝖼(𝕋)` itself and
in that of the bonds of `T^{(j)}` along the translations `ψ_j = L^{n+1-j} ·` of the top lattice
(`towerTranslationHom_intCast`), is a decimated bond-local stencil
(`isDecimatedBondLocalStencil_unitCentralMap`) with real analytic coefficients
(`analyticAt_unitCentralStencilCoeff`), so its vertices have the symbols `stencilBlochSymbol`,
`stencilBlochSymbol₂` of the stencil
(`hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil`).
-/
theorem exists_hasBlochVertexSymbolsAlong_bareLevelCentralMap (n j : ℕ) (hj : j ≤ n) :
    ∃ g₁ g₁' g₁₀ g₂, HasBlochVertexSymbolsAlong atTop
      (fun m ↦ P.levelCoarseChart n m j hj) (fun m ↦ P.levelCoarseChart n m j hj)
      (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ))
      (fun m ↦ cellForm (P.levelSets n m j hj).coarse)
      (fun m ↦ cellForm (P.levelSets n m j hj).coarse)
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m j) ↦
        LieSpace.realForm G.lieInput_of_compactSpace)
      (fun m _ ↦ bareMapFamily G.lieInput_of_compactSpace (P.levelCentralMapAt n m j hj))
      g₁ g₁' g₁₀ g₂ := by
  have : NeZero L := ⟨P.odd_L.pos.ne'⟩
  refine ⟨_, _, _, _, hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil
    (s := 1) (s' := 1) (L₀ := 1) (L := L ^ (n + 1 - j)) (v := fun _ : Unit ↦ 0)
    (κ := fun x : (Fin 4 × (Fin 4 → Fin (L ^ (n - j)))) × Fin 4 × Site (L * 2) ↦ x.2.1)
    (w := fun x ↦
      (L : ℤ) • (fun i ↦ blockOffset (L ^ (n - j)) (x.1.2 i)) + AxialReference.rep 0 (L / 2) x.2.2)
    (C := unitCentralStencilCoeff G.lieInput_of_compactSpace P.r L Prod.fst)
    (ι₀ := fun _ ↦ id) (ι := fun m ↦ P.towerTranslationHom n m j)
    (P.tendsto_chainScales_cellNum n (n + 1)) (fun _ ↦ one_mul _)
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j (hj.trans n.le_succ))
    (fun _ ↦ AddAction.FundamentalChart.isAffineIntOver_refl _)
    (fun _ ↦ AddAction.FundamentalChart.isAffineIntOver_refl _)
    (fun m ↦ (P.towerChart_isAffineIntChart n m j _).prodSnd_isAffineIntOver _)
    ?_ ?_ ?_ ?_ _ _ _⟩
  · exact fun _ z ↦ by simp
  · exact fun _ z ↦ P.towerTranslationHom_intCast (hj.trans n.le_succ) z
  · exact fun t d' d ↦ (analyticAt_unitCentralStencilCoeff P.isLogRadius.pos
      P.isLogRadius.lt_one.le P.odd_L _ t d' d).contDiffAt
  · filter_upwards [(P.tendsto_chainScales_cellNum n (j + 1)).eventually_ge_atTop 2] with m hm q
    exact isDecimatedBondLocalStencil_unitCentralMap (P.levelSize_eq_L_mul_cellNum n m j hj)
      P.odd_L hm (P.coe_levelCoarseChart_equiv_apply n m j hj) (P.cast_towerTranslationHom hj)

/-! ### The gap -/

/-- **The vertices of the bare form `Γ` at the Bloch waves of the top lattice have symbols**
(Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): in the regime, for every step
`n + 1` and level `j ≤ n`, the family of the forms `Γ(e^{iz})` at the configurations `e^{iz}` of
the fine lattice (`bareMapFamily`, `levelGammaAt`), read in the chart of the star bonds
(`levelStarChart`) and in that of the bonds of the fine lattice (`towerBondChart`) by the cells of
`T^{(n+1)}`, has symbols of its vertices at the Bloch waves (`HasBlochVertexSymbolsAlong`).

The planned proof: `Γ = C^* Δ^{(j)} C` is formed from local operators of the configuration and the
current (the averages, the projections `C`, the transports, the current `J(U)`) and from inverses
of operators of the old sequence (`G_1`, `(Q G_1 Q^*)^{-1}`), all covariant under the translations
of `T^{(n+1)}`.  At the Bloch waves the vertices of composites and inverses are sums of composites
of the fibres of the factors and of their vertices, so their symbols are those of the factors: for
composites by the Leibniz rules (`HasBlochVertexSymbolsAlong.comp`), for inverses through the
derivative `-A⁻¹ A' A⁻¹` (`HasBlochVertexSymbolsAlong.inverse`).

**Sorried**: the symbols of the operators of the old sequence along the chain are not yet in the
library. -/
theorem eventually_exists_hasBlochVertexSymbolsAlong_bareLevelGamma [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ g₁ g₁' g₁₀ g₂, HasBlochVertexSymbolsAlong (V' := 𝔤ᶜ) (W' := 𝔤ᶜ) (Z' := 𝔤ᶜ) atTop
        (fun m ↦ P.levelStarChart n m j j.is_le) (fun m ↦ P.levelStarChart n m j j.is_le)
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).starBonds)
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).starBonds)
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
          LieSpace.realForm G.lieInput_of_compactSpace)
        (fun m _ ↦ bareMapFamily G.lieInput_of_compactSpace (P.levelGammaAt n m j j.is_le))
        g₁ g₁' g₁₀ g₂ := by
  -- `Γ = C^* Δ C`: the symbols of the vertices of a composite are those of its factors
  have _ := @HasBlochVertexSymbolsAlong.comp.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  -- the inverses of the operators of the old sequence: the expansion `-A⁻¹ A' A⁻¹`
  have _ := @HasBlochVertexSymbolsAlong.inverse.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  -- the transposes `C^*`: the adjoints of the symbols of `C` at the conjugate cell values
  have _ := @HasBlochVertexSymbolsAlong.adjoint.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  -- `Γ = Cᵀ M_Δ C` near `z = 0`, where the average of the data is real; the symbols of the
  -- vertices depend only on the germs at `0` of the families
  have _ := @levelGammaAt_eq_adjoint_comp
  have _ :=
    @HasBlochVertexSymbolsAlong.congr_of_eventuallyEq.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  -- the conjugate values `ū` in the symbols of `C^*` are the matrix adjoints `uᴴ` in `𝔤^c`
  have _ := @GaugeGroup.LieSpace.coe_realForm_conjₛₗ_apply
  -- the factors of `Γ` read on the bonds of the top lattice (the one-point cell chart), such as
  -- the operators of the top level: their symbols at the Bloch waves are vertex symbols
  have _ := @HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  sorry

/-! ### The symbols of the vertices -/

/-- **The vertices of the map of the central bonds have symbols along the chain** (Supplement
`S-sec:symbols`, "Symbols"; Core `lem:unit-average-bond`(i): `L q_c` is a local analytic function
of the average `V = M^j(U)` near `1`): in the regime, for every step `n + 1` and level `j ≤ n`, the
vertices of first and second order of `B ↦ L q(U(B))` at the plane waves of the labels have fibres
on the cells of `T^{(n+1)}` (`levelCoarseChart`) which are, on the tori of the chain of large side,
functions of the momenta alone, periodic and continuous off their singular points
(`HasVertexSymbolsAlong`).  `L q(U(B))` is the bare map `G(z) = L q(e^{iz})` at the logarithm
`z = Φ_j(B)` of `M^j(U(B))` (`levelCentralOperator_eq_configFamily`,
`eventually_chainLevelConfig_eq_expField`), analytic at `0`
(`analyticAt_bareMapFamily_levelCentralMapAt`), so the chain rule
(`hasVertexSymbolsAlong_chainLevelConfigFamily`) gives the symbols from those of the Taylor
coefficients of `Φ_j` (`eventually_exists_hasTaylorSymbolsAlong_chainLevelLogField`) and of the
vertices of `G` (`exists_hasBlochVertexSymbolsAlong_bareLevelCentralMap`). -/
theorem eventually_exists_hasVertexSymbolsAlong_levelCentralOperator [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.levelCoarseChart n m j j.is_le)
        (fun m ↦ P.levelCoarseChart n m j j.is_le)
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).coarse)
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).coarse)
        (fun m _ ↦ P.levelCentralOperator n m j) s₁ s₁' s₂ := by
  filter_upwards [eventually_exists_hasTaylorSymbolsAlong_chainLevelLogField,
    eventually_chainLevelConfig_eq_expField, eventually_analyticAt_chainLandauConfig]
    with P hT hid han n j
  obtain ⟨φ₁, φ₁', φ₂, hT⟩ := hT n j (j.is_le.trans n.le_succ)
  obtain ⟨g₁, g₁', g₁₀, g₂, hS⟩ :=
    P.exists_hasBlochVertexSymbolsAlong_bareLevelCentralMap n j j.is_le
  simp only [levelCentralOperator_eq_configFamily]
  exact ⟨_, _, _, P.hasVertexSymbolsAlong_chainLevelConfigFamily _ hT
    (hid n j (j.is_le.trans n.le_succ)) (fun m ↦ (han n m).1) (fun m ↦ (han n m).2) hS
    fun m ↦ (P.analyticAt_bareMapFamily_levelCentralMapAt n m j j.is_le).contDiffAt⟩

/-- **The vertices of the form `Γ` of a step have symbols along the chain** (Supplement
`S-sec:symbols`, "Symbols"; Core `thm:unit-lattice`(iii): the form of the unit lattice is analytic
in the configuration near `1`): in the regime, for every step `n + 1` and level `j ≤ n`, the
vertices of first and second order of `B ↦ Γ(U(B))` at the plane waves of the labels have fibres
on the cells of `T^{(n+1)}` (`levelStarChart`) which are, on the tori of the chain of large side,
functions of the momenta alone, periodic and continuous off their singular points
(`HasVertexSymbolsAlong`).  `Γ(U(B))` is the bare form `G(z) = Γ(e^{iz})` at the logarithm
`z = Φ(B)` of `U(B)` (`levelGammaOperator_eq_configFamily`,
`eventually_towerConfig_chainLandauConfig_eq_expField`), analytic at `0` on the tori which admit
the step (`eventually_analyticAt_bareMapFamily_levelGammaAt`), so the chain rule
(`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`) gives the symbols from those of the
Taylor coefficients of `Φ` (`eventually_exists_hasTaylorSymbolsAlong_chainLogField`) and of the
vertices of `G` (`eventually_exists_hasBlochVertexSymbolsAlong_bareLevelGamma`). -/
theorem eventually_exists_hasVertexSymbolsAlong_levelGammaOperator [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.levelStarChart n m j j.is_le)
        (fun m ↦ P.levelStarChart n m j j.is_le)
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).starBonds)
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).starBonds)
        (fun m _ ↦ P.levelGammaOperator n m j) s₁ s₁' s₂ := by
  filter_upwards [eventually_exists_hasTaylorSymbolsAlong_chainLogField,
    eventually_towerConfig_chainLandauConfig_eq_expField, eventually_analyticAt_chainLogField,
    eventually_chainLogField_zero, eventually_exists_hasBlochVertexSymbolsAlong_bareLevelGamma,
    eventually_analyticAt_bareMapFamily_levelGammaAt] with P hT hid han h0 hS hC n j
  obtain ⟨φ₁, φ₁', φ₂, hT⟩ := hT n
  obtain ⟨g₁, g₁', g₁₀, g₂, hS⟩ := hS n j
  refine ⟨_, _, _, hS.hasVertexSymbolsAlong_comp hT ?_ ?_
    (Eventually.of_forall fun m ↦ (han n m).contDiffAt) (Eventually.of_forall (h0 n))⟩
  · filter_upwards [hid n] with m hm _
    filter_upwards [hm] with B hB
    rw [levelGammaOperator_eq_configFamily, configFamily, hB]
    rfl
  · filter_upwards [hC n j j.is_le] with m hm _
    exact hm.contDiffAt

end ZeroCouplingSetting

end CoreLean.WilsonLoop
