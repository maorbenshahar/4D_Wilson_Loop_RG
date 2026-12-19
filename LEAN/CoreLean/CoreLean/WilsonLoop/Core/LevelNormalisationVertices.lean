import CoreLean.WilsonLoop.Core.BlockAverageAnalytic
import CoreLean.WilsonLoop.Core.LevelBlockOperators
import CoreLean.WilsonLoop.Core.LevelCoordinateCharts
import CoreLean.WilsonLoop.Core.LevelLogTaylorSymbols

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

* `unitCentralMap hG r L V T`: `ν ↦ (L q_c(V) ν(c))_c` on the `ℓ²` functions on a set `T` of bonds
  of the block lattice; `UnitFormData.centralMap` is its value at the data.
* `ZeroCouplingSetting.levelCentralMapAt`, `ZeroCouplingSetting.levelGammaAt`: the map of the
  central bonds at a configuration of `T^{(j)}`, and the form `Γ` at a fine configuration.

## Main statements

* `ZeroCouplingSetting.eventually_exists_hasVertexSymbolsAlong_levelCentralOperator`,
  `ZeroCouplingSetting.eventually_exists_hasVertexSymbolsAlong_levelGammaOperator`: **the vertices
  of `L q(U(B))` and of `Γ(U(B))` have symbols along the chain**.

## The gaps (sorried)

* `ZeroCouplingSetting.exists_hasBlochVertexSymbolsAlong_bareLevelCentralMap`: the vertices of the
  bare map `z ↦ L q(e^{iz})` at the Bloch waves have symbols.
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

/-! ### The map of the central bonds at a configuration -/

section Central

variable {G : GaugeGroup N} (hG : G.LieInput) (r : ℝ) (L : ℕ) {m : ℕ} [NeZero (L * m)]

/-- **The map of the central bonds at a configuration** (Core `def:unit-average`(ii),
`lem:unit-average-bond`): `ν ↦ (L q_c(V) ν(c))_c` on the `ℓ²` functions on a set `T` of bonds of
the block lattice, `L q_c` the real linear maps of `𝔤` (`unitQcLie`).  The map of the central bonds
of data of the form is its value at their average and their coarse bonds
(`UnitFormData.centralMap_eq_unitCentralMap`). -/
def unitCentralMap (V : Config N (L * m)) (T : Finset (Fin 4 × Site m)) :
    Module.End ℝ (PiLp 2 fun _ : T ↦ LieSpace hG) :=
  (WithLp.linearEquiv 2 ℝ (T → LieSpace hG)).symm.conj
    (LinearMap.pi fun c : T ↦ unitQcLie hG r L V c.1 ∘ₗ LinearMap.proj c)

@[simp]
theorem unitCentralMap_apply (V : Config N (L * m)) (T : Finset (Fin 4 × Site m))
    (f : PiLp 2 fun _ : T ↦ LieSpace hG) (c : T) :
    (unitCentralMap hG r L V T f).ofLp c = unitQcLie hG r L V c.1 (f.ofLp c) :=
  rfl

/-- The map of the central bonds of data is `unitCentralMap` at their average and coarse bonds. -/
theorem UnitFormData.centralMap_eq_unitCentralMap [NeZero N] (d : UnitFormData N L m) :
    d.centralMap hG = unitCentralMap hG d.r L d.config d.sets.coarse :=
  rfl

variable {hG r L}

/-- **The map of the central bonds is analytic in the configuration near `1`** (Core
`lem:unit-average-bond`(i); `analyticAt_smul_unitQc_comp`): for odd `L` and `0 < r ≤ 1`, along a
family of configurations `V(p)` real analytic at `p₀` with `V(p₀) = 1`, `p ↦ L q(V(p))` is real
analytic at `p₀`.  The maps `L q_c` are holomorphic along the holomorphic families through `1`,
whose loops are trivial (`Config.avgLoopsLtAt_one`), hence real analytic along the real families
(`Config.analyticAt_comp_of_forall_analyticAt`). -/
theorem analyticAt_unitCentralMap (hr : 0 < r) (hr₁ : r ≤ 1) (hL : Odd L) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → Config N (L * m)} {p₀ : E}
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1)
    (T : Finset (Fin 4 × Site m)) :
    AnalyticAt ℝ (fun p ↦ LinearMap.toContinuousLinearMap (unitCentralMap hG r L (V p) T)) p₀ := by
  refine analyticAt_toContinuousLinearMap_iff.2 fun f ↦ ?_
  have h : AnalyticAt ℝ (fun p (c : T) ↦ unitQcLie hG r L (V p) c.1 (f.ofLp c)) p₀ :=
    analyticAt_pi_iff.2 fun c ↦ by
      have hq : AnalyticAt ℝ (fun p ↦ ((L : ℂ) • unitQc r L (V p) c.1) (LieSpace.val (f.ofLp c)))
          p₀ :=
        Config.analyticAt_comp_of_forall_analyticAt (U := V)
          (F := fun W ↦ ((L : ℂ) • unitQc r L W c.1) (LieSpace.val (f.ofLp c)))
          (fun W X₀ hW hW₀ ↦ (analyticAt_smul_unitQc_comp hL hr₁ hW
            (by rw [hW₀, h1]; exact Config.avgLoopsLtAt_one hr)).clm_apply analyticAt_const) hV
      exact ((LieSpace.proj hG).toContinuousLinearMap.analyticAt _).comp hq
  exact (((PiLp.continuousLinearEquiv 2 ℝ fun _ : T ↦ LieSpace hG).symm.analyticAt _).comp
    h).congr (Eventually.of_forall fun _ ↦ rfl)

end Central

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

/-- **The form `Γ` of the step `j + 1` at a fine configuration `V`**, read on the lattice `T^{(0)}`
of the tower: the form `Γ` of the data of the step at `V`, read on the fine lattice of the torus
(`UnitFormData.starGamma`, `levelUnitData`).  The form `Γ` of the step along `U(B)` is its value at
the fine configuration `U(B)` (`levelGammaOperator_eq_configFamily`). -/
def levelGammaAt (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦
      LieSpace G.lieInput_of_compactSpace) :=
  (P.levelUnitData n m j hj (V.cast (P.chainScales n m).size_eq_nn.symm)).starGamma
    G.lieInput_of_compactSpace

/-- **The form `Γ` of a step is a function of the fine configuration** (`levelGammaAt`, read on
the lattice `T^{(0)}` of the tower, `towerConfig`). -/
theorem levelGammaOperator_eq_configFamily (n m : ℕ) (j : Fin (n + 1)) :
    P.levelGammaOperator n m j = configFamily (P.chainLandauConfig n m)
      fun U ↦ P.levelGammaAt n m j j.is_le (P.towerConfig n m U) := by
  funext B
  rw [configFamily, levelGammaAt, towerConfig, Config.cast_cast, Config.cast_rfl]
  rfl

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

/-! ### The gaps -/

/-- **The vertices of the bare map of the central bonds at the Bloch waves of the top lattice have
symbols** (Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local
operators the fibre of each operator at `U = 1` is its infinite-volume symbol";
`S-eq:vertex-symbols`): for every step `n + 1` and level `j ≤ n`, the family of the maps of the
central bonds `L q(e^{iz})` at the configurations `e^{iz}` of the lattice `T^{(j)}`
(`bareMapFamily`, `levelCentralMapAt`), read in the chart of the bonds `𝖼(𝕋)` of `T^{(j+1)}`
(`levelCoarseChart`) and in that of the bonds of `T^{(j)}` (`towerBondChart`) by the cells of
`T^{(n+1)}`, has symbols of its vertices at the Bloch waves (`HasBlochVertexSymbolsAlong`).

The planned proof is that of the steps `Q̃(e^{iz})` of the averages: `L q_c(V)` at the bond `c` of
`T^{(j+1)}` is the derivative of the logarithm of the relative average over the block of the
central bond of `c` (Core `lem:unit-average-bond`), a function of the configuration on the bonds of
that block alone, the same function on all the tori larger than the block.  So `z ↦ L q(e^{iz})` is
a bond-local stencil of `T^{(j)}` (`IsBondLocalStencil`) followed by the decimation `y ↦ L y`, as
the bare step, and the symbols of its vertices at the Bloch waves are trigonometric polynomials (the
decimated analogue of `hasBlochVertexSymbolsAlong_of_isBondLocalStencil`).

**Sorried**: the locality of `L q_c` in the configuration and the symbols of the decimated stencils
are not yet in the library. -/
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
  sorry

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
of the fibres of the factors and of their vertices (`IsTwistedIntertwiningMap.blochFibre_comp`,
the derivative `-A⁻¹ A' A⁻¹` of an inverse), so their symbols are those of the factors.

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
    eventually_towerConfig_chainLandauConfig_eq_expField, eventually_analyticAt_chainLandauConfig,
    eventually_exists_hasBlochVertexSymbolsAlong_bareLevelGamma,
    eventually_analyticAt_bareMapFamily_levelGammaAt] with P hT hid han hS hC n j
  obtain ⟨φ₁, φ₁', φ₂, hT⟩ := hT n
  obtain ⟨g₁, g₁', g₁₀, g₂, hS⟩ := hS n j
  refine ⟨_, _, _, hS.hasVertexSymbolsAlong_comp hT ?_ ?_
    (Eventually.of_forall fun m ↦ (P.analyticAt_chainLogField (han n m).1 (han n m).2).contDiffAt)
    (Eventually.of_forall fun m ↦ P.chainLogField_zero (han n m).1)⟩
  · filter_upwards [hid n] with m hm _
    filter_upwards [hm] with B hB
    rw [levelGammaOperator_eq_configFamily, configFamily, hB]
    rfl
  · filter_upwards [hC n j j.is_le] with m hm _
    exact hm.contDiffAt

end ZeroCouplingSetting

end CoreLean.WilsonLoop
