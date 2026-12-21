import CoreLean.WilsonLoop.Core.BareFamilyCovariance
import CoreLean.WilsonLoop.Core.BlochVertexFamilyLinear
import CoreLean.WilsonLoop.Core.ExpFieldChart
import CoreLean.WilsonLoop.Core.LevelBlockOperators
import CoreLean.WilsonLoop.Core.LevelCoordinateCharts
import CoreLean.WilsonLoop.Core.LevelLandauAnalytic
import CoreLean.WilsonLoop.Core.LevelLogTaylorSymbols
import CoreLean.WilsonLoop.Core.LevelNormalisationCovariance
import CoreLean.WilsonLoop.Core.ReFormL2OperatorLinear
import CoreLean.WilsonLoop.Core.SmallPlaquettesNhds
import CoreLean.WilsonLoop.Core.StarGammaFactor
import CoreLean.WilsonLoop.Core.StencilBlochVertices
import CoreLean.WilsonLoop.Core.TowerChartAffine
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
* `ZeroCouplingSetting.levelStarProjAt`, `ZeroCouplingSetting.levelFormOperatorAt`: the factors
  `C` (the `𝔤`-valued `1`-forms of the fine lattice read on the star bonds) and `M_Δ` (the
  operator of `Re Δ^{(j)}`) of `Γ = Cᵀ M_Δ C`.
* `ZeroCouplingSetting.levelFormSumOperatorAt`: the operator `M_β` of the sum `β` of the terms of
  `Δ^{(j)}`.
* `ZeroCouplingSetting.towerFieldRep`, `ZeroCouplingSetting.levelFineBondRep`: the translations of
  the top lattice on the fields and on the `ℓ²` `1`-forms of the fine lattice.

## Main statements

* `ZeroCouplingSetting.levelGammaAt_eq_adjoint_comp`: `Γ = Cᵀ M_Δ C` at a fine configuration
  where the average of the data is real, `M_Δ` the operator of `Re Δ`.
* `ZeroCouplingSetting.levelFormOperatorAt_eq`,
  `ZeroCouplingSetting.bareMapFamily_levelFormOperatorAt`: `M_Δ = ½(M_β + M_βᵀ)`, and so for the
  bare families.
* `ZeroCouplingSetting.exists_hasBlochVertexSymbolsAlong_bareLevelCentralMap`: the vertices of the
  bare map `z ↦ L q(e^{iz})` at the Bloch waves have symbols: it is a decimated bond-local stencil.
* `ZeroCouplingSetting.eventually_exists_hasVertexSymbolsAlong_levelCentralOperator`,
  `ZeroCouplingSetting.eventually_exists_hasVertexSymbolsAlong_levelGammaOperator`: **the vertices
  of `L q(U(B))` and of `Γ(U(B))` have symbols along the chain**.

* `ZeroCouplingSetting.eventually_isRealUnitAverage_levelUnitDataAt_expField`: the average of the
  data at `e^{iz}` is real and invertible for `z` near `0`, the plaquettes of `e^{iz}` being small.
* `ZeroCouplingSetting.levelFormSumOperatorAt_eq`,
  `ZeroCouplingSetting.bareMapFamily_levelFormSumOperatorAt`: `M_β = M_block - 2 M_current +
  M_gauge`, the operators of the terms of `Δ^{(j)}`, and so for the bare families.
* `ZeroCouplingSetting.isCovariantNear_bareLevelStarProjAt`: the bare map `C` is covariant near
  `0` under the translations of the top lattice, for every setting and torus.
* `ZeroCouplingSetting.eventually_exists_isBlochVertexFamilyAlong_bareLevelStarProjAt`: the bare
  map `z ↦ C(e^{iz})` is a Bloch vertex family.
* `ZeroCouplingSetting.eventually_exists_isBlochVertexFamilyAlong_bareLevelFormSumOperatorAt`: so
  is `z ↦ M_β(e^{iz})`, by the rules for differences, real multiples and sums.
* `ZeroCouplingSetting.eventually_exists_isBlochVertexFamilyAlong_bareLevelFormOperatorAt`: so is
  `z ↦ M_Δ(e^{iz}) = ½(M_β + M_βᵀ)`, by the rules for sums, transposes and real multiples.
* `ZeroCouplingSetting.eventually_exists_hasBlochVertexSymbolsAlong_bareLevelGamma`: the vertices
  of the bare form `z ↦ Γ(e^{iz})` at the Bloch waves have symbols, by the rules for adjoints and
  composites of Bloch vertex families (`IsBlochVertexFamilyAlong.adjoint`,
  `IsBlochVertexFamilyAlong.comp`) applied to `Γ = Cᵀ M_Δ C` near `0`.

## The gaps (sorried)

* `ZeroCouplingSetting.levelStarProjAt_translate`: `C` is covariant at the gauge fields.
* `ZeroCouplingSetting.eventually_contDiffAt_bareLevelStarProjAt`: the bare map `C` is of class
  `C²` at `0`.
* `ZeroCouplingSetting.exists_blochVertexSymbols_bareLevelStarProjAt`: the symbols of the fibres of
  `C` at `0` and of its vertices at the Bloch waves.
* `ZeroCouplingSetting.eventually_exists_isBlochVertexFamilyAlong_bareLevelBlockFormOperatorAt`,
  `ZeroCouplingSetting.eventually_exists_isBlochVertexFamilyAlong_bareLevelCurrentFormOperatorAt`,
  `ZeroCouplingSetting.eventually_exists_isBlochVertexFamilyAlong_bareLevelGaugeFormOperatorAt`:
  the bare operators of the three terms of `Δ^{(j)}` are Bloch vertex families in the affine
  charts of the tower.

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

/-- **The map `C` of the star bonds of the step `j + 1` at a fine configuration `V`**: the map
`C` of the data of the step at `V` (`levelUnitDataAt`), from the `𝔤`-valued `ℓ²` functions on the
star bonds `𝖻^*(𝕋)` to the `𝔤`-valued `ℓ²` `1`-forms of `T^{(j)}` (`lieFormProj`). -/
irreducible_def levelStarProjAt (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    LieSpace.L2 G.lieInput_of_compactSpace (P.levelSets n m j hj).starBonds →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace
        (Fin 4 × Site (P.levelFineSize n m j)) :=
  lieFormProj G.lieInput_of_compactSpace (P.levelUnitDataAt n m j hj V).proj
    (P.levelSets n m j hj).starBonds

/-- **The operator `M_Δ` of the step `j + 1` at a fine configuration `V`**: the operator of the
real part `Re Δ^{(j)}` of the form of the unit lattice of the data of the step at `V` on the
`𝔤`-valued `ℓ²` `1`-forms of `T^{(j)}` (`reFormL2Operator`). -/
irreducible_def levelFormOperatorAt (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace
      (Fin 4 × Site (P.levelFineSize n m j))) :=
  reFormL2Operator G.lieInput_of_compactSpace
    (unitForm G.lieInput_of_compactSpace (P.levelUnitDataAt n m j hj V))

/-- **The operator `M_β` of the sum of the terms of `Δ^{(j)}`** at a fine configuration `V`: the
operator of the real part of the form `β` of the data of the step at `V` (`unitFormSum`), whose
symmetrisation is `Δ^{(j)}`, on the `𝔤`-valued `ℓ²` `1`-forms of `T^{(j)}`; it is
`M_block - 2 M_current + M_gauge` (`UnitFormData.reFormL2Operator_unitFormSum`). -/
irreducible_def levelFormSumOperatorAt (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace
      (Fin 4 × Site (P.levelFineSize n m j))) :=
  reFormL2Operator G.lieInput_of_compactSpace
    (unitFormSum G.lieInput_of_compactSpace (P.levelUnitDataAt n m j hj V))

/-- **`M_Δ = ½(M_β + M_βᵀ)`** (Core `def:unit-form`(ii)): the operator of the form of the step is
the symmetrisation of that of the sum of its terms (`UnitFormData.reFormL2Operator_unitForm`). -/
theorem levelFormOperatorAt_eq (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    P.levelFormOperatorAt n m j hj V = (2 : ℝ)⁻¹ • (P.levelFormSumOperatorAt n m j hj V +
      (P.levelFormSumOperatorAt n m j hj V).adjoint) := by
  rw [levelFormOperatorAt_def, levelFormSumOperatorAt_def, UnitFormData.reFormL2Operator_unitForm]

/-- **The bare family of `M_Δ` is `½(M_β + M_βᵀ)`** (`levelFormOperatorAt_eq`): the family
`z ↦ M_Δ(e^{iz})` is a real linear combination of the family `z ↦ M_β(e^{iz})` and of its
transpose, to which the rules of the Bloch vertex families for sums, real multiples and
transposes apply. -/
theorem bareMapFamily_levelFormOperatorAt (n m j : ℕ) (hj : j ≤ n) :
    bareMapFamily G.lieInput_of_compactSpace (P.levelFormOperatorAt n m j hj) = fun z ↦
      (2 : ℝ)⁻¹ • (bareMapFamily G.lieInput_of_compactSpace (P.levelFormSumOperatorAt n m j hj) z +
        ContinuousLinearMap.adjoint
          (bareMapFamily G.lieInput_of_compactSpace (P.levelFormSumOperatorAt n m j hj) z)) := by
  funext z
  simp only [bareMapFamily, levelFormOperatorAt_eq, map_smul, map_add,
    LinearMap.adjoint_toContinuousLinearMap]

/-- **The operator `M_block` of the first term of `Δ^{(j)}`** at a fine configuration `V`: the
operator of the real part of the form `(B, B') ↦ ⟨B, ((Q G₁ Q^*)⁻¹ - 𝖺) B'⟩` of the data of the
step at `V` (`unitFormBlock`) on the `𝔤`-valued `ℓ²` `1`-forms of `T^{(j)}`. -/
irreducible_def levelBlockFormOperatorAt (n m j : ℕ) (hj : j ≤ n)
    (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace
      (Fin 4 × Site (P.levelFineSize n m j))) :=
  reFormL2Operator G.lieInput_of_compactSpace
    (unitFormBlock G.lieInput_of_compactSpace (P.levelUnitDataAt n m j hj V))

/-- **The operator `M_current` of the second term of `Δ^{(j)}`** at a fine configuration `V`: the
operator of the real part of the form `(B, B') ↦ ⟨H₁ h C̃^{(2)}(B, B'), 𝐉⟩` of the data of the
step at `V` (`unitFormCurrent`). -/
irreducible_def levelCurrentFormOperatorAt (n m j : ℕ) (hj : j ≤ n)
    (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace
      (Fin 4 × Site (P.levelFineSize n m j))) :=
  reFormL2Operator G.lieInput_of_compactSpace
    (unitFormCurrent G.lieInput_of_compactSpace (P.levelUnitDataAt n m j hj V))

/-- **The operator `M_gauge` of the gauge-fixing term `𝐆^{(2)}` of `Δ^{(j)}`** at a fine
configuration `V`: the operator of the real part of the gauge-fixing form of the data of the step
at `V` (`unitGaugeForm`, Core `eq:unit-gauge-fixing`). -/
irreducible_def levelGaugeFormOperatorAt (n m j : ℕ) (hj : j ≤ n)
    (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace
      (Fin 4 × Site (P.levelFineSize n m j))) :=
  reFormL2Operator G.lieInput_of_compactSpace
    (unitGaugeForm _ (P.levelUnitDataAt n m j hj V).config
      (P.levelUnitDataAt n m j hj V).gaugeSites)

/-- **`M_β = M_block - 2 M_current + M_gauge`** (Core `eq:unit-form`): the operator of the sum of
the terms of `Δ^{(j)}` is the sum of the operators of the terms
(`UnitFormData.reFormL2Operator_unitFormSum`). -/
theorem levelFormSumOperatorAt_eq (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    P.levelFormSumOperatorAt n m j hj V = P.levelBlockFormOperatorAt n m j hj V -
      (2 : ℝ) • P.levelCurrentFormOperatorAt n m j hj V +
        P.levelGaugeFormOperatorAt n m j hj V := by
  rw [levelFormSumOperatorAt_def, levelBlockFormOperatorAt_def, levelCurrentFormOperatorAt_def,
    levelGaugeFormOperatorAt_def, UnitFormData.reFormL2Operator_unitFormSum]

/-- **The bare family of `M_β` is `M_block - 2 M_current + M_gauge`**
(`levelFormSumOperatorAt_eq`): the family `z ↦ M_β(e^{iz})` is a real linear combination of the
bare families of the terms, to which the rules of the Bloch vertex families for sums, differences
and real multiples apply. -/
theorem bareMapFamily_levelFormSumOperatorAt (n m j : ℕ) (hj : j ≤ n) :
    bareMapFamily G.lieInput_of_compactSpace (P.levelFormSumOperatorAt n m j hj) = fun z ↦
      bareMapFamily G.lieInput_of_compactSpace (P.levelBlockFormOperatorAt n m j hj) z -
        (2 : ℝ) •
          bareMapFamily G.lieInput_of_compactSpace (P.levelCurrentFormOperatorAt n m j hj) z +
        bareMapFamily G.lieInput_of_compactSpace (P.levelGaugeFormOperatorAt n m j hj) z := by
  funext z
  simp only [bareMapFamily, levelFormSumOperatorAt_eq, map_add, map_sub, map_smul]

/-- **The form `Γ` of a step at a fine configuration is `Cᵀ M_Δ C`** (Core `def:unit-walks`(iii),
`Γ = C^* Δ^{(j)} C`) where the average of the data of the step is real and invertible: the map `C`
of the star bonds of the data (`levelStarProjAt`), the operator of `Re Δ^{(j)}` on the
`𝔤`-valued `ℓ²` `1`-forms of `T^{(j)}` (`levelFormOperatorAt`), and the transpose of `C`
(`UnitFormData.starGamma_eq_adjoint_comp`).  It writes the bare form `z ↦ Γ(e^{iz})` as a
composite of families of maps of `ℓ²` spaces of fields, to which the rules of the symbols of the
vertices of composites and transposes apply. -/
theorem levelGammaAt_eq_adjoint_comp (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0))
    (hV : IsRealUnitAverage G P.r (P.chainScales n m).L (P.levelUnitDataAt n m j hj V).config
      (P.levelSets n m j hj).coarse) :
    P.levelGammaAt n m j hj V = (P.levelStarProjAt n m j hj V).adjoint ∘ₗ
      P.levelFormOperatorAt n m j hj V ∘ₗ P.levelStarProjAt n m j hj V := by
  rw [levelStarProjAt_def, levelFormOperatorAt_def]
  exact UnitFormData.starGamma_eq_adjoint_comp G.lieInput_of_compactSpace _ hV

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

/-! ### The factors of `Γ`

The bare form `z ↦ Γ(e^{iz})` is, near `z = 0`, the composite `Cᵀ M_Δ C` of the bare families of
the map `C` of the star bonds and of the operator `M_Δ` of `Re Δ^{(j)}`
(`levelGammaAt_eq_adjoint_comp`, at the configurations `e^{iz}` where the average of the data is
real, `eventually_isRealUnitAverage_levelUnitDataAt_expField`).  Each factor is a Bloch vertex
family (`IsBlochVertexFamilyAlong`): it is covariant under the translations of `T^{(n+1)}` and of
class `C²` at `0`, its value at `0` has a fibre symbol, and its vertices at the Bloch waves have
symbols.  The rules for composites and transposes then give the symbols of `Γ`. -/

/-- **The average of the data of the step at `e^{iz}` is real and invertible for `z` near `0`**
(Core `prop:unit-linearising`(iv), `lem:unit-average-bond`): for every step `n + 1` and level
`j ≤ n`, on the tori of the chain which admit the step, the average `M^j(e^{iz})` of the data of
the step at the configuration `e^{iz}` of the fine lattice is a real invertible average at the
bonds `𝖼(𝕋)` for `z` near `0`.  The configurations `e^{iz}` tend to `1` as `z → 0`, so their
plaquettes are small (`Filter.Tendsto.eventually_hasSmallPlaquettes`), where the average of the
data of a step is real and invertible (`DomainSeq.exists_isRealUnitAverage_stepData`; the data of
the step on the torus are those of the torus sequence, `torusUnitData_eq_stepData`). -/
theorem eventually_isRealUnitAverage_levelUnitDataAt_expField (n : ℕ) (j : Fin (n + 1)) :
    ∀ᶠ m in atTop, ∀ᶠ z in 𝓝 0,
      IsRealUnitAverage G P.r (P.chainScales n m).L
        (P.levelUnitDataAt n m j j.is_le (expField G.lieInput_of_compactSpace 1 z).toConfig).config
        (P.levelSets n m j j.is_le).coarse := by
  filter_upwards [Scales.eventually_admitsStep_torusChain (L := L) (hL := P.odd_L)
    (h3 := P.three_le_L) (n := n) (e := P.e)] with m hm
  obtain ⟨β, hβ, hreal⟩ := DomainSeq.exists_isRealUnitAverage_stepData (N := N) P.isLogRadius
    G.lieInput_of_compactSpace (P.chainScales n m).L
  have hU : Tendsto (fun z ↦ (expField G.lieInput_of_compactSpace 1 z).cast
      (P.chainScales n m).size_eq_nn.symm) (𝓝 0) (𝓝 1) := by
    have h := ((GField.continuous_cast (P.chainScales n m).size_eq_nn.symm).comp
      (continuous_expField G.lieInput_of_compactSpace 1)).tendsto 0
    rwa [Function.comp_apply, expField_zero, GField.cast_one] at h
  filter_upwards [hU.eventually_hasSmallPlaquettes (P.levelTorus n m j j.is_le) j hβ] with z hz
  have hK : P.K.Fits (P.levelTorus n m j j.is_le) := P.fitsBlock_of_admitsStep hm _
  rw [levelUnitDataAt, ← GField.toConfig_cast]
  exact hreal rfl (P.levelTorus n m j j.is_le) hK.two_mul_L_le (Nat.succ_le_succ j.is_le) _ hβ.le
    le_rfl hz _

/-- **The map `C` of the star bonds is covariant at the gauge fields** (Core
`thm:unit-lattice`(iv); Supplement `S-sec:symbols`, "Cosets": "every operator above is a
translation-covariant function of the background"): for every step `n + 1`, level `j ≤ n`, torus
`𝕋_m` of the chain and translation `g` of `T^{(n+1)}`, at a fine configuration `V` with values in
`G`, `C(θ_{-ψ_0 g} V) = σ(g) C(V) ρ(g)⁻¹` (`IsGaugeTranslationCovariant`), `ρ` the translations
of the star bonds (`levelStarRep`) and `σ` those of the bonds of `T^{(j)}` (`levelFineBondRep`).

**Sorried.**  The planned proof: the translate `θ_{-ψ_0 g} V` is the lift of the translation by
`ψ_{j+1} g` (`translate_neg_fineTranslationHom_eq_act`), at which the data of the step are the
translate of the data (`isTranslate_torusUnitData_liftTranslation`), whose projections `C` are
conjugate by the pull-back of the forms along the translation (`UnitFormData.proj_formPullback`),
the translation of the forms (`LatticeSymm.formPullback_translation`); on the bonds of `T^{(j)}`
these are the translations `levelBondRep` of the level `j` of the tower, read along
`N_j = L N_{j+1}` as `levelFineBondRep` (`isIntertwiningMap_castForm1L2_levelBondRep`). -/
theorem levelStarProjAt_translate (n m j : ℕ) (hj : j ≤ n) :
    IsGaugeTranslationCovariant G (P.towerTranslationHom n m 0)
      (P.levelStarRep n m j hj (P.levelTranslationHom n m j)) (P.levelFineBondRep n m j)
      (P.levelStarProjAt n m j hj) := by
  -- `levelFineBondRep` is the representation `levelBondRep` of the level `j` of the tower
  have _ := @isIntertwiningMap_castForm1L2_levelBondRep
  have _ := @translate_neg_fineTranslationHom_eq_act
  have _ := @isTranslate_torusUnitData_liftTranslation
  have _ := @UnitFormData.proj_formPullback
  have _ := @LatticeSymm.formPullback_translation
  sorry

/-- **The bare map `C` of the star bonds is covariant near `0`** (Core `thm:unit-lattice`(iv);
Supplement `S-sec:symbols`, "Symbols"): for every setting, step `n + 1`, level `j ≤ n` and torus
`𝕋_m` of the chain, the family `z ↦ C(e^{iz})` is covariant near `0` under the translations of
`T^{(n+1)}` on the fields of `T^{(0)}`, the star bonds and the bonds of `T^{(j)}`: `C` is
covariant at the gauge fields (`levelStarProjAt_translate`), and the configurations `e^{iz}` are
gauge fields (`IsGaugeTranslationCovariant.isCovariantNear_bareMapFamily`). -/
theorem isCovariantNear_bareLevelStarProjAt (n m : ℕ) (j : Fin (n + 1)) :
    (P.towerFieldRep n m 0).IsCovariantNear
      (P.levelStarRep n m j j.is_le (P.levelTranslationHom n m j)) (P.levelFineBondRep n m j)
      (bareMapFamily G.lieInput_of_compactSpace (P.levelStarProjAt n m j j.is_le)) 0 :=
  (P.levelStarProjAt_translate n m j j.is_le).isCovariantNear_bareMapFamily _ _

/-- **The bare map `C` of the star bonds is of class `C²` at `0`** (Core `thm:unit-lattice`(iii),
`lem:unit-average-bond`(i): the data of the step are analytic in the configuration near `1`): in
the regime, for every step `n + 1` and level `j ≤ n`, on the tori of the chain of large side, the
family `z ↦ C(e^{iz})` is of class `C²` at `0`.

**Sorried.**  The planned proof: as for `Γ` (`eventually_analyticAt_starGamma_levelUnitData`), from
the analyticity of the data of the step at the configurations near `1`
(`analyticAt_unitRealForm_levelUnitData`). -/
theorem eventually_contDiffAt_bareLevelStarProjAt [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∀ᶠ m in atTop,
      ContDiffAt ℝ 2
        (bareMapFamily G.lieInput_of_compactSpace (P.levelStarProjAt n m j j.is_le)) 0 := by
  have _ := @analyticAt_unitRealForm_levelUnitData.{0}
  have _ := @eventually_analyticAt_starGamma_levelUnitData.{0}
  sorry

/-- **The symbols of the bare map `C` of the star bonds** (Supplement `S-sec:symbols`, "Symbols",
`S-eq:vertex-symbols`): in the regime, for every step `n + 1` and level `j ≤ n`, the fibres of the
complex extension of `C(1)` from the star bonds (`levelStarChart`) to the bonds of `T^{(j)}`
(`levelBondChart`) have a symbol, and the vertices of `z ↦ C(e^{iz})` at the Bloch waves of the
top lattice (`towerBondChart`) have symbols.  `C` is local in the configuration (the transports of
the averages), so its symbols are those of a stencil.  The symbols of the transpose `Cᵀ` in `Γ`
are read from these at the conjugate values of the cell, the matrix adjoints in `𝔤^c`
(`GaugeGroup.LieSpace.coe_realForm_conjₛₗ_apply`).

**Sorried.** -/
theorem exists_blochVertexSymbols_bareLevelStarProjAt [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
        (fun m q' _ ↦ blochFibre (P.levelStarChart n m j j.is_le) (P.levelBondChart n m j j.is_le)
          (planeWave q') ((cellForm (P.levelSets n m j j.is_le).starBonds).extendHom
            (cellForm (Fin 4 × Site (P.levelFineSize n m j)))
            (bareMapFamily G.lieInput_of_compactSpace (P.levelStarProjAt n m j j.is_le) 0 :
              LieSpace.L2 G.lieInput_of_compactSpace (P.levelSets n m j j.is_le).starBonds →ₗ[ℝ]
                LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)))))
        (fun p' _ ↦ s.f₀ p') ∧
      HasBlochVertexSymbolsAlong atTop (fun m ↦ P.levelStarChart n m j j.is_le)
        (fun m ↦ P.levelBondChart n m j j.is_le) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).starBonds)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
          LieSpace.realForm G.lieInput_of_compactSpace)
        (fun m _ ↦ bareMapFamily G.lieInput_of_compactSpace (P.levelStarProjAt n m j j.is_le))
        s.g₁ s.g₁' s.g₁₀ s.g₂ := by
  -- the conjugate values `ū` in the symbols of `Cᵀ` are the matrix adjoints `uᴴ` in `𝔤^c`
  have _ := @GaugeGroup.LieSpace.coe_realForm_conjₛₗ_apply
  sorry

/-- **The bare map `C` of the star bonds is a Bloch vertex family** (`IsBlochVertexFamilyAlong`):
the translations complexify (`RealForm.isComplexification_translation`,
`isComplexification_starRep`, `isComplexification_bondTranslationRep`), and the covariance, the
smoothness and the symbols are `isCovariantNear_bareLevelStarProjAt`,
`eventually_contDiffAt_bareLevelStarProjAt` and `exists_blochVertexSymbols_bareLevelStarProjAt`. -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelStarProjAt [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.levelStarChart n m j j.is_le)
        (fun m ↦ P.levelBondChart n m j j.is_le) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (P.levelSets n m j j.is_le).starBonds)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
          LieSpace.realForm G.lieInput_of_compactSpace)
        (fun m ↦ P.towerFieldRep n m 0)
        (fun m ↦ P.levelStarRep n m j j.is_le (P.levelTranslationHom n m j))
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ ↦ bareMapFamily G.lieInput_of_compactSpace (P.levelStarProjAt n m j j.is_le))
        s := by
  filter_upwards [eventually_contDiffAt_bareLevelStarProjAt,
    exists_blochVertexSymbols_bareLevelStarProjAt] with P hP hs n j
  obtain ⟨s, h₀, h⟩ := hs n j
  exact ⟨s,
    { isComplexification_left m := (P.levelSets n m j j.is_le).isComplexification_starRep
        (P.isTranslationInvariant_levelSets n m j j.is_le) (P.levelTranslationHom n m j) _
      isComplexification_right m :=
        isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) _
      isCovariantNear := .of_forall fun m _ ↦ P.isCovariantNear_bareLevelStarProjAt n m j
      contDiffAt := (hP n j).mono fun _ h _ ↦ h
      symbol_zero := h₀
      isComplexification_field _ := RealForm.isComplexification_translation _ _ _
      hasBlochVertexSymbols := h }⟩

/-! ### The terms of `M_β` -/

/-- **The first term `(Q G₁ Q^*)⁻¹ - 𝖺` of `Δ^{(j)}` is a Bloch vertex family** (Core
`eq:unit-form`, `thm:unit-lattice`(iii),(iv); Supplement `S-sec:symbols`, "Symbols",
`S-eq:vertex-symbols`): in the regime, for every step `n + 1` and level `j ≤ n`, the family
`z ↦ M(e^{iz})` of the operators of the term at the configurations `e^{iz}` of the fine lattice
(`bareMapFamily`), read in the charts of the bonds of `T^{(j)}` (`levelBondChart`) and in that of
the bonds of the fine lattice (`towerBondChart`) by the cells of `T^{(n+1)}`, is a Bloch vertex
family (`IsBlochVertexFamilyAlong`): it is covariant near `0` under the translations of `T^{(n+1)}`,
of class `C²` at `0`, the fibres of its value at `0` have a symbol, and its vertices at the Bloch
waves have symbols.

**Sorried.** The planned proof stays in the charts of the tower, whose cells are affine over those
of the levels (`towerBondChart_isAffineIntOver`), with the translations of `T^{(n+1)}` throughout.
The covariance: the data at the translate of a configuration are the translate of the data
(`isTranslate_torusUnitData_liftTranslation`), and the term is the pull-back of the same term at the
translate along the translation of the forms (`LatticeSymm.formPullback_translation`), an isometry,
by `unitFormBlock_apply_map`, as in the proof of `unitForm_torusUnitData_liftTranslation` through
`unitForm_apply_map`. `UnitFormData.IsTranslate` carries only the form `Δ`: the pull-back identities
of the three terms are to be stated once (a `unitFormSum` version of
`unitForm_torusUnitData_liftTranslation`), and that of `Δ` derived from them. The smoothness and the
symbols: the averages `Q`, the embedding of the unit lattice into the layers and the pairing of the
layers are decimated bond-local stencils in the configuration, whose vertices at the Bloch waves
have the symbols of the stencils
(`hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil`); `G₁`, analytic in the
configuration near `1` (`analyticAt_G1_levelUnitData`), and `(Q G₁ Q^*)⁻¹` are inverses of operators
of the old sequence (`IsBlochVertexFamilyAlong.inverse`), whose symbols at `0` are read off the
operators of the sequence at `U = 1` (`IsBlochVertexFamilyAlong.withSymbolZero`); the composites
follow the Leibniz rule (`IsBlochVertexFamilyAlong.comp`) and the constant `𝖺` the rule for
constants (`IsBlochVertexFamilyAlong.add_const`). -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelBlockFormOperatorAt
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.levelBondChart n m j j.is_le)
        (fun m ↦ P.levelBondChart n m j j.is_le) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
          LieSpace.realForm G.lieInput_of_compactSpace)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ ↦
          bareMapFamily G.lieInput_of_compactSpace (P.levelBlockFormOperatorAt n m j j.is_le))
        s := by
  -- the covariance: the data at the translate are the translate of the data
  have _ := @isTranslate_torusUnitData_liftTranslation
  have _ := @LatticeSymm.formPullback_translation
  have _ := @unitForm_torusUnitData_liftTranslation
  -- the charts of the tower are affine over those of the levels: the symbols of the stencils
  have _ := @ZeroCouplingSetting.towerBondChart_isAffineIntOver
  have _ := @hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil.{0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0}
  -- `G₁`, `(Q G₁ Q^*)⁻¹`: inverses, their symbols at `0`, the composites, the constant `𝖺`
  have _ := @analyticAt_G1_levelUnitData.{0}
  have _ := @IsBlochVertexFamilyAlong.inverse.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @IsBlochVertexFamilyAlong.withSymbolZero.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @IsBlochVertexFamilyAlong.add_const.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  sorry

/-- **The second term `⟨H₁ h C̃^{(2)}(·, ·), 𝐉⟩` of `Δ^{(j)}` is a Bloch vertex family** (Core
`eq:unit-form`, `thm:unit-lattice`(iii),(iv); Supplement `S-sec:symbols`, "Symbols",
`S-eq:vertex-symbols`): in the regime, for every step `n + 1` and level `j ≤ n`, the family
`z ↦ M(e^{iz})` of the operators of the term at the configurations `e^{iz}` of the fine lattice
(`bareMapFamily`), read in the charts of the bonds of `T^{(j)}` (`levelBondChart`) and in that of
the bonds of the fine lattice (`towerBondChart`) by the cells of `T^{(n+1)}`, is a Bloch vertex
family (`IsBlochVertexFamilyAlong`): it is covariant near `0` under the translations of `T^{(n+1)}`,
of class `C²` at `0`, the fibres of its value at `0` have a symbol, and its vertices at the Bloch
waves have symbols.

**Sorried.** The planned proof stays in the charts of the tower, whose cells are affine over those
of the levels (`towerBondChart_isAffineIntOver`), with the translations of `T^{(n+1)}` throughout.
The covariance: the data at the translate of a configuration are the translate of the data
(`isTranslate_torusUnitData_liftTranslation`), and the term is the pull-back of the same term at the
translate along the translation of the forms (`LatticeSymm.formPullback_translation`), an isometry,
by `unitFormCurrent_apply_map`, as in the proof of `unitForm_torusUnitData_liftTranslation` through
`unitForm_apply_map`. `UnitFormData.IsTranslate` carries only the form `Δ`: the pull-back identities
of the three terms are to be stated once (a `unitFormSum` version of
`unitForm_torusUnitData_liftTranslation`), and that of `Δ` derived from them. At `z = 0` the current
`𝐉` of the data at the trivial configuration vanishes (`current_one`), so the term vanishes at `1`
and its symbol at `0` is `0`; this is the fact that makes `β(1)` real on the real forms. The
smoothness and the
symbols: the polar form of `C̃^{(2)}`, the map `h` and the current `𝐉` are local in the
configuration, decimated bond-local stencils
(`hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil`), and `H₁` is an operator of the
old sequence built from the inverse `G₁` as in the first term; the composites follow the Leibniz
rule (`IsBlochVertexFamilyAlong.comp`). -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelCurrentFormOperatorAt
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.levelBondChart n m j j.is_le)
        (fun m ↦ P.levelBondChart n m j j.is_le) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
          LieSpace.realForm G.lieInput_of_compactSpace)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ ↦
          bareMapFamily G.lieInput_of_compactSpace (P.levelCurrentFormOperatorAt n m j j.is_le))
        s := by
  -- the covariance: the data at the translate are the translate of the data
  have _ := @isTranslate_torusUnitData_liftTranslation
  have _ := @LatticeSymm.formPullback_translation
  have _ := @unitForm_torusUnitData_liftTranslation
  -- the charts of the tower are affine over those of the levels: the symbols of the stencils
  have _ := @ZeroCouplingSetting.towerBondChart_isAffineIntOver
  have _ := @hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil.{0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0}
  -- the current vanishes at `1`: the term vanishes at `z = 0`
  have _ := @current_one
  -- `H₁` composed with the local maps
  have _ := @IsBlochVertexFamilyAlong.comp.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  sorry

/-- **The gauge-fixing term `𝐆^{(2)}` of `Δ^{(j)}` is a Bloch vertex family** (Core
`eq:unit-gauge-fixing`, `eq:unit-form`, `thm:unit-lattice`(iii),(iv); Supplement `S-sec:symbols`,
"Symbols", `S-eq:vertex-symbols`): in the regime, for every step `n + 1` and level `j ≤ n`, the
family `z ↦ M(e^{iz})` of the operators of the term at the configurations `e^{iz}` of the fine
lattice (`bareMapFamily`), read in the charts of the bonds of `T^{(j)}` (`levelBondChart`) and in
that of the bonds of the fine lattice (`towerBondChart`) by the cells of `T^{(n+1)}`, is a Bloch
vertex family (`IsBlochVertexFamilyAlong`): it is covariant near `0` under the translations of
`T^{(n+1)}`, of class `C²` at `0`, the fibres of its value at `0` have a symbol, and its vertices at
the Bloch waves have symbols.

**Sorried.** The planned proof stays in the charts of the tower, whose cells are affine over those
of the levels (`towerBondChart_isAffineIntOver`), with the translations of `T^{(n+1)}` throughout.
The covariance: the data at the translate of a configuration are the translate of the data
(`isTranslate_torusUnitData_liftTranslation`), and the term is the pull-back of the same term at the
translate along the translation of the forms (`LatticeSymm.formPullback_translation`), an isometry,
by the identity of the gauge-fixing form that `unitForm_apply_map` takes. `UnitFormData.IsTranslate`
carries only the form `Δ`: the pull-back identities of the three terms are to be stated once (a
`unitFormSum` version of `unitForm_torusUnitData_liftTranslation`), and that of `Δ` derived from
them. The smoothness and the symbols: `𝐆^{(2)}` is a sum over the sites `y` of `T^{(n+1)}` of the
squares of the transports `B̃(y, x)` along the paths of the blocks, a decimated bond-local stencil
in the configuration with analytic coefficients, whose vertices have the symbols of the stencil
(`hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil`). -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelGaugeFormOperatorAt
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.levelBondChart n m j j.is_le)
        (fun m ↦ P.levelBondChart n m j j.is_le) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
          LieSpace.realForm G.lieInput_of_compactSpace)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ ↦
          bareMapFamily G.lieInput_of_compactSpace (P.levelGaugeFormOperatorAt n m j j.is_le))
        s := by
  -- the covariance: the data at the translate are the translate of the data
  have _ := @isTranslate_torusUnitData_liftTranslation
  have _ := @LatticeSymm.formPullback_translation
  have _ := @unitForm_torusUnitData_liftTranslation
  -- the charts of the tower are affine over those of the levels: the symbols of the stencils
  have _ := @ZeroCouplingSetting.towerBondChart_isAffineIntOver
  have _ := @hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil.{0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0}
  sorry

/-- **The bare operator `M_β` is a Bloch vertex family** (`IsBlochVertexFamilyAlong`): it is
`M_block - 2 M_current + M_gauge` (`bareMapFamily_levelFormSumOperatorAt`), a real linear
combination of the Bloch vertex families of the terms of `Δ^{(j)}`
(`eventually_exists_isBlochVertexFamilyAlong_bareLevelBlockFormOperatorAt`,
`eventually_exists_isBlochVertexFamilyAlong_bareLevelCurrentFormOperatorAt`,
`eventually_exists_isBlochVertexFamilyAlong_bareLevelGaugeFormOperatorAt`) by the rules for
differences, real multiples and sums (`IsBlochVertexFamilyAlong.sub`,
`IsBlochVertexFamilyAlong.const_smul`, `IsBlochVertexFamilyAlong.add`). -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelFormSumOperatorAt
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.levelBondChart n m j j.is_le)
        (fun m ↦ P.levelBondChart n m j j.is_le) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
          LieSpace.realForm G.lieInput_of_compactSpace)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ ↦
          bareMapFamily G.lieInput_of_compactSpace (P.levelFormSumOperatorAt n m j j.is_le))
        s := by
  filter_upwards [eventually_exists_isBlochVertexFamilyAlong_bareLevelBlockFormOperatorAt,
    eventually_exists_isBlochVertexFamilyAlong_bareLevelCurrentFormOperatorAt,
    eventually_exists_isBlochVertexFamilyAlong_bareLevelGaugeFormOperatorAt] with P hB hC hg n j
  obtain ⟨_, hB⟩ := hB n j
  obtain ⟨_, hC⟩ := hC n j
  obtain ⟨_, hg⟩ := hg n j
  simp only [bareMapFamily_levelFormSumOperatorAt]
  exact ⟨_, (hB.sub (hC.const_smul 2)).add hg⟩

/-- **The bare operator `M_Δ` is a Bloch vertex family** (`IsBlochVertexFamilyAlong`): it is
`½(M_β + M_βᵀ)` (`bareMapFamily_levelFormOperatorAt`), a real multiple of the sum of a Bloch vertex
family and of its transpose
(`eventually_exists_isBlochVertexFamilyAlong_bareLevelFormSumOperatorAt`,
`IsBlochVertexFamilyAlong.add`, `IsBlochVertexFamilyAlong.adjoint`,
`IsBlochVertexFamilyAlong.const_smul`). -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelFormOperatorAt
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.levelBondChart n m j j.is_le)
        (fun m ↦ P.levelBondChart n m j j.is_le) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
          LieSpace.realForm G.lieInput_of_compactSpace)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ ↦ bareMapFamily G.lieInput_of_compactSpace (P.levelFormOperatorAt n m j j.is_le))
        s := by
  filter_upwards [eventually_exists_isBlochVertexFamilyAlong_bareLevelFormSumOperatorAt]
    with P hP n j
  obtain ⟨s, hβ⟩ := hP n j
  simp only [bareMapFamily_levelFormOperatorAt]
  exact ⟨_, (hβ.add hβ.adjoint).const_smul (2 : ℝ)⁻¹⟩

/-! ### The vertices of `Γ` -/

/-- **The vertices of the bare form `Γ` at the Bloch waves of the top lattice have symbols**
(Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): in the regime, for every step
`n + 1` and level `j ≤ n`, the family of the forms `Γ(e^{iz})` at the configurations `e^{iz}` of
the fine lattice (`bareMapFamily`, `levelGammaAt`), read in the chart of the star bonds
(`levelStarChart`) and in that of the bonds of the fine lattice (`towerBondChart`) by the cells of
`T^{(n+1)}`, has symbols of its vertices at the Bloch waves (`HasBlochVertexSymbolsAlong`).

Near `z = 0` the form is `Γ = Cᵀ M_Δ C` (`levelGammaAt_eq_adjoint_comp`, where the average is
real, `eventually_isRealUnitAverage_levelUnitDataAt_expField`), a composite of the Bloch vertex
families `C` and `M_Δ` (`eventually_exists_isBlochVertexFamilyAlong_bareLevelStarProjAt`,
`eventually_exists_isBlochVertexFamilyAlong_bareLevelFormOperatorAt`) and of the transpose of `C`:
its symbols are given by the rules for composites and transposes
(`IsBlochVertexFamilyAlong.comp`, `IsBlochVertexFamilyAlong.adjoint`), and the symbols depend only
on the germs at `0` (`HasBlochVertexSymbolsAlong.congr_of_eventuallyEq`). -/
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
  filter_upwards [eventually_exists_isBlochVertexFamilyAlong_bareLevelStarProjAt,
    eventually_exists_isBlochVertexFamilyAlong_bareLevelFormOperatorAt] with P hC hM n j
  obtain ⟨s, hs⟩ := hC n j
  obtain ⟨t, ht⟩ := hM n j
  refine ⟨_, _, _, _, (hs.adjoint.comp (ht.comp hs)).hasBlochVertexSymbols.congr_of_eventuallyEq ?_⟩
  -- near `0`, `Γ(e^{iz}) = C(e^{iz})ᵀ M_Δ(e^{iz}) C(e^{iz})`
  filter_upwards [P.eventually_isRealUnitAverage_levelUnitDataAt_expField n j] with m hm _
  filter_upwards [hm] with z hz
  refine ContinuousLinearMap.coe_injective ?_
  simp only [bareMapFamily, LinearMap.coe_toContinuousLinearMap,
    ← LinearMap.adjoint_toContinuousLinearMap, P.levelGammaAt_eq_adjoint_comp n m j j.is_le _ hz]
  rfl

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
