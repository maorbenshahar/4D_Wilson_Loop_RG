import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
import CoreLean.WilsonLoop.Core.LevelCoordinateCharts
import CoreLean.WilsonLoop.Core.LevelFormOperators
import CoreLean.WilsonLoop.Core.UnitGaugeFixingMap
import CoreLean.WilsonLoop.Core.UnitMapsLatticeSymm

/-!
# The symbol of the gauge-fixing term of the form of a level at `U = 1`

The gauge-fixing term `𝐆^{(2)}(B) = Σ_{y ∈ ys} Σ_{x ≠ y} |B̃(y, x) B|²` of the form of the unit
lattice (Core `eq:unit-gauge-fixing`, `unitGaugeForm`) is the square of the norm of the gauge-fixing
map `A : B ↦ (B̃(y, x) B)_{y, x}` (`unitGaugeFixingMap`) where the transports preserve `𝔤`
(`unitGaugeForm_valForm1L2`), so its operator is `M_gauge = Aᵀ A`
(`reFormL2Operator_unitGaugeForm`).

At `U = 1` the transports of the blocks are the means of the path sums (`unitTransportLin_oneC`),
which preserve `𝔤`, and the sites of `𝐆^{(2)}` are all the sites of `T^{(j+1)}`
(`gaugeSites_torusUnitData`).  The gauge-fixing map of the level `j` at `U = 1`, its values read on
the pairs `(x, y)` of a non-central point of a block and a site of the level `j + 1` of the tower
(`levelGaugeFixingMapOne`), commutes with the translations of the top lattice `T^{(n+1)}`
(`isIntertwiningMap_levelGaugeFixingMapOne`): on the forms it is the pull-back along the
translation by `L ψ a` (`valForm1L2_bondTranslationRep`), which the transports carry to the
translation of the sites by `ψ a` (`unitTransportLin_pullback_translation`).  So the fibres of
`M_gauge(1) = Aᵀ A` have the symbol `σ(p)^* σ(p)`, with the symbol `σ` of `A`
(`HasFibreSymbol.adjoint_comp`), continuous and periodic with `σ`
(`exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormGauge_one`).

## Main definitions

* `ZeroCouplingSetting.levelGaugeFixingMapOne`: the gauge-fixing map of the level `j` at `U = 1`.

## Main statements

* `reFormL2Operator_unitGaugeForm`: `M_gauge = Aᵀ A` where the transports preserve `𝔤`.
* `ZeroCouplingSetting.levelReFormOperatorAt_unitFormGauge_one`: `M_gauge(1) = Aᵀ A` on the level.
* `ZeroCouplingSetting.isIntertwiningMap_levelGaugeFixingMapOne`: `A` commutes with the
  translations of `T^{(n+1)}`.
* `ZeroCouplingSetting.exists_hasFibreSymbol_extend_levelGaugeFixingMapOne`: the fibres of `A`
  have a continuous periodic symbol (**sorried**).
* `ZeroCouplingSetting.exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormGauge_one`: the
  fibres of `M_gauge(1)` have a continuous periodic symbol.

## References

* Core `def:unit-form`(i), `eq:unit-gauge-fixing`; Supplement (`BALABAN_SUPPLEMENT.tex`)
  `S-sec:symbols` ("Symbols").
-/

open Filter AddAction Representation

open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.GaugeGroup.LieSpace

/-- **The Gram operator does not see an isometry of the target**: `(e A)ᵀ (e A) = Aᵀ A` for a
linear isometric equivalence `e`. -/
theorem _root_.LinearIsometryEquiv.adjoint_comp_self_toLinearMap_comp {𝕜 E F F' : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [NormedAddCommGroup F']
    [InnerProductSpace 𝕜 F'] [FiniteDimensional 𝕜 F'] (e : F ≃ₗᵢ[𝕜] F') (A : E →ₗ[𝕜] F) :
    (e.toLinearEquiv.toLinearMap ∘ₗ A).adjoint ∘ₗ (e.toLinearEquiv.toLinearMap ∘ₗ A) =
      A.adjoint ∘ₗ A := by
  rw [LinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
  ext x
  simp

/-- **The trivial configuration is fixed by the maps of the bonds**: `T(1) = 1`. -/
@[simp]
theorem _root_.CoreLean.AverageHolo.act_one_config {N n : ℕ} [NeZero n] (T : Bond n → Bond n) :
    AverageHolo.act T (1 : Config N n) = 1 := by
  funext μ x
  simp [AverageHolo.act, Config.val]

section Generic

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  {V : Config N (L * m)} {ys : Finset (Site m)}

/-- **`M_gauge = Aᵀ A`** (Core `eq:unit-gauge-fixing`): where the transports of the blocks preserve
`𝔤`, the operator of the real part of the gauge-fixing form `𝐆^{(2)}` on the `𝔤`-valued `ℓ²`
`1`-forms (`reFormL2Operator`) is the Gram operator of the gauge-fixing map `A`
(`unitGaugeForm_valForm1L2`). -/
theorem reFormL2Operator_unitGaugeForm (hV : UnitTransportsPreserveLie G L V ys) :
    reFormL2Operator hG (unitGaugeForm L V ys) =
      (unitGaugeFixingMap hG L V ys).adjoint ∘ₗ unitGaugeFixingMap hG L V ys :=
  LinearMap.ext fun f ↦ ext_inner_right ℝ fun f' ↦ by
    rw [inner_reFormL2Operator_apply, unitGaugeForm_valForm1L2 hG hV, Complex.ofReal_re,
      LinearMap.comp_apply, LinearMap.adjoint_inner_left]

end Generic

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

namespace ZeroCouplingSetting

open scoped LevelAction TowerAction LieSpace LinearMap.ModuleTopology

variable (P : ZeroCouplingSetting G L)

/-- The pairs `(y, x)` of the gauge-fixing map of the level `j`, a site `y` of `T^{(j+1)}` and a
non-central point `x` of its block, read as pairs `(x, y)` with `y` a site of the level `j + 1` of
the tower (`Scales.cellNum_eq_nn`). -/
def levelGaugePairEquiv (n m j : ℕ) (hj : j ≤ n) :
    ↥(Finset.univ : Finset (Site ((P.chainScales n m).cellNum (j + 1)))) ×
        ↥(blockPtsNonCentre L) ≃ ↥(blockPtsNonCentre L) × Site (P.levelSize n m (j + 1)) :=
  ((Equiv.subtypeUnivEquiv Finset.mem_univ).prodCongr (Equiv.refl _)).trans <|
    (Equiv.prodComm _ _).trans <| (Equiv.refl _).prodCongr <|
      Site.castEquiv (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj)))

/-- **The gauge-fixing map of the level `j` at `U = 1`** (Core `def:unit-form`(i),
`eq:unit-gauge-fixing`): the gauge-fixing map `A` of the unit lattice of the step `j + 1` at the
trivial configuration, on all the sites of `T^{(j+1)}` (`unitGaugeFixingMap`), its values read on
the pairs `(x, y)` of a non-central point of a block and a site of the level `j + 1` of the tower
(`levelGaugePairEquiv`). -/
def levelGaugeFixingMapOne (n m j : ℕ) (hj : j ≤ n) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace
        (↥(blockPtsNonCentre L) × Site (P.levelSize n m (j + 1))) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ _
      (P.levelGaugePairEquiv n m j hj)).toLinearEquiv.toLinearMap ∘ₗ
    unitGaugeFixingMap G.lieInput_of_compactSpace (P.chainScales n m).L 1 Finset.univ

/-- The value of the gauge-fixing map of the level at `U = 1` at a pair `(x, y)`:
`proj B̃(1; y, x) B`, with `y` read on `T^{(j+1)}`. -/
theorem ofLp_levelGaugeFixingMapOne_apply (n m j : ℕ) (hj : j ≤ n)
    (f : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)))
    (x : ↥(blockPtsNonCentre L)) (y : Site (P.levelSize n m (j + 1))) :
    (P.levelGaugeFixingMapOne n m j hj f).ofLp (x, y) =
      LieSpace.proj G.lieInput_of_compactSpace (unitTransportLin (P.chainScales n m).L 1
        (y.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm)
        (x : blockPts L) (LieSpace.valForm1L2 G.lieInput_of_compactSpace _ f)) :=
  rfl

/-- **`M_gauge(1) = Aᵀ A`** (Core `eq:unit-gauge-fixing` at `U = 1`): the operator of the real part
of the gauge-fixing term of the form of the level `j` at the trivial configuration is the Gram
operator of the gauge-fixing map of the level (`reFormL2Operator_unitGaugeForm`): the configuration
of the data is `1` (`config_levelUnitData_one`), whose transports preserve `𝔤`
(`unitTransportsPreserveLie_oneC`), and the sites of `𝐆^{(2)}` are all the sites
(`gaugeSites_torusUnitData`); the relabelling of the pairs is an isometry. -/
theorem levelReFormOperatorAt_unitFormGauge_one (n m j : ℕ) (hj : j ≤ n) :
    P.levelReFormOperatorAt unitFormGauge n m j hj 1 =
      (P.levelGaugeFixingMapOne n m j hj).adjoint ∘ₗ P.levelGaugeFixingMapOne n m j hj := by
  have hs : (P.levelUnitData n m j hj 1).gaugeSites = Finset.univ := gaugeSites_torusUnitData ..
  rw [levelReFormOperatorAt_def, levelUnitDataAt, Config.cast_one, unitFormGauge,
    P.config_levelUnitData_one n m j hj, hs,
    reFormL2Operator_unitGaugeForm (V := 1) _
      (unitTransportsPreserveLie_oneC G.lieInput_of_compactSpace),
    levelGaugeFixingMapOne]
  exact (LinearIsometryEquiv.adjoint_comp_self_toLinearMap_comp _ _).symm

attribute [local instance] AddAction.prodSnd in
/-- **The gauge-fixing map of the level at `U = 1` commutes with the translations of the top
lattice** (Core `def:unit-form`(i), `eq:unit-gauge-fixing`; Supplement `S-sec:symbols`,
"Symbols"): the translation by `a` of `T^{(n+1)}` acts on the `1`-forms of the fine lattice as the
pull-back along the translation by `L ψ a` (`valForm1L2_bondTranslationRep`), which the transports
of the trivial configuration carry to the translation of the sites of `T^{(j+1)}` by `ψ a`
(`unitTransportLin_pullback_translation`), read on the level `j + 1` of the tower as the
translation by `ψ_{j+1} a` (`cast_towerTranslationHom_succ`). -/
theorem isIntertwiningMap_levelGaugeFixingMapOne (n m j : ℕ) (hj : j ≤ n) :
    (translationL2 ℝ (LieSpace G.lieInput_of_compactSpace)
      (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelFineSize n m j))).IsIntertwiningMap
      (translationL2 ℝ (LieSpace G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1)))
        (↥(blockPtsNonCentre L) × Site (P.levelSize n m (j + 1))))
      (P.levelGaugeFixingMapOne n m j hj) := by
  refine ⟨fun g f ↦ ?_⟩
  ext ⟨x, y⟩ : 1
  have hR : (P.levelGaugeFixingMapOne n m j hj f).ofLp (Multiplicative.toAdd g +ᵥ (x, y)) =
      LieSpace.proj G.lieInput_of_compactSpace (unitTransportLin (P.chainScales n m).L 1
        (P.levelTranslationHom n m j (Multiplicative.toAdd g) +
          y.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm)
        (x : blockPts L) (LieSpace.valForm1L2 G.lieInput_of_compactSpace _ f)) := by
    rw [show Multiplicative.toAdd g +ᵥ (x, y) =
      (x, P.towerTranslationHom n m (j + 1) (Multiplicative.toAdd g) + y) from rfl,
      ofLp_levelGaugeFixingMapOne_apply, Site.cast_add, P.cast_towerTranslationHom_succ hj]
  have hL := valForm1L2_bondTranslationRep (P.levelFineSiteHom n m j) (g := g) rfl 1 f
  have hT := unitTransportLin_pullback_translation (L := (P.chainScales n m).L) (1 : Config N _)
    (P.levelTranslationHom n m j (Multiplicative.toAdd g))
    (y.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm)
    (x : blockPts L) (LieSpace.valForm1L2 G.lieInput_of_compactSpace _ f)
  rw [AverageHolo.act_one_config] at hT
  rw [translationL2_apply, hR, ofLp_levelGaugeFixingMapOne_apply]
  exact congrArg _ ((congrArg _ hL).trans (hT.trans (congrArg
    (fun z ↦ unitTransportLin (P.chainScales n m).L 1 z (x : blockPts L) _) (add_comm _ _))))

attribute [local instance] AddAction.prodSnd in
/-- **The fibres of the gauge-fixing map of the level at `U = 1` have a continuous symbol along the
chain** (Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local
operators the fibre of each operator at `U = 1` is its infinite-volume symbol"): for every step
`n + 1` and level `j ≤ n`, the fibres of the complex extension of `A(1)`
(`levelGaugeFixingMapOne`), from the cells of `T^{(n+1)}` in the bonds of the fine lattice
(`levelBondChart`) to the cells of `T^{(n+1)}` in the pairs `(x, y)` (the chart `towerChart` of
the level `j + 1` of the tower, on the second factor), are on the tori of the chain of large side a
function of the momentum alone, continuous and periodic.

**Sorried.**  The planned proof: at `U = 1` the transport `B̃(y, x)` is the mean of the sums of `B`
along the paths from `L y` to `L y + x` in the block (`unitTransportLin_oneC`), a linear map of
the values of `B` on the bonds of the box of `L y`; so `A(1)` is a decimation following a stencil
with integer shifts and constant coefficients (`eq_funLeft_comp_stencilOp_of_dependsOn`), whose
fibres have a continuous periodic symbol in the affine charts of the tower
(`levelFineSiteChart_isAffineIntChart`, `towerChart_isAffineIntChart`,
`exists_hasFibreSymbol_funLeft_comp_stencilOp`). -/
theorem exists_hasFibreSymbol_extend_levelGaugeFixingMapOne (n j : ℕ) (hj : j ≤ n) :
    ∃ σ : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ]
        (↥(blockPtsNonCentre L) × (Fin 4 → Fin (L ^ (n + 1 - (j + 1)))) → 𝔤ᶜ),
      Continuous σ ∧ MomentumPeriodic σ ∧
      HasFibreSymbol atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ (P.towerChart n m (j + 1) (Nat.succ_le_succ hj)).prodSnd _)
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelFineSize n m j))).extendHom
          (cellForm (↥(blockPtsNonCentre L) × Site (P.levelSize n m (j + 1))))
          (P.levelGaugeFixingMapOne n m j hj)) σ := by
  sorry

attribute [local instance] AddAction.prodSnd in
/-- **The fibres of `M_gauge(1)` have a continuous symbol along the chain** (Supplement
`S-sec:symbols`, "Symbols"; Core `eq:unit-gauge-fixing`): for every step `n + 1` and level
`j ≤ n`, the fibres on the cells of `T^{(n+1)}` (`levelBondChart`) of the complex extension of the
operator of the gauge-fixing term of the form of the level at `U = 1` are on the tori of the chain
of large side a function of the momentum alone, continuous and periodic: `σ(p)^* σ(p)`, with the
symbol `σ` of the gauge-fixing map `A(1)` (`levelReFormOperatorAt_unitFormGauge_one`,
`exists_hasFibreSymbol_extend_levelGaugeFixingMapOne`, `HasFibreSymbol.adjoint_comp`), which
commutes with the translations (`isIntertwiningMap_levelGaugeFixingMapOne`). -/
theorem exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormGauge_one (n j : ℕ)
    (hj : j ≤ n) :
    ∃ g : EuclideanSpace ℝ (Fin 4) →
        Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      Continuous g ∧ MomentumPeriodic g ∧
      HasFibreSymbol atTop (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelFineSize n m j))).extend
          (P.levelReFormOperatorAt unitFormGauge n m j hj 1)) g := by
  obtain ⟨σ, hσ, hσp, hs⟩ := P.exists_hasFibreSymbol_extend_levelGaugeFixingMapOne n j hj
  -- the intertwining hypotheses are given after `hs`, which fixes the actions they are stated for
  have h := HasFibreSymbol.adjoint_comp _ _ _ hs hs ?_ ?_
  rotate_left
  iterate 2 exact .of_forall fun m ↦ P.isIntertwiningMap_levelGaugeFixingMapOne n m j hj
  -- the symbol is fixed by `h`, so the claim on the operator is proved first
  refine ⟨?g, ?_, ?_, ?_⟩
  rotate_left 3
  · convert h using 2 with m
    rw [P.levelReFormOperatorAt_unitFormGauge_one n m j hj, RealForm.extendHom_self]
  · exact ((RealForm.continuous_adjoint _ _).comp hσ).linearMap_comp hσ
  · exact hσp.comp fun s ↦ _ ∘ₗ s

end ZeroCouplingSetting

end CoreLean.WilsonLoop
