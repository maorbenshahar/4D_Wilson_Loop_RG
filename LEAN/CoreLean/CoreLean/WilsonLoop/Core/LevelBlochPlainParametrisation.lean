module

public import CoreLean.WilsonLoop.Core.ConstraintJacobian
public import CoreLean.WilsonLoop.Core.GaugeFixedParametrisation
public import CoreLean.WilsonLoop.Core.LevelBlochGaugeFixing
public import CoreLean.WilsonLoop.Core.LevelBlochParametrisation
public import CoreLean.WilsonLoop.Core.LevelBlochPlainSetting
public import CoreLean.WilsonLoop.Core.LevelOperatorsCast
public import CoreLean.WilsonLoop.Core.StepGammaCosets
public import CoreLean.WilsonLoop.Core.StepHessianBridge
public import CoreLean.WilsonLoop.Core.LevelCurrents
public import CoreLean.WilsonLoop.Core.LevelLandauInvertible
public import CoreLean.WilsonLoop.Core.LevelUnitGaugeAverage
public import CoreLean.WilsonLoop.Core.LevelUnitLattice
public import CoreLean.WilsonLoop.Core.OneLoopFactorComparison
public import CoreLean.WilsonLoop.Core.UnitGaugeFixingMap

/-!
# The plain parametrisation of the blocks of the step: the open steps

Supplement `S-prop:current-terms`(b) computes the Jacobian of the constraint of the step `j + 1`
in the plain setting `(D̄_j, Δ_j, L Q^{pl}, restriction, D̄_{j+1})`, on the Bloch blocks of the
cosets `𝒪 ≠ ℤp` (`S-sec:symbols`, "Cosets").  The maps of this setting on a block are
`LevelBlochPlainSetting`'s; the identities among them which hold on the whole torus are proved
there.  This file states, near `B = 0` at the fields `U(B)` of the window
(`windowConfig`), the steps of the source which involve the field:

* the plain constraint is covariant, `M_O D̄_{j,O} = L² D̄_{j+1,O} P'_O`
  (`eventually_levelBlochPlainStep_comp_levelBlochGaugeAction_windowConfig`; Core
  `prop:relative-average`(iv));
* the plain and the relative constraints differ by coarse gauge directions
  (`eventually_levelBlochStep_sub_levelBlochPlainStep_mem_range_windowConfig`; Core
  `prop:relative-average`(iii), `Q^{pl} = Q - D̄ Λ`);
* the block `(L q)_O` of the map of the central bonds is invertible
  (`eventually_bijective_levelBlochCentralMap_windowConfig`), so that the plain constraint is onto
  on the block;
* the parametrisation `𝒫_O` and the axial gauge fixing `A_O` give `Γ^{(j)}(U, 0)_O` up to the
  normalisations (`eventually_exists_isGaugeFixedParametrisation_levelBlochPlainParametrisation`;
  `S-lem:top-representation`);
* the axial gauge fixing has the constant norm `|A_O D̄_{j,O} ω| = L^{-j} |ω|` on the residual
  gauge parameters (`eventually_norm_levelBlochAxialGaugeFixing_levelBlochGaugeAction_windowConfig`;
  "the axial slice has the Faddeev–Popov determinant one").

These are sorried; with the identities of `LevelBlochPlainSetting` they give the plain
parametrisation of the blocks (`eventually_exists_hasBlochPlainParametrisation_windowConfig`, in
`CurrentTermDeterminant`).  The file also holds the blocks `Γ^{(j)}(U, 0)_O`
(`levelBlochStepGamma`) and `(L q)_O` (`levelBlochCentralMap`), and the facts on the data of the
levels at a gauge field (`valForm1L2_levelCurrent`, `gaugeInvariantHessian_levelUnitData`), moved
from `CurrentTermDeterminant`.

## Main definitions

* `ZeroCouplingSetting.levelBlochStepGamma`, `ZeroCouplingSetting.levelBlochCentralMap`: the
  blocks of `Γ^{(j)}(U, 0)` and of the central map `L q`.

## References

* Supplement `S-prop:current-terms` (step (b)), `S-lem:top-representation`, `S-sec:symbols`
  ("Cosets").
* Core `prop:relative-average`(iii), (iv), `def:unit-average`, `eq:unit-gauge-fixing`.
-/

@[expose] public section

open Filter Finset Function Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The data of the levels at a gauge field -/

variable {P} in
/-- **The real current of a level reads back as the current of its data** at a gauge field with
values in `G`, whose current has its values in `𝔤` (`current_mem_lie_of_isGField`). -/
theorem valForm1L2_levelCurrent {n m j : ℕ} (hj : j ≤ n) {U : Config N (P.chainScales n m).size}
    (hU : LatticeKappa.IsGField G U) :
    LieSpace.valForm1L2 _ _ (P.levelCurrent n m j hj U) = (P.levelUnitData n m j hj U).J := by
  refine LieSpace.valForm1L2_projForm1L2_of_mem fun μ x ↦ ?_
  rw [levelUnitData_J]
  exact current_mem_lie_of_isGField _ (by simp) ((LatticeKappa.isGField_cast _).2 hU) μ x

variable {P} in
/-- **The real `h` of the data of a level is the `h` of the chain, transported** (Supplement
`S-eq:gauge-invariant-hessian`): the fine lattice of the data of the level `j`
(`SequenceAverages.N0 (levelSeq n m j hj)`) and the lattice `T^{(0)}` of upstream's tower on which
`chainGaugeInvariantHessian` is built (`levelSize n m 0`) are the fine lattice of the torus, with
sizes equal only propositionally (`levelSize_zero_eq_N0_levelSeq`), and `h` at the configuration of
the data is `h(U)` conjugated by the transport of the `𝔤`-valued forms
(`gaugeInvariantHessian_cast`). -/
theorem gaugeInvariantHessian_levelUnitData {n m j : ℕ} (hj : j ≤ n)
    (U : Config N (P.chainScales n m).size) :
    gaugeInvariantHessian G.lieInput_of_compactSpace (P.levelUnitData n m j hj U).U =
      (LieSpace.castForm1L2 G.lieInput_of_compactSpace
          (P.levelSize_zero_eq_N0_levelSeq n m j hj)).toLinearEquiv.conj
        (P.chainGaugeInvariantHessian n m U) := by
  rw [levelUnitData_U, chainGaugeInvariantHessian, towerConfig, ← gaugeInvariantHessian_cast,
    Config.cast_cast]
  -- the two sides differ only in the size `N0 (levelUnitData …).S = N0 (levelSeq …)`
  -- (`levelUnitData_S`), which holds by definition
  rfl


/-! ### The blocks of the operators of the step -/

/-- **The block `Γ^{(j)}(U, 0)_O`** of the operator of the form of the step `j + 1` at the current
`0` (`UnitFormData.stepGamma`) on the functions of the coset `O` on the star bonds, the operator of
the Gaussian integral of `levelStepBlochLogNormalisation`. -/
abbrev levelBlochStepGamma (n m j : ℕ) (hj : j ≤ n) {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :=
  Representation.blochBlockMap ((P.levelUnitData n m j hj U).sets.starRep
      (isTranslationInvariant_sets_torusUnitData _ U) φ (LieSpace G.lieInput_of_compactSpace))
    ((P.levelUnitData n m j hj U).sets.starRep
      (isTranslationInvariant_sets_torusUnitData _ U) φ (LieSpace G.lieInput_of_compactSpace))
    ψ₀ ((P.levelUnitData n m j hj U).stepGamma G.lieInput_of_compactSpace 0) O

/-- **The block `(L q)_O` of the map of the central bonds** of the step `j + 1`
(`UnitFormData.centralMap`) on the functions of the coset `O` on the bonds `𝖼'`, whose determinant
is the Jacobian of the constraint in `levelStepBlochLogNormalisation`. -/
abbrev levelBlochCentralMap (n m j : ℕ) (hj : j ≤ n) {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :=
  Representation.blochBlockMap ((P.levelUnitData n m j hj U).sets.coarseRep
      (isTranslationInvariant_sets_torusUnitData _ U) φ (LieSpace G.lieInput_of_compactSpace))
    ((P.levelUnitData n m j hj U).sets.coarseRep
      (isTranslationInvariant_sets_torusUnitData _ U) φ (LieSpace G.lieInput_of_compactSpace))
    ψ₀ ((P.levelUnitData n m j hj U).centralMap G.lieInput_of_compactSpace) O

/-! ### The open steps near `B = 0` -/

/-- **The plain constraint is covariant on the block** (Core `prop:relative-average`(iv): the
plain average is covariant, `Q^{pl} D λ = D̄ (λ|_{T^{(j+1)}})`; Supplement
`S-prop:current-terms`(b)): in the regime, on every torus of the chain, at every level `j ≤ n`,
every label `q` of `T^{(n+1)}` and every coset `𝒪 ≠ ℤp` of `q`, near `B = 0`,
`M_O D̄_{j,O} = L² D̄_{j+1,O} P'_O`, the factor `L²` being that of the normalisation `L² Q` of the
steps of the levels (`levelPlainStep`).

The covariance holds on the whole torus (Core `prop:relative-average`(iv); upstream's
`RelativeAverage.Qpl_D` on a good loop), and passes to the block as `D̄_j`, `D̄_{j+1}` commute
with `T_p` near `B = 0` (`eventually_isKerIntertwining_chainLevelOperators_chainLandauConfig`) and
`P'` does (`isKerIntertwining_levelRestriction`). -/
theorem eventually_levelBlochPlainStep_comp_levelBlochGaugeAction_windowConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0,
            P.levelBlochPlainStep n m j hj (planeWave q) O (P.windowConfig n m q B) ∘ₗ
                P.levelBlochGaugeAction n m (P.towerTranslationHom n m) (planeWave q)
                  (P.windowConfig n m q B) j O =
              (((P.chainScales n m).L : ℝ) ^ 2 •
                  P.levelBlochGaugeAction n m (P.towerTranslationHom n m) (planeWave q)
                    (P.windowConfig n m q B) (j + 1) O) ∘ₗ
                P.levelBlochRestriction n m j hj (planeWave q) O := by
  have _ := @eventually_isKerIntertwining_chainLevelOperators_chainLandauConfig.{0}
  have _ := @isKerIntertwining_levelRestriction
  sorry

/-- **The plain and the relative constraints differ by coarse gauge directions on the block**
(Core `prop:relative-average`(iii): `Q^{pl} = Q - D̄ Λ`; Supplement `S-sec:symbols` (ii)): in the
regime, on every torus of the chain, at every level `j ≤ n`, every label `q` of `T^{(n+1)}` and
every coset `𝒪 ≠ ℤp` of `q`, near `B = 0`, `Q̃_{j,O} x - M_O x ∈ ran D̄_{j+1,O}` for every `x`.

On the whole torus this is `RelativeAverage.two_linear_parts`, with `Q^{pl}` the derivative of the
plain average (`unitConstraint`) and `Q̃_j` the step of the level, read on the averages of the pair
(`eventually_surjective_seqComp_chainLevelStep_chainLandauConfig`). -/
theorem eventually_levelBlochStep_sub_levelBlochPlainStep_mem_range_windowConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0, ∀ x,
            P.levelBlochStep n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O x -
              P.levelBlochPlainStep n m j hj (planeWave q) O (P.windowConfig n m q B) x ∈
              LinearMap.range (P.levelBlochGaugeAction n m (P.towerTranslationHom n m)
                (planeWave q) (P.windowConfig n m q B) (j + 1) O) := by
  have _ := @RelativeAverage.two_linear_parts
  have _ := @unitConstraint
  have _ := @eventually_surjective_seqComp_chainLevelStep_chainLandauConfig
  sorry

/-- **The block `(L q)_O` of the map of the central bonds is invertible near `B = 0`**
(Supplement `S-sec:symbols`, "Cosets": the plain constraint is onto on the block): in the regime,
on every torus of the chain, at every level `j ≤ n`, every label `q` of `T^{(n+1)}` and every
coset `𝒪 ≠ ℤp` of `q`, the block `(L q)_O` (`levelBlochCentralMap`) is bijective near `B = 0`.

At `B = 0` the average is trivial and `L q = L⁻³` (`UnitFormData.centralMap_eq_smul_one`); near
`B = 0` the map commutes with `T_p` (`UnitFormData.isKerIntertwining_centralMap`) and depends
continuously on `B`. -/
theorem eventually_bijective_levelBlochCentralMap_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0,
            Bijective (P.levelBlochCentralMap n m j hj (P.levelTranslationHom n m j) (planeWave q)
              (P.windowConfig n m q B) O) := by
  have _ := @UnitFormData.centralMap_eq_smul_one
  have _ := @UnitFormData.isKerIntertwining_centralMap.{0}
  sorry

/-- **The top representation on the block** (Supplement `S-lem:top-representation`,
`S-prop:current-terms`(b): "`⟨B', Δ^{(k)}(U, 0) B'⟩ = ⟨B', Δ_k B'⟩ + 𝐆^{(2)}(B')`"; Core
`def:unit-average`(iii), `eq:unit-gauge-fixing`): in the regime, on every torus of the chain, at
every level `j ≤ n`, every label `q` of `T^{(n+1)}` and every coset `𝒪 ≠ ℤp` of `q`, there are
normalisations `s > 0` and `t ≠ 0` such that near `B = 0` the parametrisation `𝒫_O` and the
axial gauge fixing `t A_O` are a gauge-fixed parametrisation of the plain constraint `M_O` with
the operator `s Γ^{(j)}(U, 0)_O` (`IsGaugeFixedParametrisation`).  The normalisations relate the
units of the unit lattice of the step to those of the level `j`.

The parts: `𝒫_O` is injective
(`adjoint_levelBlochStarInclusion_comp_levelBlochPlainParametrisation`) with range `ker M_O`
(`levelPlainStep_comp_levelPlainParametrisation`, at a real average, and the dimensions of the
blocks); `t A_O D̄_{j,O}` is bijective on `ker P'_O`
(`eventually_norm_levelBlochAxialGaugeFixing_levelBlochGaugeAction_windowConfig`); and
`s Γ_O = 𝒫_Oᵀ (Δ_{j,O} + t² A_Oᵀ A_O) 𝒫_O`: the first term of the form at the current `0`
(`stepUnitForm`, `stepUnitForm_zero`) is the level form `Δ_j` through the bridges between the
complex operators of the step and the real ones of the chain
(`PairConcrete.Data.gaugeParameter_valForm1L2`, …, `gaugeInvariantHessian_levelUnitData`,
`hessianDifference_cast`), and the gauge-fixing form `𝐆^{(2)}` (`unitGaugeForm`, all the sites of
`T^{(j+1)}` by `gaugeSites_torusUnitData`) is `|A B'|²` where the transports preserve `𝔤`
(`unitGaugeForm_valForm1L2_self`, `exists_unitTransportsPreserveLie_of_regularField`); the blocks
of the composites are the composites of the blocks (`PairConcrete.Data.Transport.stepG1_eq`, …). -/
theorem eventually_exists_isGaugeFixedParametrisation_levelBlochPlainParametrisation
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∃ s t : ℝ, 0 < s ∧ t ≠ 0 ∧ ∀ᶠ B in 𝓝 0,
            IsGaugeFixedParametrisation
              (V := LinearMap.ker (P.levelBlochRestriction n m j hj (planeWave q) O))
              (P.levelBlochGaugeAction n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O)
              (P.levelBlochForm n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O)
              (P.levelBlochPlainStep n m j hj (planeWave q) O (P.windowConfig n m q B))
              (P.levelBlochRestriction n m j hj (planeWave q) O)
              (P.levelBlochPlainParametrisation n m j hj (planeWave q) O (P.windowConfig n m q B))
              (t • P.levelBlochAxialGaugeFixing n m j hj (planeWave q) O (P.windowConfig n m q B))
              (s • P.levelBlochStepGamma n m j hj (P.levelTranslationHom n m j) (planeWave q)
                (P.windowConfig n m q B) O) := by
  have _ := @unitProjLie
  have _ := @stepUnitForm_zero
  -- the complex and the real operators of the step, and their transport to the level
  have _ := @PairConcrete.Data.gaugeParameter_valForm1L2
  have _ := @PairConcrete.Data.gaugeProjection_valForm1L2
  have _ := @PairConcrete.Data.piF1_gaugeInvariantHessian_valForm1L2
  have _ := @PairConcrete.Data.piF1_hessianDifference_valForm1L2
  have _ := @eventually_isGField_levelLandauConfig
  have _ := @gaugeInvariantHessian_levelUnitData
  have _ := @hessianDifference_cast
  have _ := @gaugeSites_torusUnitData
  -- the blocks of the composites are the composites of the blocks
  have _ := @PairConcrete.Data.Transport.compress_gaugeInvariantHessian_map
  have _ := @PairConcrete.Data.Transport.stepG1_eq
  have _ := @PairConcrete.Data.Transport.stepH1_eq
  -- `𝐆^{(2)} = |A B'|²` where the transports preserve `𝔤`
  have _ := @unitGaugeForm_valForm1L2_self
  have _ := @exists_unitTransportsPreserveLie_of_regularField
  -- the parametrisation solves the plain constraint
  have _ := @levelPlainStep_comp_levelPlainParametrisation
  have _ := @adjoint_levelBlochStarInclusion_comp_levelBlochPlainParametrisation
  sorry

/-- **The axial gauge fixing has constant norm on the residual gauge parameters of the block**
(Supplement `S-prop:current-terms`(b): "the gauge directions of `Δ_k` are the `ω` which vanish at
the sites of `T^{(k+1)}` … the axial slice has the Faddeev–Popov determinant one"): in the regime,
on every torus of the chain, at every level `j ≤ n`, every label `q` of `T^{(n+1)}` and every
coset `𝒪 ≠ ℤp` of `q`, near `B = 0`, `|A_O D̄_{j,O} ω| = L^{-j} |ω|` for `ω ∈ ker P'_O`, `L^j` the
spacing of the level.

`A D̄_j ω` is the gauge fixing of the unit lattice at `D_{L^j} ω`
(`levelGaugeFixingMap_chainLevelGaugeAction`), whose norm on the gauge parameters which vanish at
the centres is `L^{-j} |ω|` at a block-regular field
(`norm_unitGaugeFixingMap_covariantDerivative_sq_of_centre_eq_zero`,
`eventually_isBlockRegular_levelUnitData_windowConfig`); on the block, the maps commute with `T_p`
(`isKerIntertwining_levelGaugeFixingMap`, `isKerIntertwining_levelRestriction`), and the values
of the axial gauge fixing vanish at the centres, so that the projection onto `ker P'_O` does not
change them. -/
theorem eventually_norm_levelBlochAxialGaugeFixing_levelBlochGaugeAction_windowConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0,
            ∀ ω ∈ LinearMap.ker (P.levelBlochRestriction n m j hj (planeWave q) O),
              ‖P.levelBlochAxialGaugeFixing n m j hj (planeWave q) O (P.windowConfig n m q B)
                  (P.levelBlochGaugeAction n m (P.towerTranslationHom n m) (planeWave q)
                    (P.windowConfig n m q B) j O ω)‖ = ((L : ℝ) ^ j)⁻¹ * ‖ω‖ := by
  have _ := @levelGaugeFixingMap_chainLevelGaugeAction
  have _ := @norm_unitGaugeFixingMap_covariantDerivative_sq_of_centre_eq_zero
  have _ := @eventually_isBlockRegular_levelUnitData_windowConfig
  have _ := @isKerIntertwining_levelGaugeFixingMap.{0}
  have _ := @LieSpace.norm_extendL2.{0, 0}
  sorry

end ZeroCouplingSetting

end CoreLean.WilsonLoop
