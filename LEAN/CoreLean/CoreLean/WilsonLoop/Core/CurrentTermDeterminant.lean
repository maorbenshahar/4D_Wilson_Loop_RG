module

public import CoreLean.WilsonLoop.Core.GaugeFixedParametrisation
public import CoreLean.WilsonLoop.Core.LevelBlochGaugeFixing
public import CoreLean.WilsonLoop.Core.LevelOperatorsCast
public import CoreLean.WilsonLoop.Core.StepGammaCosets
public import CoreLean.WilsonLoop.Core.StepHessianBridge
public import CoreLean.WilsonLoop.Core.LevelCurrents
public import CoreLean.WilsonLoop.Core.LevelLandauInvertible
public import CoreLean.WilsonLoop.Core.LevelUnitGaugeAverage
public import CoreLean.WilsonLoop.Core.LevelUnitLattice
public import CoreLean.WilsonLoop.Core.UnitGaugeFixingMap

/-!
# The term of the current as a determinant, at the levels of the chain

Supplement `S-prop:current-terms`, step (b) of its proof, on the tori of the chain.  On the
torus `𝕋_m` of the chain for the step `n + 1`, at the level `j ≤ n` and on the Bloch block `O`
of a coset `𝒪 ≠ ℤp`, the restriction of `log Z^{(j)}` to the block is that of the normalisation
of the form of the step at the current `0`, `log Z_𝒪[Δ^{(j)}(U, 0)]`
(`levelStepBlochLogNormalisation`), plus `𝓕_𝒪(U, J(U))`
(`UnitFormData.blochLogNormalisation_eq_add_currentLogDet`).  This file states the two facts on
the levels at `U(B)` which the source's step (b) adds to it:

* the form of `Γ^{(j)}(U(B), 0)` is positive definite on the blocks of the cosets `𝒪 ≠ ℤp` near
  `B = 0` (`eventually_isBlochPosDef_stepGamma_zero_levelUnitData_windowConfig`), as it is at
  `B = 0`, where it is the form of the unit lattice at `U = 1`;
* `log Z_𝒪[Δ^{(j)}(U(B), 0)] - log Z^{(j)}[h]_𝒪(U(B))` is constant near `B = 0`
  (`eventuallyConst_levelStepBlochLogNormalisation_sub_log_levelBlochOneLoopFactor`: "at `j = 0`
  the argument of `S-lem:top-representation` gives `⟨B', Δ^{(k)}(U, 0) B'⟩ = ⟨B', Δ_k B'⟩ +
  𝐆^{(2)}(B')` … the integral … is `Z^{(k)}[h]` up to a constant");

and the facts on the data of the levels at a gauge field which the identity needs: the
real current `J(U)` of the level reads back as the current of the data, and the real `h` of the
data is the `h` of the chain, transported (`valForm1L2_levelCurrent`,
`gaugeInvariantHessian_levelUnitData`; the configuration lies in `G^c` and the current is
upstream's current of the configuration, `levelUnitData_U_mem_complexified`, `levelUnitData_J` in
`Core/StepGammaCosets.lean`).

## Main definitions

* `ZeroCouplingSetting.levelStepBlochLogNormalisation`: `log Z^{(j)}_𝒪[Δ^{(j)}(U, 0)]`.
* `ZeroCouplingSetting.levelBlochStepGamma`, `ZeroCouplingSetting.levelBlochCentralMap`: the
  blocks of `Γ^{(j)}(U, 0)` and of the central map `L q`.
* `ZeroCouplingSetting.HasBlochGaugeFixedParametrisation`: `Γ^{(j)}(U, 0)_O` is the gauge-fixed
  form of the level `j` on the block, with the Jacobian `c`.
* `ZeroCouplingSetting.HasBlochConstraintJacobian`: `Γ^{(j)}(U, 0)_O = Cᵀ (Δ_{j,O} + A_Oᵀ A_O) C`
  with `A_O` the block of the gauge-fixing map of the level, and the Jacobian of the constraint
  `c`; with `C` existential, this is an identity of Jacobians.

## Main statements

* `ZeroCouplingSetting.eventually_isBlochPosDef_stepGamma_zero_levelUnitData_windowConfig`:
  the form of `Γ^{(j)}(U(B), 0)` is positive definite on the blocks of the cosets `𝒪 ≠ ℤp` near
  `B = 0`, from the regularity of these blocks in `B` (`Core/StepGammaCosets.lean`, sorried there).
* `ZeroCouplingSetting.eventually_hasBlochConstraintJacobian_windowConfig`: near `B = 0` the
  block of `Γ^{(j)}(U(B), 0)` factors through the level form and the gauge fixing with a Jacobian
  `c` of the constraint which does not depend on `B`; **sorried**.
* `ZeroCouplingSetting.eventually_exists_isGaugeFixedParametrisation_levelBlochStepGamma`: near
  `B = 0` the block of `Γ^{(j)}(U(B), 0)` is the gauge-fixed form of the level with a Jacobian
  `c` which does not depend on `B`, from the previous statement, the gauge fixing of the blocks
  (`ZeroCouplingSetting.exists_levelBlochGaugeFixing`) and the constancy of the Faddeev–Popov
  determinant (`eventually_levelBlochFaddeevPopovDet_windowConfig`).
* `eventuallyConst_levelStepBlochLogNormalisation_sub_log_levelBlochOneLoopFactor`
  (in `ZeroCouplingSetting`):
  `log Z_𝒪[Δ^{(j)}(U(B), 0)] - log Z^{(j)}[h]_𝒪(U(B))` is constant near `B = 0`, from the two
  statements above and the Gaussian calculus of the gauge fixing
  (`IsLinearGaugeSetting.log_oneLoopFactor_of_isGaugeFixedParametrisation`).

## References

* Supplement `S-prop:current-terms` (step (b)), `S-eq:current-term-determinant`,
  `S-lem:top-representation`, `S-cor:one-step`, `S-sec:symbols` ("Cosets").
-/

@[expose] public section

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup Lattices

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The blocks of the translations on the star bonds depend only on the sets**: equal sets of
coordinates have blocks of the same dimension, whatever the proofs of their invariance under the
translations. -/
theorem CoordinateSets.finrank_blochBlock_starRep_congr {L m : ℕ} [NeZero m]
    {S S' : CoordinateSets L m} (h : S = S') (hS : S.IsTranslationInvariant)
    (hS' : S'.IsTranslationInvariant) {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ Site m) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ₀ : AddChar H ℂ) (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    Module.finrank ℝ ((S.starRep hS φ E).blochBlock ψ₀ O) =
      Module.finrank ℝ ((S'.starRep hS' φ E).blochBlock ψ₀ O) := by
  subst h
  rfl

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

/-! ### The normalisation of the form of the step at the current `0` -/

/-- **`log Z^{(j)}_𝒪[Δ^{(j)}(U, 0)]`** (Supplement `S-prop:current-terms`(b)): the restriction to
the Bloch block `O` of the normalisation of the form of the step `j + 1` at the current `0`
(`UnitFormData.stepBlochLogNormalisation` at the data `levelUnitData`), the translations of
`T^{(j+1)}` being indexed by `H` through `φ`. -/
abbrev levelStepBlochLogNormalisation (n m j : ℕ) (hj : j ≤ n) {H : Type*} [AddCommGroup H]
    [Fintype H] (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) : ℝ :=
  (P.levelUnitData n m j hj U).stepBlochLogNormalisation G.lieInput_of_compactSpace
    (isTranslationInvariant_sets_torusUnitData _ U) φ ψ₀ O 0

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

/-- **The form of the step `j + 1` at the current `0` is, on the block `O`, the gauge-fixed form
of the level `j`, with the Jacobian `c`** (Supplement `S-prop:current-terms`(b)): there are a map
`C` from the functions of the coset `O` on the star bonds onto the kernel of the block `Q̃_{j,O}`
of the step and a gauge fixing `A` of the residual gauge directions on the block with
`Γ^{(j)}(U, 0)_O = Cᵀ (Δ_{j,O} + Aᵀ A) C` (`IsGaugeFixedParametrisation`, `levelBlochStepGamma`,
`levelBlochForm`), and their Jacobians
`2 log |det (L q)_O| + log det(Cᵀ C) + log det((A D_0)ᵀ (A D_0)) - log det(Q̃_{j,O} Q̃_{j,O}ᵀ)`
(`levelBlochCentralMap`, `faddeevPopovOperator`) are `c`.  The translations of the level `i` are
indexed through `ψ i`, and those of `T^{(j+1)}` on the coordinates of the step through `φ`. -/
def HasBlochGaugeFixedParametrisation (n m j : ℕ) (hj : j ≤ n) {H : Type*} [AddCommGroup H]
    [Fintype H] (ψ : ∀ i, H →+ Site (P.levelSize n m i))
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) (c : ℝ) : Prop :=
  ∃ (C : ((P.levelUnitData n m j hj U).sets.starRep
      (isTranslationInvariant_sets_torusUnitData _ U) φ
      (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O →ₗ[ℝ]
      (bondTranslationRep (ψ j) G.lieInput_of_compactSpace).blochBlock ψ₀ O)
    (A : (bondTranslationRep (ψ j) G.lieInput_of_compactSpace).blochBlock ψ₀ O →ₗ[ℝ]
      LinearMap.ker (P.levelBlochGaugeAverage n m ψ ψ₀ U j O)),
    -- `V` is given: unified from the type of `A`, it carries the `Module` instance of a submodule,
    -- which the elaborator does not match with that of its `InnerProductSpace` instance
    IsGaugeFixedParametrisation (V := LinearMap.ker (P.levelBlochGaugeAverage n m ψ ψ₀ U j O))
      (P.levelBlochGaugeAction n m ψ ψ₀ U j O) (P.levelBlochForm n m ψ ψ₀ U j O)
      (P.levelBlochStep n m ψ ψ₀ U j O) (P.levelBlochGaugeAverage n m ψ ψ₀ U j O) C A
      (P.levelBlochStepGamma n m j hj φ ψ₀ U O) ∧
    2 * Real.log |LinearMap.det (P.levelBlochCentralMap n m j hj φ ψ₀ U O)| +
        Real.log (LinearMap.det (C.adjoint ∘ₗ C)) +
        Real.log (LinearMap.det (faddeevPopovOperator
          (V := LinearMap.ker (P.levelBlochGaugeAverage n m ψ ψ₀ U j O))
          (P.levelBlochGaugeAction n m ψ ψ₀ U j O) (P.levelBlochGaugeAverage n m ψ ψ₀ U j O) A)) -
        Real.log (LinearMap.det (P.levelBlochStep n m ψ ψ₀ U j O ∘ₗ
          (P.levelBlochStep n m ψ ψ₀ U j O).adjoint)) = c

/-- **The Jacobian of the constraint of the step on a block** (Supplement
`S-prop:current-terms`(b): the integral `∫ δ(Q̃B') exp[-½ ⟨B', Δ^{(k)}(U, 0) B'⟩] dB'` "carries
the same Jacobian `𝔧(U)`"): there is a map `C` from the functions of the coset `O` on the star
bonds onto the kernel of the block `Q̃_{j,O}` of the step with
`Γ^{(j)}(U, 0)_O = Cᵀ (Δ_{j,O} + A_Oᵀ A_O) C`, `A_O` the block of the gauge-fixing map of the level
(`levelBlochGaugeFixingMap`), the operator of the gauge-fixing form `𝐆^{(2)}` on the block, and
the Jacobian `2 log |det (L q)_O| + log det(Cᵀ C) - log det(Q̃_{j,O} Q̃_{j,O}ᵀ)` of the
constraint is `c`.  The translations act on the level `i` through `ψ_i ∘ θ`
(`towerTranslationHom`) and on the coordinates of the step through `φ_j ∘ θ`
(`levelTranslationHom`).

With `C` existential, the identity of the forms is no constraint beyond positivity, and the
property is an identity of Jacobians: where `Γ_O` is positive definite and
`M = Δ_{j,O} + A_Oᵀ A_O` is positive definite on `ker Q̃_{j,O}`, a `C` with `Γ_O = Cᵀ M C` exists
(any parametrisation of the kernel, corrected by square roots), and every such `C` has
`det(Cᵀ C) = det Γ_O / det M_{ker}`, `M_{ker}` the compression of `M` to `ker Q̃_{j,O}`
(`LinearMap.det_adjoint_comp_self_eq_of_norm_eq` and the Sylvester identities of
`LinearMap.det_comp_adjoint_eq_mul_det_adjoint_comp_self`).  So the property says
`2 log |det (L q)_O| + log det Γ_O - log det M_{ker} - log det(Q̃_{j,O} Q̃_{j,O}ᵀ) = c`.  It is
not the top representation of `S-lem:top-representation`, whose parametrisation `𝒫` is that of
the kernel of the plain constraint, not of `ker Q̃_{j,O}`. -/
def HasBlochConstraintJacobian (n m j : ℕ) (hj : j ≤ n) {H : Type*} [AddCommGroup H] [Fintype H]
    (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) (c : ℝ) : Prop :=
  ∃ C : ((P.levelUnitData n m j hj U).sets.starRep
      (isTranslationInvariant_sets_torusUnitData _ U) ((P.levelTranslationHom n m j).comp θ)
      (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O →ₗ[ℝ]
      (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).blochBlock ψ₀ O,
    Function.Injective C ∧
    LinearMap.range C = LinearMap.ker (P.levelBlochStep n m
      (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀ U j O) ∧
    P.levelBlochStepGamma n m j hj ((P.levelTranslationHom n m j).comp θ) ψ₀ U O =
      C.adjoint ∘ₗ (P.levelBlochForm n m (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀ U j O +
        (P.levelBlochGaugeFixingMap hj θ ψ₀ U O).adjoint ∘ₗ
          P.levelBlochGaugeFixingMap hj θ ψ₀ U O) ∘ₗ C ∧
    2 * Real.log |LinearMap.det
        (P.levelBlochCentralMap n m j hj ((P.levelTranslationHom n m j).comp θ) ψ₀ U O)| +
        Real.log (LinearMap.det (C.adjoint ∘ₗ C)) -
        Real.log (LinearMap.det
          (P.levelBlochStep n m (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀ U j O ∘ₗ
            (P.levelBlochStep n m (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀ U j O).adjoint))
      = c

/-- **The form of the step at the current `0` is positive definite on the cosets near `B = 0`**
(Supplement `S-sec:symbols`, "Cosets": "On a nonzero fibre at `U = 1`, `D` and `D̄` are
injective … for `T_p`-invariant `U` near `1` these properties persist", with
`S-prop:current-terms`(c): "`𝒫^* Δ^{(k)}(1, 0) 𝒫 = C^{(k)}(1)⁻¹` is invertible"): in the regime, on
every torus of the chain, at every level `j ≤ n`, every label `q` of
`T^{(n+1)}` and every coset `𝒪 ≠ ℤp` of `q`, the form of `Γ^{(j)}(U(B), 0)` is positive definite
on the block `X_𝒪` of the star bonds (`Representation.IsBlochPosDef`) for the fields `U(B)` of the
cosets of `q` near `B = 0`, which are invariant under `T_p`.

The statement is on the blocks of the cosets `𝒪 ≠ ℤp`, not on all the star bonds: `Γ(U, 0)` is
built from `h`, which contains `Π_D = D φ` with `φ` the Drazin inverse of the compressed `DᵀD`, and
at `U = 1` the constants lie in the kernel of `D`, so that `h(U(B))` has no limit at `B = 0` on the
block of `ℤp` (its limit along a ray depends on the direction).

This is `eventually_isBlochPosDef_stepGamma_zero_levelUnitData_chainLandauConfig` along the average
`planeWaveAverage` over `T_p`, whose values are fixed by `T_p`
(`fieldEquiv_translation_planeWaveAverage`): at `B = 0` the configuration is `1`, whose current is
`0`, so that `Γ(1, 0) = Γ(1)` (`eventually_stepGamma_zero_levelUnitData_one`), which is positive
definite in the real regime; on a block of a coset `𝒪 ≠ ℤp`, which `U(B)` preserves, the block of
`Γ(U(B), 0)` is real analytic at `B = 0`
(`eventually_analyticAt_blochBlockMap_stepGamma_zero_levelUnitData_chainLandauConfig`, sorried:
`D(U(B))` is injective on the block near `B = 0` as `D(1)` is, so that the Drazin inverses there
are the inverses of the blocks); and positive definiteness on a fixed finite-dimensional block is
an open condition (`Representation.IsBlochPosDef.eventually_nhds_of_blochBlockMap`). -/
theorem eventually_isBlochPosDef_stepGamma_zero_levelUnitData_windowConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0,
            ((P.levelUnitData n m j hj (P.windowConfig n m q B)).sets.starRep
                (isTranslationInvariant_sets_torusUnitData _ _) (P.levelTranslationHom n m j)
                (LieSpace G.lieInput_of_compactSpace)).IsBlochPosDef (planeWave q)
              ((P.levelUnitData n m j hj (P.windowConfig n m q B)).stepGamma
                G.lieInput_of_compactSpace 0) O := by
  filter_upwards [eventually_isBlochPosDef_stepGamma_zero_levelUnitData_chainLandauConfig]
    with P h n m j hj q O hO
  exact h n m (planeWaveAverage _ q) (AddMonoidHom.id _) (planeWave q)
    (fun B _ hy ↦ fieldEquiv_translation_planeWaveAverage hy B) O hO j hj

/-- **The form of the step at the current `0` is, on a block, the level form plus the gauge-fixing
form on the kernel of the step, with a constant Jacobian of the constraint** (Supplement
`S-prop:current-terms`(b): "At `j = 0` the argument of `S-lem:top-representation` gives
`⟨B', Δ^{(k)}(U, 0) B'⟩ = ⟨B', Δ_k B'⟩ + 𝐆^{(2)}(B')` … the integral
`∫ δ(Q̃B') exp[-½ ⟨B', Δ^{(k)}(U, 0) B'⟩] dB'`, which carries the same Jacobian `𝔧(U)`"): in the
regime, on every torus of the chain, at every level `j ≤ n`, every label `q` of `T^{(n+1)}` and
every coset `𝒪 ≠ ℤp` of `q`, there is a number `c` such that for the fields `U(B)` of the cosets
of `q` near `B = 0` the block `Γ^{(j)}(U(B), 0)_O` factors through the level form and the gauge
fixing (`HasBlochConstraintJacobian`): `Γ_O = Cᵀ (Δ_{j,O} + A_Oᵀ A_O) C` for a map `C` from
the functions of the coset on the star bonds onto `ker Q̃_{j,O}`, `A_O` the block of the
gauge-fixing map of the level, with the Jacobian
`2 log |det (L q)_O| + log det(Cᵀ C) - log det(Q̃_{j,O} Q̃_{j,O}ᵀ)` equal to `c`.  With `C`
existential this is an identity of Jacobians, see `HasBlochConstraintJacobian`.

This is the open part of step (b); the gauge fixing (v) is done
(`eventually_exists_isGaugeFixedParametrisation_levelBlochStepGamma`).  It is to be proved through
the bridges between the form of the unit lattice and the operators of the levels, on the block:

* (i) the source's parametrisation `𝒫` (`unitProjLie`) is that of the kernel of the plain
  constraint `L Q^{pl}` (`unitConstraint`), while `Q̃_{j,O}` is the block of `L² Q'`, the
  relative linear part of the average; `Q^{pl} = Q - D̄ Λ` (`RelativeAverage.two_linear_parts`),
  so `range 𝒫 = ker Q^{pl} ≠ ker Q̃_{j,O}` and `𝒫` is not a `C` of the statement.  The route is
  to split `log det Γ_O` through `𝒫` on `ker Q^{pl}`, with the Jacobian of a graph
  parametrisation, `det(M Mᵀ) = det(M k)² det(Cᵀ C)` for `C` a graph parametrisation of `ker M`
  over the star bonds and `k` the inclusion of the central bonds
  (`LinearMap.det_comp_adjoint_eq_sq_det_mul_det_adjoint_comp_self`), and to use the
  Faddeev–Popov identity in the two linear settings `(Δ_j, Q^{pl}, restriction)` and
  `(Δ_j, Q, L² Q')`: the statement then holds iff the one-loop factors of the two settings have a
  ratio which does not depend on `B` (the two coarse gauge averages of `S-eq:linear-setting` and
  `S-sec:symbols`);
* (ii) the complex operators of the step, built with the Drazin inverse `φ`, and the real ones,
  built with the pseudo-inverse `D⁺`, agree on the `𝔤`-valued forms up to powers of the spacing:
  `φ`, `Π_D`, `h` and `K(U, j)` do on the whole torus at a configuration with values in `G`
  (`PairConcrete.Data.gaugeParameter_valForm1L2`, `PairConcrete.Data.gaugeProjection_valForm1L2`,
  `PairConcrete.Data.piF1_gaugeInvariantHessian_valForm1L2`,
  `PairConcrete.Data.piF1_hessianDifference_valForm1L2`), as `U(B)` has near `B = 0`
  (`eventually_isGField_levelLandauConfig`), and the `h` and `K(U, j)` of the data of the level
  are those of the chain, transported (`gaugeInvariantHessian_levelUnitData`,
  `hessianDifference_cast`);
* (iii) the averages `Qseq`/`embed` of the pair on the bonds `LBond` are the composites
  `seqComp chainLevelStep j` (`eventually_surjective_seqComp_chainLevelStep_chainLandauConfig`);
* (iv) `S-lem:top-representation` on the block: the first term
  `⟨B', ((Q G₁ Q^*)⁻¹ - 𝖺) B'⟩` of the form at the current `0` (`stepUnitForm`, which is
  `unitFormOf` at `G₁(U, 0)` and `0` by `stepUnitForm_zero`) is the level form
  `Δ_j` (`levelForm`), with `G₁⁻¹ = h + D R D^* + 𝖺 Q^* Q`; the gauge-fixing form `𝐆^{(2)}`
  (`unitGaugeForm`, the sites of the block lattice being all of `T^{(j+1)}`,
  `gaugeSites_torusUnitData`) is `|A B'|²`, with `A` the gauge-fixing map `unitGaugeFixingMap`
  where the transports preserve `𝔤` (`unitGaugeForm_valForm1L2_self`, `UnitTransportsPreserveLie`;
  at the averaged field of a step near `𝒪`, `exists_unitTransportsPreserveLie_of_regularField`),
  read on the fields of the level through `levelUnitForm1L2`;
* (vi) `Γ(U, 0)` and the parametrisation commute with the translations of `T_p`
  (`PairConcrete.Data.Transport.compress_gaugeInvariantHessian_map`, `Transport.stepG1_eq`,
  `Transport.stepH1_eq`), so that the blocks of the composites are the composites of the blocks. -/
theorem eventually_hasBlochConstraintJacobian_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∃ c : ℝ, ∀ᶠ B in 𝓝 0,
            P.HasBlochConstraintJacobian n m j hj (AddMonoidHom.id _) (planeWave q)
              (P.windowConfig n m q B) O c := by
  have _ := @unitProjLie
  have _ := @eventually_surjective_seqComp_chainLevelStep_chainLandauConfig
  have _ := @stepUnitForm_zero
  -- (ii): the complex and the real operators of the step, and their transport to the level
  have _ := @PairConcrete.Data.gaugeParameter_valForm1L2
  have _ := @PairConcrete.Data.gaugeProjection_valForm1L2
  have _ := @PairConcrete.Data.piF1_gaugeInvariantHessian_valForm1L2
  have _ := @PairConcrete.Data.piF1_hessianDifference_valForm1L2
  have _ := @eventually_isGField_levelLandauConfig
  have _ := @gaugeInvariantHessian_levelUnitData
  have _ := @hessianDifference_cast
  have _ := @gaugeSites_torusUnitData
  -- (vi): the blocks of the composites are the composites of the blocks
  have _ := @PairConcrete.Data.Transport.compress_gaugeInvariantHessian_map
  have _ := @PairConcrete.Data.Transport.stepG1_eq
  have _ := @PairConcrete.Data.Transport.stepH1_eq
  -- (iv): `𝐆^{(2)} = |A B'|²` where the transports preserve `𝔤`
  have _ := @unitGaugeForm_valForm1L2_self
  have _ := @exists_unitTransportsPreserveLie_of_regularField
  -- (i): the Jacobian of the parametrisation of the constraint by the star bonds
  have _ := @LinearMap.det_comp_adjoint_eq_sq_det_mul_det_adjoint_comp_self.{0, 0, 0}
  sorry

/-- **The form of the step at the current `0` is the gauge-fixed form of the level on the kernel
of the step, with a constant Jacobian** (Supplement `S-prop:current-terms`(b): "At `j = 0` the
argument of `S-lem:top-representation` gives `⟨B', Δ^{(k)}(U, 0) B'⟩ = ⟨B', Δ_k B'⟩ + 𝐆^{(2)}(B')`.
On `{Q̃ B' = 0}` the gauge directions of `Δ_k` are the `ω` which vanish at the sites of `T^{(k+1)}`
… and they shift the linear part `B̃'(y, x)` … by `-i Ad(V^{(k)}(y, x)) ω(x)`, which is orthogonal
at real `V^{(k)}`; so the Gaussian integral over these directions against `e^{-½ 𝐆^{(2)}}` is a
constant, the axial slice has the Faddeev–Popov determinant one, and the integral
`∫ δ(Q̃B') exp[-½ ⟨B', Δ^{(k)}(U, 0) B'⟩] dB'`, which carries the same Jacobian `𝔧(U)`, is
`Z^{(k)}[h]` up to a constant"; the factor `i` of the shift is a source error, see (v) below):
in the regime, on every torus of the chain, at every level `j ≤ n`,
every label `q` of `T^{(n+1)}` and every coset `𝒪 ≠ ℤp` of `q`,
there is a number `c` such that for the fields `U(B)` of the cosets of `q` near `B = 0`, the block
`Γ^{(j)}(U(B), 0)_O` (`levelBlochStepGamma`) has a gauge-fixed parametrisation
(`IsGaugeFixedParametrisation`) by the blocks of the operators of the level `j` at `U(B)`
(`levelBlochGaugeAction`, `levelBlochForm`, `levelBlochStep`, `levelBlochGaugeAverage`): a map
`C` from the functions of the coset on the star bonds onto the kernel of the step `Q̃_{j,O}` and a
gauge fixing `A` of the residual gauge directions with `Γ_O = Cᵀ (Δ_{j,O} + Aᵀ A) C`, whose
Jacobians
`2 log |det (L q)_O| + log det(Cᵀ C) + log det((A D_0)ᵀ (A D_0)) - log det(Q̃_{j,O} Q̃_{j,O}ᵀ)`
are `c` (`faddeevPopovOperator`).

**Status: proved from the Jacobian of the constraint**
(`eventually_hasBlochConstraintJacobian_windowConfig`,
the bridges (i)–(iv) and (vi) between the form of the unit lattice and the operators of the
levels, open), with `A` the gauge-fixing map of the level moved to `ker P̃_{j,O}` by an isometry
(`ZeroCouplingSetting.exists_levelBlochGaugeFixing`), which changes neither `Aᵀ A` nor the
Faddeev–Popov operator, and with the constancy of the Faddeev–Popov determinant (v):

* (v) `det((A D_0)ᵀ (A D_0))` on `ker P̃_{j,O}` does not depend on `B`.  In the source the
  residual gauge directions are the axial ones, the `ω` which vanish at the sites of `T^{(k+1)}`,
  on which `A D_0 ω = -i Ad(V) ω` is orthogonal at real `V` ("the axial slice has the
  Faddeev–Popov determinant one").  **The factor `i` is a source error**: the expression drops
  the `1/i` of Core `def:unit-form`(i), which the same sentence quotes; it is settled by
  `RetainedUnit.Btil_Dfine`: `B̃(y, x)(D_V ω) = Ad_{V(y, x)} ω(x) - ω(y)`, so that on the axial
  slice the shift along `u_t = e^{itω}` (`B_t = -t D_V ω + O(t²)`) is `-t Ad_{V(y, x)} ω(x)`, with
  no factor `i`, and `A D_a ω (y, x) = a⁻¹ Ad_{V(y, x)} ω(x)`
  (`unitGaugeFixingMap_covariantDerivative`); the orthogonality is
  `|A D_a ω|² = a⁻² Σ_y Σ_{x ≠ y} |ω(x)|²`
  (`norm_unitGaugeFixingMap_covariantDerivative_sq_of_centre_eq_zero`).  Here `ker P̃_j` is the
  kernel of the average over the balls, not the axial directions, and `A D_0` is not an isometry
  up to a constant there: at `U = 1` and on one ball `B¹(y)` of `b` sites,
  `|A D_0 ω|² = Σ_{x ≠ y} |ω(x) - ω(y)|² = |ω|² + b |ω(y)|²` for the `ω` of mean
  zero on the ball, up to the factor `a⁻²` of the spacing `a = L^j` of `D̄_j`
  (`unitGaugeFixingMap_oneC_covariantDerivative`,
  `norm_unitGaugeFixingMap_oneC_covariantDerivative_sq`,
  `levelUnitForm1L2_symm_chainLevelGaugeAction`).  At a field `V` regular on the blocks
  (`Config.IsBlockRegular`: values and transports in `G`, transports holomorphic means) the same
  holds covariantly: `A D_V ω (y, x) = a⁻¹ (Ad_{V(y, x)} ω(x) - ω(y))`
  (`unitGaugeFixingMap_covariantDerivative`), and on the kernel of the block average `Q'(V)`
  (`RelativeAverage.blockAvg`, of which `P̃_j` is a multiple) the Gram form is the same expression
  `a⁻² Σ_y (Σ_x |ω(x)|² + |B| |ω(y)|²)`, independent of `V`
  (`norm_unitGaugeFixingMap_covariantDerivative_sq`).  The transports of `P̃_j` are those of the
  data of the level, so that `ker P̃_j` is the kernel of `Q'(V^{(j)})` on the unit lattice of the
  level (`chainLevelGaugeAverage_apply`, `mem_ker_chainLevelGaugeAverage_iff`), and at `U(B)` near
  `B = 0` the configuration `V^{(j)}` is regular on the blocks
  (`eventually_isBlockRegular_levelUnitData_windowConfig`).  The constancy in `B` is then that of
  the determinant of this Gram operator on the block.  It is settled by the block rotation
  `R_V ω (L y + x) = Ad_{V(y, x)} ω(L y + x)` (`blockRotation`): `R_V` is an isometry which fixes
  the centres, maps the kernel of `Q'(V)` onto that of `Q'(1)` (`blockAvg_oneC_blockRotation`) and
  commutes with the translations which fix `V` (`blockTransportGauge_scaleSite_add`), and
  `|A_V D_{a,V} ω| = |A_1 D_{a,1} (R_V ω)|` there
  (`norm_unitGaugeFixingMap_covariantDerivative_blockRotation`), so that the determinants of the
  Gram operators are equal (`LinearMap.det_adjoint_comp_self_eq_of_norm_eq`).  On the levels,
  `R_{V'}⁻¹ R_V` read on `T^{(j)}` (`ZeroCouplingSetting.levelBlockRotation`) commutes with `T_p`
  and maps `ker P̃_{j,O}(U)` onto `ker P̃_{j,O}(U')` isometrically, so that every gauge fixing
  with the norms of the gauge-fixing map of the level (`ZeroCouplingSetting.levelGaugeFixingMap`)
  has the same Faddeev–Popov determinant at all the fields `U(B)` near `B = 0`
  (`ZeroCouplingSetting.det_faddeevPopovOperator_levelBloch_eq`,
  `eventually_levelBlochFaddeevPopovDet_windowConfig`). -/
theorem eventually_exists_isGaugeFixedParametrisation_levelBlochStepGamma
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∃ c : ℝ, ∀ᶠ B in 𝓝 0,
            P.HasBlochGaugeFixedParametrisation n m j hj (P.towerTranslationHom n m)
              (P.levelTranslationHom n m j) (planeWave q) (P.windowConfig n m q B) O c := by
  filter_upwards [eventually_hasBlochConstraintJacobian_windowConfig,
    eventually_levelBlochFaddeevPopovDet_windowConfig,
    eventually_isTopTranslationInvariant_windowConfig,
    eventually_isBlockRegular_levelUnitData_windowConfig] with P hT hFP hinv hreg n m j hj q O hO
  obtain ⟨c, hc⟩ := hT n m j hj q O hO
  refine ⟨c + Real.log (P.levelBlochFaddeevPopovDet hj (P.towerTranslationHom n m) (planeWave q)
    (P.windowConfig n m q 0) O), ?_⟩
  filter_upwards [hc, hFP n m j hj q O, hinv n m q, hreg n m q] with B hB hdet hU hV
  obtain ⟨C, hCi, hCr, hΓ, hJ⟩ := hB
  obtain ⟨A, hAn, hAb⟩ := exists_levelBlochGaugeFixing (θ := AddMonoidHom.id _) hj
    Function.injective_id hU (hV j hj) O
  have hF := coe_levelBlochGaugeFixingMap_apply (θ := AddMonoidHom.id _) hj hU (O := O)
  refine ⟨C, A, ⟨hCi, hCr, hAb, hΓ.trans ?_⟩, ?_⟩
  · congr 3
    exact LinearMap.adjoint_comp_self_eq_of_norm_eq fun x ↦ by rw [hAn, ← hF, Submodule.norm_coe]
  · have hJ' : 2 * Real.log |LinearMap.det (P.levelBlochCentralMap n m j hj
          (P.levelTranslationHom n m j) (planeWave q) (P.windowConfig n m q B) O)| +
          Real.log (LinearMap.det (C.adjoint ∘ₗ C)) -
          Real.log (LinearMap.det
            (P.levelBlochStep n m (P.towerTranslationHom n m) (planeWave q)
              (P.windowConfig n m q B) j O ∘ₗ (P.levelBlochStep n m (P.towerTranslationHom n m)
                (planeWave q) (P.windowConfig n m q B) j O).adjoint)) = c := hJ
    have hFPA : LinearMap.det (faddeevPopovOperator (V := LinearMap.ker
        (P.levelBlochGaugeAverage n m (P.towerTranslationHom n m) (planeWave q)
          (P.windowConfig n m q B) j O))
        (P.levelBlochGaugeAction n m (P.towerTranslationHom n m) (planeWave q)
          (P.windowConfig n m q B) j O)
        (P.levelBlochGaugeAverage n m (P.towerTranslationHom n m) (planeWave q)
          (P.windowConfig n m q B) j O) A) =
        P.levelBlochFaddeevPopovDet hj (P.towerTranslationHom n m) (planeWave q)
          (P.windowConfig n m q B) O :=
      congrArg LinearMap.det (LinearMap.adjoint_comp_self_eq_of_norm_eq fun ω ↦ hAn _)
    simp only [hFPA, hdet]
    linarith

/-- **The normalisation of the form at the current `0` is the one-loop factor up to a constant**
(Supplement `S-prop:current-terms`(b): "At `j = 0` the argument of `S-lem:top-representation`
gives `⟨B', Δ^{(k)}(U, 0) B'⟩ = ⟨B', Δ_k B'⟩ + 𝐆^{(2)}(B')` … so the Gaussian integral over these
directions against `e^{-½ 𝐆^{(2)}}` is a constant, the axial slice has the Faddeev–Popov
determinant one, and the integral `∫ δ(Q̃B') exp[-½ ⟨B', Δ^{(k)}(U, 0) B'⟩] dB'`, which carries the
same Jacobian `𝔧(U)`, is `Z^{(k)}[h]` up to a constant"): in the regime, on every torus of the
chain, at every level `j ≤ n`, every label `q` of `T^{(n+1)}` and
every coset `𝒪 ≠ ℤp` of `q`, `log Z^{(j)}_𝒪[Δ^{(j)}(U(B), 0)] - log Z^{(j)}[h]_𝒪(U(B))`
(`levelStepBlochLogNormalisation`, `levelBlochOneLoopFactor`) is constant near `B = 0`.

The Gaussian integral of the block of `Γ(U, 0)` (`log_blochGaussianIntegral_eq_of_isBlochPosDef`,
`eventually_isBlochPosDef_stepGamma_zero_levelUnitData_windowConfig`) is compared with
`Z^{(j)}[h]_𝒪` (`oneLoopFactor`) through the gauge-fixed parametrisation of the block
(`eventually_exists_isGaugeFixedParametrisation_levelBlochStepGamma`,
`IsLinearGaugeSetting.log_oneLoopFactor_of_isGaugeFixedParametrisation`): the two differ by
`d/2 log 2π - c/2`, where the dimension `d` of the block does not depend on `B`.  The step is a
linear gauge setting on the block (`eventually_isLinearGaugeSetting_chainLandauConfig`,
`isLinearGaugeSetting_levelForm_blochBlockMap`) at the fields `U(B)`, which are invariant under the
translations of the kernel of the plane wave (`eventually_act_levelLandauConfig_eq_self`). -/
theorem eventuallyConst_levelStepBlochLogNormalisation_sub_log_levelBlochOneLoopFactor
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs,
            EventuallyConst (fun B ↦ P.levelStepBlochLogNormalisation n m j hj
                (P.levelTranslationHom n m j) (planeWave q) (P.windowConfig n m q B) O -
              Real.log (P.levelBlochOneLoopFactor n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O)) (𝓝 0) := by
  filter_upwards [eventually_exists_isGaugeFixedParametrisation_levelBlochStepGamma,
    eventually_isBlochPosDef_stepGamma_zero_levelUnitData_windowConfig,
    eventually_act_levelLandauConfig_eq_self,
    eventually_isKerIntertwining_chainLevelOperators_chainLandauConfig.{0},
    eventually_isLinearGaugeSetting_chainLandauConfig.{0}]
    with P hgap hpos hinv hint hset n m j hj q O hO
  obtain ⟨c, hc⟩ := hgap n m j hj q O hO
  have ht : Tendsto (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q) (𝓝 0) (𝓝 0) := by
    simpa using (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q).continuous.tendsto 0
  refine eventuallyConst_iff_exists_eventuallyEq.2 ⟨(Module.finrank ℝ
      (((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
        (P.levelTranslationHom n m j) (LieSpace G.lieInput_of_compactSpace)).blochBlock
          (planeWave q) O) : ℝ) / 2 *
      Real.log (2 * Real.pi) - c / 2, ?_⟩
  filter_upwards [hc, hpos n m j hj q O hO, ht.eventually (hinv n m n le_rfl),
    ht.eventually (hint n m), ht.eventually (hset n m)]
    with B hcB hposB hinvB hintB hsetB
  obtain ⟨C, A, hC, hJ⟩ := hcB
  have hθ (y) (hy : y ∈ (planeWave q).ker) :
      (LatticeSymm.translation ((AddMonoidHom.id _) y)).fieldEquiv _
        (planeWaveAverage _ q B) = planeWaveAverage _ q B :=
    fieldEquiv_translation_planeWaveAverage hy B
  -- the step `(Z_j, Δ_j, Ȳ_j, D̄_j, Q̃_j, P̃_j, D̄_{j+1})` on the block is a setting
  have hstep : IsLinearGaugeSetting
      (P.levelBlochGaugeAction n m (P.towerTranslationHom n m) (planeWave q)
        (P.windowConfig n m q B) j O)
      (P.levelBlochForm n m (P.towerTranslationHom n m) (planeWave q) (P.windowConfig n m q B) j O)
      (P.levelBlochStep n m (P.towerTranslationHom n m) (planeWave q) (P.windowConfig n m q B) j O)
      (P.levelBlochGaugeAverage n m (P.towerTranslationHom n m) (planeWave q)
        (P.windowConfig n m q B) j O)
      (Representation.blochBlockMap (siteTranslationRep (P.towerTranslationHom n m (j + 1)) _)
        (bondTranslationRep (P.towerTranslationHom n m (j + 1)) _) (planeWave q)
        (P.chainLevelGaugeAction n m (P.windowConfig n m q B) (j + 1)) O) :=
    isLinearGaugeSetting_levelForm_blochBlockMap
      (Ps := P.chainLevelGaugeAverage n m (P.windowConfig n m q B))
      (fun i hi ↦ (hintB (AddMonoidHom.id _) (planeWave q) hθ).2.1 i (by omega))
      (fun i hi ↦ isKerIntertwining_chainLevelGaugeAverage (θ := AddMonoidHom.id _)
        (fun y hy ↦ hinvB y (hθ y hy)) (by omega))
      (hsetB (AddMonoidHom.id _) (planeWave q) hθ O hO j (by omega))
      (hsetB (AddMonoidHom.id _) (planeWave q) hθ O hO (j + 1) (by omega))
  -- the Gaussian integral of the block, and the one-loop factor from the parametrisation
  rw [levelStepBlochLogNormalisation, UnitFormData.stepBlochLogNormalisation,
    Representation.log_blochGaussianIntegral_eq_of_isBlochPosDef
      (UnitFormData.isSymmetric_stepGamma _) hposB,
    CoordinateSets.finrank_blochBlock_starRep_congr (P.levelUnitData_sets n m j hj _) _
      (P.isTranslationInvariant_levelSets n m j hj), levelBlochOneLoopFactor,
    hstep.log_oneLoopFactor_of_isGaugeFixedParametrisation hC]
  linear_combination (-1 / 2 : ℝ) * hJ

end ZeroCouplingSetting

end CoreLean.WilsonLoop
