module

public import CoreLean.WilsonLoop.Core.LandauOperatorBlocks
public import CoreLean.WilsonLoop.Core.LevelFormLandauOperator
public import CoreLean.WilsonLoop.Core.LevelLandauExpansion

/-!
# The form of a level on a coset as the constrained minimum of the operator of the whole torus

Supplement `S-lem:top-representation` on the cosets `𝒪 ≠ ℤp`, along the chain.  The operator
`h̃ + D R Dᵀ + QᵀQ` of `Core/LevelLandauExpansion.lean` (`cosetLevelLandauOperator`) is defined on
the whole torus, with `h̃ = (1 - Π̃)ᵀ 𝐇 (1 - Π̃)`.  At a configuration fixed by the translations
`T_p` its block on `𝒪 ≠ ℤp` is the Landau operator of the blocks, with the gauge invariant part `h`
of the Hessian, and there

`L^{2j} Δ_{j,𝒪} = ((Q (h̃ + D R Dᵀ + QᵀQ)⁻¹ Qᵀ)⁻¹ - 1)_𝒪`,

with `Δ_j` the form of the level in the units of the chain.  This is the change of units and the
restriction to the cosets in `S-eq:top-expansion`.

## Main statements

* `IsLinearGaugeSetting.sq_smul_levelForm_eq_blockFormInverse_sub`: `S-lem:top-representation` with
  a change of units, `c² Δ = (Q (c² h + c² D R Dᵀ + b QᵀQ)⁻¹ Qᵀ)⁻¹ - b`.
* `ZeroCouplingSetting.blochBlockMap_cosetLevelTransverseForm_eq_levelBlochForm`: the transverse
  form of the cosets is the form of the level on the blocks `𝒪 ≠ ℤp`.
* `ZeroCouplingSetting.blochBlockMap_blockFormInverse_cosetLevelLandauOperator_sub_one`: **the
  coefficient of the constrained minimum on a block is the form of the level** in its units.
* `ZeroCouplingSetting.isKerIntertwining_blockFormInverse_cosetLevelLandauOperator`: the
  coefficient commutes with `T_p`.
* `ZeroCouplingSetting.isUnit_cosetLevelLandauOperator_one`,
  `ZeroCouplingSetting.analyticAt_blockFormInverse_cosetLevelLandauOperator_apply`: the operator is
  invertible at `U = 1`, and the coefficient is analytic along analytic families of configurations
  through `1`.

## References

* Supplement `S-lem:top-representation`, `S-prop:top-level` (a), (b), `S-eq:top-expansion`,
  `S-eq:schur-level`, `S-sec:symbols` ("Cosets"); Core `def:operators`.
-/

@[expose] public section

open Filter LinearMap Representation
open scoped Matrix.Norms.L2Operator Ring Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The change of units -/

section Units

variable {X Y Ybar Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Ybar] [InnerProductSpace ℝ Ybar] [FiniteDimensional ℝ Ybar]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {h : X →ₗ[ℝ] X} {D : Y →ₗ[ℝ] X} {Q : X →ₗ[ℝ] Z} {P : Y →ₗ[ℝ] Ybar} {Dbar : Ybar →ₗ[ℝ] Z}

/-- **`S-lem:top-representation` with a change of units**: in the setting `S-eq:linear-setting`,
`c² Δ = (Q T⁻¹ Qᵀ)⁻¹ - b` for the Landau operator `T` of `c² h` and `c D`, `c ≠ 0` and `a, b > 0`
(`levelForm_eq_blockFormInverse_sub` with `a / c²`, `b / c²`). -/
theorem IsLinearGaugeSetting.sq_smul_levelForm_eq_blockFormInverse_sub
    (hS : IsLinearGaugeSetting D h Q P Dbar) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : c ≠ 0) :
    c ^ 2 • levelForm h Q Dbar =
      (landauOperator (c ^ 2 • h) (c • D) Q P a b).blockFormInverse Q - b • 1 := by
  have hc₂ : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hT := landauOperator_smul hc h D Q P (a / c ^ 2) (b / c ^ 2)
  rw [mul_div_cancel₀ _ hc₂, mul_div_cancel₀ _ hc₂] at hT
  rw [hT, blockFormInverse_smul hc₂, hS.levelForm_eq_blockFormInverse_sub (a := a / c ^ 2)
    (b := b / c ^ 2) (by positivity) (by positivity), smul_sub, smul_smul, mul_div_cancel₀ _ hc₂]

end Units

open _root_.CoreLean.GaugeGroup MultiscaleAverages
open SequenceOperators (aseq aseq_pos)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "lie" => G.lieInput_of_compactSpace

namespace ZeroCouplingSetting

variable {P : ZeroCouplingSetting G L} {H : Type*} [AddCommGroup H] [Fintype H] {n m j : ℕ}
  {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
  {U : Config N (P.chainScales n m).size}

/-! ### The blocks -/

section Blocks

variable (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y))
include hU

omit [Fintype H] in
/-- The averages `Q'` of the `0`-forms along the chain commute with `T_p` at a configuration fixed
by `T_p`. -/
theorem isKerIntertwining_seqComp_chainLevelGaugeAverage (hj : j ≤ n + 1) :
    (P.levelSiteRep n m θ 0).IsKerIntertwining (P.levelSiteRep n m θ j) ψ₀
      (seqComp (P.chainLevelGaugeAverage n m U) j) :=
  isIntertwiningMap_seqComp (ρ := fun i ↦ (P.levelSiteRep n m θ i).comp
      ψ₀.ker.subtype.toMultiplicative) fun i hi ↦
    isKerIntertwining_chainLevelGaugeAverage hU (by omega)

omit [Fintype H] in
/-- `D_U` in the units of a level commutes with `T_p` at a configuration fixed by `T_p`. -/
theorem isKerIntertwining_levelUnitGaugeAction :
    (P.levelSiteRep n m θ 0).IsKerIntertwining (P.levelBondRep n m θ 0) ψ₀
      (P.levelUnitGaugeAction n m U j) :=
  IsIntertwiningMap.smul (P.isKerIntertwining_chainLevelGaugeAction hU (Nat.zero_le _)) _

/-- `h̃ = (1 - Π̃)ᵀ 𝐇 (1 - Π̃)` commutes with `T_p` at a configuration fixed by `T_p`. -/
private theorem isKerIntertwining_compressedHessian :
    (P.levelBondRep n m θ 0).IsKerIntertwining (P.levelBondRep n m θ 0) ψ₀
      ((1 - cosetRangeProj lie ((P.towerTranslationHom n m 0).comp θ) ψ₀
          (P.towerConfig n m U)).adjoint ∘ₗ levelHessian lie (P.towerConfig n m U) ∘ₗ
        (1 - cosetRangeProj lie ((P.towerTranslationHom n m 0).comp θ) ψ₀
          (P.towerConfig n m U))) := by
  have hV := fun y hy ↦ P.translate_towerConfig_towerTranslationHom (hU y hy)
  have hT := isKerIntertwining_one_sub_cosetRangeProj (φ := (P.towerTranslationHom n m 0).comp θ)
    lie hV
  exact IsIntertwiningMap.comp (IsKerIntertwining.adjoint hT isUnitary_bondTranslationRep
    isUnitary_bondTranslationRep) (IsIntertwiningMap.comp (isKerIntertwining_levelHessian hV) hT)

/-- **On a block `𝒪 ≠ ℤp`, `h̃ = (1 - Π̃)ᵀ 𝐇 (1 - Π̃)` is the gauge invariant part of the Hessian**,
where the ghost operator of the cosets is invertible: it is the Feynman operator of the cosets
without `D Dᵀ + Q₀` (`blochBlockMap_cosetFeynmanOperator`). -/
private theorem blochBlockMap_compressedHessian (hu : IsUnit (P.chainCosetGhostOperator n m θ ψ₀ U))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (P.levelBondRep n m θ 0) (P.levelBondRep n m θ 0) ψ₀
      ((1 - cosetRangeProj lie ((P.towerTranslationHom n m 0).comp θ) ψ₀
          (P.towerConfig n m U)).adjoint ∘ₗ levelHessian lie (P.towerConfig n m U) ∘ₗ
        (1 - cosetRangeProj lie ((P.towerTranslationHom n m 0).comp θ) ψ₀
          (P.towerConfig n m U))) O =
      blochBlockMap (P.levelBondRep n m θ 0) (P.levelBondRep n m θ 0) ψ₀
        (P.chainGaugeInvariantHessian n m U) O := by
  have hV := fun y hy ↦ P.translate_towerConfig_towerTranslationHom (hU y hy)
  have hD := isKerIntertwining_covariantDerivative (φ₀ := (P.towerTranslationHom n m 0).comp θ)
    (hG := lie) (a := 1) hV
  have h := blochBlockMap_cosetFeynmanOperator (φ := (P.towerTranslationHom n m 0).comp θ) lie hV
    hu hO
  rw [cosetFeynmanOperator, blochBlockMap_add, blochBlockMap_add,
    blochBlockMap_realBlochProj_of_ne hO, add_zero,
    (IsKerIntertwining.adjoint hD isUnitary_siteTranslationRep
      isUnitary_bondTranslationRep).blochBlockMap_comp, ← adjoint_blochBlockMap] at h
  exact add_right_cancel h

/-- **The transverse form of the cosets is the form of the level on the blocks `𝒪 ≠ ℤp`**
(Supplement `S-prop:top-level` (a), `S-eq:schur-level`), at a configuration fixed by `T_p` where the
operators of the cosets are invertible and the block is a setting `S-eq:linear-setting`. -/
theorem blochBlockMap_cosetLevelTransverseForm_eq_levelBlochForm (hj : j ≤ n + 1)
    (hu : IsUnit (P.chainCosetGhostOperator n m θ ψ₀ U))
    (hF : IsUnit (P.chainCosetFeynmanOperator n m θ ψ₀ U))
    (hS : IsUnit (P.cosetLevelCovariance n m θ ψ₀ U j))
    (hΓ' : IsUnit (P.cosetLevelGhostOperator n m θ ψ₀ U j))
    (hΓ : IsUnit (P.cosetLevelLaplacian n m θ ψ₀ U j))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0)
    (hset : P.IsLevelBlochLinearSetting n m (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀
      U j O) :
    blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j) ψ₀
        (P.cosetLevelTransverseForm n m θ ψ₀ U j) O =
      P.levelBlochForm n m (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀ U j O := by
  rw [blochBlockMap_cosetLevelTransverseForm hU hj hS hΓ' hΓ hO,
    blochBlockMap_cosetLevelCovariance hU hj hu hF hO]
  exact IsLinearGaugeSetting.schurComplement_ringInverse_feynmanAverageCovariance hset

/-- **The operator `h̃ + D R Dᵀ + QᵀQ` commutes with `T_p`** at a configuration fixed by `T_p`. -/
theorem isKerIntertwining_cosetLevelLandauOperator (hj : j ≤ n + 1) :
    (P.levelBondRep n m θ 0).IsKerIntertwining (P.levelBondRep n m θ 0) ψ₀
      (P.cosetLevelLandauOperator n m θ ψ₀ U j) :=
  IsKerIntertwining.landauOperator
    (IsIntertwiningMap.smul (isKerIntertwining_compressedHessian hU) _)
    (isKerIntertwining_levelUnitGaugeAction hU) (isKerIntertwining_seqComp_chainLevelStep hU hj)
    (isKerIntertwining_seqComp_chainLevelGaugeAverage hU hj) isUnitary_bondTranslationRep
    isUnitary_siteTranslationRep isUnitary_siteTranslationRep isUnitary_bondTranslationRep _ _

/-- **The coefficient `(Q (h̃ + D R Dᵀ + QᵀQ)⁻¹ Qᵀ)⁻¹` commutes with `T_p`** at a configuration
fixed by `T_p`. -/
theorem isKerIntertwining_blockFormInverse_cosetLevelLandauOperator (hj : j ≤ n + 1) :
    (P.levelBondRep n m θ j).IsKerIntertwining (P.levelBondRep n m θ j) ψ₀
      ((P.cosetLevelLandauOperator n m θ ψ₀ U j).blockFormInverse
        (seqComp (P.chainLevelStep n m U) j)) :=
  (isKerIntertwining_cosetLevelLandauOperator hU hj).blockFormInverse
    (isKerIntertwining_seqComp_chainLevelStep hU hj) isUnitary_bondTranslationRep
    isUnitary_bondTranslationRep

/-- **The coefficient of the constrained minimum on a block is the form of the level in its units**
(Supplement `S-lem:top-representation` on a coset `𝒪 ≠ ℤp`):
`((Q (h̃ + D R Dᵀ + QᵀQ)⁻¹ Qᵀ)⁻¹ - 1)_𝒪 = L^{2j} Δ_{j,𝒪}`, at a configuration fixed by `T_p` where
the operators are invertible and the block is a setting `S-eq:linear-setting`. -/
theorem blochBlockMap_blockFormInverse_cosetLevelLandauOperator_sub_one (hj : j ≤ n + 1)
    (hu : IsUnit (P.chainCosetGhostOperator n m θ ψ₀ U))
    (hΔ : IsUnit (constraintLaplacian (P.levelUnitGaugeAction n m U j)
      (seqComp (P.chainLevelGaugeAverage n m U) j) (aseq 1 L j)))
    (hP : Function.Surjective (seqComp (P.chainLevelGaugeAverage n m U) j))
    (hT : IsUnit (P.cosetLevelLandauOperator n m θ ψ₀ U j))
    (hC : IsUnit ((P.cosetLevelLandauOperator n m θ ψ₀ U j).averageCovariance
      (seqComp (P.chainLevelStep n m U) j)))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0)
    (hset : P.IsLevelBlochLinearSetting n m (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀
      U j O) :
    blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j) ψ₀
        ((P.cosetLevelLandauOperator n m θ ψ₀ U j).blockFormInverse
          (seqComp (P.chainLevelStep n m U) j) - 1) O =
      ((L : ℝ) ^ j) ^ 2 •
        P.levelBlochForm n m (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀ U j O := by
  have hh := IsIntertwiningMap.smul (isKerIntertwining_compressedHessian (P := P) (θ := θ) hU)
    (((L : ℝ) ^ j) ^ 2)
  have h := blochBlockMap_blockFormInverse_landauOperator hh
    (isKerIntertwining_levelUnitGaugeAction hU) (isKerIntertwining_seqComp_chainLevelStep hU hj)
    (isKerIntertwining_seqComp_chainLevelGaugeAverage hU hj) isUnitary_bondTranslationRep
    isUnitary_siteTranslationRep isUnitary_siteTranslationRep isUnitary_bondTranslationRep hΔ hP
    hT hC O
  have h' := IsLinearGaugeSetting.sq_smul_levelForm_eq_blockFormInverse_sub hset
    (aseq_pos one_pos L j) one_pos (P.L_pow_pos j).ne'
  rw [blochBlockMap_smul, blochBlockMap_compressedHessian hU hu hO, levelUnitGaugeAction,
    blochBlockMap_smul] at h
  rw [one_smul] at h'
  rw [blochBlockMap_sub, Module.End.one_eq_id, blochBlockMap_id]
  exact (congrArg (· - LinearMap.id) h).trans h'.symm

end Blocks

/-! ### At the trivial configuration, and analyticity -/

section Near

variable [ConnectedSpace G.carrier] (θ ψ₀)

/-- At `U = 1` the operator of the constrained minimum is `G⁻¹`, as the current vanishes. -/
theorem cosetLevelLandauOperator_one :
    P.cosetLevelLandauOperator n m θ ψ₀ 1 j = P.levelLandauPrecision n m 1 j := by
  rw [← levelLandauPrecision_sub_eq_cosetLevelLandauOperator (U := 1) θ ψ₀
    (fun _ _ ↦ G.carrier.one_mem) j,
    levelUnitCurrent_one, cosetLevelHessianDifference, map_zero, map_zero,
    levelLandauCorrection_zero, sub_zero, sub_zero]

/-- The operator of the constrained minimum is invertible at `U = 1`. -/
theorem isUnit_cosetLevelLandauOperator_one (hj : j ≤ n + 1) :
    IsUnit (P.cosetLevelLandauOperator n m θ ψ₀ 1 j) := by
  rw [cosetLevelLandauOperator_one]
  exact isUnit_levelLandauPrecision_one hj

/-- `Q (h̃ + D R Dᵀ + QᵀQ)⁻¹ Qᵀ` is invertible at `U = 1`. -/
theorem isUnit_averageCovariance_cosetLevelLandauOperator_one (hj : j ≤ n + 1) :
    IsUnit ((P.cosetLevelLandauOperator n m θ ψ₀ 1 j).averageCovariance
      (seqComp (P.chainLevelStep n m 1) j)) := by
  rw [cosetLevelLandauOperator_one]
  exact isUnit_averageCovariance_levelLandauPrecision_one hj

section Analytic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {V : X → Config N (P.chainScales n m).size} {x₀ : X} (hV : Config.AnalyticFamilyAt V x₀)
  (h1 : V x₀ = 1) (hG : ∀ᶠ x in 𝓝 x₀, LatticeKappa.IsGField G (V x)) (hj : j ≤ n + 1)
include hV h1 hG hj

/-- **The operator of the constrained minimum is analytic** along analytic families of
configurations through `1` with values in `G`: there it is `G⁻¹ - K'`
(`levelLandauPrecision_sub_eq_cosetLevelLandauOperator`). -/
theorem analyticAt_cosetLevelLandauOperator_apply
    (f : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun x ↦ P.cosetLevelLandauOperator n m θ ψ₀ (V x) j f) x₀ := by
  have hJ := analyticAt_levelUnitCurrent (j := j) hV
  refine ((analyticAt_levelLandauPrecision_apply hV h1 hj f).sub
    ((analyticAt_cosetLevelHessianDifference_apply (j := j) θ ψ₀ hV h1 hJ f).sub
      (analyticAt_levelLandauCorrection_apply hV h1 hj hJ f))).congr ?_
  filter_upwards [hG] with x hx
  exact LinearMap.congr_fun (levelLandauPrecision_sub_eq_cosetLevelLandauOperator θ ψ₀ hx j) f

/-- `Q (h̃ + D R Dᵀ + QᵀQ)⁻¹ Qᵀ` is analytic along analytic families of configurations through `1`
with values in `G`. -/
theorem analyticAt_averageCovariance_cosetLevelLandauOperator_apply
    (f : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun x ↦ (P.cosetLevelLandauOperator n m θ ψ₀ (V x) j).averageCovariance
      (seqComp (P.chainLevelStep n m (V x)) j) f) x₀ :=
  AnalyticAt.linearMap_averageCovariance
    (analyticAt_cosetLevelLandauOperator_apply θ ψ₀ hV h1 hG hj)
    (by rw [h1]; exact isUnit_cosetLevelLandauOperator_one θ ψ₀ hj)
    (analyticAt_seqComp_chainLevelStep_apply hV h1 hj) f

/-- **The coefficient of the constrained minimum is analytic** along analytic families of
configurations through `1` with values in `G`. -/
theorem analyticAt_blockFormInverse_cosetLevelLandauOperator_apply
    (f : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun x ↦ (P.cosetLevelLandauOperator n m θ ψ₀ (V x) j).blockFormInverse
      (seqComp (P.chainLevelStep n m (V x)) j) f) x₀ :=
  AnalyticAt.linearMap_ringInverse
    (analyticAt_averageCovariance_cosetLevelLandauOperator_apply θ ψ₀ hV h1 hG hj)
    (by rw [h1]; exact isUnit_averageCovariance_cosetLevelLandauOperator_one θ ψ₀ hj) f

end Analytic

end Near

end ZeroCouplingSetting

end CoreLean.WilsonLoop
