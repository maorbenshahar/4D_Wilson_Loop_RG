module

public import CoreLean.WilsonLoop.Core.CosetOperatorTranslation
public import CoreLean.WilsonLoop.Core.FineBondBlochFamily
public import CoreLean.WilsonLoop.Core.LandauOperatorVertices
public import CoreLean.WilsonLoop.Core.LevelDeltaAOneSymbol
public import CoreLean.WilsonLoop.Core.LevelLayerAverageSymbols
public import CoreLean.WilsonLoop.Core.LevelSiteAverageSymbols
public import CoreLean.WilsonLoop.Core.SequenceOperatorsNearOne
public import CoreLean.WilsonLoop.Core.TowerStencilVertices

/-!
# The vertices of the operators `G'`, `R` and `Δ_𝖺` of a level

Supplement `S-sec:symbols` ("The operators", "Symbols"), `S-eq:vertex-symbols`.  The operators `G'`,
`R` and `Δ_𝖺` of Core `def:operators`(ii)–(iv) of the old sequence of a level `j`, at the
configurations `e^{iz}` of the fine lattices of the chain, are Bloch vertex families.

The four maps from which they are formed are Bloch vertex families: the Hessian `𝐇` and the
covariant derivative `D` as bond-local stencils, and the averages `Q'`, `Q` of the sequence, here in
the units of the levels.  Their symbols at `0` form a setting of the Landau operators at every
momentum (`isLandauGaugeSetting_levelSymbols`), so the inverses in `G'` and `R` may be taken
fibrewise.  The rules of `Core/LandauOperatorVertices.lean` give the families of the abstract
operators, which near `z = 0` are the real compressions of `G'`, `R` and `Δ_𝖺`
(`Core/FullSeqOperators.lean`): there the averages preserve the `𝔤`-valued forms
(`Core/SequenceOperatorsNearOne.lean`).

All statements hold for every setting of the zero-coupling limit, outside the regime too.

## Main statements

* `ZeroCouplingSetting.exists_isBlochVertexFamilyAlong_bareCovariantDerivative`,
  `ZeroCouplingSetting.exists_isBlochVertexFamilyAlong_bareLevelHessian`: the families of `D` and
  `𝐇`.
* `ZeroCouplingSetting.exists_landauVertexFamilies`: the families of `𝐇`, `D`, `L^{2j} Q` and
  `L^{2j} Q'`, with symbols at `0` in a setting of the Landau operators.
* `ZeroCouplingSetting.compressL2_Gp_levelSeq`, `ZeroCouplingSetting.compressL2_Rs_levelSeq`,
  `ZeroCouplingSetting.compressL2_DeltaA_levelSeq`: `G'`, `R` and `Δ_𝖺` of the old sequence are the
  abstract operators of these maps.
* `ZeroCouplingSetting.exists_isBlochVertexFamilyAlong_bareLevelGp`,
  `ZeroCouplingSetting.exists_isBlochVertexFamilyAlong_bareLevelRs`: **the families of `G'` and
  `R`**.
* `ZeroCouplingSetting.hasFineBondBlochFamily_bareLevelDeltaA`: **the family of `Δ_𝖺`**.

## References

* Core `def:operators`(i)–(iv); Supplement `S-sec:symbols`, `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation
open scoped LinearMap.ModuleTopology Topology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup GaugeGroup.LieSpace Lattices MultiscaleAverages PairConcrete SequenceAverages
  SequenceOperators
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D:max => RealForm.piLp (fun _ : D ↦ 𝔤ᵣ) 2

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms. -/
local notation "curryF " n:max => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

/-! ### The families of the four maps -/

/-- **The family of the covariant derivative `D` of the fine lattice** (Core `def:differences`(i),
Supplement `S-eq:vertex-symbols`), with the symbol of the gradient at `0`. -/
theorem exists_isBlochVertexFamilyAlong_bareCovariantDerivative (n : ℕ) :
    ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ, s.f₀ = P.levelGaugeSymbol n 0 ∧
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ ↦ bareCovariantDerivativeFamily h𝔤 (K := P.levelSize n m 0)) s := by
  refine ⟨{ f₀ := P.levelGaugeSymbol n 0, g₁ := _, g₁' := _, g₁₀ := _, g₂ := _ }, rfl,
    P.isBlochVertexFamilyAlong_bareMapFamily
      (fun m ↦ isComplexification_siteTranslationRep (P.towerTranslationHom n m 0) _)
      (fun m ↦ isComplexification_bondTranslationRep (P.towerTranslationHom n m 0) _)
      (fun m ↦ (isTranslationCovariant_covariantDerivative h𝔤 (P.towerTranslationHom n m 0)
        1).isGaugeTranslationCovariant)
      (.of_forall fun m ↦
        (analyticAt_bareCovariantDerivativeFamily h𝔤 (P.levelSize n m 0)).contDiffAt) ?_
      (P.hasStencilBlochVertexSymbolsAlong_bareCovariantDerivativeFamily n 0
        (Nat.zero_le _)).hasBlochVertexSymbolsAlong⟩
  simp only [bareMapFamily_zero, LinearMap.coe_toContinuousLinearMap]
  refine ((P.hasFibreSymbol_chainLevelGaugeAction_one n 0
    (Nat.zero_le _)).isTorusSymbolAlong_of_continuousOn
      (fun _ hℓ q ↦ P.levelGaugeSymbol_add_of_mem_cubicLattice n 0 q hℓ) {0}
        (P.continuous_levelGaugeSymbol n 0).continuousOn).congr (fun m _ _ ↦ ?_) fun _ _ ↦ rfl
  exact congrArg (fun D ↦ blochFibre _ _ _ ((cellForm (Site (P.levelSize n m 0))).extendHom
    (cellForm (Fin 4 × Site (P.levelSize n m 0))) D))
      (P.covariantDerivative_levelSeq_one n m 0 n.zero_le).symm

/-- **The family of the Hessian `𝐇` of the fine lattice** (Core `def:hessian`, Supplement
`S-eq:vertex-symbols`), with a given continuous periodic symbol of `𝐇(1)` at `0`. -/
theorem exists_isBlochVertexFamilyAlong_bareLevelHessian {n : ℕ}
    {g : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ)}
    (hc : Continuous g) (hp : MomentumPeriodic g)
    (hg : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.complexChainGaugeInvariantHessian n m 1) g) :
    ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ, s.f₀ = g ∧
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ ↦ bareLevelHessianFamily h𝔤 (K := P.levelSize n m 0)) s := by
  refine ⟨{ f₀ := g, g₁ := _, g₁' := _, g₁₀ := _, g₂ := _ }, rfl,
    P.isBlochVertexFamilyAlong_bareMapFamily
      (fun m ↦ isComplexification_bondTranslationRep (P.towerTranslationHom n m 0) _)
      (fun m ↦ isComplexification_bondTranslationRep (P.towerTranslationHom n m 0) _)
      (fun m ↦ (isTranslationCovariant_levelHessian h𝔤
        (P.towerTranslationHom n m 0)).isGaugeTranslationCovariant)
      (.of_forall fun m ↦ contDiffAt_bareLevelHessianFamily h𝔤 (P.levelSize n m 0)) ?_
      (P.hasStencilBlochVertexSymbolsAlong_bareLevelHessianFamily n 0
        (Nat.zero_le _)).hasBlochVertexSymbolsAlong⟩
  simp only [bareMapFamily_zero, LinearMap.coe_toContinuousLinearMap]
  refine (hg.isTorusSymbolAlong_of_continuousOn hp {0} hc.continuousOn).congr
    (fun m _ _ ↦ ?_) fun _ _ ↦ rfl
  exact congrArg (fun A ↦ blochFibre _ _ _
    ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extend A))
      (P.levelHessian_levelSeq_one n m 0 n.zero_le).symm

/-- `L^{2j} Q'(1)` is the composite of the coarse gauge averages (`levelSiteAverageAt_one`). -/
theorem smul_levelSiteAverageAt_one (n m j : ℕ) (hj : j ≤ n) :
    (L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj 1 =
      seqComp (P.chainLevelGaugeAverage n m 1) j := by
  rw [levelSiteAverageAt_one, smul_smul, mul_inv_cancel₀ (P.L_pow_pos _).ne', one_smul]

/-- **The families from which `G'`, `R` and `Δ_𝖺` of the level `j` are formed** (Core
`def:operators`, Supplement `S-sec:symbols`): the Hessian `𝐇`, the covariant derivative `D` and the
averages `L^{2j} Q`, `L^{2j} Q'` in the units of the levels are Bloch vertex families, and at every
momentum their symbols at `0` form a setting of the Landau operators
(`isLandauGaugeSetting_levelSymbols`). -/
theorem exists_landauVertexFamilies (n j : ℕ) (hj : j ≤ n) :
    ∃ (sh : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ) (sD : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ)
      (sQ : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ) (sP : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ),
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ ↦ bareLevelHessianFamily h𝔤 (K := P.levelSize n m 0)) sh ∧
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ ↦ bareCovariantDerivativeFamily h𝔤 (K := P.levelSize n m 0)) sD ∧
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ ↦ bareMapFamily h𝔤 fun U ↦
          (L : ℝ) ^ (2 * j) • P.levelLayerAverageAt n m j hj U) sQ ∧
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerChart n m j (hj.trans n.le_succ))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Site (P.levelSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m ↦ P.levelSiteRep n m (.id _) j)
        (fun m _ ↦ bareMapFamily h𝔤 fun U ↦
          (L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj U) sP ∧
      ∀ p, (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).IsLandauGaugeSetting
        (cellForm (Fin 4 → Fin (L ^ (n + 1)))) (cellForm (Fin 4 → Fin (L ^ (n + 1 - j))))
        (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (sD.f₀ p) (sh.f₀ p) (sQ.f₀ p)
        (sP.f₀ p) (P.levelGaugeSymbol n j p) := by
  have ht := hj.trans n.le_succ
  obtain ⟨S, κ, -, hh⟩ := P.exists_hasFibreSymbol_chainGaugeInvariantHessian_one n
  obtain ⟨gQ, hQ, hQc, hQp, -⟩ := P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n j ht
  obtain ⟨gP, hP, hPc, hPp⟩ := P.exists_hasFibreSymbol_seqComp_chainLevelGaugeAverage_one n j ht
  have hhc := continuous_kernelSymbol (V := 𝔤ᶜ) (W := 𝔤ᶜ) S κ
  have hhp : MomentumPeriodic (kernelSymbol (V := 𝔤ᶜ) (W := 𝔤ᶜ) S κ) := fun ℓ hℓ p ↦
    kernelSymbol_add_of_mem_cubicLattice S κ p hℓ
  have hS := P.isLandauGaugeSetting_levelSymbols n j ht hh hQ hP hhc hQc hPc hhp hQp hPp
  obtain ⟨sh, hsh, fh⟩ := P.exists_isBlochVertexFamilyAlong_bareLevelHessian hhc hhp hh
  obtain ⟨sD, hsD, fD⟩ := P.exists_isBlochVertexFamilyAlong_bareCovariantDerivative n
  obtain ⟨sQ, fQ⟩ := P.exists_isBlochVertexFamilyAlong_bareLevelLayerAverage n j hj
  obtain ⟨sP, fP⟩ := P.exists_isBlochVertexFamilyAlong_bareLevelSiteAverage n j hj
  have fQ' := fQ.const_smul ((L : ℝ) ^ (2 * j))
  have fP' := fP.const_smul ((L : ℝ) ^ (2 * j))
  simp only [bareMapFamily, ← map_smul] at fQ' fP'
  refine ⟨sh, sD, _, _, fh, fD, fQ'.withSymbolZero (g₀ := gQ) ?_, fP'.withSymbolZero (g₀ := gP) ?_,
    fun p ↦ ?_⟩
  · refine ((P.hasFibreSymbol_smul_levelLayerAverageAt_one hj hQ).isTorusSymbolAlong_of_continuousOn
      hQp {0} hQc.continuousOn).congr (fun m _ _ ↦ ?_) fun _ _ ↦ rfl
    simp only [LinearMap.coe_toContinuousLinearMap, expField_zero, GField.toConfig_one]
  · refine (hP.isTorusSymbolAlong_of_continuousOn hPp {0} hPc.continuousOn).congr
      (fun m _ _ ↦ ?_) fun _ _ ↦ rfl
    simp only [LinearMap.coe_toContinuousLinearMap, expField_zero, GField.toConfig_one]
    rw [smul_levelSiteAverageAt_one]
  · rw [hsh, hsD]
    exact hS p

/-! ### The base point on the tori -/

/-- At the zero field `Δ'_𝖺` of the families is `levelDeltaPOne`. -/
private theorem constraintLaplacian_expField_zero (n m j : ℕ) (hj : j ≤ n) :
    constraintLaplacian (covariantDerivative h𝔤 1 (expField h𝔤 1 0).toConfig)
      ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj (expField h𝔤 1 0).toConfig)
      (aseq 1 L j / (L : ℝ) ^ (2 * j)) = P.levelDeltaPOne n m j := by
  rw [expField_zero, GField.toConfig_one, smul_levelSiteAverageAt_one, levelDeltaPOne,
    ← P.covariantDerivative_levelSeq_one n m 0 n.zero_le]
  rfl

/-- `Δ'_𝖺` of the families is invertible at the zero field of every torus (Core
`def:operators`(ii); `isUnit_levelDeltaPOne`). -/
private theorem isUnit_constraintLaplacian_expField_zero (n m j : ℕ) (hj : j ≤ n) :
    IsUnit (constraintLaplacian (covariantDerivative h𝔤 1 (expField h𝔤 1 0).toConfig)
      ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj (expField h𝔤 1 0).toConfig)
      (aseq 1 L j / (L : ℝ) ^ (2 * j))) := by
  rw [constraintLaplacian_expField_zero]
  exact P.isUnit_levelDeltaPOne n m j

/-- `P G'² Pᵀ` of the families is invertible at the zero field of every torus (Core
`def:operators`(iii)). -/
private theorem isUnit_averageInverseSq_expField_zero (n m j : ℕ) (hj : j ≤ n) :
    IsUnit (LinearMap.averageInverseSq
      (constraintLaplacian (covariantDerivative h𝔤 1 (expField h𝔤 1 0).toConfig)
        ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj (expField h𝔤 1 0).toConfig)
        (aseq 1 L j / (L : ℝ) ^ (2 * j)))
      ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj (expField h𝔤 1 0).toConfig)) := by
  rw [constraintLaplacian_expField_zero, expField_zero, GField.toConfig_one,
    smul_levelSiteAverageAt_one]
  exact isSymmetric_constraintLaplacian.isUnit_averageInverseSq (P.isUnit_levelDeltaPOne n m j)
    (P.isLandauGaugeSetting_one (m := m) (hj.trans n.le_succ)).surjective_P

/-! ### The operators of a level at a general configuration -/

section Level

variable {n m j : ℕ} (hj : j ≤ n) {U : Config N (P.levelSize n m 0)}
  (hV : LatticeKappa.IsGField G U)
  (hU : HasTransportsIn G (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU U)

include hV hU

/-- **`G'(U) = a₀² (DᵀD + 𝖺_j L^{-2j} P̃ᵀP̃)⁻¹`** for the old sequence of the level `j` (Core
`def:operators`(ii)), with `P̃ = L^{2j} Q'(U)` on the lattice of the level `j`
(`Lattices.SeqDom.IsFull.compressL2_Gp_eq`). -/
theorem compressL2_Gp_levelSeq :
    compressL2 h𝔤 ((Gp (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU U 1
      Set.univ).restrictScalars ℝ) =
      (P.chainScales n m).spacing 0 ^ 2 • Ring.inverse
        (constraintLaplacian (covariantDerivative h𝔤 1 U)
          ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj U)
          (aseq 1 L j / (L : ℝ) ^ (2 * j))) := by
  have h := (P.isFull_levelSeq n m j hj).compressL2_Gp_eq h𝔤 hV hU 1
  rw [a0_levelSeq] at h
  exact h

/-- **`R(U)` of the old sequence of the level `j` is the abstract projection** (Core
`def:operators`(iii); `Lattices.SeqDom.IsFull.compressL2_Rs_eq`). -/
theorem compressL2_Rs_levelSeq :
    compressL2 h𝔤 ((Rs (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU U 1
      Set.univ).restrictScalars ℝ) =
      landauProjection (covariantDerivative h𝔤 1 U)
        ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj U)
        (aseq 1 L j / (L : ℝ) ^ (2 * j)) :=
  (P.isFull_levelSeq n m j hj).compressL2_Rs_eq h𝔤 hV hU 1

/-- **`Δ_𝖺(U) = a₀⁻² (𝐇 + D R Dᵀ + L^{-2j} Q̃ᵀQ̃)`** for the old sequence of the level `j` (Core
`def:operators`(iv)), with `Q̃ = L^{2j} Q(U)` on the unit lattice of the level; the relabelling of
its bonds is an isometry, which drops out (`landauOperator_isometry_comp`,
`Lattices.SeqDom.IsFull.compressL2_DeltaA_eq`). -/
theorem compressL2_DeltaA_levelSeq
    (hQ : G.PreservesLie (Qseq (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU U ∘ₗ
      (curryF (P.levelSize n m 0)).toLinearMap)) :
    compressL2 h𝔤 (((curryF (P.levelSize n m 0)).symm.conj
      (DeltaA (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU U 1 Set.univ
        (aC_ne _))).restrictScalars ℝ) =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • landauOperator (levelHessian h𝔤 U)
        (covariantDerivative h𝔤 1 U) ((L : ℝ) ^ (2 * j) • P.levelLayerAverageAt n m j hj U)
        ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj U)
        (aseq 1 L j / (L : ℝ) ^ (2 * j)) (1 / (L : ℝ) ^ (2 * j)) := by
  have h := (P.isFull_levelSeq n m j hj).compressL2_DeltaA_eq h𝔤 hV hU hQ 1 (aC_ne _)
  rw [a0_levelSeq] at h
  have he : (L : ℝ) ^ (2 * j) • P.levelLayerAverageAt n m j hj U =
      (P.levelUnitForm1L2 n m j hj).symm.toLinearIsometry.toLinearMap ∘ₗ
        (P.isFull_levelSeq n m j hj).bondAverageL2 h𝔤 (Average.InBall P.r) Average.logU U := by
    rw [levelLayerAverageAt_eq]
    exact LinearMap.ext fun f ↦ (map_smul (P.levelUnitForm1L2 n m j hj).symm _ _).symm
  rw [he]
  exact h.trans (congrArg (_ • ·) (landauOperator_isometry_comp _ _ _ _ _ _ _).symm)

end Level

/-! ### The families of the operators -/

/-- **The family of `G'(e^{iz}) = Δ'_𝖺(e^{iz})⁻¹`** of the old sequence of the level `j` on the
torus (Core `def:operators`(ii), Supplement `S-eq:vertex-symbols`). -/
theorem exists_isBlochVertexFamilyAlong_bareLevelGp (n j : ℕ) (hj : j ≤ n) :
    ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m _ ↦ bareMapFamily h𝔤 fun U : Config N (P.levelSize n m 0) ↦
          compressL2 h𝔤 ((Gp (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU U 1
            Set.univ).restrictScalars ℝ)) s := by
  obtain ⟨_, _, _, _, -, fD, -, fP, hset⟩ := P.exists_landauVertexFamilies n j hj
  have h := (fD.ringInverse_constraintLaplacian (r := aseq 1 L j / (L : ℝ) ^ (2 * j)) fP
    (.of_forall fun m _ ↦ P.isUnit_constraintLaplacian_expField_zero n m j hj)
    fun p _ ↦ (hset p).isUnit_constraintLaplacian (P.aseq_div_L_pow_pos j)).const_smul
      ((P.chainScales n 0).spacing 0 ^ 2)
  refine ⟨_, h.congr_of_eventuallyEq
    (.of_forall fun _ _ ↦ (LinearMap.continuous_of_finiteDimensional _).continuousAt)
    (.of_forall fun m _ ↦ ?_)⟩
  filter_upwards [eventually_hasTransportsIn_expField h𝔤 P.isLogRadius (P.levelSeq n m j hj)]
    with z hz
  rw [P.chainScales_spacing_eq n 0 m 0, ← map_smul]
  exact congrArg (fun A : Module.End ℝ (LieSpace.L2 h𝔤 (Site (P.levelSize n m 0))) ↦
    LinearMap.toContinuousLinearMap A)
      (P.compressL2_Gp_levelSeq hj (GField.isGField_toConfig _) hz).symm

/-- **The family of the projection `R(e^{iz})`** of the old sequence of the level `j` on the torus
(Core `def:operators`(iii), Supplement `S-eq:vertex-symbols`). -/
theorem exists_isBlochVertexFamilyAlong_bareLevelRs (n j : ℕ) (hj : j ≤ n) :
    ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m _ ↦ bareMapFamily h𝔤 fun U : Config N (P.levelSize n m 0) ↦
          compressL2 h𝔤 ((Rs (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU U 1
            Set.univ).restrictScalars ℝ)) s := by
  obtain ⟨_, _, _, _, -, fD, -, fP, hset⟩ := P.exists_landauVertexFamilies n j hj
  have h := fD.landauProjection (r := aseq 1 L j / (L : ℝ) ^ (2 * j)) fP
    (.of_forall fun m _ ↦ P.isUnit_constraintLaplacian_expField_zero n m j hj)
    (fun p _ ↦ (hset p).isUnit_constraintLaplacian (P.aseq_div_L_pow_pos j))
    (.of_forall fun m _ ↦ P.isUnit_averageInverseSq_expField_zero n m j hj)
    fun p _ ↦ (hset p).isUnit_averageInverseSq (P.aseq_div_L_pow_pos j)
  refine ⟨_, h.congr_of_eventuallyEq
    (.of_forall fun _ _ ↦ (LinearMap.continuous_of_finiteDimensional _).continuousAt)
    (.of_forall fun m _ ↦ ?_)⟩
  filter_upwards [eventually_hasTransportsIn_expField h𝔤 P.isLogRadius (P.levelSeq n m j hj)]
    with z hz
  exact congrArg (fun A : Module.End ℝ (LieSpace.L2 h𝔤 (Site (P.levelSize n m 0))) ↦
    LinearMap.toContinuousLinearMap A)
      (P.compressL2_Rs_levelSeq hj (GField.isGField_toConfig _) hz).symm

/-- **The family of `Δ_𝖺(e^{iz}) = 𝐇 + D R D^* + Q^*𝖺Q`** of the old sequence of the level `j` on
the torus (Core `def:operators`(iv), Supplement `S-eq:vertex-symbols`), the `1`-forms read through
the currying. -/
theorem hasFineBondBlochFamily_bareLevelDeltaA (n j : ℕ) (hj : j ≤ n) :
    P.HasFineBondBlochFamily n fun m ↦
      bareMapFamily h𝔤 fun U : Config N (P.levelSize n m 0) ↦
        compressL2 h𝔤 (((curryF (P.levelSize n m 0)).symm.conj
          (DeltaA (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU U 1 Set.univ
            (aC_ne _))).restrictScalars ℝ) := by
  obtain ⟨_, _, _, _, fh, fD, fQ, fP, hset⟩ := P.exists_landauVertexFamilies n j hj
  have h := (fD.landauOperator (r := aseq 1 L j / (L : ℝ) ^ (2 * j)) fP
    (.of_forall fun m _ ↦ P.isUnit_constraintLaplacian_expField_zero n m j hj)
    (fun p _ ↦ (hset p).isUnit_constraintLaplacian (P.aseq_div_L_pow_pos j))
    (.of_forall fun m _ ↦ P.isUnit_averageInverseSq_expField_zero n m j hj)
    (fun p _ ↦ (hset p).isUnit_averageInverseSq (P.aseq_div_L_pow_pos j)) fh fQ
    (1 / (L : ℝ) ^ (2 * j))).const_smul ((P.chainScales n 0).spacing 0 ^ 2)⁻¹
  refine HasFineBondBlochFamily.congr ⟨_, h⟩ (.of_forall fun m ↦ ?_)
  have hN : ∀ i < (P.levelSeq n m j hj).k, 4 * hS (P.levelSeq n m j hj) + 4 ≤
      nn (hS (P.levelSeq n m j hj)) (P.levelSeq n m j hj).mT (P.levelSeq n m j hj).k i :=
    fun _ hi ↦ (P.chainScales n m).four_mul_blockRadius_add_four_le_nn hi
  filter_upwards [eventually_hasTransportsIn_expField h𝔤 P.isLogRadius (P.levelSeq n m j hj),
    eventually_preservesLie_Qseq_expField h𝔤 P.isLogRadius (P.levelSeq n m j hj) hN] with z hz hQ
  have he := P.compressL2_DeltaA_levelSeq (U := (expField h𝔤 1 z).toConfig) hj
    (GField.isGField_toConfig _) hz hQ
  rw [P.chainScales_spacing_eq n 0 m 0, ← map_smul]
  exact congrArg (fun A : Module.End ℝ (LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))) ↦
    LinearMap.toContinuousLinearMap A) he.symm

end CoreLean.WilsonLoop.ZeroCouplingSetting
