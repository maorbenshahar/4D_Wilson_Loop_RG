module

public import CoreLean.WilsonLoop.Core.BlochHessianDifference
public import CoreLean.WilsonLoop.Core.ConstrainedInverseVertices
public import CoreLean.WilsonLoop.Core.GaugeParameterMultiplier
public import CoreLean.WilsonLoop.Core.LandauLineOperators
public import CoreLean.WilsonLoop.Core.LandauOperatorBlocks
public import CoreLean.WilsonLoop.Core.LevelFormLandauOperator
public import CoreLean.WilsonLoop.Core.LevelLandauExpansion
public import CoreLean.WilsonLoop.Core.TopFormAssembly
public import CoreLean.WilsonLoop.Core.VertexCosetFields

/-!
# The expansion of the form of the top level and the bounds of its four terms

The two estimates from which `Core/TopFormAssembly.lean` proves the bounds `S-eq:top-vertices` for
the vertices of the transverse form of the top level, as separate statements.  **They are open**:
each is a theorem without its proof.

## Main statements

* `ZeroCouplingSetting.eventually_hasTopFibreVertexBoundsAlong_levelSplitFormFamily_sub_terms`: the
  expansion `S-eq:top-expansion`.
* `ZeroCouplingSetting.eventually_hasTopFibreVertexBoundsAlong_levelAnalyticTerm`,
  `…_cosetLevelCurrentTerm`, `…_cosetLevelQuadraticTerm`, `…_cosetLevelMixedTerm`: the four items of
  the proof of `S-eq:top-vertices`.

## Implementation notes

*Uniformity in the label.*  The constants are chosen before the level, the torus and the label `q`.
So are the source's: the constants of `S-prop:top-level` (b)–(d) do not depend on `p₀`, and the
compact set of `p₀` in its statement is used for the integral of `S-eq:top-integral` only.  The
fields enter through their suprema, which are those of a plane wave for every `q`.  The gauge
parameter, `(DᵀD)⁻¹Dᵀ`, is singular at the momentum `0` of its argument.  At the momentum `q'` of
the external fields it acts on the minimiser of a transverse field, where it is bounded
(`S-lem:gauge-parameter`), and at the momenta `q' ± q` of the internal line it costs at most
`d(q' ± q)⁻²`, the weight of the second vertex (`topVertexWeight`).  No other momentum occurs in the
mixed second vertex, so nothing depends on the size of `q` or of `2q`.

*The two modes.*  The source separates the modes `p ± p₀` of `H^{[1]}z` by `2p₀ ≠ 0`
(`S-lem:top-taylor` (iii)).  Here the vertices are complex linear derivatives in the direction of
one wave (`complexVertex`, `complexVertex₂`), which have one mode.

## References

* Supplement `S-lem:top-representation`, `S-lem:gauge-parameter`, `S-lem:top-taylor`,
  `S-prop:top-level` (b), (c), `S-eq:top-expansion`, `S-eq:top-vertices`, `S-eq:defect-bloch`.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open _root_.CoreLean.GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- **The expansion of the form of the top level** (Supplement `S-eq:top-expansion`): in the regime,
at every level and on the tested fibres, the vertices of first and second order of
`P_T Δ̃_{n+1} P_T` are `L^{-2(n+1)}` times those of the sum of the four terms.  This is the bound of
the vertices of the difference with the constant `0`.

It contains three steps of the source: the representation of the form as a constrained minimum of
`G⁻¹ - K'`, `K' = K - Δ'_π` (`S-lem:top-representation`); the expansion of the minimum to the second
order in `K'`, with `Hᵀ Δ'_π H = 0`; and the change from the units of the top lattice to those of
the chain.  The second step is proved on the whole torus, for the operator
`cosetLevelLandauOperator` of the minimum (`fderiv_blockFormInverse_cosetLevelLandauOperator`,
`fderiv_fderiv_blockFormInverse_cosetLevelLandauOperator`).  What is left is that on the cosets
`𝒪 ≠ ℤp` this operator is that of the level, to which the first step applies
(`IsLinearGaugeSetting.levelForm_eq_blockFormInverse_sub`), and the units. -/
theorem eventually_hasTopFibreVertexBoundsAlong_levelSplitFormFamily_sub_terms
    [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in ZeroCouplingSetting.regime G L, ∀ n : ℕ,
      HasTopFibreVertexBoundsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (fun m q B ↦ P.levelSplitFormFamily n m q (n + 1) B -
          (((L : ℝ) ^ (n + 1)) ^ 2)⁻¹ • P.levelTransverseTermsFamily n m q (n + 1) B) 0 := by
  -- Apply S-eq:top-expansion on the coset with precision G⁻¹ and perturbation K - Δ'π.
  have _ := @complexVertex_blockFormInverse_sub.{0, 0, 0, 0, 0, 0}
  have _ := @complexVertex₂_blockFormInverse_sub.{0, 0, 0, 0, 0, 0}
  -- The same for the sum of the four terms, on the whole torus and in the units of a level.
  have _ := @fderiv_blockFormInverse_cosetLevelLandauOperator.{0, 0}
  have _ := @fderiv_fderiv_blockFormInverse_cosetLevelLandauOperator.{0, 0}
  have _ := @eventually_isRegularStep_Mpow_chainLandauConfig
  -- The form of the coset is a constrained minimum (S-lem:top-representation).
  have _ := @IsLinearGaugeSetting.levelForm_eq_blockFormInverse_sub.{0, 0, 0, 0}
  have _ := @IsLinearGaugeSetting.schurComplement_ringInverse_feynmanAverageCovariance.{0, 0, 0, 0}
  -- the coefficient of the constrained minimum on the blocks
  have _ := @blochBlockMap_blockFormInverse_landauOperator.{0, 0, 0, 0, 0}
  -- an identity on the blocks off `ℤq`, at the fields of the cosets, is one of the tested vertices
  have _ := @blochFibre_complexVertex_planeWaveField_eq_zero.{0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @blochFibre_complexVertex_star_planeWaveField_eq_zero.{0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @blochFibre_complexVertex₂_star_planeWaveField_eq_zero.{0, 0, 0, 0, 0, 0, 0, 0, 0}
  sorry

/-- **The analytic term** `P_T ((Q G Qᵀ)⁻¹ - 1) P_T` satisfies `S-eq:top-vertices` (Supplement
`S-prop:top-level` (c), "The analytic term"): by `S-lem:top-taylor` (ii) its vertices are bounded
without the weight. -/
theorem eventually_hasTopFibreVertexBoundsAlong_levelAnalyticTerm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, ∀ n : ℕ,
      HasTopFibreVertexBoundsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
          (P.levelAnalyticTerm n m · (n + 1))) C := by
  -- The vertices of `(QGQ^*)⁻¹`: Cauchy's estimate on the complex lines of the background
  -- (`S-lem:top-taylor` (ii)).
  have _ := @exists_retainedLandauOperatorsAt_isLandauLine_current
  sorry

/-- **The current term** `-P_T H₁ᵀ K(1, J(U)) H₁ P_T` satisfies `S-eq:top-vertices` (Supplement
`S-prop:top-level` (c), "First order in `J` at `U = 1`"): its vertices are those of `K(1, J^{[1]})`
and `K(1, J^{[2]})` between minimisers of transverse fields, bounded without the weight by
`S-lem:gauge-parameter` and `S-eq:defect-bloch`. -/
theorem eventually_hasTopFibreVertexBoundsAlong_cosetLevelCurrentTerm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, ∀ n : ℕ,
      HasTopFibreVertexBoundsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
          (P.cosetLevelCurrentTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) C := by
  -- the gauge parameter of the minimiser of a transverse field, `S-lem:gauge-parameter`
  have _ := @norm_extendHom_gaugeParameter_le
  -- `K(U, j)` between complex Bloch fields: `S-eq:hessian-difference`, bounded by
  -- `S-eq:defect-bloch`.
  have _ := @sesqExtend_hessianDifferenceForm
  have _ := @norm_inv_card_mul_complexHessianDefectForm_le.{0, 0}
  have _ := @norm_inv_card_mul_symm_hessianDifferenceForm_le.{0, 0}
  have _ := @half_pairForm1_defect1_eq_card_mul_cellHessianDefect.{0, 0}
  have _ := @norm_cellHessianDefect_le.{0, 0}
  -- The norms on the cell are those of the fibre spaces.
  have _ := @cellSiteL2_valL2.{0}
  have _ := @cellBondL2_valForm1L2.{0}
  sorry

/-- **The quadratic term** `-P_T H₁ᵀ K' C_G K' H₁ P_T` satisfies `S-eq:top-vertices` (Supplement
`S-prop:top-level` (c), "The term `H^*K'C_GK'H` at `U = 1`"): its first vertices vanish, and the
second is bounded by the energy of the constrained covariance on the internal lines `q' ± q`. -/
theorem eventually_hasTopFibreVertexBoundsAlong_cosetLevelQuadraticTerm
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, ∀ n : ℕ,
      HasTopFibreVertexBoundsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
          (P.cosetLevelQuadraticTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) C := by
  -- Bound the two shifted quadratic terms by duality on ker Q and Cauchy–Schwarz for C_G.
  have _ := @LinearMap.IsPositive.isGreatest_inner_constrainedCovariance.{0, 0, 0}
  have _ := @LinearMap.IsPositive.constrainedCovariance.{0, 0, 0}
  -- the gauge parameters of the Bloch fields `Y` on the internal lines
  have _ := @sum_norm_sq_extendHom_bondGradient_gaugeParameter_le.{0}
  have _ := @sqrt_sum_norm_sq_extendHom_gaugeParameter_le.{0}
  -- `⟨Hz, Δ'_π Y⟩` is one pairing `T(j, λ_Y, Hz)` of `S-eq:hessian-difference`.
  have _ := @symm_hessianDifferenceForm_of_apply_eq_zero.{0, 0, 0}
  sorry

/-- **The mixed term** `-P_T (Hᵀ K(U, J(U)) H - H₁ᵀ K(1, J(U)) H₁) P_T` satisfies
`S-eq:top-vertices` (Supplement `S-prop:top-level` (c), "First order in `J` and in `U`"): its first
vertices vanish, and in the second the other derivative falls on `H`, on `D`, on the gauge parameter
or on the transports of the defect, at the internal lines `q' ± q`. -/
theorem eventually_hasTopFibreVertexBoundsAlong_cosetLevelMixedTerm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, ∀ n : ℕ,
      HasTopFibreVertexBoundsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
          (P.cosetLevelMixedTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) C := by
  -- The vertices of `H`, from the same operators on the complex lines (`S-lem:top-taylor` (ii)).
  have _ := @exists_retainedLandauOperatorsAt_isLandauLine_current
  sorry

end CoreLean.WilsonLoop.ZeroCouplingSetting
