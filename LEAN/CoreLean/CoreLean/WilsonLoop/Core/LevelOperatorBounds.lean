import CoreLean.RetainedUnitAverageLemma
import CoreLean.WilsonLoop.Core.LandauLinePairDomain
import CoreLean.WilsonLoop.Core.LevelBlockOperators
import CoreLean.WilsonLoop.Core.UnitConfigAnalytic
import CoreLean.WilsonLoop.Core.UnitFormAnalytic
import CoreLean.WilsonLoop.Core.UnitLatticePairBound
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.RealCauchyEstimates

/-!
# The derivatives of the operators of the levels at `B = 0`, uniformly in the torus and the step

Supplement `S-prop:one-loop-window`, Step 2, bounds the polarisation of the block of the cosets
`ℤp₀` by the dimension of the block times the norms of the inverses at `B = 0` and of the first two
derivatives at `0` of the two families of operators of each level: the map `ν ↦ (L q_c ν(c))_c` of
the central bonds (`ZeroCouplingSetting.levelCentralOperator`) and the form `Γ = C^* Δ^{(j)} C`
(`ZeroCouplingSetting.levelGammaOperator`), at the configuration `U(B)` in the Landau gauge, as
functions of the field `B` of the top lattice.  The source asserts these bounds in the words "the
block of the cosets `ℤp₀` is regular"; it does not state them.  This file reconstructs them by
the method of Supplement `S-lem:top-taylor`(ii):

1. along every line `t ↦ tB`, `‖B‖_∞ ≤ 1`, the matrix elements `t ↦ ⟪u, F(tB) w⟫`,
   `‖u‖, ‖w‖ ≤ 1`, of each family extend holomorphically to a disc of the complex `t` whose radius
   `ρ` and bound `M` do not depend on the torus, the level nor the step
   (`exists_hasBoundedHolomorphicMatrixElements_levelCentralOperator`,
   `exists_hasBoundedHolomorphicMatrixElements_levelGammaOperator`, **sorried**);
2. Cauchy's estimates on these discs bound the first derivative by `M / ρ` and the second by
   `4 M / ρ²` (`HasBoundedHolomorphicMatrixElements.norm_fderiv_le`,
   `HasBoundedHolomorphicMatrixElements.norm_fderiv_fderiv_le`); the families are analytic at `0`
   (`eventually_analyticAt_levelCentralOperator`, `eventually_analyticAt_levelGammaOperator`), hence
   of class `C²` there, as the second estimate needs.

## Main statements

* `ZeroCouplingSetting.exists_hasBoundedHolomorphicMatrixElements_levelCentralOperator`,
  `ZeroCouplingSetting.exists_hasBoundedHolomorphicMatrixElements_levelGammaOperator`: the
  holomorphic extensions of the matrix elements of the operators of the levels, with a radius and
  a bound uniform in the torus, the level and the step, **sorried**.
* `ZeroCouplingSetting.exists_levelOperatorBounds`: the bounds of the first two derivatives at `0`
  of the operators of the levels, uniform in the torus, the level and the step
  (`LevelOperatorBounds`).

## Implementation notes

* **The constants are uniform in the step**, as the source's (`ρ₀` and `C` of `S-lem:top-taylor`,
  which depend on `L` and `G` only): the radius and the bound of the extensions depend on the
  setting only.  The pairs of the complex lines lie in the domain of `thm:unit-lattice`(iii) under
  a condition on `τ` which does not depend on the step (`IsLandauLine.mem_pairDomain`), because
  the remainder of the current is bounded in the weights `a(x)^k` of the regular pairs (Core
  `lem:current-expansion`, `eq:current-remainder`; `norm_current_expMul_oneC_sub_le_of_mul_le`);
  the unweighted bound `norm_current_expMul_oneC_sub_le` would cost a factor `(a(x)/a₀)³`, a power
  of `L^n`.  The bound of the coset `ℤp` takes a constant for each step
  (`exists_norm_polarisation_windowCosetTerm_le`); the uniform form
  (`exists_levelOperatorBounds`) is the one Supplement `S-prop:top-level` needs, which reads
  `S-lem:top-taylor`(ii) uniformly in `k`.
* **The extensions** are read, in the source, from the holomorphy of the operators at the complex
  configurations `U(τ) = e^{ia₀𝓗(τB)}` and their currents, on a disc `|τ| ≤ ρ₀/‖B‖_∞`: the field
  `𝓗(τB)` is a complex line of the configuration in the Landau gauge on a disc of a radius uniform
  in the torus (`ZeroCouplingSetting.exists_isLandauLine`), whose pairs lie in the domain of Core
  `thm:unit-lattice`(iii) (`ZeroCouplingSetting.IsLandauLine.mem_pairDomain`).  The matrix
  elements of the real operators are the real parts of the complex bilinear forms of the
  operators at the complex pairs (`HasBoundedHolomorphicMatrixElements.of_re`).

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:one-loop-window` (Step 2), `S-lem:top-taylor`.
* Core (`BALABAN_CORE.tex`) `thm:background-field`(ii), `thm:unit-lattice`(ii), (iii),
  `lem:unit-average-bond`(i), `lem:current-expansion`, `def:unit-form`.
-/

open Filter
open scoped Topology RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-! ### The holomorphic extensions of the operators of the levels -/

/-- **The matrix elements of the map of the central bonds extend holomorphically, uniformly in the
torus, the level and the step** (Supplement `S-lem:top-taylor`(ii) for the averages, by its method;
Core `lem:unit-average-bond`(i)): in the regime there are a radius `ρ > 0` and a bound `M` such that
for every step `n + 1`, on every torus `𝕋_m` of the chain which admits the step, at every level
`j + 1 ≤ n + 1`, the matrix elements `t ↦ ⟪u, L q(tB) w⟫`, `‖B‖_∞, ‖u‖, ‖w‖ ≤ 1`, of the map of the
central bonds at `U(tB)` (`levelCentralOperator`) extend holomorphically to the disc `|t| < ρ` with
the bound `M` (`HasBoundedHolomorphicMatrixElements`).

The source does not state this; it is the step of the proof of `S-lem:top-taylor`(ii) for the map
`L q_c` of the averages at `V^{(j)} = M^j(U(τ))`, read at the levels.  The map is diagonal in the
central bonds `c`, and `L q_c` is holomorphic in the complex configuration near `1`
(`analyticAt_smul_unitQc_unitConfig`).  The averages `V^{(j)}` of the complex configurations are
close to `1` uniformly: Core `prop:relative-average-order`(i) and (vi), at the level `i = 0`, the
configuration `U = 1` and the form `A = A(τ)`, bound `V^{(j)} = e^{iA_j}` with `|A_j|` at most a
constant times `a_j|A(τ)| ≤ a_k|A(τ)|`, and "the constants do not depend on `n`" (upstream's
`levels_moved_deviation`, `relative_average_order_iv_vi`).  At a configuration `e^{iA_j}` of the
block of `c` with `A_j` small (Core `lem:unit-average-bond`(i)), `q_c = L⁻⁴ (1 + E_c)` with
`‖E_c‖ ≤ 1/4` (upstream's `retained_unit_average_bond`, at the gauge transformation `u = 1`), so
that `‖L q_c‖ ≤ (5/4) L⁻³` on the disc, uniformly in `c`, the torus and the level.  The complex
configuration is `U(τB) = e^{ia₀A(τ)}` of a complex line (`exists_isLandauLine`), and the matrix
elements are the real parts of `∑_c tr(u_c · L q_c w_c)`
(`HasBoundedHolomorphicMatrixElements.of_re`). The radius and the bound depend on the setting only,
as the source's constants depend on the constants of the construction (see the module docstring). -/
theorem exists_hasBoundedHolomorphicMatrixElements_levelCentralOperator
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∃ ρ > (0 : ℝ), ∃ M : ℝ, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
        HasBoundedHolomorphicMatrixElements (P.levelCentralOperator n m j) 0 ρ M := by
  -- the complex configuration `U(τB)` along the lines, on a uniform disc
  obtain ⟨ρ₀, hρ₀, B₆, hB₆, hline⟩ := exists_isLandauLine (G := G) (L := L)
  filter_upwards [hline] with P hP
  -- `L q_c` at the averages of the complex configurations: holomorphic, and `L⁻³ (1 + E_c)` with
  -- `‖E_c‖ ≤ 1/4`
  have _ := @analyticAt_smul_unitQc_unitConfig.{0}
  -- the averages of the complex configurations near `1`, uniformly in the level
  have _ := @RetainedRegionalRegularAverages.levels_moved_deviation
  have _ := @RetainedUnit.retained_unit_average_bond
  -- the matrix elements as the real parts of the complex bilinear forms
  have _ := @HasBoundedHolomorphicMatrixElements.of_re.{0, 0, 0}
  sorry

/-- **The matrix elements of the form `Γ` extend holomorphically, uniformly in the torus, the level
and the step** (Supplement `S-lem:top-taylor`(ii), by its method; Core `thm:unit-lattice`(ii),
(iii)): in the regime there are a radius `ρ > 0` and a bound `M` such that for every step `n + 1`,
on every torus `𝕋_m` of the chain which admits the step, at every level `j + 1 ≤ n + 1`, the matrix
elements `t ↦ ⟪u, Γ(tB) w⟫`, `‖B‖_∞, ‖u‖, ‖w‖ ≤ 1`, of the form `Γ = C^* Δ^{(j)} C` at `U(tB)`
(`levelGammaOperator`) extend holomorphically to the disc `|t| < ρ` with the bound `M`
(`HasBoundedHolomorphicMatrixElements`).

The source does not state this; it is the step of the proof of `S-lem:top-taylor`(ii) for the
operators of the unit lattice, read at the levels:

* the complex configuration `U(τB) = e^{ia₀A(τ)}` is that of a complex line `A(τ)` of the
  configuration in the Landau gauge, on a disc of a radius uniform in the torus
  (`exists_isLandauLine`), which agrees with `U(tB)` at the real `t` near `0`;
* its pair `(A(τ), J(U(τB)))` lies in the domain of `thm:unit-lattice`(iii) about `(1, 0)` of the
  old sequence of every level for `|τ|` small, uniformly in the torus, the level and the step
  (`IsLandauLine.mem_pairDomain`; the current by Core `lem:current-expansion` in the weights of
  the regular pairs);
* there, upstream's matrix `GamV` of the form is holomorphic in the pair
  (`RetainedUnit.exists_analyticAt_GamV_of_isStepSequence`) and bounded on `ℓ²` uniformly in the
  torus (`RetainedUnit.exists_l2_opNorm_GamV_le_of_isStepSequence`, by the test of Schur);
* at the real configurations, the entries of the kernels of `Γ` in upstream's orthonormal basis of
  `𝔤` are the real parts of the entries of `GamV`
  (`RetainedUnit.CoordSetting.IsStepAt.inner_blockKernel_unitGamma_stepData_eq_re_GamV`), so that
  the matrix elements of `Γ` are the real parts of the bilinear forms of `GamV`
  (`HasBoundedHolomorphicMatrixElements.of_re`).

The radius and the bound depend on the setting only (see the module docstring). -/
theorem exists_hasBoundedHolomorphicMatrixElements_levelGammaOperator
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∃ ρ > (0 : ℝ), ∃ M : ℝ, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
        HasBoundedHolomorphicMatrixElements (P.levelGammaOperator n m j) 0 ρ M := by
  -- the complex configuration `U(τB)` along the lines, on a uniform disc
  obtain ⟨ρ₀, hρ₀, B₆, hB₆, hline⟩ := exists_isLandauLine (G := G) (L := L)
  filter_upwards [hline] with P hP
  -- its pair in the domain of `thm:unit-lattice`(iii) at every level
  have _ := @IsLandauLine.mem_pairDomain
  -- upstream's matrix `GamV` at the complex pairs: holomorphic, and bounded on `ℓ²` uniformly in
  -- the torus
  have _ := @RetainedUnit.exists_analyticAt_GamV_of_isStepSequence
  have _ := @RetainedUnit.exists_l2_opNorm_GamV_le_of_isStepSequence
  -- at the real configurations, the kernels of `Γ` are the real parts of the entries of `GamV`
  have _ := @RetainedUnit.CoordSetting.IsStepAt.inner_blockKernel_unitGamma_stepData_eq_re_GamV
  have _ := @HasBoundedHolomorphicMatrixElements.of_re.{0, 0, 0}
  sorry

/-! ### The bounds of the derivatives -/

/-- **The first two derivatives of the operators of the levels at `B = 0` are bounded uniformly in
the torus, the level and the step**: in the regime there is a constant `C` such that for every step
`n + 1`, on every torus `𝕋_m` of the chain which admits the step, at every level `j + 1 ≤ n + 1`,
the first derivative and the polarisation (the second derivative) at `0` of the map of the central
bonds and of the form `Γ`, as functions of the field `B` of `T^{(n+1)}` with the supremum norm into
the operators on `ℓ²`, have norm at most `C` (`LevelOperatorBounds`).

**The source does not state this.**  It reconstructs what Supplement `S-prop:one-loop-window`,
Step 2, asserts in the words "the block of the cosets `ℤp₀` is regular", by the method of the
proof of `S-lem:top-taylor`(ii): the matrix elements of the operators extend holomorphically to a
disc of the complex `t` along every line `t ↦ tB`, `‖B‖_∞ ≤ 1`, with a radius `ρ` and a bound `M`
uniform in the torus, the level and the step
(`exists_hasBoundedHolomorphicMatrixElements_levelCentralOperator`,
`exists_hasBoundedHolomorphicMatrixElements_levelGammaOperator`), and Cauchy's estimates give
`‖DF(0)‖ ≤ M / ρ` and `‖D²F(0)‖ ≤ 4 M / ρ²` (`HasBoundedHolomorphicMatrixElements.norm_fderiv_le`,
`HasBoundedHolomorphicMatrixElements.norm_fderiv_fderiv_le`), the families being analytic at `0`
(`eventually_analyticAt_levelCentralOperator`, `eventually_analyticAt_levelGammaOperator`).
`S-lem:top-taylor` itself states the coefficients along a plane wave and for the top level only;
its proof uses only the bound of the supremum norm of the field.  The constant depends on the
setting only, as the source's constants depend on `L`, `G` and the constants of the construction;
Supplement `S-prop:top-level` needs this uniformity in the step. -/
theorem exists_levelOperatorBounds [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∃ C : ℝ, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
        P.LevelOperatorBounds n m j C := by
  filter_upwards [exists_hasBoundedHolomorphicMatrixElements_levelCentralOperator,
    exists_hasBoundedHolomorphicMatrixElements_levelGammaOperator,
    eventually_analyticAt_levelCentralOperator, eventually_analyticAt_levelGammaOperator]
    with P hq hΓ hAq hAΓ
  obtain ⟨ρ₁, hρ₁, M₁, h₁⟩ := hq
  obtain ⟨ρ₂, hρ₂, M₂, h₂⟩ := hΓ
  refine ⟨max (max (M₁ / ρ₁) (4 * M₁ / ρ₁ ^ 2)) (max (M₂ / ρ₂) (4 * M₂ / ρ₂ ^ 2)),
    fun n m hm j ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ((h₁ n m hm j).norm_fderiv_le hρ₁).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact ((h₁ n m hm j).norm_fderiv_fderiv_le (hAq n m hm j).contDiffAt hρ₁).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · exact ((h₂ n m hm j).norm_fderiv_le hρ₂).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact ((h₂ n m hm j).norm_fderiv_fderiv_le (hAΓ n m hm j).contDiffAt hρ₂).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end ZeroCouplingSetting

end CoreLean.WilsonLoop
