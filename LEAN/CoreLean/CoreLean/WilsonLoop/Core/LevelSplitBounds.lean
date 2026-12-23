import CoreLean.WilsonLoop.Core.ConstrainedInverseVertices
import CoreLean.WilsonLoop.Core.LevelTopSplitIntegrand
import CoreLean.WilsonLoop.Core.TopCoarseBounds
import CoreLean.WilsonLoop.Core.TopFormInverse
import CoreLean.WilsonLoop.Core.TowerChart

/-!
# Bounds for the three determinants of the top level

## Main definitions

* `ZeroCouplingSetting.HasTopLevelBounds` asks for the finite-volume vertex and propagator
  estimates of Supplement `S-prop:top-level` (b)–(d) in the units of `LevelOperators`.

## Main statements

* `eventually_hasTopFibreProductBoundAlong_levelSplitFormFamily` is the open form estimate.
* `eventually_hasTopLevelBounds` combines the bounds for the form, projection and ghost.

## Implementation notes

The top-level cell has one site. The two bond operators act on four copies of the
complexified Lie algebra and the ghost acts on one. We use the full bond space since the
splitting completes the transverse form by the identity.

## References

Supplement `S-prop:top-level` (a)–(e), `S-eq:top-split`, `S-eq:top-vertices`,
`S-eq:top-integral`.
-/

open Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open CoreLean.GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- Finite-volume estimates of `S-prop:top-level` (b)–(d) at step `n + 1`. The bound `R`
on the product of the two constants is invariant under scalar rescaling of a determinant.
The estimates only concern the cosets off `ℤq` and labels with `2q ≠ 0`. -/
structure HasTopLevelBounds (P : ZeroCouplingSetting G L) (n : ℕ) (R : ℝ) : Prop where
  /-- The transverse form, completed on the longitudinal space. -/
  form : HasTopFibreProductBoundAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
    (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
    (fun m q ↦ P.levelSplitFormFamily n m q (n + 1)) R
  /-- The compressed transverse projection. -/
  proj : HasTopFibreProductBoundAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
    (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
    (fun m q ↦ P.levelSplitProjFamily n m q (n + 1)) R
  /-- The coarse ghost. -/
  laplacian : HasTopFibreProductBoundAlong atTop (fun m ↦ P.towerChart n m (n + 1) le_rfl)
    (fun m ↦ cellForm (Site (P.levelSize n m (n + 1))))
    (fun m q ↦ P.levelLaplacianFamily n m q (n + 1)) R

/-- A common bound on the products of nonnegative constants is nonnegative. -/
theorem HasTopLevelBounds.nonneg {P : ZeroCouplingSetting G L} {n : ℕ} {R : ℝ}
    (h : P.HasTopLevelBounds n R) : 0 ≤ R := by
  obtain ⟨_, _, hB, hC, hBC, -⟩ := h.form
  exact (mul_nonneg hB hC).trans hBC

/-- The remaining form estimate (`S-prop:top-level` (b)–(c)). The inverse at the trivial
background is `exists_eventually_norm_blochFibre_ringInverse_levelSplitFormFamily_zero_le`. The
four contributions of `S-eq:top-expansion` to the two vertex estimates `S-eq:top-vertices` are
still required. The completion by the identity has no vertices. -/
theorem eventually_hasTopFibreProductBoundAlong_levelSplitFormFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ R : ℝ, ∀ n : ℕ,
      HasTopFibreProductBoundAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (fun m q ↦ P.levelSplitFormFamily n m q (n + 1)) R := by
  -- Apply S-eq:top-expansion on the coset with precision G⁻¹ and perturbation K - Δ'π.
  have _ := @complexVertex_blockFormInverse_sub.{0, 0, 0, 0, 0, 0}
  have _ := @complexVertex₂_blockFormInverse_sub.{0, 0, 0, 0, 0, 0}
  -- Bound the two shifted quadratic terms by duality on ker Q and Cauchy–Schwarz for C_G.
  have _ := @LinearMap.IsPositive.isGreatest_inner_constrainedCovariance.{0, 0, 0}
  have _ := @LinearMap.IsPositive.constrainedCovariance.{0, 0, 0}
  -- The field `propagator` of `HasTopFibreBoundsAlong`, with `B = C L^(2(n+1))`.
  have _ := @exists_eventually_norm_blochFibre_ringInverse_levelSplitFormFamily_zero_le
  sorry

/-- **The finite-volume bounds for the three determinants** (`S-prop:top-level` (b)–(d)).
Only the products of the vertex and propagator constants are made uniform in the level.
The two coarse determinants use the coarse-field estimate `S-lem:top-taylor` (i). -/
theorem eventually_hasTopLevelBounds [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ R : ℝ, ∀ n, P.HasTopLevelBounds n R := by
  filter_upwards [eventually_hasTopFibreProductBoundAlong_levelSplitFormFamily,
    eventually_hasTopFibreProductBoundAlong_levelSplitProjFamily,
    eventually_hasTopFibreProductBoundAlong_levelLaplacianFamily] with P hf hp hg
  obtain ⟨F, hf⟩ := hf
  obtain ⟨A, hp⟩ := hp
  obtain ⟨B, hg⟩ := hg
  exact ⟨max F (max A B), fun n ↦
    { form := (hf n).mono (le_max_left _ _)
      proj := (hp n).mono ((le_max_left _ _).trans (le_max_right _ _))
      laplacian := (hg n).mono ((le_max_right _ _).trans (le_max_right _ _)) }⟩

end CoreLean.WilsonLoop.ZeroCouplingSetting
