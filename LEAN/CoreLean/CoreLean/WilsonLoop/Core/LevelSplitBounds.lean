import CoreLean.WilsonLoop.Core.LevelTopSplitIntegrand
import CoreLean.WilsonLoop.Core.TopVertexSymbols
import CoreLean.WilsonLoop.Core.TowerChart

/-!
# Bounds for the three determinants of the top level

## Main definitions

* `ZeroCouplingSetting.HasTopLevelBounds` asks for the finite-volume vertex and propagator
  estimates of Supplement `S-prop:top-level` (b)–(d) in the units of `LevelOperators`.

## Main statements

* `eventually_hasTopLevelBounds` is the remaining finite-volume estimate.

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

/-- **The remaining finite-volume bounds** (`S-prop:top-level` (b)–(d)).
For the form, this needs the expansion `S-eq:top-expansion` of the constrained minimum,
the estimates on its four kinds of terms in `S-eq:top-vertices` and the transverse lower
bound. For the other two determinants it needs the bounds on the coarse field of
`S-lem:top-taylor` (i) and the projection identity `S-eq:coarse-projection-term`.
The spacing in `levelGaugeAction` is `L^(n+1)`, so a bound independent of the level on
the ghost inverse alone would be incorrect. -/
theorem eventually_hasTopLevelBounds [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ R : ℝ, ∀ n, P.HasTopLevelBounds n R := by
  sorry

end CoreLean.WilsonLoop.ZeroCouplingSetting
