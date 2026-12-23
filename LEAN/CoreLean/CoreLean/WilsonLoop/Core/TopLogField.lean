import CoreLean.WilsonLoop.Core.LevelLogCoordinates
import CoreLean.WilsonLoop.Core.PlaneWaveTaylorBounds
import CoreLean.WilsonLoop.Core.TowerFibres

/-!
# The top logarithm on real waves and its Taylor symbols

## Main definitions

* `HasPlaneWaveTaylorBounds` measures the first and diagonal second derivatives on a torus.

## Main statements

* `eventually_hasPlaneWaveTaylorBounds_chainLevelLogField_top` gives the finite-volume estimate.
* `eventually_norm_chainLevelLogField_top_le` passes it to all three cell symbols.

## References

Supplement `S-lem:top-taylor` (i), `S-prop:top-level` (d).
-/

open Filter Representation
open scoped Matrix.Norms.L2Operator Real

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "lie" => G.lieInput_of_compactSpace
local notation "𝔤" => LieSpace lie

/-- **Open finite-volume estimate** of `S-lem:top-taylor` (i). On every torus the first
and diagonal second derivatives of the top logarithm on real waves have a common
supremum bound, uniform in the level, torus and nonzero external label. -/
theorem eventually_hasPlaneWaveTaylorBounds_chainLevelLogField_top
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ,
      ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 →
        HasPlaneWaveTaylorBounds (P.chainLevelLogField n m (n + 1)) q C := by
  sorry

/-- The coarse-field part of `S-lem:top-taylor` (i), in the plane-wave coordinates used
by the chain rule. Only the values on one cell, away from zero external momentum, are
needed. The mixed coefficient is obtained by polarising the quadratic estimate. Passing
from the tori to the symbols uses density at each fixed amplitude, as for the vertices.
Existence of Taylor symbols alone gives no uniform bound in the level. -/
theorem eventually_norm_chainLevelLogField_top_le [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ φ₁ φ₁' φ₂,
      HasTaylorCellSymbolsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m (n + 1)) ↦
          LieSpace.realForm lie) (fun m ↦ P.chainLevelLogField n m (n + 1)) φ₁ φ₁' φ₂ →
      ∀ p, 0 < momentumDist p → ∀ μ ν X,
        ‖φ₁ p ν X‖ ≤ C * ‖X‖ ∧ ‖φ₁' p μ X‖ ≤ C * ‖X‖ ∧ ‖φ₂ p μ ν X‖ ≤ C * ‖X‖ ^ 2 := by
  filter_upwards [eventually_hasPlaneWaveTaylorBounds_chainLevelLogField_top,
    eventually_analyticAt_chainLandauConfig] with P hb ha
  obtain ⟨C, hC, hb⟩ := hb
  refine ⟨8 * √N * C, by positivity, fun n φ ψ χ hs p hp μ ν X ↦ ?_⟩
  have hk := P.tendsto_chainScales_cellNum n (n + 1)
  have he (m : ℕ) (z : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤) :
      ‖(RealForm.pi fun _ ↦ LieSpace.realForm lie).incl z‖ ≤ √N * ‖z‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    rw [RealForm.pi_incl_apply, ← Submodule.norm_coe, LieSpace.coe_realForm_incl_apply]
    exact (LieSpace.norm_val_le _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (by positivity))
  have h1 : 2 * (√N * (C * ‖X‖)) ≤ 8 * √N * C * ‖X‖ := by
    linarith only [show 0 ≤ √N * C * ‖X‖ by positivity]
  refine ⟨norm_le_of_cellSymbol (hs.symbol₁ ν X) hk (by positivity) ?_ hp,
    norm_le_of_cellSymbol (hs.symbol₁' μ X) hk (by positivity) ?_ hp,
    norm_le_of_cellSymbol (hs.symbol₂ μ ν X) hk (by positivity) ?_ hp⟩
  · exact .of_forall fun m q hq ↦ ((hb n m q hq).norm_complexFieldDeriv_le (he m)
      (by positivity) (ν := ν) (Or.inl rfl) X).trans h1
  · exact .of_forall fun m q hq ↦ ((hb n m q hq).norm_complexFieldDeriv_le (he m)
      (by positivity) (ν := μ) (Or.inr rfl) X).trans h1
  · refine .of_forall fun m q hq ↦ ?_
    have h := P.analyticAt_chainLevelLogField (n := n) (m := m) le_rfl
      (ha n m).1 (ha n m).2
    exact ((hb n m q hq).norm_complexFieldDeriv₂_le h.contDiffAt (he m)
      (by positivity) μ ν X).trans_eq (by ring)

end CoreLean.WilsonLoop.ZeroCouplingSetting
