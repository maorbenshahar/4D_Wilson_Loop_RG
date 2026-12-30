module

public import CoreLean.WilsonLoop.Core.BoxOldAction
public import CoreLean.WilsonLoop.Core.PlaquetteActionOnWeight
public import CoreLean.WilsonLoop.Core.WilsonTail

/-!
# The actions of the local part on the support — `prop:lumped-real`

The local part `W^loc_X` of the Wilson part of a small and old component `X` is minus the action of
`c^{(0)}_X`, with the coupling function `g''(·)⁻²` near the old region `W_h`, plus `g_n⁻²` times the
action of the configuration `U^r_0` of the box.  In the proof of `prop:lumped-real` it is bounded
above by minus the action `A(g''(·)⁻²χ_{W_h}, U_{h,1/2}(F))` of the old region, up to small numbers:
`Label.IsSmallOld.re_localWilsonPartInner_le` (`Core/WilsonLocalReal.lean`).  This file has general
facts about the actions on the support which that proof uses.

## Main statements

* `CoreLean.WilsonLoop.re_plaquetteActionOn_mono`: the action increases with the weight.
* `CoreLean.WilsonLoop.plaquetteActionOn_eq_plaquetteAction_of_forall`: for a weight which vanishes
  off a support, the action on the support is that of the whole lattice.
* `CoreLean.WilsonLoop.Label.IsSmallOld.weightedAction_oldNbhd_eq`: an action with a weight on `W_h`
  is an action on the support `X`.

## References

* Core, `prop:lumped-real` (the proof, "The local part"), `lem:treated-coupling`(iii),
  `prop:wilson-terms`, `lem:old-region-configuration`, `lem:stage-action`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- **The real part of the action of a gauge field increases with the weight** (Core,
`def:support`(iii)): a plaquette contributes `|U(∂p) - 1|²/2 ≥ 0`. -/
theorem re_plaquetteActionOn_mono [NeZero N] {m : ℕ} [NeZero m] {W : Finset (Site m)}
    {ζ ζ' : Site m × Fin 4 × Fin 4 → ℝ} (h : ∀ p ∈ plaquettesIn W, ζ p ≤ ζ' p) (U : GField G m) :
    (plaquetteActionOn W ζ U.toConfig).re ≤ (plaquetteActionOn W ζ' U.toConfig).re := by
  rw [re_plaquetteActionOn_eq_sum, re_plaquetteActionOn_eq_sum]
  exact sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (h p hp) (by positivity)

/-- The action on the support `W` is that of the whole lattice, for a weight which vanishes unless
the corners of the plaquette are in `W`.  Beyond `plaquetteActionOn_eq_plaquetteAction` the weight
may be anything at the triples `(x, μ, ν)` with `μ ≥ ν`, which the action does not read. -/
theorem plaquetteActionOn_eq_plaquetteAction_of_forall {m : ℕ} [NeZero m]
    {ζ : Site m × Fin 4 × Fin 4 → ℝ} {W : Finset (Site m)}
    (h : ∀ p, p.2.1 < p.2.2 → ζ p ≠ 0 → plaqCorners p.1 p.2.1 p.2.2 ⊆ W) (U : Config N m) :
    plaquetteActionOn W ζ U = plaquetteAction ζ U := by
  rw [plaquetteActionOn_eq_plaquetteAction_ite]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  split_ifs with hμν
  · by_cases h0 : ζ (x, μ, ν) = 0
    · simp [h0]
    · simp [h _ hμν h0]
  · rfl

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The action with a weight on `W_h` is an action on the support `X`** (Core, `prop:lumped-real`,
"The local part"): the plaquettes based in `W_h` lie in `X`. -/
theorem IsSmallOld.weightedAction_oldNbhd_eq (hX : ℓ.IsSmallOld P X) (w : Site C.size → ℝ)
    (U : Config N C.size) :
    weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator w) U =
      plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
        (fun p ↦ (ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator w p.1) U := by
  refine (plaquetteActionOn_eq_plaquetteAction_of_forall (fun p hp h z hz ↦ ?_) U).symm
  have h₁ := hX.wilsonInnerWeight_eq_one_of_mem_oldNbhd hp
    (by exact_mod_cast Set.mem_of_indicator_ne_zero h)
  by_contra hzX
  exact one_ne_zero (h₁.symm.trans (wilsonInnerWeight_eq_zero_of_notMem hz hzX))

end Label

end CoreLean.WilsonLoop
