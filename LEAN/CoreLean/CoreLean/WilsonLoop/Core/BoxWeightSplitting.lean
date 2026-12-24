module

public import CoreLean.WilsonLoop.Core.BoxNormaliserChart
public import CoreLean.WilsonLoop.Core.DataActionPlaquettes

/-!
# Splitting the action of the box

## Main statements

* `CoreLean.WilsonLoop.Label.ofReal_boxWeightAction_eq_plaquetteActionOn`: the action in the
  exponential of `eq:box-weight` is the complex action on `X` with the weight `ζ_X`.
* `CoreLean.WilsonLoop.Label.ofReal_boxWeightAction_sub`: the splitting `F = Φ - Φ_{1-ζ}` of the
  difference of two values.

## Implementation notes

The two increments on the right are continued to complex fields by `CubeTestParams.IsFreeDataAction`
and `CubeTestParams.IsFreeWeightedAction`.

## References

* Core `def:box-weight`, `eq:box-weight`, `prop:box-denominator` (“The exponent”),
  `lem:action` and `eq:data-action`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Label

open GaugeGroup

variable {N n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "U" => 𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le W

/-- The exponent of `eq:box-weight` is the real part of the weighted action.  The action of a gauge
field is real and the weight `ζ_X` is supported on `X` (Core `lem:action`(i),
`sec:normalised-weight`), so it is the complex action on `X`. -/
theorem ofReal_boxWeightAction_eq_plaquetteActionOn (V : GField G (C.cellNum n)) :
    (ℓ.boxWeightAction X 𝔫 V : ℂ) =
      plaquetteActionOn W (ℓ.boxActionWeight X) ((U V).extend 1).toConfig := by
  rw [plaquetteActionOn_eq_plaquetteAction fun p hp ↦ ?_]
  · exact Complex.ext rfl
      (im_plaquetteAction_eq_zero _ (GField.isGaugeField_toConfig _)).symm
  · obtain ⟨c, hc, hcX⟩ := not_subset.mp hp
    exact boxActionWeight_eq_zero_of_dinf_le hc hcX
      (by simp only [Blocks.dinf_self, Nat.cast_zero]; positivity)

/-- **`F = Φ - Φ_{1-ζ}`** (Core `prop:box-denominator`, “The exponent”), for the fields `V₀` and
`V`, in the Core the background and the field of the chart: the increment of the action with the
weight `ζ_X` is that of the least action less that of the action with the weight `1 - ζ_X`. -/
theorem ofReal_boxWeightAction_sub (V₀ V : GField G (C.cellNum n)) :
    ((ℓ.boxWeightAction X 𝔫 V - ℓ.boxWeightAction X 𝔫 V₀ : ℝ) : ℂ) =
      ((𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le W V -
        𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le W V₀ : ℝ) : ℂ) -
        (plaquetteActionOn W (1 - ℓ.boxActionWeight X) ((U V).extend 1).toConfig -
          plaquetteActionOn W (1 - ℓ.boxActionWeight X) ((U V₀).extend 1).toConfig) := by
  rw [Complex.ofReal_sub, Complex.ofReal_sub, ofReal_boxWeightAction_eq_plaquetteActionOn,
    ofReal_boxWeightAction_eq_plaquetteActionOn, CubeTestParams.freeAction,
    CubeTestParams.freeAction, ofReal_action_eq_plaquetteActionOn,
    ofReal_action_eq_plaquetteActionOn, plaquetteActionOn_eq_sub W (ℓ.boxActionWeight X),
    plaquetteActionOn_eq_sub W (ℓ.boxActionWeight X), sub_sub_sub_comm]

end CoreLean.WilsonLoop.Label
