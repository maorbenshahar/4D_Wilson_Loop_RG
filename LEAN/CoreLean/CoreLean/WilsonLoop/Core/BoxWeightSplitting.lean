module

public import CoreLean.WilsonLoop.Core.BoxNormaliserChart
public import CoreLean.WilsonLoop.Core.DataActionPlaquettes

/-!
# Splitting the action of the box

## Main statements

* `CoreLean.WilsonLoop.Label.ofReal_boxWeightAction_eq_plaquetteActionOn`: the action in the
  exponential of `eq:box-weight` is the complex action on `X` with the weight `ζ_X`.
* `CoreLean.WilsonLoop.Label.boxWeightAction_eq_freeAction_sub`: it is the least action of
  `prop:free-data` less the action with the weight `1 - ζ_X`.
* `CoreLean.WilsonLoop.Label.ofReal_boxWeightAction_sub`: the splitting `F = Φ - Φ_{1-ζ}` of the
  difference of two values, in any representatives of the two minimisers up to gauge on `X`.

## Implementation notes

The splitting only needs the identification of the minimisers up to gauge on the support.  The
first difference is `Φ` of `eq:data-action` for the representatives of `lem:data-action`
(`RetainedVariational.dataAction_eq_plaquetteActionOn_sub`), and both continue analytically along a
holomorphic family (`analyticOnNhd_plaquetteActionOn`).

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

/-- The real splitting of `prop:box-denominator` before the change of gauge: the action of the
weight is the least action of `prop:free-data` on `X` less the action with the weight `1 - ζ_X`. -/
theorem boxWeightAction_eq_freeAction_sub (V : GField G (C.cellNum n)) :
    ℓ.boxWeightAction X 𝔫 V = 𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le W V -
      (plaquetteActionOn W (1 - ℓ.boxActionWeight X) ((U V).extend 1).toConfig).re := by
  have h := ℓ.ofReal_boxWeightAction_eq_plaquetteActionOn X 𝔫 V
  rw [plaquetteActionOn_eq_sub] at h
  simpa only [CubeTestParams.freeAction, Complex.ofReal_re, Complex.sub_re,
    re_plaquetteActionOn_one] using congrArg Complex.re h

/-- **`F = Φ - Φ_{1-ζ}`** (Core `prop:box-denominator`, “The exponent”), for the fields `V₀` and
`V`, in the Core the background and the field of the chart.  The hypotheses identify the two
configurations of `eq:data-action` with the minimisers up to gauge on `X`; their values outside
`X` play no role. -/
theorem ofReal_boxWeightAction_sub {V₀ V : GField G (C.cellNum n)} {U₀ U' : Config N C.size}
    {u₀ u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h₀ : EqOnBondsIn W U₀ (((U V₀).extend 1).toConfig.gauge u₀))
    (h : EqOnBondsIn W U' (((U V).extend 1).toConfig.gauge u)) :
    ((ℓ.boxWeightAction X 𝔫 V - ℓ.boxWeightAction X 𝔫 V₀ : ℝ) : ℂ) =
      (plaquetteActionOn W 1 U' - plaquetteActionOn W 1 U₀) -
        (plaquetteActionOn W (1 - ℓ.boxActionWeight X) U' -
          plaquetteActionOn W (1 - ℓ.boxActionWeight X) U₀) := by
  rw [Complex.ofReal_sub, ofReal_boxWeightAction_eq_plaquetteActionOn,
    ofReal_boxWeightAction_eq_plaquetteActionOn, ← plaquetteActionOn_eq_of_eqOnBondsIn_gauge h,
    ← plaquetteActionOn_eq_of_eqOnBondsIn_gauge h₀, plaquetteActionOn_eq_sub W _ U',
    plaquetteActionOn_eq_sub W _ U₀, sub_sub_sub_comm]

end CoreLean.WilsonLoop.Label
