import CoreLean.MarkedActivityArith
import CoreLean.WilsonLoop.Core.ActivitySumConstants

/-!
# The constant `ε_M` of the activity of a marked polymer

The numbers of `lem:marked-activity` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`): the
constant `ε_M` of its statement and the number `ε^θ_M` of its part "With a mean", the weight `w(Y)`
of a domain in its proof ("The sum"), the rate `κ/6 - 2⁹(1 + θ)` of that weight, and the last step
of the proof, `W ≤ #(D') + d'`.

## Main definitions

* `markedActivityConstant θ L M κ E₀ εV cA w`: `ε^θ_M`,
  `L⁴ c_dom e^{15κ + 2⁹ + 2⁹θ} ε₁ + 8(LM)⁴ e^{390κ + 32 + 32θ} w`; `ε_M` is the case `θ = 0`.
* `markedDomainWeight θ M κ E₀ εV cA d`: the weight
  `w(Y) = ε₁ e^{15κ + 2⁹ + 2⁹θ} e^{-(κ/6 - 2⁹ - 2⁹θ) d}` of a domain of linear size `d`.

## Main statements

* `markedActivityConstant_zero_eq`: `ε_M` is the number of the statement of `lem:marked-activity`;
  `markedActivityConstant_eq`: `ε^θ_M` is that of its part "With a mean".
* `kappaC_le_markedDomainRate`, `kappaC_le_markedDomainRate_sub`: the rate `κ/6 - 2⁹` of `w(Y)` is
  at least `κ_c = 2⁹(6 log 2 + 1)` for `κ ≥ 6κ₂`, and so is `κ/6 - 2⁹(1 + θ)` for `κ ≥ 10κ₂`,
  `θ ≤ 1`, so that `eq:domain-sum` applies.
* `markedActivity_le_of_le_mul_exp`: the last step of the proof of `lem:marked-activity`.

## Implementation notes

* **`θ`.**  The Core's `ε^θ_M` has `e^{15κ + 2⁹ + 2⁹θ + α₄}` and `e^{390κ + 32 + 32θ}` in the places
  of `e^{15κ + 2⁹ + α₄}` and `e^{390κ + 32}`; the definition takes `θ` as its first argument, and
  `ε_M` is `markedActivityConstant 0`.  The weight `w_P = e^{390κ + 32} w` of a bond is
  `activityBondWeight 390 κ w` (`Core/ActivitySumConstants.lean`), and at `θ` it is
  `activityBondWeight 390 κ (e^{32θ} w)`.
* **Not `activitySumConstant`.**  `ε_M` has neither the factor `1 + 2¹²M⁴` nor the exponent `19κ`
  of `ε_H(w)`: the marked bound asks the terms for numbers `K_𝔠 ≤ K w^{#P}`, without the product
  `Π(𝐃)` of `lem:activity-sum`(ii).
* **Upstream.**  The rates and the step `W ≤ #(D') + d'` are upstream's
  `CoreLean.MarkedActivityArith.marked_rates` and `CoreLean.MarkedActivityArith.W_bound`.  Its
  `marked_bound` has the exponent `11κ m_D` of an older version of the Core (now `15κ m_D`) and
  is not used.

## References

* Core, `lem:marked-activity`, `eq:marked-activity-bound`, `lem:activity-term`, `lem:cube-count`,
  `eq:domain-sum`, `lem:contracted-geometry`(v).
-/

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The constant `ε_M` -/

/-- **`ε^θ_M`** (Core, `lem:marked-activity`, and its part "With a mean"):
`L⁴ c_dom e^{15κ + 2⁹ + 2⁹θ} ε₁ + 8(LM)⁴ w_P`, with `c_dom = 2^{6·2¹⁰} + 1` (`PolymerGrid.D7`),
`ε₁ = 4e^{α₄} M⁸ ε_V / c_A` (`activityEpsOne`) and `w_P = e^{390κ + 32 + 32θ} w`
(`activityBondWeight`).  At `θ = 0` it is the Core's
`ε_M = 4L⁴(2^{6·2¹⁰} + 1) e^{15κ + 2⁹ + α₄} M⁸ε_V/c_A + 8(LM)⁴ e^{390κ + 32} e^{-½γ₂r²}` for
`w = e^{-½γ₂r²}` (`markedActivityConstant_zero_eq`), and in general the Core's `ε^θ_M`
(`markedActivityConstant_eq`). -/
def markedActivityConstant (θ L M κ E₀ εV cA w : ℝ) : ℝ :=
  domainBondConstant L M PolymerGrid.D7
    (activityEpsOne M E₀ εV cA * Real.exp (15 * κ + 2 ^ 9 + 2 ^ 9 * θ))
    (activityBondWeight 390 κ (Real.exp (32 * θ) * w))

section MarkedActivityConstant

variable {θ L M κ E₀ εV cA w : ℝ}

/-- **`ε^θ_M` is the number of `lem:marked-activity`, "With a mean"** (Core):
`4L⁴(2^{6·2¹⁰} + 1) e^{15κ + 2⁹ + 2⁹θ + α₄} M⁸ε_V/c_A + 8(LM)⁴ e^{390κ + 32 + 32θ} w`. -/
theorem markedActivityConstant_eq :
    markedActivityConstant θ L M κ E₀ εV cA w =
      4 * L ^ 4 * PolymerGrid.D7 * Real.exp (15 * κ + 2 ^ 9 + 2 ^ 9 * θ + cA * E₀ / M ^ 8) *
          (M ^ 8 * εV / cA) +
        8 * (L * M) ^ 4 * Real.exp (390 * κ + 32 + 32 * θ) * w := by
  rw [markedActivityConstant, domainBondConstant, activityEpsOne, activityBondWeight,
    Real.exp_add (15 * κ + 2 ^ 9 + 2 ^ 9 * θ), Real.exp_add (390 * κ + 32)]
  ring

/-- **`ε_M` is the number of `lem:marked-activity`** (Core):
`ε_M = 4L⁴(2^{6·2¹⁰} + 1) e^{15κ + 2⁹ + α₄} M⁸ε_V/c_A + 8(LM)⁴ e^{390κ + 32} w`, the Core's at
`w = e^{-½γ₂r²}`. -/
theorem markedActivityConstant_zero_eq :
    markedActivityConstant 0 L M κ E₀ εV cA w =
      4 * L ^ 4 * PolymerGrid.D7 * Real.exp (15 * κ + 2 ^ 9 + cA * E₀ / M ^ 8) *
          (M ^ 8 * εV / cA) +
        8 * (L * M) ^ 4 * Real.exp (390 * κ + 32) * w := by
  simp [markedActivityConstant_eq]

/-- `ε^θ_M` is the constant of the weights `w(Y) = ε₁ e^{15κ + 2⁹ + 2⁹θ} e^{-ρ d}`
(`markedDomainWeight`) and `w_P = e^{390κ + 32 + 32θ} w`. -/
theorem markedActivityConstant_eq_domainBondConstant :
    markedActivityConstant θ L M κ E₀ εV cA w =
      domainBondConstant L M PolymerGrid.D7
        (activityEpsOne M E₀ εV cA * Real.exp (15 * κ + 2 ^ 9 + 2 ^ 9 * θ))
        (activityBondWeight 390 κ (Real.exp (32 * θ) * w)) :=
  rfl

/-- `ε^θ_M ≥ 0`. -/
theorem markedActivityConstant_nonneg (hεV : 0 ≤ εV) (hcA : 0 ≤ cA) (hw : 0 ≤ w) :
    0 ≤ markedActivityConstant θ L M κ E₀ εV cA w := by
  have := activityEpsOne_nonneg (M := M) (E₀ := E₀) hεV hcA
  exact domainBondConstant_nonneg PolymerGrid.D7_pos.le (by positivity)
    (activityBondWeight_nonneg (by positivity))

variable (θ L M κ E₀ εV cA) in
/-- `ε^θ_M` grows with `w`. -/
theorem markedActivityConstant_mono : Monotone (markedActivityConstant θ L M κ E₀ εV cA) :=
  fun w w' h ↦ by
    unfold markedActivityConstant activityBondWeight
    exact domainBondConstant_le_domainBondConstant PolymerGrid.D7_pos.le le_rfl (by gcongr)

variable (L M κ E₀ εV cA w) in
/-- `ε^θ_M` grows with `θ`: `ε_M ≤ ε^θ_M` for `θ ≥ 0`. -/
theorem markedActivityConstant_mono_left (hεV : 0 ≤ εV) (hcA : 0 ≤ cA) (hw : 0 ≤ w) :
    Monotone fun θ ↦ markedActivityConstant θ L M κ E₀ εV cA w :=
  fun θ θ' h ↦ by
    have := activityEpsOne_nonneg (M := M) (E₀ := E₀) hεV hcA
    simp only [markedActivityConstant, activityBondWeight]
    exact domainBondConstant_le_domainBondConstant PolymerGrid.D7_pos.le (by gcongr) (by gcongr)

end MarkedActivityConstant

/-! ### The weight of a domain and its rate -/

/-- **The weight `w(Y)` of a domain** in the proof of `lem:marked-activity` (Core, "The sum" and
"With a mean"): `ε₁ e^{15κ + 2⁹ + 2⁹θ} e^{-(κ/6 - 2⁹ - 2⁹θ) d}` for a domain of linear size `d`;
the Core's `w(Y) = ε₁ e^{15κ + 2⁹} e^{-(κ/6 - 2⁹) d_n(Y)}` is the case `θ = 0`, and
`e^{2⁹θ} e^{2⁹θ d_n(Y)} w(Y)` of "With a mean" is the weight at `θ`. -/
def markedDomainWeight (θ M κ E₀ εV cA d : ℝ) : ℝ :=
  domainWeight (activityEpsOne M E₀ εV cA * Real.exp (15 * κ + 2 ^ 9 + 2 ^ 9 * θ))
    (κ / 6 - 2 ^ 9 - 2 ^ 9 * θ) d

/-- `w(Y)` is the weight of the coefficient `ε₁ e^{15κ + 2⁹ + 2⁹θ}` at the rate
`κ/6 - 2⁹ - 2⁹θ`. -/
theorem markedDomainWeight_eq_domainWeight (θ M κ E₀ εV cA d : ℝ) :
    markedDomainWeight θ M κ E₀ εV cA d =
      domainWeight (activityEpsOne M E₀ εV cA * Real.exp (15 * κ + 2 ^ 9 + 2 ^ 9 * θ))
        (κ / 6 - 2 ^ 9 - 2 ^ 9 * θ) d :=
  rfl

/-- The weight of a domain is nonnegative. -/
theorem markedDomainWeight_nonneg {M κ E₀ εV cA : ℝ} (hεV : 0 ≤ εV) (hcA : 0 ≤ cA) (θ d : ℝ) :
    0 ≤ markedDomainWeight θ M κ E₀ εV cA d := by
  have := activityEpsOne_nonneg (M := M) (E₀ := E₀) hεV hcA
  exact domainWeight_nonneg (by positivity) _ d

/-- **The rate of the weight of a domain** (Core, the proof of `lem:marked-activity`, "The sum"):
for `κ ≥ 6κ₂`, `κ/6 - 2⁹ ≥ 2⁹(6 log 2 + 1) = κ_c`, so that `eq:domain-sum` applies at it.  It is
upstream's `MarkedActivityArith.marked_rates`. -/
theorem kappaC_le_markedDomainRate {κ : ℝ} (hκ : 6 * PolymerGrid.kappa2 ≤ κ) :
    kappaC ≤ κ / 6 - 2 ^ 9 := by
  rw [PolymerGrid.kappa2_eq_two_pow_nine_mul] at hκ
  exact (MarkedActivityArith.marked_rates hκ).2.2

/-- **The rate of the weight of a domain, with a mean** (Core, the proof of `lem:marked-activity`,
"With a mean"): for `κ ≥ 10κ₂` and `θ ≤ 1`, `κ/6 - 2⁹(1 + θ) ≥ κ/6 - 2¹⁰ ≥ κ_c`. -/
theorem kappaC_le_markedDomainRate_sub {κ θ : ℝ} (hκ : 10 * PolymerGrid.kappa2 ≤ κ)
    (hθ : θ ≤ 1) : kappaC ≤ κ / 6 - 2 ^ 9 - 2 ^ 9 * θ := by
  have := PolymerGrid.two_pow_ten_le_kappa2
  have := kappaC_eq
  linarith

/-! ### The last step -/

/-- **The last step of the proof of `lem:marked-activity`** (Core, "The sum"): with
`W ≤ ε_M #(M)`, `#(M) ≤ 81 #(D') + 324 d'` (`lem:contracted-geometry`(v)) and `324 ε_M ≤ 1`, so
that `W ≤ #(D') + d'` (upstream's `MarkedActivityArith.W_bound`), a bound `X e^a e^{-(ρ + 1)d'} e^W`
is at most `X e^{a + #(D')} e^{-ρ d'}`.  The Core takes `ρ = 9/10 κ`. -/
theorem markedActivity_le_of_le_mul_exp {H X a W εM nM nD d ρ : ℝ} (hX : 0 ≤ X) (hεM : 0 ≤ εM)
    (hnD : 0 ≤ nD) (hd : 0 ≤ d) (hW : W ≤ εM * nM) (hnM : nM ≤ 81 * nD + 324 * d)
    (hsmall : 324 * εM ≤ 1)
    (hH : H ≤ X * Real.exp a * Real.exp (-((ρ + 1) * d)) * Real.exp W) :
    H ≤ X * Real.exp (a + nD) * Real.exp (-(ρ * d)) := by
  have hW' := MarkedActivityArith.W_bound hεM hnD hd hW hnM hsmall
  refine hH.trans ?_
  calc X * Real.exp a * Real.exp (-((ρ + 1) * d)) * Real.exp W
      ≤ X * Real.exp a * Real.exp (-((ρ + 1) * d)) * Real.exp (nD + d) := by gcongr
    _ = X * Real.exp (a + nD) * Real.exp (-(ρ * d)) := by
        rw [show -(ρ * d) = -((ρ + 1) * d) + d by ring]
        simp only [Real.exp_add]
        ring

end CoreLean.WilsonLoop
