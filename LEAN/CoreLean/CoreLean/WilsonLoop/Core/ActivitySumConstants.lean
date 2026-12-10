import CoreLean.ActivitySumArith
import CoreLean.WilsonLoop.Core.DomainSum

/-!
# The constants and the rates of the bound of the activities — `eq:activity-sum-constant`

The numbers of `lem:activity-sum` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`): the
constant `ε_H(w)` of `eq:activity-sum-constant`, the weights `w_P` and `w(Y)` of the bonds and of
the domains in its proof, and the rate data of its parts: the rate `11/10 κ` of (i)–(iii) and the
higher rate `5/4 κ` of (iv), with the exponents `377` and `393` of `w_P` and the rates
`κ/5 - 2⁹ - 1` and `7κ/40 - 2⁹ - 2` of `w(Y)`.

## Main definitions

* `activityEpsOne`, `activityBondWeight`, `activityDomainWeight`, `cutoffWeight`: the numbers `ε₁`,
  `w_P`, `w(Y)` of the proof and the weight `e^{-½γ₂r²}` of the cut-offs.
* `activitySumConstant`: `ε_H(w)` of `eq:activity-sum-constant`, and `ε^♯_H(w)` of
  `lem:activity-sum`(iv), as the same definition at the bond exponents `377` and `393`.
* `IsActivitySumRate κ ρ β ρ_D`: the inequalities between the rate `ρ` of the bound, the exponent
  `β` of `w_P` and the rate `ρ_D` of `w(Y)` which the proof of `lem:activity-sum` uses.

## Main statements

* `activitySumConstant_eq`: `ε_H(w)` is the number of `eq:activity-sum-constant`.
* `IsActivitySumRate.of_ten_kappa2_le`, `IsActivitySumRate.sharp_of_ten_kappa2_le`: for
  `κ ≥ 10κ₂`, the rate data of `lem:activity-sum`(i)–(iii) and of (iv).
* `activitySum_le_of_le_mul_exp`: the last step of the proof, for any rate.

## References

* Core, `lem:activity-sum`, `eq:activity-sum-constant`, `eq:domain-sum`, `lem:cube-count`.
-/

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The constant `ε_H(w)` -/

/-- **`ε₁`** (Core, the proof of `lem:activity-sum`, "The terms"): `ε₁ = 4 e^{α₄} M⁸ ε_V / c_A`,
`α₄ = c_A E₀ M⁻⁸`, so that the factor `4e^{α₄}/R_Y` of `eq:activity-term-general` is
`ε₁ e^{-4/5 κ d_n(Y)}` (`activityBound_eq_mul_prod`). -/
def activityEpsOne (M E₀ εV cA : ℝ) : ℝ :=
  4 * Real.exp (cA * E₀ / M ^ 8) * (M ^ 8 * εV / cA)

/-- **The weight `w_P = e^{βκ + 32} w` of a bond** in the proof of `lem:activity-sum` (Core, "The
sum"), with `β = 377` in (i)–(iii) and `β = 393` in (iv). -/
def activityBondWeight (β κ w : ℝ) : ℝ :=
  Real.exp (β * κ + 32) * w

/-- **The weight `e^{-½γ₂r²}` of the cut-offs** (Core, `lem:activity-term`, step D;
`lem:activity-sum`(i)), with `γ₂ = c_A M⁻⁴` and `r = t/2`: the factor of the cut-offs of a pair
`(𝐃, P)` has `K_𝔠 = (e^{-½γ₂r²})^{#P}` (`IsActivitySetting.isActivityFactor_cutoffFactor`). -/
def cutoffWeight (cA M t : ℝ) : ℝ :=
  Real.exp (-(1 / 2 * (cA / M ^ 4) * (t / 2) ^ 2))

/-- **`ε_H(w)`** (Core, `eq:activity-sum-constant`, in the form of the end of the proof of
`lem:activity-sum`): `L⁴ c_dom (1 + 2¹²M⁴) e^{19κ + 2⁹} ε₁ + 8(LM)⁴ w_P`, with
`c_dom = 2^{6·2¹⁰} + 1` (`PolymerGrid.D7`) and `w_P = e^{βκ + 32} w`.  At `β = 377` it is the
Core's `ε_H(w) = 4L⁴(2^{6·2¹⁰} + 1)(1 + 2¹²M⁴) e^{19κ + 2⁹ + α₄} M⁸ε_V/c_A + 8(LM)⁴ e^{377κ + 32} w`
(`activitySumConstant_eq`), and at `β = 393` the number `ε^♯_H(w)` of `lem:activity-sum`(iv).  The
Core's `ε_H` is `ε_H(e^{-½γ₂r²})`. -/
def activitySumConstant (β L M κ E₀ εV cA w : ℝ) : ℝ :=
  L ^ 4 * PolymerGrid.D7 * (1 + 2 ^ 12 * M ^ 4) * Real.exp (19 * κ + 2 ^ 9) *
      activityEpsOne M E₀ εV cA +
    8 * (L * M) ^ 4 * activityBondWeight β κ w

section ActivitySumConstant

variable {β L M κ E₀ εV cA w t : ℝ}

/-- `ε₁ ≥ 0`. -/
theorem activityEpsOne_nonneg (hεV : 0 ≤ εV) (hcA : 0 ≤ cA) : 0 ≤ activityEpsOne M E₀ εV cA := by
  unfold activityEpsOne
  positivity

/-- `w_P ≥ 0`. -/
theorem activityBondWeight_nonneg (hw : 0 ≤ w) : 0 ≤ activityBondWeight β κ w := by
  unfold activityBondWeight
  positivity

/-- `e^{-½γ₂r²} > 0`. -/
theorem cutoffWeight_pos : 0 < cutoffWeight cA M t :=
  Real.exp_pos _

/-- `(e^{-½γ₂r²})^k = e^{-½γ₂r²k}`. -/
theorem cutoffWeight_pow (k : ℕ) :
    cutoffWeight cA M t ^ k = Real.exp (-(1 / 2 * (cA / M ^ 4) * (t / 2) ^ 2 * k)) := by
  rw [cutoffWeight, ← Real.exp_nat_mul]
  ring_nf

/-- **`ε_H(w)` is the number of `eq:activity-sum-constant`** (Core), with `e^{βκ + 32}` in the
place of `e^{377κ + 32}`; at `β = 393` it is `ε^♯_H(w)` of `lem:activity-sum`(iv). -/
theorem activitySumConstant_eq :
    activitySumConstant β L M κ E₀ εV cA w =
      4 * L ^ 4 * PolymerGrid.D7 * (1 + 2 ^ 12 * M ^ 4) *
          Real.exp (19 * κ + 2 ^ 9 + cA * E₀ / M ^ 8) * (M ^ 8 * εV / cA) +
        8 * (L * M) ^ 4 * Real.exp (β * κ + 32) * w := by
  rw [activitySumConstant, activityEpsOne, activityBondWeight, Real.exp_add (19 * κ + 2 ^ 9)]
  ring

/-- `ε_H(w) ≥ 0`. -/
theorem activitySumConstant_nonneg (hεV : 0 ≤ εV) (hcA : 0 ≤ cA) (hw : 0 ≤ w) :
    0 ≤ activitySumConstant β L M κ E₀ εV cA w := by
  have := PolymerGrid.D7_pos
  have := activityEpsOne_nonneg (M := M) (E₀ := E₀) hεV hcA
  have := activityBondWeight_nonneg (β := β) (κ := κ) hw
  unfold activitySumConstant
  positivity

variable (β L M κ E₀ εV cA) in
/-- `ε_H(w)` grows with `w`. -/
theorem activitySumConstant_mono : Monotone (activitySumConstant β L M κ E₀ εV cA) :=
  fun w w' h ↦ by
    unfold activitySumConstant activityBondWeight
    gcongr

end ActivitySumConstant

/-- **The weight `w(Y)` of a domain** in the proof of `lem:activity-sum` (Core, "The sum"):
`ε₁(1 + 2¹²M⁴) e^{19κ + 2⁹} e^{-ρ d}` for a domain of linear size `d`, with the rate
`ρ = κ/5 - 2⁹ - 1` in (i), (ii), `ρ = κ/5 - 2⁹(1 + θ) - 1` in (iii) and `ρ = 7κ/40 - 2⁹ - 2` in
(iv). -/
def activityDomainWeight (M κ E₀ εV cA ρ d : ℝ) : ℝ :=
  activityEpsOne M E₀ εV cA * (1 + 2 ^ 12 * M ^ 4) * Real.exp (19 * κ + 2 ^ 9) *
    Real.exp (-(ρ * d))

/-- The weight of a domain is nonnegative. -/
theorem activityDomainWeight_nonneg {M κ E₀ εV cA : ℝ} (hεV : 0 ≤ εV) (hcA : 0 ≤ cA) (ρ d : ℝ) :
    0 ≤ activityDomainWeight M κ E₀ εV cA ρ d := by
  have := activityEpsOne_nonneg (M := M) (E₀ := E₀) hεV hcA
  unfold activityDomainWeight
  positivity

/-- A factor `e^{a d}` lowers the rate of the weight of a domain by `a` (Core, the proof of
`lem:activity-sum`, "(iii)": `e^{2⁹θ d_n(Y)} w(Y)` has the rate `κ/5 - 2⁹(1 + θ) - 1`). -/
theorem exp_mul_activityDomainWeight (M κ E₀ εV cA a ρ d : ℝ) :
    Real.exp (a * d) * activityDomainWeight M κ E₀ εV cA ρ d =
      activityDomainWeight M κ E₀ εV cA (ρ - a) d := by
  simp only [activityDomainWeight]
  rw [mul_left_comm, ← Real.exp_add]
  ring_nf

/-- A factor of the weight of a bond is a factor of `w` (Core, the proof of `lem:activity-sum`,
"(iii)": `e^{32θ} w_P` is `w_P` with `e^{32θ} w` in the place of `w`). -/
theorem mul_activityBondWeight (β κ a w : ℝ) :
    a * activityBondWeight β κ w = activityBondWeight β κ (a * w) := by
  simp only [activityBondWeight]
  ring

/-! ### The rates -/

/-- `κ₂ ≥ 2¹⁰`: `κ₂ = 2¹⁰(3 log 2 + 1)`. -/
theorem PolymerGrid.two_pow_ten_le_kappa2 : (2 : ℝ) ^ 10 ≤ PolymerGrid.kappa2 := by
  have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
  unfold PolymerGrid.kappa2
  nlinarith

/-- **The rate of the sum over the domains** (Core, the proof of `lem:activity-sum`, "The sum"): for
`κ ≥ 10κ₂`, `κ/5 - 2⁹ - 1 ≥ κ_c`, the rate of `eq:domain-sum`. -/
theorem kappaC_le_of_ten_kappa2_le {κ : ℝ} (hκ : 10 * PolymerGrid.kappa2 ≤ κ) :
    kappaC ≤ κ / 5 - 2 ^ 9 - 1 := by
  have := PolymerGrid.two_pow_ten_le_kappa2
  rw [kappaC_eq]
  linarith

/-- **The rate data of `lem:activity-sum`** (Core, the proof, "The sum", "(iii)" and "(iv)"): the
inequalities which the proof uses between `κ`, the rate `ρ` of the bound (`τ = ρ + 2`), the
exponent `β` of the weight `w_P = e^{βκ + 32} w` of a bond and the rate `ρ_D` of the weight `w(Y)`
of a domain.  Multiplied by `τ`, `eq:activity-sum-geometry`
`d ≤ ½ Σ_{Y ∈ 𝐃} d_n(Y) + 15 #𝐃 + 314 #P + 3 #σ` gives
`τ d ≤ (4/5 κ - ρ_D - 2⁹ - 1) Σ d_n(Y) + 19κ #𝐃 + βκ #P + 4κ #σ`, and `ρ_D - 2⁹ ≥ κ_c` leaves room
for the factor `e^{θ #(Z₀)}`, `θ ≤ 1`, of (iii) in `eq:domain-sum`.  For `κ ≥ 10κ₂`, the rate
`11/10 κ` with `β = 377`, `ρ_D = κ/5 - 2⁹ - 1` (`IsActivitySumRate.of_ten_kappa2_le`) and the rate
`5/4 κ` with `β = 393`, `ρ_D = 7κ/40 - 2⁹ - 2` (`IsActivitySumRate.sharp_of_ten_kappa2_le`) have
them. -/
structure IsActivitySumRate (κ ρ β ρD : ℝ) : Prop where
  /-- The rate is nonnegative. -/
  nonneg : 0 ≤ ρ
  /-- The coefficient of `Σ d_n(Y)`: `τ/2 ≤ 4/5 κ - ρ_D - 2⁹ - 1`. -/
  half_add_le : (ρ + 2) / 2 + ρD + 2 ^ 9 + 1 ≤ 4 / 5 * κ
  /-- The coefficient of `#𝐃`: `15τ ≤ 19κ`. -/
  fifteen_mul_le : 15 * (ρ + 2) ≤ 19 * κ
  /-- The coefficient of `#P`: `314τ ≤ βκ`. -/
  bond_mul_le : 314 * (ρ + 2) ≤ β * κ
  /-- The coefficient of `#σ`: `3τ ≤ 4κ = κ₁`. -/
  three_mul_le : 3 * (ρ + 2) ≤ 4 * κ
  /-- `eq:domain-sum` applies at the rate `ρ_D - 2⁹θ`, `θ ≤ 1`. -/
  kappaC_add_le : kappaC + 2 ^ 9 ≤ ρD

namespace IsActivitySumRate

variable {κ : ℝ}

/-- **The rate data of `lem:activity-sum`(i)–(iii)** (Core): for `κ ≥ 10κ₂`, the rate `11/10 κ`,
`τ = 11/10 κ + 2`, with `w_P = e^{377κ + 32} w` and the rate `κ/5 - 2⁹ - 1` of `w(Y)`. -/
theorem of_ten_kappa2_le (hκ : 10 * PolymerGrid.kappa2 ≤ κ) :
    IsActivitySumRate κ (11 / 10 * κ) 377 (κ / 5 - 2 ^ 9 - 1) := by
  have := PolymerGrid.two_pow_ten_le_kappa2
  have := kappaC_eq
  constructor <;> linarith

/-- **The rate data of `lem:activity-sum`(iv)** (Core): for `κ ≥ 10κ₂ ≥ 2¹²`, the higher rate
`5/4 κ`, `τ = 5/4 κ + 2`, with `15τ ≤ 19κ`, `314τ ≤ 393κ`, `3τ ≤ 4κ - 1`, the weight
`w_P = e^{393κ + 32} w` and the rate `7κ/40 - 2⁹ - 2` of `w(Y)`. -/
theorem sharp_of_ten_kappa2_le (hκ : 10 * PolymerGrid.kappa2 ≤ κ) :
    IsActivitySumRate κ (5 / 4 * κ) 393 (7 / 40 * κ - 2 ^ 9 - 2) := by
  have := PolymerGrid.two_pow_ten_le_kappa2
  have := kappaC_eq
  constructor <;> linarith

variable {ρ β ρD : ℝ} (h : IsActivitySumRate κ ρ β ρD)
include h

/-- `κ ≥ 0`. -/
theorem kappa_nonneg : 0 ≤ κ := by
  linarith [h.nonneg, h.three_mul_le]

/-- **`eq:domain-sum` at the rate of (iii)** (Core, the proof of `lem:activity-sum`, "(iii)"): for
`θ ≤ 1`, `ρ_D - 2⁹θ ≥ κ_c`. -/
theorem kappaC_le_sub {θ : ℝ} (hθ : θ ≤ 1) : kappaC ≤ ρD - 2 ^ 9 * θ := by
  linarith [h.kappaC_add_le]

end IsActivitySumRate

/-- **The last step of the proof of `lem:activity-sum`** (Core, "The sum"), at any rate `ρ`: with
`W ≤ ε_H #(Z)`, `#(Z) ≤ 2⁹(1 + d)` (`lem:cube-count`) and `2⁹ ε_H ≤ 1`, a bound
`K e^{-(ρ + 2) d} W e^W` is at most `2¹¹ K ε_H e^{-ρ d}`.  It is upstream's
`ActivitySumArith.final_bound`, stated there for `ρ = 11/10 κ`. -/
theorem activitySum_le_of_le_mul_exp {W εH nZ d K ρ H : ℝ} (hd : 0 ≤ d) (hK : 0 ≤ K)
    (hεH : 0 ≤ εH) (hW0 : 0 ≤ W) (hW : W ≤ εH * nZ) (hnZ : nZ ≤ 2 ^ 9 * (1 + d))
    (hsmall : 2 ^ 9 * εH ≤ 1) (hH : H ≤ K * Real.exp (-((ρ + 2) * d)) * (W * Real.exp W)) :
    H ≤ 2 ^ 11 * K * εH * Real.exp (-(ρ * d)) := by
  have hρ : 11 / 10 * (10 / 11 * ρ) = ρ := by ring
  have h := ActivitySumArith.final_bound (κ := 10 / 11 * ρ) (H := H) hd hK hεH hW0 hW hnZ hsmall
    (by rwa [hρ])
  rwa [hρ] at h

end CoreLean.WilsonLoop
