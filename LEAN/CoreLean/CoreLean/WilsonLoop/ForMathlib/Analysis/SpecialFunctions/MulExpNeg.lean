module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A factor absorbed by one unit of an exponential rate

`x e^{-κ' x} ≤ e^{-κ d}` for `x ≥ 0`, `κ ≥ 0`, `κ' ≥ κ + 1` and `d ≤ x`: the factor `x` costs one
unit of the rate, since `x ≤ e^x`.  In the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the
proof of `lem:deviation-test-action`) `x = #(Y)` is the number of cubes of a domain, whose number of
bonds is at most `8M⁴#(Y)`, and `d = d_n(Y) ≤ #(Y)` its linear size.

## Main statements

* `Real.mul_exp_neg_mul_le_exp_neg_mul`: the bound.
-/

@[expose] public section

namespace Real

/-- **`x e^{-κ' x} ≤ e^{-κ d}`** for `x ≥ 0`, `κ ≥ 0`, `κ' ≥ κ + 1` and `d ≤ x`: the factor `x` is
absorbed by one unit of the rate (`x ≤ e^x`). -/
theorem mul_exp_neg_mul_le_exp_neg_mul {κ κ' d x : ℝ} (hx : 0 ≤ x) (hκ : 0 ≤ κ)
    (hκ' : κ + 1 ≤ κ') (hd : d ≤ x) : x * exp (-(κ' * x)) ≤ exp (-(κ * d)) := by
  have hxe : x ≤ exp x := by linarith [add_one_le_exp x]
  calc x * exp (-(κ' * x)) ≤ exp x * exp (-(κ' * x)) :=
        mul_le_mul_of_nonneg_right hxe (exp_pos _).le
    _ = exp (-((κ' - 1) * x)) := by rw [← exp_add]; ring_nf
    _ ≤ exp (-(κ * d)) := exp_le_exp.2 <| neg_le_neg <|
        (mul_le_mul_of_nonneg_left hd hκ).trans <| mul_le_mul_of_nonneg_right (by linarith) hx

end Real
