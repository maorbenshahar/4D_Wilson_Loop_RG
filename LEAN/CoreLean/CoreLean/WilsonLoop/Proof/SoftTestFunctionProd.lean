module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import CoreLean.WilsonLoop.Proof.SoftTestFunction

/-!
# Support of a product of soft test functions

## Main statements

* `norm_lt_of_prod_softChiReal_ne_zero` bounds each coordinate.
* `norm_le_of_prod_softChiReal_smul_ne_zero` bounds the sup norm after rescaling.

## Implementation notes

Use the product over the field's index type, including the empty field. For Lie
algebra coordinates pass the matrices, so the cut-off uses their operator norm.

The home of these lemmas is next to `softChiReal_eq_zero_iff` (`Proof/SoftTestFunction.lean`).  They
are here to spare the dependents of that file a rebuild.

## References

* Core, `def:soft-test`, `def:box-weight`, `prop:box-denominator` (“The variable”).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open Finset

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] {κ c : ℝ} {B : ι → E}

/-- Each coordinate is strictly inside the outer radius of a nonzero product of
soft cut-offs (Core, `def:soft-test`). -/
theorem norm_lt_of_prod_softChiReal_ne_zero (hκ : 0 < κ) (hc : 0 < c)
    (h : ∏ i, softChiReal κ (‖B i‖ / c) ≠ 0) (i : ι) :
    ‖B i‖ < (1 + κ) * c :=
  (div_lt_iff₀ hc).mp (lt_of_not_ge (mt (softChiReal_eq_zero hκ)
    (prod_ne_zero_iff.mp h i (mem_univ _))))

/-- The rescaled field has sup norm at most twice the rescaled cut-off radius
(Core, `prop:box-denominator`, `ρ₀ = c/g`). -/
theorem norm_le_of_prod_softChiReal_smul_ne_zero [NormedSpace ℝ E] {g : ℝ}
    (hκ : 0 < κ) (hκ' : κ ≤ 1) (hc : 0 < c) (hg : 0 < g)
    (h : ∏ i, softChiReal κ (‖g • B i‖ / c) ≠ 0) :
    ‖B‖ ≤ 2 * (c / g) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  have hi := norm_lt_of_prod_softChiReal_ne_zero (B := g • B) hκ hc h i
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hg.le, mul_comm g] at hi
  rw [← mul_div_assoc, le_div_iff₀ hg]
  exact hi.le.trans (mul_le_mul_of_nonneg_right (by linarith) hc.le)

end CoreLean.WilsonLoop
