import CoreLean.MomentumMinimal
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Lagrange

/-!
# Upstream's fibre energy through the wedge norm

Upstream's `MomentumMinimal` (Core `prop:momentum-space`(iv)) writes the curvature energy
`½ Σ_{μν} |∂_μ a_ν - ∂_ν a_μ|²` of an amplitude `a` with the difference symbol `∂` out in
coordinates (in `Fq`, `VF`, `lagrange`, `MomentumSymbols.fibre_minimum`), with its own squared norm
`nsq` and inner product `ip` of `ℂ^4`.  This file reads `lagrange` and `Fq` through `wedgeNormSq`
(`ForMathlib/Analysis/InnerProductSpace/Lagrange.lean`), the general wedge norm with its API, so
that our statements use the one notion.

## Main statements

* `MomentumMinimal.wedgeNormSq_eq_nsq_mul_nsq_sub`: upstream's `lagrange`,
  `wedgeNormSq x y = nsq x * nsq y - ‖ip x y‖²`.
* `MomentumMinimal.wedgeNormSq_eq_nsq_mul_nsq`, `wedgeNormSq_le_nsq_mul_nsq`: the values on
  orthogonal vectors and the bound by `nsq x * nsq y`.
* `MomentumMinimal.Fq_eq_sum_wedgeNormSq`: `F(a) = Σ_l ‖∂(l) ∧ a(l)‖²`.

## Implementation notes

Upstream candidates, for `CoreLean/MomentumMinimal.lean`, where `Fq` and `lagrange` would be
restated through `wedgeNormSq`; upstream's files are not edited here (`MomentumMinimal` has about
1,900 modules downstream).
-/

open Finset

noncomputable section

namespace CoreLean.MomentumMinimal

/-- **Lagrange's identity** in upstream's notation (upstream's `lagrange`):
`‖x ∧ y‖² = nsq x * nsq y - ‖ip x y‖²`. -/
theorem wedgeNormSq_eq_nsq_mul_nsq_sub (x y : Fin 4 → ℂ) :
    wedgeNormSq x y = nsq x * nsq y - ‖ip x y‖ ^ 2 :=
  lagrange x y

/-- **For `ip x y = 0`**, `‖x ∧ y‖² = nsq x * nsq y`. -/
theorem wedgeNormSq_eq_nsq_mul_nsq {x y : Fin 4 → ℂ} (h : ip x y = 0) :
    wedgeNormSq x y = nsq x * nsq y :=
  wedgeNormSq_eq_of_inner_eq_zero h

/-- `‖x ∧ y‖² ≤ nsq x * nsq y`. -/
theorem wedgeNormSq_le_nsq_mul_nsq (x y : Fin 4 → ℂ) : wedgeNormSq x y ≤ nsq x * nsq y :=
  wedgeNormSq_le x y

/-- **Upstream's fibre energy is a sum of wedge norms**:
`F(a) = ½ Σ_l Σ_{μν} |∂_μ(l) a_ν(l) - ∂_ν(l) a_μ(l)|² = Σ_l ‖∂(l) ∧ a(l)‖²`. -/
theorem Fq_eq_sum_wedgeNormSq {ι : Type*} [Fintype ι] (D a : ι → Fin 4 → ℂ) :
    Fq D a = ∑ l, wedgeNormSq (D l) (a l) := by
  rw [Fq, mul_sum]
  rfl

end CoreLean.MomentumMinimal
