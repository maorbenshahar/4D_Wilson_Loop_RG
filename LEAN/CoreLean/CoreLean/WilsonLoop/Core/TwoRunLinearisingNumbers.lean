module

public import CoreLean.WilsonLoop.Core.ParameterRemainderRows

/-!
# The cube bound and linearising radius of two runs

## Main definitions

* `TwoRunNumbers.IsLinearisingFor` records the bounds on the numbers of a step at prescribed
  constants for the remainder rows.
* `TwoRunNumbers.IsLinearising` requires those bounds at constants for which the row estimates
  hold uniformly for parameter families of the same scale factor.

## Implementation notes

The two runs use the same cube bound and the same ball for the linearising equation.
The strict radius inequality places the closed ball of radius `a₃` inside the domain
of analyticity used in Core `prop:linearising-pair`. The second inequality ensures that
the quadratic estimate there bounds the correction by `a₃`.
Positivity of `ccube` and `a₃` is recorded separately in `TwoRunNumbers.IsChosenFor`.

## References

* Supplement `def:two-run-step`, `lem:two-run-parameter-operators`, `lem:two-run-linearising`.
* Core `prop:parameter-field`, `lem:constraint-remainder`, `prop:linearising-pair`.
-/

public section

namespace CoreLean.WilsonLoop.TwoRunNumbers

open WalkLocal

/-- Bounds for the linearising equation of Supplement `lem:two-run-linearising`, at prescribed
row constants. The radius of Core `prop:linearising-pair` uses the operator bound `B_s` with
the matrix norm factor `√N` as in `ParameterFamilies.analyticAt_linearise_of_row_bounds`. -/
structure IsLinearisingFor (ν : TwoRunNumbers) (N : ℕ) (c ε C₂ C₃ : ℝ) : Prop where
  /-- The cube domains lie within the threshold of the remainder estimates. -/
  ccube_mem : ν.ccube ∈ Set.Icc (0 : ℝ) c
  /-- The common bound of the operators in Supplement `lem:two-run-parameter-operators`. -/
  one_le_Bs : 1 ≤ ν.Bs
  /-- The closed ball of radius `a₃` lies inside the contraction radius. -/
  a₃_lt : ν.a₃ < retainedLinearisingRadius ν.L ε ((C₂ + 1) * (ν.L : ℝ) ^ 2)
    ((C₃ + 1) * (ν.L : ℝ) ^ 2) (ν.Bs * Real.sqrt N)
  /-- The quadratic bound on the correction is at most `a₃` on that ball for positive `a₃`. -/
  two_mul_a₃_le : 2 * ((C₂ + 1) * (ν.L : ℝ) ^ 2) * ν.a₃ ≤ 1

/-- The upper bound on the cube constant in the choice of Core `prop:parameter-field`. -/
theorem IsLinearisingFor.ccube_le {ν : TwoRunNumbers} {N : ℕ} {c ε C₂ C₃ : ℝ}
    (h : ν.IsLinearisingFor N c ε C₂ C₃) : ν.ccube ≤ c :=
  h.ccube_mem.2

/-- The numbers satisfy the bounds of Supplement `lem:two-run-linearising` at a common
choice of constants for the rows of Core `lem:constraint-remainder`. -/
structure IsLinearising {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (ν : TwoRunNumbers) : Prop where
  /-- The same threshold and row constants apply to the chosen numbers and to the estimates. -/
  out : ∃ c ε C₂ C₃ C_Q C_K : ℝ, 0 < ε ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C_Q ∧ 0 ≤ C_K ∧
    ParameterFamilies.HasRemainderRows hG ν.L c ε C₂ C₃ C_Q C_K ∧ ν.IsLinearisingFor N c ε C₂ C₃

end CoreLean.WilsonLoop.TwoRunNumbers
