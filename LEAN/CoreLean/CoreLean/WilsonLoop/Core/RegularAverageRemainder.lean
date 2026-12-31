module

public import CoreLean.WilsonLoop.Core.MovedFamilyConstants

/-!
# The averages of a regular gauge field: differences of the remainders

The remainder `r₁` of `eq:moved-average-field` is quadratically small: the three numbers of
`r₁(A₁ + A₂) - r₁(A₁)` are at most `C (a₀/a_j)^{1-β}(2ϱ₁ + ϱ₂)ϱ₂`.

## Main statements

* `exists_regularAverageRemainderBounds`: numbers `C ≥ 1`, `c ∈ (0, 1]` with
  `RegularAverageRemainderBounds`.

## References

Supplement `lem:regular-averages`(iii), `def:regular-families`. Core `prop:relative-average`,
`lem:moved-transports`.
-/

@[expose] public section

noncomputable section

open Set

namespace CoreLean

variable {N : ℕ} {G : GaugeGroup N}

namespace WilsonLoop

/-- **Supplement `lem:regular-averages`(iii)**: the numbers `C ≥ 1`, `c ∈ (0, 1]` exist, depending
on `L` and `G` only. -/
theorem exists_regularAverageRemainderBounds [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ C c : ℝ, 1 ≤ C ∧ c ∈ Ioc (0 : ℝ) 1 ∧ RegularAverageRemainderBounds G L C c := sorry

end WilsonLoop

end CoreLean
