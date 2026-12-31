module

public import CoreLean.WilsonLoop.Core.MovedFamilyConstants

/-!
# The averages of a regular gauge field: the linear part of the first average

The linear part `Q₁ = Q(U)` of the first average keeps the supremum of a `1`-form up to `C`,
and its gradient and Hölder numbers with the transports of `M(U)` up to
`C α_r (a₀/a_j)` and `C α_r (a₀/a_j)^{1-β}` times the lower numbers.

## Main statements

* `exists_regularAverageFieldBounds`: numbers `C ≥ 1`, `c ∈ (0, 1]` with
  `RegularAverageFieldBounds`.

## References

Supplement `lem:regular-averages`(ii), `def:regular-families`. Core `prop:relative-average`,
`lem:moved-transports`.
-/

@[expose] public section

noncomputable section

open Set

namespace CoreLean

variable {N : ℕ} {G : GaugeGroup N}

namespace WilsonLoop

/-- **Supplement `lem:regular-averages`(ii)**: the numbers `C ≥ 1`, `c ∈ (0, 1]` exist, depending
on `L` and `G` only. -/
theorem exists_regularAverageFieldBounds [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ C c : ℝ, 1 ≤ C ∧ c ∈ Ioc (0 : ℝ) 1 ∧ RegularAverageFieldBounds G L C c := sorry

end WilsonLoop

end CoreLean
