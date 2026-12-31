module

public import CoreLean.WilsonLoop.Core.MovedFamilyConstants

/-!
# The averages of a regular gauge field: sources

The first averages `Q'₁ψ` of a `0`-form and `Q^{(2)}_1K` of a `2`-form of run B, read on a
domain `X` of run A with the transports of `M(U)`, keep the suprema and the Hölder numbers of
`ψ`, `K` on `X⁺` up to `C α_r (a₀/a_j)` times the supremum, when the plaquettes of `U` on `X⁺`
are at most `α_r (a₋₁/a_j)²`.

## Main statements

* `exists_regularAverageSourceBounds`: numbers `C ≥ 1`, `c ∈ (0, 1]` with
  `RegularAverageSourceBounds`.

## References

Supplement `lem:regular-averages`(i), `def:regular-families`. Core `prop:relative-average`,
`lem:moved-transports`.
-/

@[expose] public section

noncomputable section

open Set

namespace CoreLean

variable {N : ℕ} {G : GaugeGroup N}

namespace WilsonLoop

/-- **Supplement `lem:regular-averages`(i)**: the numbers `C ≥ 1`, `c ∈ (0, 1]` exist, depending
on `L` and `G` only. -/
theorem exists_regularAverageSourceBounds [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ C c : ℝ, 1 ≤ C ∧ c ∈ Ioc (0 : ℝ) 1 ∧ RegularAverageSourceBounds G L C c := sorry

end WilsonLoop

end CoreLean
