module

public import CoreLean.WilsonLoop.Core.MovedFamilyConstants

/-!
# The averages of a regular gauge field: the transpose of the lift

The transpose `𝓛(U)ᵀ` of the torus lift maps the forms of run B, bounded on the interior bonds
of `X⁺`, to forms of run A bounded on the interior bonds of `X`, up to a factor `C`.

## Main statements

* `exists_regularAverageLiftBounds`: numbers `C ≥ 1`, `c ∈ (0, 1]` with
  `RegularAverageLiftBounds`.

## References

Supplement `lem:regular-averages`(i) (the last bound), `def:regular-families`.
Core `prop:relative-average`, `lem:moved-transports`.
-/

@[expose] public section

noncomputable section

open Set

namespace CoreLean

variable {N : ℕ} {G : GaugeGroup N}

namespace WilsonLoop

/-- **Supplement `lem:regular-averages`(i), the last bound**: the numbers `C ≥ 1`, `c ∈ (0, 1]`
exist, depending on `L` and `G` only. -/
theorem exists_regularAverageLiftBounds [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ C c : ℝ, 1 ≤ C ∧ c ∈ Ioc (0 : ℝ) 1 ∧ RegularAverageLiftBounds G L C c := sorry

end WilsonLoop

end CoreLean
