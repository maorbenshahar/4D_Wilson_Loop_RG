module

public import CoreLean.WilsonLoop.Core.MovedFamilyConstants

/-!
# The averages of a regular gauge field: the values in `𝔤^c`

The field `Y_U(Z)` of a small form `Z` with values in `𝔤^c`, and the second entry of the
pull-back of forms with values in `𝔤^c`, have their values in `𝔤^c` on the bonds of `X`.

## Main statements

* `exists_regularAverageValues`: a number `c ∈ (0, 1]` with `RegularAverageValues`.

## References

Supplement `lem:regular-averages` (all forms have their values in `𝔤^c`), `eq:moved-average-field`,
`eq:pull-back`, `def:regular-families`. Core `prop:relative-average`, `lem:moved-transports`.
-/

@[expose] public section

noncomputable section

open Set

namespace CoreLean

variable {N : ℕ} {G : GaugeGroup N}

namespace WilsonLoop

/-- **Supplement `lem:regular-averages`, the values in `𝔤^c`**: the number `c ∈ (0, 1]` exists,
depending on `L` and `G` only. -/
theorem exists_regularAverageValues [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ c : ℝ, c ∈ Ioc (0 : ℝ) 1 ∧ RegularAverageValues G L c := sorry

end WilsonLoop

end CoreLean
