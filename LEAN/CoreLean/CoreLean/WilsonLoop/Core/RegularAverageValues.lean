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
depending on `L` and `G` only.

Open. The Supplement does not state it: its forms all have their values in `𝔤^c`, and the moved
pairs of `lem:moved-families` lie in `𝔘^c`. It is expected from Core `prop:relative-average`
(the average `M(U)` lies in `G`) and `lem:moved-transports`, for a radius small enough that the
logarithms stay on their branch. `RegularAverageValues` asks more than the source's setting:
any forms with values in `𝔤^c` (no skew-symmetry of `K`), and the second entry at every bond of
`X`, including the bonds at the boundary, whose backward differences read sites outside `X`. -/
theorem exists_regularAverageValues [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ c : ℝ, c ∈ Ioc (0 : ℝ) 1 ∧ RegularAverageValues G L c := sorry

end WilsonLoop

end CoreLean
