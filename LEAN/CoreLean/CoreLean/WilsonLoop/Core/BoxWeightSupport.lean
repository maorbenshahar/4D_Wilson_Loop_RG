import CoreLean.WilsonLoop.Core.BoxBackground
import CoreLean.WilsonLoop.Core.DeviationTest

/-!
# Where the weight of a box does not vanish

The weight of the box of the operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:box-weight`(i), `eq:box-weight`) is
`w^r_X(V_n) = ∏_b χ̄(‖(1/i) log V'(b)‖/(M₀ ε_n)) exp(-A(ζ_X, U_{n,X}(V_n))/g_n²)`, with
`V' = V_n (V^r_Λ)⁻¹` on the bonds `b` with an end in the box `Λ`, and `0` where the logarithms or
the configuration are not defined.  So `w^r_X(V_n) ≠ 0` says that "the logarithms and the
configuration of `eq:box-weight` are defined and none of its cut-offs vanishes" (Core,
`def:history`(iii)(c)), a condition which reads neither the coupling `g_n` nor the weight `ζ_X` of
the action.  This file states it for a region `Z`, a box `Λ` and a lattice symmetry `h` (the
isometry `r`), at the level of the numbers `CubeTestParams` of the plaquette tests, so that the
histories (`Core/History.lean`) can record it before the weight itself is defined
(`Label.boxWeight`, `Core/BoxWeight.lean`; `Label.isBoxWeightPositive_iff` relates the two).

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.IsBoxWeightPositive`: `V^r_Λ` and `U_{n,Z}(V_n)` are
  defined and, at every bond `b` with an end in `Λ`, `‖V'(b) - 1‖ < 1` (the logarithm converges)
  and the cut-off `χ̄_κ(‖(1/i) log V'(b)‖/c)` does not vanish.

## References

* Core, `def:box-weight`(i), `eq:box-weight`, `def:box-background`(iii), `def:history`(iii)(c).
-/

open scoped Matrix.Norms.L2Operator

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size)) (s : ℝ)

/-- **The weight of the box does not vanish** at the field `V_n` (Core, `eq:box-weight`,
`def:history`(iii)(c): "the logarithms and the configuration of `eq:box-weight` are defined and
none of its cut-offs vanishes"), for the region `Z`, the box `Λ`, the number `s` of the critical
set of the background `V^r_Λ` (`boxBackground`), the lattice symmetry `h` of the isometry `r`,
the softness `κ` and the scale `c` of the cut-offs (the Core's `M₀ ε_n`): the background `V^r_Λ`
is defined (`HasBoxBackground`), the minimiser with free data `U_{n,Z}(V_n)` is defined, and at
every bond `b` of `T^{(n)}` with an end in `Λ`, with `V' = V_n (V^r_Λ)⁻¹`, `‖V'(b) - 1‖ < 1`, so
that the logarithm `(1/i) log V'(b)` (`bondLog`) converges, and the cut-off
`χ̄_κ(‖(1/i) log V'(b)‖/c)` (`softChiReal`) does not vanish.

The Core's logarithm of `V'` presupposes `V^r_Λ`; `Label.boxWeight` takes the junk value `V_n`
for it where it is not defined (ledger #703, #704), so that its support is larger:
`Label.isBoxWeightPositive_iff` says that this condition is `HasBoxBackground` together with
`w^r_X(V_n) ≠ 0`. -/
def IsBoxWeightPositive (h : LatticeSymm (C.cellNum n)) (κ c : ℝ) (V : GField G (C.cellNum n)) :
    Prop :=
  P.HasBoxBackground 𝔱 n hn Z Λ s h V ∧ P.IsFreeDefined 𝔱 n hn Z V ∧
    ∀ b ∈ C.bondsMeeting n hn Λ,
      bondDeviation V (P.boxBackground 𝔱 n hn Z Λ s h V) b < 1 ∧
        softChiReal κ (‖bondLog V (P.boxBackground 𝔱 n hn Z Λ s h V) b‖ / c) ≠ 0

end CubeTestParams

end WilsonLoop

end CoreLean
