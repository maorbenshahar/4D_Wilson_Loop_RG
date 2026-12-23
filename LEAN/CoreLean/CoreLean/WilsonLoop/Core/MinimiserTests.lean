import CoreLean.WilsonLoop.Core.History
import CoreLean.WilsonLoop.Core.MeanTransportTests
import CoreLean.WilsonLoop.Core.Minimiser
import CoreLean.WilsonLoop.Core.RetainedTransportRule

/-!
# Tests of a history at the numbers of `thm:minimiser`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) forms the tests of the steps with the numbers
`M₁`, `a^v_0`, `a^v_1` of `thm:minimiser` and a block size `M_c` (`def:cube-minimiser`(ii),
`eq:layer-condition`).  In Lean the numbers are `K : MinimiserConstants G r L`, and the plaquette
tests are a field of `HistoryTests`; this file states that the tests are formed with `K` and
`M_c = L^{eMc}` (`HistoryTests.UsesMinimiserConstants`).  The statements "for the tests of every
cube system with the numbers `K` and `M_c`" quantify over it: `lem:old-tests` and its parts
(`Core/OldTestsHolds.lean`, `Core/OldTestsExistence.lean`), and the setting
`HistoryTests.MinimiserSetting` of the step extends it.

## Main definitions

* `CoreLean.WilsonLoop.HistoryTests.UsesMinimiserConstants`: the scale factor of the cube system is
  `L`, and the plaquette tests are those of `K` and `M_c`
  (`MinimiserConstants.cubeTestParams`).

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.UsesMinimiserConstants.r_eq` and the other `_eq` lemmas of the
  namespace: the numbers and the rule of the tests are those of `K`, for rewriting and substituting.
* `CoreLean.WilsonLoop.HistoryTests.UsesMinimiserConstants.exists_ofRetained_eq_iff`: the transport
  rule of such tests is one of the Core's two rules, `TransportRule.ofRetained t`, iff it is `ax` or
  the tests use the mean transports.

## References

* Core, `thm:minimiser`, `def:cube-minimiser`(ii), `eq:layer-condition`, `lem:old-tests`.
-/

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  (H : HistoryTests C G) {r : ℝ} {L : ℕ}

/-- **The tests are formed with the numbers `K` of `thm:minimiser` and the block size
`M_c = L^{eMc}`** (Core, `def:cube-minimiser`(ii)): the scale factor of the cube system is `L`, and
the plaquette tests are those of `K` and `M_c` (`MinimiserConstants.cubeTestParams`: the radius
`r_G`, the block size `M_c ≤ L^{m_𝕋}` and the numbers `M₁`, `a^v_0`, `a^v_1`,
`MinimiserConstants.eq_cubeTestParams_iff`).  The other numbers `κ_s`, `ε_j`, `ϑ_j` and the
transport rule `𝔱` of the tests are free. -/
structure UsesMinimiserConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) : Prop where
  /-- The scale factor of the cube system is `L`. -/
  L_eq : C.L = L
  /-- `M_c ≤ L^{m_𝕋}`. -/
  eMc_le_mT : eMc ≤ C.mT
  /-- The plaquette tests are those of `K` and `M_c`. -/
  cubeTest_eq : H.cubeTest = K.cubeTestParams hr hG C eMc eMc_le_mT

namespace UsesMinimiserConstants

variable {H} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  (h : H.UsesMinimiserConstants K hr hG eMc)
include h

/-- The radius `r_G` of the tests is the radius `r` of `K`.  A statement at the constants `r`, `L`
is used for the tests by substituting this equation and `L_eq`. -/
theorem r_eq : H.cubeTest.r = r := by rw [h.cubeTest_eq]; rfl

/-- The exponent of the block size `M_c = L^{eMc}` of the tests is `eMc`. -/
theorem eMc_eq : H.cubeTest.eMc = eMc := by rw [h.cubeTest_eq]; rfl

/-- The number `M₁` of the tests is that of `K`. -/
theorem M₁_eq : H.cubeTest.M₁ = K.M₁ := by rw [h.cubeTest_eq]; rfl

/-- The distance `M₁` of the tests is positive. -/
theorem cubeTest_M₁_pos : 0 < H.cubeTest.M₁ := h.M₁_eq ▸ K.M₁_pos

/-- `M₁ ≤ M_c` for the numbers of the tests, if `R₂ M₁ ≤ M_c`. -/
theorem M₁_le (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc := by
  rw [h.M₁_eq, h.eMc_eq]
  exact (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc

/-- The number `a^v_0` of the tests is that of `K`. -/
theorem a₀v_eq : H.cubeTest.a₀v = K.a₀v := by rw [h.cubeTest_eq]; rfl

/-- The number `a^v_1` of the tests is that of `K`. -/
theorem a₁v_eq : H.cubeTest.a₁v = K.a₁v := by rw [h.cubeTest_eq]; rfl

/-- The mean transports at the radius and the Lie input of the tests are those of `K`. -/
theorem mean_eq :
    TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG =
      TransportRule.mean C.toScales hr hG := by
  rw [h.cubeTest_eq]; rfl

/-- The rule of tests with the mean transports is the rule `m` of `K`. -/
theorem 𝔱_eq (h𝔱 : H.UsesMeanTransports) : H.𝔱 = TransportRule.mean C.toScales hr hG :=
  Eq.trans h𝔱 h.mean_eq

/-- **The Core's two transport rules for the tests** (Core, `def:transports`: `𝔱 ∈ {ax, m}`): the
rule of the tests is `TransportRule.ofRetained t` for some `t`, at the radius and the Lie input of
`K`, iff it is `ax` or the tests use the mean transports (`UsesMeanTransports`). -/
theorem exists_ofRetained_eq_iff :
    (∃ t, TransportRule.ofRetained C.toScales hr hG t = H.𝔱) ↔
      H.𝔱 = TransportRule.ax G C.toScales ∨ H.UsesMeanTransports := by
  rw [← TransportRule.eq_ax_or_eq_mean_iff, UsesMeanTransports, h.mean_eq]

/-- Tests which use the mean transports have one of the Core's two rules. -/
theorem exists_ofRetained_eq (h𝔱 : H.UsesMeanTransports) :
    ∃ t, TransportRule.ofRetained C.toScales hr hG t = H.𝔱 :=
  h.exists_ofRetained_eq_iff.2 (.inr h𝔱)

end UsesMinimiserConstants

end HistoryTests

end WilsonLoop

end CoreLean
