import CoreLean.WilsonLoop.Core.BoxEntryGauge
import CoreLean.WilsonLoop.Core.DataActionGradient
import CoreLean.WilsonLoop.Core.DataActionSupport
import CoreLean.WilsonLoop.Core.FreeDataHessian
import CoreLean.WilsonLoop.Core.SupportedMinimalOrbit

/-!
# Existence of the free-data constants

## Main statements

* `exists_isFreeDataConstants_isCriticalClosedConstants` asks for the constants of
  `prop:free-data` with closed critical small fields.
* `free_data` gives the proposition by forgetting closedness.

## Implementation notes

The field, its critical set and the predicates on the constants are defined in
`FreeData`. The Hessian estimate uses those definitions in the proof of existence.

## References

Core, `prop:free-data`, `lem:data-action`, `lem:box-gauges`, `lem:free-hessian`.
-/

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **`prop:free-data` with closed critical small fields** (owed; implicit in the Core): there
are numbers `c₉`, `B₈` of `prop:free-data` (`MinimiserConstants.IsFreeDataConstants`) at which the
critical small fields form a closed set (`MinimiserConstants.IsCriticalClosedConstants`).  This
implies `free_data`, and the `c₉` of the later sections is to be taken from it.

The source is `lem:data-action`(i) (with `thm:minimiser` and `thm:background-field`): the data of
an `s`-small field are regular with the constant `s` (the averages of its straight extension, as
for `U^e` in the proof of `prop:free-data`), so that for `c₉` small `U_{n,Z}` is defined near it
and the least action is a holomorphic function `Φ` of the variation of the data; its derivative
is continuous, so that the critical points form a closed subset of the closed set of the `s`-small
fields.  The Core's `c₉` is chosen small enough for its proof of `prop:free-data`, and this asks
only more smallness of it; for large `s` the closedness need not hold
(`MinimiserConstants.IsCriticalClosedConstants`).

This closedness makes the background `V^r_Λ` of the box Borel
(`CubeTestParams.measurable_boxBackground_of_isClosed`, ledger #669); at the box `Λ_X` of a small
and old component, a region with `IsFreeDataRegion`, this is
`Label.IsSmallOld.isBoxWeightMeasurable` (`Core/TreatedBoxRegion.lean`). -/
theorem exists_isFreeDataConstants_isCriticalClosedConstants {r : ℝ} [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (K : MinimiserConstants G r L) (hK : K.IsMinimalOrbit hr hG) (eMc : ℕ)
    (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ ∧ K.IsCriticalClosedConstants hr hG eMc c₉ := by
  -- Match the critical extensions on the entry bonds and compare them (lem:box-gauges(ii)).
  have _ := @GField.existsUnique_gauge_eq_on_boxEntry
  have _ := @GField.hsDist_gauge_le_four_mul_sq_of_boxEntry
  have _ := @entry_poincare_box.{0} -- lem:free-hessian, lem:box-gauges(iii)
  have _ := @MinimiserConstants.free_hessian_pure_gauge_inner -- lem:free-hessian
  -- lem:data-action(i),(ii) at the minimal sequence of Z (proof of prop:free-data)
  have _ := @RetainedVariational.RetainedVariationalProblemOnSupportAt.exists_dataAction
  -- The top-layer expansion of lem:data-action(iii) gives the bracket in lem:free-hessian.
  have _ := @RetainedVariational.dataAction_top_layer
  -- Its cutoff `a^v_0` is at least that of `K`, with the same minimisers.
  have _ := @RetainedVariational.RetainedSupportedMinimalOrbitAt.supportedMinimalField_iff
  sorry

/-- **`prop:free-data`** (Core, the minimiser with free data): for every system of numbers `K` of
`thm:minimiser` at which its conclusion holds, and every block size `M_c = L^{eMc}` of the minimal
sequences with `R₂ M₁ ≤ M_c`, there are numbers `c₉ > 0` and `B₈ ≥ 1` of the proposition
(`MinimiserConstants.IsFreeDataConstants`).

The Core's numbers `c₉`, `B₈` depend on `L` and `G` only; here they may depend on `K` and `M_c`,
which the Core fixes as functions of `L` and `G`.  It follows from the stronger
`exists_isFreeDataConstants_isCriticalClosedConstants`. -/
theorem free_data {r : ℝ} [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (K : MinimiserConstants G r L)
    (hK : K.IsMinimalOrbit hr hG) (eMc : ℕ) (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ c₉ B₈ : ℝ, K.IsFreeDataConstants hr hG eMc c₉ B₈ :=
  let ⟨c₉, B₈, h, _⟩ :=
    exists_isFreeDataConstants_isCriticalClosedConstants hr hG K hK eMc hMc
  ⟨c₉, B₈, h⟩

end WilsonLoop

end CoreLean
