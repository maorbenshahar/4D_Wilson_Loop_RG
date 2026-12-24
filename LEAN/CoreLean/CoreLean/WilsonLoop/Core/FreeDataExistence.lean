module

public import CoreLean.WilsonLoop.Core.DataActionGradient
public import CoreLean.WilsonLoop.Core.DataActionSupport
public import CoreLean.WilsonLoop.Core.FreeDataAction
public import CoreLean.WilsonLoop.Core.FreeDataCriticalPoint
public import CoreLean.WilsonLoop.Core.FreeDataEntryGauge
public import CoreLean.WilsonLoop.Core.FreeDataGradient
public import CoreLean.WilsonLoop.Core.FreeDataPropertyAt
public import CoreLean.WilsonLoop.Core.FreeHessian
public import CoreLean.WilsonLoop.Core.SupportNumbersHessian

/-!
# Existence of the free-data constants

## Main statements

* `exists_isFreeDataConstants_isCriticalClosedConstants` asks for the constants of
  `prop:free-data` with closed critical small fields.
* `free_data` gives the proposition by forgetting closedness.

## Implementation notes

The numbers are chosen in the order of the Core: `M₁`, `R₂`, `a^v_0` of `thm:minimiser` beyond the
thresholds of `lem:free-hessian` (`MinimiserConstants.orbitRegime`), then the block size `M_c` of
the minimal sequences, large in terms of them (`eq:layer-condition`), then `c₉` and `B₈`.  The
hypothesis `28 ≤ L` is that of the Core from `def:block-size` on.

The field, its critical set and the predicates on the constants are defined in
`FreeData`. The Hessian estimate uses those definitions in the proof of existence.

## References

Core, `prop:free-data`, `lem:data-action`, `lem:box-gauges`, `lem:free-hessian`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **`prop:free-data` with closed critical small fields** (owed; implicit in the Core): for the
numbers `K` of `thm:minimiser` beyond some thresholds (`MinimiserConstants.orbitRegime`) and every
large block size `M_c = L^{eMc}` of the minimal sequences, "large" in terms of `K`, there are
numbers `c₉`, `B₈` of `prop:free-data` (`MinimiserConstants.IsFreeDataConstants`) at which the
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
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∃ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ ∧ K.IsCriticalClosedConstants hr hG eMc c₉ := by
  -- Match the critical extensions on the entry bonds and compare them (lem:box-gauges(ii)).
  have _ := @Scales.existsUnique_smul_eq_on_entryBonds
  have _ := @Scales.hsDist_smul_le_of_eq_on_entryBonds
  -- The lower bound for the second derivative (lem:free-hessian, with lem:box-gauges(iii)).
  have _ := @MinimiserConstants.eventually_exists_isFreeHessianNumbers
  -- The numbers of thm:support and lem:data-action, with the thresholds on K which they give.
  have _ := @RetainedVariational.exists_supportNumbers
  -- The same numbers serve lem:free-hessian.
  have _ := @SupportNumbers.exists_forall_isHessianComparisonNumbers
  -- The least action near V is a holomorphic function of the variation, with the gradient of
  -- lem:data-action(ii) and the second derivative of lem:free-hessian ("The function").
  have _ := @SupportNumbers.exists_isFreeDataAction
  -- On the fields of the box it is holomorphic, real and coercive ("The gradient", "The second
  -- derivative"), so its critical points form a holomorphic family of minima ("The contraction").
  have _ := @CubeTestParams.IsFreeDataAction.isCoerciveHolomorphic
  have _ := @RealForm.IsCoerciveHolomorphic.exists_differentiableOn_partialDual_eq_zero.{0, 0, 0}
  have _ := @RealForm.IsCoerciveHolomorphic.exists_isMinOn_of_partialDual_eq_zero.{0, 0, 0}
  -- The critical points in exponential coordinates, and the closed set which they form.
  have _ := @CubeTestParams.IsFreeDataAction.isCriticalOn_expField_iff
  have _ := @CubeTestParams.isClosed_criticalSmallSet
  -- The conclusions at one outer field, for numbers related by inequalities: each small extension
  -- is a gauge transform of a field of the ball, whose only minimum is the critical field.
  have _ := @CubeTestParams.IsFreeDataAction.freeDataProperty
  -- lem:data-action(i),(ii) with its own numbers, and (iii) on the top layer of any support.
  have _ := @RetainedVariational.RetainedVariationalProblemOnSupportAt.exists_dataAction
  have _ := @RetainedVariational.dataAction_top_layer
  sorry

/-- **`prop:free-data`** (Core, the minimiser with free data): for the numbers `K` of
`thm:minimiser` beyond some thresholds (`MinimiserConstants.orbitRegime`) and every large block size
`M_c = L^{eMc}` of the minimal sequences, there are numbers `c₉ > 0` and `B₈ ≥ 1` of the proposition
(`MinimiserConstants.IsFreeDataConstants`).

The Core's numbers `c₉`, `B₈` depend on `L` and `G` only; here they may depend on `K` and `M_c`,
which the Core fixes as functions of `L` and `G`.  It follows from the stronger
`exists_isFreeDataConstants_isCriticalClosedConstants`. -/
theorem free_data {r : ℝ} [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∃ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ :=
  (exists_isFreeDataConstants_isCriticalClosedConstants hr hG hL).mono fun _ h ↦
    h.mono fun _ ⟨c₉, B₈, h, _⟩ ↦ ⟨c₉, B₈, h⟩

end WilsonLoop

end CoreLean
