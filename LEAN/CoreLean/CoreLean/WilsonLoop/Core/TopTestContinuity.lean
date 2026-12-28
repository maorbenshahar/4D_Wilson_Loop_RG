module

public import CoreLean.WilsonLoop.Core.HistoryRegularOperation
public import CoreLean.WilsonLoop.Core.OldTestsCubes
public import CoreLean.WilsonLoop.Core.StepOuterWeightContinuity
public import CoreLean.WilsonLoop.Core.StepTestsMeanDomain
public import CoreLean.WilsonLoop.Core.TrivialFieldTests
public import CoreLean.WilsonLoop.Core.TrivialStepContinuity

/-!
# The test function of the whole torus is continuous

The plaquette test `f_□` of a cube (Core, `def:cube-minimiser`(ii)) is continuous where the data of
the cube are regular, and is `∞` elsewhere, so that the test function `χ_n(X)` of a region need not
be continuous at the edge of the regular data.  For the whole torus it is: where `χ_n(𝕋)` does not
vanish all the plaquettes of the field are at most `2 (1 + κ_s) ε_n`, below the constant `a^v_1` of
the regular data.

## Main statements

* `HistoryTests.MinimiserSetting.continuous_regionTest_univ`: `χ_n(𝕋)` is continuous.
* `HistoryTests.MinimiserSetting.continuous_labelTest_top`: so is the test function of the label
  of `ℓ₀`.

## References

* Core, `def:cube-minimiser`(ii), `def:soft-test`, `eq:density`, `thm:minimiser`; Supplement
  `S-prop:flat-values`.
-/

@[expose] public section

open Finset Topology

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace HistoryTests.MinimiserSetting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {n : ℕ}

/-- **The test function `χ_n(𝕋)` of the whole torus is continuous** (Core, `def:soft-test`,
`def:cube-minimiser`(ii), `thm:minimiser`), for `2 (1 + κ_s) ε_n < a^v_1`: where all the plaquettes
of the field are at most `2 (1 + κ_s) ε_n`, a closed set, the tests of the cubes are continuous
(`continuousAt_test`), and off this set the function vanishes
(`HistoryTests.plaqDev_le_of_regionTest_ne_zero`). -/
theorem continuous_regionTest_univ (hS : H.MinimiserSetting K hr hG eMc) (hn : n ≤ C.k)
    (hR : 7 ≤ C.R n) (hκ : 0 < H.κs) (hε : H.ε n ≠ 0) (hε' : H.ε n ≠ ⊤)
    (ha : 2 * ((1 + H.κs) * (H.ε n).toReal) < H.cubeTest.a₁v) :
    Continuous (H.regionTest n hn univ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [funext (H.regionTest_zero hn univ)]
    exact continuous_const
  refine continuous_iff_continuousAt.2 fun V ↦ ?_
  by_cases hV : C.PlaqSmallOn n hn univ (2 * ((1 + H.κs) * (H.ε n).toReal)) V
  · refine H.continuousAt_regionTest hκ hε fun c _ ↦ hS.continuousAt_test c
      (H.isRegularData_cubeData_of_plaqSmallOn (by positivity) ?_) ha
    exact Scales.plaqSmallOn_iff.2 fun p hp _ ↦
      Scales.plaqSmallOn_iff.1 hV p hp (subset_univ _)
  · refine ContinuousAt.congr continuousAt_const (f := fun _ ↦ 0) ?_
    have hc := (Scales.isClosed_setOf_plaqSmallOn (G := G) C.toScales n hn univ
      (2 * ((1 + H.κs) * (H.ε n).toReal))).isOpen_compl
    filter_upwards [hc.mem_nhds hV] with V' hV'
    by_contra h
    refine hV' (Scales.plaqSmallOn_iff.2 fun p hp _ ↦ ?_)
    exact HistoryTests.plaqDev_le_of_regionTest_ne_zero hS.parameterBounds hn0 hR hκ hε hε'
      (Ne.symm h) hp.ne (mem_insert_self _ _) (CubeGrid.mem_inner.2 (subset_univ _))

/-- **The test function of the label of `ℓ₀` is continuous** (Core, `eq:density`, `def:soft-test`;
[WL] `sec:reference-gas`; `continuous_regionTest_univ`). -/
theorem continuous_labelTest_top (hS : H.MinimiserSetting K hr hG eMc) (hn : n ≤ C.k)
    (hR : 7 ≤ C.R n) (hκ : 0 < H.κs) (hε : H.ε n ≠ 0) (hε' : H.ε n ≠ ⊤)
    (ha : 2 * ((1 + H.κs) * (H.ε n).toReal) < H.cubeTest.a₁v) :
    Continuous (H.labelTest (Label.top C n hn)) := by
  have h : (Label.top C n hn).densityTestRegion = univ := by
    rw [Label.densityTestRegion_eq_Ω _ (by simp [Label.relicsAt])]
    simp
  have h' : H.labelTest (Label.top C n hn) = H.regionTest n hn univ :=
    funext fun V ↦ congrArg (H.regionTest n hn · V) h
  exact h' ▸ hS.continuous_regionTest_univ hn hR hκ hε hε' ha

end HistoryTests.MinimiserSetting

end WilsonLoop

end CoreLean
