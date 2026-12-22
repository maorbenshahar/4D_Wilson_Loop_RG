import CoreLean.OldTestsArith
import CoreLean.WilsonLoop.Core.AxialStraightAverages
import CoreLean.WilsonLoop.Core.MinimiserSetting
import CoreLean.WilsonLoop.Core.OldTestsNewData
import CoreLean.WilsonLoop.Core.OldTestsReference
import CoreLean.WilsonLoop.Core.StepCascade

/-!
# What the tests of a step give at a tested cube

The first paragraph of the proof of Core `lem:old-tests`(i) (`Continuum Limit
Drafts/BALABAN_CORE.tex`), used again in the proofs of its second statement and of (ii).  Let the
tests of a step `n → n + 1` pass at a gauge field `V_n` of `T^{(n)}` (`HistoryTests.StepTestsPass`),
and let `V_{n+1} = M(V_n)`.  A *tested cube* is a cube `□''` of `𝗌_{n+1}` in `Ω^{∼2}_{n+1}`.  Its
minimal configuration `U'' = U_{n+1,□''}(V_{n+1})` is defined and in the axial gauge, and with
`V^{(n)}_{□''} = M^n(U'')`:

* `f_{□''}(V_{n+1}) < (1 + κ_s) ε_{n+1}`, that is, `|U''(∂p) - 1| ≤ (1 + κ_s) ε_{n+1} (a₀/a_{n+1})²`
  for the plaquettes in `□''^∼`;
* `‖V_n(b) V^{(n)}_{□''}(b)⁻¹ - 1‖ ≤ 3 ϑ_n` for `b ∈ (□''^{∼2})^*`;
* the plaquettes of `V_{n+1}` whose blocks lie in `□''^∼` are at most `2 (1 + κ_s) ε_{n+1}`, and
  those of `V^{(n)}_{□''}` at most `α_t = 2 (1 + κ_s) ε_{n+1} L⁻²` (`prop:regular-averages`(ii));
* `V^{(n)}_{□'',𝔱}(y, x) = 1` for the points `x` of `T^{(n)}` in `□''^{∼3}`: they lie in the top
  domain of the minimal sequence of `□''^{∼4}`, where the axial gauge fixes the transports.

They are the fields of one structure, `HistoryTests.TestedCube`.

## Main definitions

* `CoreLean.WilsonLoop.HistoryTests.stepCubeField`: the minimal configuration `U''` of a cube at
  `V_{n+1} = M(V_n)`, continued by the datum `V₀`.
* `CoreLean.WilsonLoop.HistoryTests.TestedCube`: what the tests give at a tested cube.

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.MinimiserSetting.isAxialMinimiserDefined_of_test_ne_top`,
  `MinimiserSetting.test_eq_cubeTestValue_axialMinimiser`: where the plaquette test of a cube is
  finite, its minimal configuration in the axial gauge is defined, and the test is its plaquette
  value.
* `CoreLean.WilsonLoop.HistoryTests.StepTestsPass.testedCube`: where the tests of the step pass,
  the cubes of `𝗌_{n+1}` in `Ω^{∼2}_{n+1}` are tested cubes.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.eventually_testedCube`: the same for every
  large block size `M_c` at all small numbers, the form of the parts of the lemma.

## Implementation notes

* **`thm:minimiser` is used.**  The plaquette test of a cube is the largest plaquette value over
  the minimisers of its problem, while `V^{(n)}_{□''}` is the average of one of them, the minimiser
  in the axial gauge.  That it is a minimiser is `thm:minimiser` with `lem:axial-representative`
  (`MinimiserConstants.IsMinimalOrbit`): `axialMinimiser` is a junk value where there is none.  The
  bound of the plaquettes of `V_{n+1}` does not need it
  (`HistoryTests.plaqDev_stepAverage_le_of_plaquetteTestProduct_ne_zero`).
* **The transport rule** `𝔱` of the tests is arbitrary here.

## References

* Core, `lem:old-tests` and its proof of (i); `prop:regular-averages`(ii), `def:axial-gauge`,
  `def:cube-minimiser`(ii), `def:step-regions`(i), (iii).
-/

open Filter (atBot atTop eventually_ge_atTop)

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ}

/-! ### The tested cube of a point -/

/-- **The points of a block of order one of a cube `□''` of `𝗌_{n+1}` lie in `□''^{∼l}`** (Core,
the proof of `lem:old-tests`(i), "The transports"): if the centre of the block of order one of a
point `z` of `T^{(n)}` lies in `□''`, so do the centres of the points `w` of the block in
`□''^{∼l}`, which contains the cube (`sites_subset_cubeSupport`) and is a union of blocks of
`T^{(n+1)}`. -/
theorem CubeSystem.centre_mem_cubeSupport_of_parent_eq (C : CubeSystem) {n : ℕ} {hk : n < C.k}
    {c : (C.s (n + 1) hk).Idx} {z w : Site (C.cellNum n)}
    (hz : (C.cells (n + 1) hk).centre (parent (C.cells n hk.le) (C.cells (n + 1) hk) z) ∈
      (C.s (n + 1) hk).sites c)
    (h : parent (C.cells n hk.le) (C.cells (n + 1) hk) w =
      parent (C.cells n hk.le) (C.cells (n + 1) hk) z) (l : ℕ) :
    (C.cells n hk.le).centre w ∈ cubeSupport C (n + 1) hk c l :=
  ((isUnion_cubeSupport C (n + 1) hk c l).centre_mem_iff_centre_parent_mem
    (C.cells_side_dvd_cells _ _ n.le_succ) w).2
    ((congrArg (fun y ↦ (C.cells (n + 1) hk).centre y ∈ cubeSupport C (n + 1) hk c l) h).mpr
      (sites_subset_cubeSupport (n + 1) hk c l hz))

/-- **The cube of `𝗌_{n+1}` of a point of `Ω^∼_{n+1}` lies in `Ω^{∼2}_{n+1}`** (Core, the proof of
`lem:old-tests`(i)): it is a tested cube. -/
theorem Label.cubeOf_mem_inner_stepTestRegion {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {hk : n < C.k} {Ω : ℓ.newRegions hk} {x : Site C.size}
    (hx : x ∈ (C.r (n + 1) hk).unionSites (enlarge ↑Ω)) :
    (C.s (n + 1) hk).cubeOf x ∈ (C.s (n + 1) hk).inner (ℓ.stepTestRegion Ω) :=
  cubeOf_mem_inner_unionSites (C.s_side_dvd_r hk)
    (unionSites_mono (enlargeIter_mono_left one_le_two _) hx)

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}

/-! ### The numbers -/

omit [CompactSpace G.carrier] in
/-- `(1 + κ_s) 2 ϑ_n ≤ 3 ϑ_n`, by `κ_s ≤ ¼` (Core, the proof of `lem:old-tests`(i); upstream's
`OldTestsArith.tested_cube`, in `[0, ∞]`). -/
theorem OldTestsNumbers.one_add_κs_mul_two_mul_ϑ_le {O : OldTestsConstants} {n : ℕ}
    (h : H.OldTestsNumbers O n) :
    (1 + ENNReal.ofReal H.κs) * (2 * H.ϑ n) ≤ 3 * H.ϑ n := by
  rw [← H.ofReal_one_add_κs_mul h.κs_pos.le (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h.ϑ_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  refine (ENNReal.ofReal_le_ofReal
    (OldTestsArith.tested_cube h.κs_le (ENNReal.toReal_nonneg (a := H.ϑ n)))).trans_eq ?_
  rw [ENNReal.ofReal_mul three_pos.le, ENNReal.ofReal_toReal h.ϑ_ne_top, ENNReal.ofReal_ofNat]

end HistoryTests

/-! ### The minimal configuration of a cube -/

section Minimiser

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}

/-- **The hypotheses of the uniqueness of the minimiser hold for the problem of a cube** (Core,
`def:cube-minimiser`(ii), `thm:minimiser`), at the numbers of `thm:minimiser`, for
`R₂ M₁ ≤ M_c ≤ M₂`: `IsMinimalOrbit.minimiserHyp` for the minimal sequence of `□^{∼4}`, of which
`□^{∼4}` is a support (`cubeSeqSupport`). -/
theorem MinimiserConstants.IsMinimalOrbit.minimiserHyp_cubeSeq (h : K.IsMinimalOrbit hr hG)
    (hL : C.L = L) {heMc : eMc ≤ C.mT} (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) {j : ℕ}
    {hj : j ≤ C.k} (c : (C.s j hj).Idx) :
    (cubeSeq C eMc K.M₁ heMc j hj c).MinimiserHyp hr (cubeSupport C j hj c 4) hG K.a₀v K.a₁v
      K.B₃ := by
  have hK := fits_cubeSeq (heMc := heMc) (hj := hj) (c := c) hL hMc
  subst hL
  exact h.minimiserHyp hK (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hK)
    (cubeSeqSupport C K.R₂_pos hMc hM₂)

namespace HistoryTests

variable {H : HistoryTests C G}

namespace MinimiserSetting

variable (hS : H.MinimiserSetting K hr hG eMc)
include hS

/-- `M₁ ≤ M_c` for the numbers of the tests: by `R₂ M₁ ≤ M_c`. -/
theorem M₁_le : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc := by
  rw [hS.cubeTest_eq]
  exact (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hS.R₂_mul_M₁_le

/-- **Where the plaquette test of a cube is finite, its minimal configuration in the axial gauge is
defined** (Core, `def:cube-minimiser`(ii)), for every transport rule: the data are regular
(`isRegularCubeData_of_cubeTest_ne_top`), so that `thm:minimiser` with `lem:axial-representative`
applies (`IsMinimalOrbit.minimiserHyp_cubeSeq`). -/
theorem isAxialMinimiserDefined_of_test_ne_top (𝔱 : TransportRule G C.toScales) {j : ℕ}
    {hj : j ≤ C.k} {c : (C.s j hj).Idx} {V : GField G (C.cellNum j)}
    (h : H.cubeTest.test j hj c V ≠ ⊤) :
    IsAxialMinimiserDefined H.cubeTest.hr
      (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc j hj c) (cubeSupport C j hj c 4)
      H.cubeTest.hG 𝔱 H.cubeTest.a₀v H.cubeTest.a₁v (cubeData C H.cubeTest.hr j hj V) := by
  have hreg := (isRegularCubeData_of_cubeTest_ne_top h).1
  revert hreg
  rw [hS.cubeTest_eq]
  intro hreg
  have hH := hS.isMinimalOrbit.minimiserHyp_cubeSeq (heMc := hS.eMc_le_mT) hS.L_eq
    hS.R₂_mul_M₁_le hS.eMc_le_eM₂ c
  exact ⟨hreg, _, hH.isMinimal_axialMinimiser 𝔱 hreg, hH.isAxialGaugeOn_axialMinimiser 𝔱 hreg⟩

/-- **The plaquette test of a cube, where it is finite, is the plaquette value of its minimal
configuration in the axial gauge** (Core, `eq:plaquette-test`):
`IsMinimalOrbit.cubeTest_eq_of_isMinimal` at `axialMinimiser`. -/
theorem test_eq_cubeTestValue_axialMinimiser (𝔱 : TransportRule G C.toScales) {j : ℕ}
    {hj : j ≤ C.k} {c : (C.s j hj).Idx} {V : GField G (C.cellNum j)}
    (h : H.cubeTest.test j hj c V ≠ ⊤) :
    H.cubeTest.test j hj c V = cubeTestValue C j hj c (axialMinimiser H.cubeTest.hr
      (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc j hj c) (cubeSupport C j hj c 4)
      H.cubeTest.hG 𝔱 H.cubeTest.a₀v H.cubeTest.a₁v (cubeData C H.cubeTest.hr j hj V)) := by
  have hdef := hS.isAxialMinimiserDefined_of_test_ne_top 𝔱 h
  have hmin := (axialMinimiser_spec hdef.1 hdef.2).1
  have hreg := hdef.1
  clear hdef h
  revert hreg hmin
  rw [hS.cubeTest_eq]
  intro hmin hreg
  exact hS.isMinimalOrbit.cubeTest_eq_of_isMinimal hS.L_eq hS.R₂_mul_M₁_le hS.eMc_le_eM₂ hreg hmin

end MinimiserSetting

end HistoryTests

end Minimiser

/-! ### Tested cubes -/

namespace HistoryTests

section Def

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G) {n : ℕ}

/-- **The minimal configuration `U'' = U_{n+1,□''}(V_{n+1})` of a cube** `□''` of `𝗌_{n+1}` at the
average `V_{n+1} = M(V_n)` of a gauge field `V_n` of `T^{(n)}` (Core, `def:cube-minimiser`(ii)), in
the axial gauge of the rule of the tests, a field of the fine lattice: the minimiser on `□''^{∼4}`
continued by the datum `V₀` of the data of the cube.  Its average of the order `n` is the reference
field `V^{(n)}_{□''}` (`stepReferenceField_eq_fieldAverage`). -/
def stepCubeField (n : ℕ) (hk : n < C.k) (c : (C.s (n + 1) hk).Idx)
    (Vn : GField G (C.cellNum n)) : GField G C.size :=
  stepBackgroundField H.cubeTest.hr
    (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc (n + 1) hk c)
    (cubeSupport C (n + 1) hk c 4) H.cubeTest.hG H.𝔱 H.cubeTest.a₀v H.cubeTest.a₁v
    (cubeData C H.cubeTest.hr (n + 1) hk (stepAverage C.toScales H.cubeTest.hr n hk Vn))

/-- The reference field `V^{(n)}_{□''}` is `M^n(U'')`. -/
theorem stepReferenceField_eq_fieldAverage (hk : n < C.k) (c : (C.s (n + 1) hk).Idx)
    (Vn : GField G (C.cellNum n)) :
    H.stepReferenceField n hk c Vn =
      fieldAverage C.toScales H.cubeTest.hr n hk.le (H.stepCubeField n hk c Vn) :=
  rfl

/-- **What the tests of a step give at a tested cube** `□''` of `𝗌_{n+1}` (Core, the first
paragraph of the proof of `lem:old-tests`(i)), for a gauge field `V_n` of `T^{(n)}`, with
`V_{n+1} = M(V_n)`, the minimal configuration `U''` of the cube at `V_{n+1}` (`stepCubeField`) and
`V^{(n)}_{□''} = M^n(U'')` (`stepReferenceField`).  It holds for the cubes of `Ω^{∼2}_{n+1}` where
the tests of the step pass (`StepTestsPass.testedCube`). -/
structure TestedCube (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) (Vn : GField G (C.cellNum n)) :
    Prop where
  /-- `f_{□''}(V_{n+1}) < (1 + κ_s) ε_{n+1}`. -/
  test_lt : H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn) <
    (1 + ENNReal.ofReal H.κs) * H.ε (n + 1)
  /-- `‖V_n(b) V^{(n)}_{□''}(b)⁻¹ - 1‖ ≤ 3 ϑ_n` for `b ∈ (□''^{∼2})^*`. -/
  bondDeviation_le : ∀ b ∈ deviationBonds n hk c,
    bondDeviation Vn (H.stepReferenceField n hk c Vn) b ≤ 3 * H.ϑ n
  /-- The minimal configuration of the cube at `V_{n+1}` in the axial gauge is defined: the data are
  regular, and there is a minimal field in the axial gauge. -/
  isAxialMinimiserDefined : IsAxialMinimiserDefined H.cubeTest.hr
    (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc (n + 1) hk c)
    (cubeSupport C (n + 1) hk c 4) H.cubeTest.hG H.𝔱 H.cubeTest.a₀v H.cubeTest.a₁v
    (cubeData C H.cubeTest.hr (n + 1) hk (stepAverage C.toScales H.cubeTest.hr n hk Vn))
  /-- `|U''(∂p) - 1| ≤ (1 + κ_s) ε_{n+1} (a₀/a_{n+1})²` for the plaquettes of `T^{(0)}` in
  `□''^∼`. -/
  plaqDev_stepCubeField_le : ∀ x ν ρ, plaqCorners x ν ρ ⊆ cubeSupport C (n + 1) hk c 1 →
    (plaqDev (H.stepCubeField n hk c Vn) (x, ν, ρ) : ℝ) ≤
      (1 + H.κs) * (H.ε (n + 1)).toReal * (C.spacing 0 / C.spacing (n + 1)) ^ 2
  /-- `|V_{n+1}(∂p') - 1| ≤ 2 (1 + κ_s) ε_{n+1}` for the plaquettes of `T^{(n+1)}` whose blocks lie
  in `□''^∼`. -/
  plaqDev_stepAverage_le : ∀ p : Site (C.cellNum (n + 1)) × Fin 4 × Fin 4,
    DomainSeq.plaqCornerSites (n + 1) hk p ⊆ cubeSupport C (n + 1) hk c 1 →
      (plaqDev (stepAverage C.toScales H.cubeTest.hr n hk Vn) p : ℝ) ≤
        2 * (1 + H.κs) * (H.ε (n + 1)).toReal
  /-- `|V^{(n)}_{□''}(∂p') - 1| ≤ α_t = 2 (1 + κ_s) ε_{n+1} L⁻²` for the plaquettes of `T^{(n)}`
  whose blocks lie in `□''^∼`. -/
  plaqDev_stepReferenceField_le : ∀ p : Site (C.cellNum n) × Fin 4 × Fin 4,
    DomainSeq.plaqCornerSites n hk.le p ⊆ cubeSupport C (n + 1) hk c 1 →
      (plaqDev (H.stepReferenceField n hk c Vn) p : ℝ) ≤
        2 * (1 + H.κs) * (H.ε (n + 1)).toReal / (C.L : ℝ) ^ 2
  /-- `V^{(n)}_{□'',𝔱}(y, x) = 1` for the points `x` of `T^{(n)}` in `□''^{∼3}`. -/
  transport_stepReferenceField : ∀ z : Site (C.cellNum n),
    (C.cells n hk.le).centre z ∈ cubeSupport C (n + 1) hk c 3 →
      H.𝔱.transport n hk (H.stepReferenceField n hk c Vn) z = 1

namespace TestedCube

variable {H} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}
  (hc : H.TestedCube hk c Vn) {z : Site (C.cellNum n)}
  (hz : (C.cells (n + 1) hk).centre (parent (C.cells n hk.le) (C.cells (n + 1) hk) z) ∈
    (C.s (n + 1) hk).sites c)
include hc hz

/-! The three facts which the proof of `lem:old-tests`(i), "The transports", uses at a block of
order one in a tested cube, given by one of its points `z`. -/

/-- **The transports of `V^{(n)}_{□''}` in a block of `□''` are trivial.** -/
theorem transport_eq_one_of_mem :
    H.𝔱.transport n hk (H.stepReferenceField n hk c Vn) z = 1 :=
  hc.transport_stepReferenceField z (C.centre_mem_cubeSupport_of_parent_eq hz rfl 3)

/-- **`‖V_n(b) V^{(n)}_{□''}(b)⁻¹ - 1‖ ≤ 3 ϑ_n` on the bonds of a block of `□''`**: they are bonds
of `(□''^{∼2})^*` (`Scales.mem_stepStarBonds_of_parent_eq`). -/
theorem bondDeviation_le_of_parent_eq {b : Fin 4 × Site (C.cellNum n)}
    (hb : parent (C.cells n hk.le) (C.cells (n + 1) hk) b.2 =
      parent (C.cells n hk.le) (C.cells (n + 1) hk) z)
    (hb' : parent (C.cells n hk.le) (C.cells (n + 1) hk) (b.2 + unit _ b.1) =
      parent (C.cells n hk.le) (C.cells (n + 1) hk) z) :
    bondDeviation Vn (H.stepReferenceField n hk c Vn) b ≤ 3 * H.ϑ n :=
  hc.bondDeviation_le b (Scales.mem_stepStarBonds_of_parent_eq (Scales.mem_bondsMeeting.2
    (.inl (C.centre_mem_cubeSupport_of_parent_eq hz hb 2))) (hb'.trans hb.symm))

/-- **The plaquettes of `V^{(n)}_{□''}` in a block of `□''` are at most `α_t`.** -/
theorem plaqDev_le_of_parent_eq {x : Site (C.cellNum n)} {μ ν : Fin 4}
    (h : ∀ w ∈ plaqCorners x μ ν, parent (C.cells n hk.le) (C.cells (n + 1) hk) w =
      parent (C.cells n hk.le) (C.cells (n + 1) hk) z) :
    (plaqDev (H.stepReferenceField n hk c Vn) (x, μ, ν) : ℝ) ≤
      2 * (1 + H.κs) * (H.ε (n + 1)).toReal / (C.L : ℝ) ^ 2 := by
  refine hc.plaqDev_stepReferenceField_le _ ?_
  simp only [plaqCorners, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at h
  simp only [DomainSeq.plaqCornerSites, insert_subset_iff, singleton_subset_iff]
  exact ⟨C.centre_mem_cubeSupport_of_parent_eq hz h.1 1,
    C.centre_mem_cubeSupport_of_parent_eq hz h.2.1 1,
    C.centre_mem_cubeSupport_of_parent_eq hz h.2.2.1 1,
    C.centre_mem_cubeSupport_of_parent_eq hz h.2.2.2 1⟩

end TestedCube

end Def

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ}

/-- **Where the tests of a step pass, the cubes of `𝗌_{n+1}` in `Ω^{∼2}_{n+1}` are tested cubes**
(Core, the first paragraph of the proof of `lem:old-tests`(i)), in the setting of `thm:minimiser`,
at numbers of the lemma with `(5/4) c₈ ≤ c₂`, the threshold of `prop:regular-averages`(ii).

* The factors of the two tests at the cube do not vanish, which gives the bounds of
  `f_{□''}(V_{n+1})` and of the deviation (`softChi_div_pos_iff`), with `(1 + κ_s) 2 ϑ_n ≤ 3 ϑ_n`.
* The test is the plaquette value of `U''`
  (`MinimiserSetting.test_eq_cubeTestValue_axialMinimiser`), and `prop:regular-averages`(ii)
  bounds the plaquettes of `M^n(U'')`
  (`plaqDev_fieldAverage_le_two_mul_pow_of_le`) and of `M^{n+1}(U'') = V_{n+1}`
  (`plaqDev_stepAverage_le_of_plaquetteTestProduct_ne_zero`).
* `□''^{∼3}` lies in the top domain of the minimal sequence of `□''^{∼4}`
  (`cubeSupport_subset_cubeSeq_Ω`), so that the axial gauge fixes the transports of `M^n(U'')` to
  its points. -/
theorem StepTestsPass.testedCube (hS : H.MinimiserSetting K hr hG eMc) {O : OldTestsConstants}
    (hc : 5 / 4 * O.c₈ ≤ regAvgSmallConst G H.cubeTest.r C.L) {n : ℕ} {hk : n < C.k}
    {ℓ : Label C n} {σ : ℓ.StepChoice hk} {Vn : GField G (C.cellNum n)}
    (hT : H.StepTestsPass ℓ σ Vn) (hnum : H.OldTestsNumbers O n) {c : (C.s (n + 1) hk).Idx}
    (hcX : c ∈ (C.s (n + 1) hk).inner (ℓ.stepTestRegion σ.region)) :
    H.TestedCube hk c Vn := by
  have hα := hnum.one_add_κs_mul_ε_succ_le.trans hc
  have hα₀ : 0 ≤ (1 + H.κs) * (H.ε (n + 1)).toReal := by have := hnum.κs_pos; positivity
  have hM₁ := hS.M₁_le
  have hR : 20 ≤ C.R (n + 1) := by have := hnum.fifty_le_R; omega
  have htest := (softChi_div_pos_iff hnum.κs_pos hnum.ε_succ_ne_zero hnum.ε_succ_ne_top).1
    ((softChi_nonneg _ _).lt_of_ne'
      (H.plaquetteTestProduct_ne_zero_iff.1 hT.plaquetteTestProduct_ne_zero c hcX))
  have hdev := (softChi_div_pos_iff hnum.κs_pos (mul_ne_zero two_ne_zero hnum.ϑ_pos.ne')
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hnum.ϑ_ne_top)).1 ((softChi_nonneg _ _).lt_of_ne'
      (H.deviationTestProduct_ne_zero_iff.1 hT.deviationTestProduct_ne_zero c hcX))
  have htop := htest.ne_top
  have hdef := hS.isAxialMinimiserDefined_of_test_ne_top H.𝔱 htop
  -- the plaquettes of `U''`
  have hU : ∀ x ν ρ, plaqCorners x ν ρ ⊆ cubeSupport C (n + 1) hk c 1 →
      (plaqDev (H.stepCubeField n hk c Vn) (x, ν, ρ) : ℝ) ≤
        (1 + H.κs) * (H.ε (n + 1)).toReal * (C.spacing 0 / C.spacing (n + 1)) ^ 2 := by
    intro x ν ρ hx
    refine C.plaqDev_extend_le_of_plaqTestValue_le (n + 1)
      (cubeSupport_one_subset_four C (n + 1) hk c) hα₀ ?_ _ hx
    refine ((hS.test_eq_cubeTestValue_axialMinimiser H.𝔱 htop).symm.trans_lt htest).le.trans_eq ?_
    exact (H.ofReal_one_add_κs_mul hnum.κs_pos.le hnum.ε_succ_ne_top).symm
  refine ⟨htest, ?_, hdef, hU, fun p hp ↦ ?_, fun p hp ↦ ?_, fun z hz ↦ ?_⟩
  · exact (CubeTestParams.le_of_deviationTest_le (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      hnum.ϑ_ne_top) (hdev.le.trans hnum.one_add_κs_mul_two_mul_ϑ_le)).2
  · rw [mul_assoc]
    exact H.plaqDev_stepAverage_le_of_plaquetteTestProduct_ne_zero hM₁ hnum.eMc_le_eM₂ hR
      hnum.κs_pos hnum.ε_succ_ne_zero hnum.ε_succ_ne_top hα hT.plaquetteTestProduct_ne_zero hcX hp
  · refine (plaqDev_fieldAverage_le_two_mul_pow_of_le H.cubeTest.hr hk
      (isUnion_cubeSupport C (n + 1) hk c 1) n.le_succ hα₀ hα hU p hp).trans_eq ?_
    rw [Nat.succ_sub le_rfl, Nat.sub_self, pow_one, ← mul_assoc, ← div_eq_mul_inv]
  · -- the axial gauge at the points of the top domain
    set D := cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc (n + 1) hk c with hD
    have hx : (C.cells n hk.le).centre z ∈ D.Ω (n + 1) :=
      cubeSupport_subset_cubeSeq_Ω C hM₁ hnum.eMc_le_eM₂ hR le_rfl hz
    have hsc : n < D.toDomSeq.sc ((C.cells n hk.le).centre z) :=
      (D.toDomSeq.mem_iff _ (n + 1)).1 (D.mem_toDomSeq_Ω.2 hx)
    have h := (axialMinimiser_spec hdef.1 hdef.2).2 _ n hsc
    exact (H.𝔱.chainStep_centre_self H.cubeTest.hr _ hk z).symm.trans h

end HistoryTests

/-! ### At every large block size and all small numbers -/

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The setting of `thm:minimiser` at a step under the hypotheses of `lem:old-tests` on the
numbers**: for a block size `M_c = L^{eMc}` with `eM₁ + R₂ ≤ eMc`, by which `R₂ M₁ ≤ M_c`
(`R₂_mul_M₁_le_pow`), and `M_c ≤ M₂`, one of these hypotheses. -/
theorem IsMinimalOrbit.minimiserSetting (hK : K.IsMinimalOrbit hr hG) {eMc : ℕ}
    (he : K.eM₁ + K.R₂ ≤ eMc) {C : CubeSystem} {H : HistoryTests C G} (hL : C.L = L)
    {heMc : eMc ≤ C.mT} (hH : H.cubeTest = K.cubeTestParams hr hG C eMc heMc)
    {O : OldTestsConstants} {n : ℕ} (hnum : H.OldTestsNumbers O n) :
    H.MinimiserSetting K hr hG eMc where
  isMinimalOrbit := hK
  L_eq := hL
  eMc_le_mT := heMc
  cubeTest_eq := hH
  R₂_mul_M₁_le := hL ▸ K.R₂_mul_M₁_le_pow he
  eMc_le_eM₂ := by
    have h := hnum.eMc_le_eM₂
    rwa [hH] at h

/-- **Where the tests of a step pass, the cubes of `𝗌_{n+1}` in `Ω^{∼2}_{n+1}` are tested cubes**
(`HistoryTests.StepTestsPass.testedCube`), in the form of the parts of `lem:old-tests`: for every
large block size `M_c = L^{eMc}`, at all small numbers `O` (a small `c₈`), for the tests of every
cube system with the numbers `K` and `M_c`.  The bound is `R₂ M₁ ≤ M_c`, and the numbers are those
with `(5/4) c₈ ≤ c₂`. -/
theorem IsMinimalOrbit.eventually_testedCube (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O : OldTestsConstants in atBot,
      ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
        H.cubeTest = K.cubeTestParams hr hG C eMc heMc →
          ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
            (Vn : GField G (C.cellNum n)), H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn →
              ∀ c ∈ (C.s (n + 1) hk).inner (ℓ.stepTestRegion σ.region), H.TestedCube hk c Vn := by
  have hc₂ := regAvgSmallConst_pos G hr.pos (L := L) (by have := K.one_lt_L; omega)
  filter_upwards [eventually_ge_atTop (K.eM₁ + K.R₂)] with eMc he
  filter_upwards [OldTestsConstants.eventually_mul_c₈_le (5 / 4) hc₂]
    with O hO C H hL heMc hH n hk ℓ σ Vn hnum hT c hc
  have hS := hK.minimiserSetting he hL hH hnum
  exact hT.testedCube hS (by rw [hS.r_eq, hL]; exact hO) hnum hc

end MinimiserConstants

end WilsonLoop

end CoreLean
