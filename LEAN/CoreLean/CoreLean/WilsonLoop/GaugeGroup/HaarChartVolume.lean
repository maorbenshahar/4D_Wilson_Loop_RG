module

public import CoreLean.WilsonLoop.GaugeGroup.HaarDensity
public import CoreLean.WilsonLoop.GaugeGroup.LieSpaceOpNorm

/-!
# Neighbourhoods of `id` in exponential coordinates and their Haar measure

The Core reads the Haar measure of a small neighbourhood of `id` in a compact group `G ⊂ U(N)` in
the exponential coordinates `X ↦ e^{iX}` of `lem:haar-density`, where it has the density `σ`: the
neighbourhood `{v ∈ G | ‖v - id‖ < ε}` is squeezed between the images of the operator-norm balls
`‖X‖ < ε` and `‖X‖ < πε/2` of `𝔤` (`lem:logarithm`(ii), (iii)); the operator-norm ball `‖X‖ < r`
lies between the Euclidean balls `|X| < r/√N` and `|X| < r` of `(𝔤, |·|)` (`lem:norms`(i)); and
`1 - re tr e^{iX}` lies between `(2/π²)|X|²` and `|X|²/2` (the proof of
`lem:gauge-fixing-weight`(i)).  With bounds of `σ` on a set `S` of the ball `‖X‖ < log 2`, the
Haar measure of `e^{iS}` lies between the Lebesgue measure of `S` times these bounds.

## Main definitions

* `CoreLean.GaugeGroup.LieSpace.opBall hG r`: the operator-norm ball `{X ∈ 𝔤 | ‖X‖ < r}`.
* `CoreLean.WilsonLoop.gaugeBall G ε`: the neighbourhood `{v ∈ G | ‖v - id‖ < ε}` of `id`
  (operator norm).

## Main statements

* `CoreLean.WilsonLoop.image_expChart_subset_gaugeBall`,
  `CoreLean.WilsonLoop.gaugeBall_subset_image_expChart`: `e^{i{‖X‖ < ε}} ⊆ {‖v - id‖ < ε}`, and
  for `ε ≤ r_G`, `{‖v - id‖ < ε} ⊆ e^{i{‖X‖ < πε/2}}`.
* `CoreLean.WilsonLoop.one_sub_re_ntr_expChart_le`,
  `CoreLean.WilsonLoop.le_one_sub_re_ntr_expChart`:
  `(2/π²)|X|² ≤ 1 - re tr e^{iX} ≤ |X|²/2` for `‖X‖ ≤ π`.
* `CoreLean.WilsonLoop.setLIntegral_image_expChart`: `∫⁻_{e^{iS}} F dV = ∫⁻_S σ(X) F(e^{iX}) dX`
  for a Borel set `S` of the ball `‖X‖ < log 2`; `haar_image_expChart`,
  `haar_image_expChart_le`, `le_haar_image_expChart`: the Haar measure of `e^{iS}`, and its
  comparison with the Lebesgue measure of `S` through bounds of `σ` on `S`.
* `CoreLean.GaugeGroup.LieSpace.volume_opBall_le`, `CoreLean.GaugeGroup.LieSpace.le_volume_opBall`:
  `ω_d (r/√N)^d ≤ |{‖X‖ < r}| ≤ ω_d r^d`, `ω_d` the volume of the unit ball of `(𝔤, |·|)` and
  `d = dim 𝔤`.

## Implementation notes

* `‖·‖` on matrices is the operator norm, `|X| = ‖X‖` on `LieSpace hG` the norm of the normalised
  trace, and `volume` on `LieSpace hG` the Lebesgue measure of `lem:haar-density`.
* The bounds of `1 - re tr e^{iX}` and the lower bound of the volume need `N ≥ 1`: for `N = 0` the
  normalised trace of `1` is `0`, and `‖X‖ ≤ √N |X|` says nothing.

## References

* Core, `lem:logarithm`(ii), (iii), `lem:norms`(i), (ii), `eq:plaquette-norm`, `lem:haar-density`,
  `def:gauge-fixing`, the proof of `lem:gauge-fixing-weight`(i).
-/

@[expose] public section

open MeasureTheory Metric Set

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open GaugeGroup

/-! ### The volume of operator-norm balls of `𝔤` -/

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N}

variable (hG : G.LieInput) in
/-- **The operator-norm ball `{X ∈ 𝔤 | ‖X‖ < r}` of `𝔤`** (Core, `lem:logarithm`,
`lem:haar-density`, `lem:gauge-fixing-weight`): the balls of the exponential chart are measured in
the operator norm `‖·‖`, not in the norm `|·|` of `LieSpace hG`.  The ball `chartBall hG` of
`lem:haar-density` is `opBall hG (log 2)` (`WilsonLoop.chartBall_eq_opBall`). -/
def opBall (r : ℝ) : Set (LieSpace hG) := {X | ‖val X‖ < r}

variable {hG : G.LieInput} {r r' : ℝ}

@[simp]
theorem mem_opBall {X : LieSpace hG} : X ∈ opBall hG r ↔ ‖val X‖ < r :=
  Iff.rfl

/-- The operator-norm ball `‖X‖ < r` of `𝔤` is open. -/
theorem isOpen_opBall (r : ℝ) : IsOpen (opBall hG r) :=
  isOpen_lt (continuous_norm.comp continuous_val) continuous_const

/-- The operator-norm ball `‖X‖ < r` of `𝔤` is a Borel set. -/
theorem measurableSet_opBall (r : ℝ) : MeasurableSet (opBall hG r) :=
  (isOpen_opBall r).measurableSet

theorem opBall_mono (h : r ≤ r') : opBall hG r ⊆ opBall hG r' := fun _ hX ↦
  mem_opBall.2 ((mem_opBall.1 hX).trans_le h)

theorem opBall_eq_empty (hr : r ≤ 0) : opBall hG r = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hX ↦ (norm_nonneg _).not_gt ((mem_opBall.1 hX).trans_le hr)

/-- The operator-norm ball `‖X‖ < r` lies in the ball `|X| < r` of `(𝔤, |·|)` (`|X| ≤ ‖X‖`). -/
theorem opBall_subset_ball (r : ℝ) : opBall hG r ⊆ ball 0 r := fun X hX ↦
  mem_ball_zero_iff.2 ((norm_le_norm_val X).trans_lt hX)

/-- The ball `|X| < r/√N` of `(𝔤, |·|)` lies in the operator-norm ball `‖X‖ < r`
(`‖X‖ ≤ √N |X|`), for `N ≥ 1`. -/
theorem ball_div_sqrt_subset_opBall [NeZero N] (r : ℝ) :
    ball 0 (r / Real.sqrt N) ⊆ opBall hG r := fun X hX ↦ by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  rw [mem_ball_zero_iff, lt_div_iff₀ hN] at hX
  exact (norm_val_le X).trans_lt (by rwa [mul_comm])

/-- **The volume of the operator-norm ball `‖X‖ < r` of `𝔤` is at most `ω_d r^d`**, `ω_d` the
volume of the unit ball of `(𝔤, |·|)`, `d = dim 𝔤` (Core, the proof of
`lem:gauge-fixing-weight`(i)). -/
theorem volume_opBall_le (r : ℝ) :
    volume (opBall hG r) ≤
      ENNReal.ofReal (r ^ Module.finrank ℝ (LieSpace hG)) * volume (ball (0 : LieSpace hG) 1) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [opBall_eq_empty hr]
  · rw [← Measure.addHaar_ball_of_pos _ 0 hr]
    exact measure_mono (opBall_subset_ball r)

/-- **The volume of the operator-norm ball `‖X‖ < r` of `𝔤` is at least `ω_d (r/√N)^d`**, `ω_d` the
volume of the unit ball of `(𝔤, |·|)`, `d = dim 𝔤`, for `r > 0` and `N ≥ 1` (Core, the proof of
`lem:gauge-fixing-weight`(i)). -/
theorem le_volume_opBall [NeZero N] (hr : 0 < r) :
    ENNReal.ofReal ((r / Real.sqrt N) ^ Module.finrank ℝ (LieSpace hG)) *
        volume (ball (0 : LieSpace hG) 1) ≤
      volume (opBall hG r) := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  rw [← Measure.addHaar_ball_of_pos _ 0 (div_pos hr hN)]
  exact measure_mono (ball_div_sqrt_subset_opBall r)

end GaugeGroup.LieSpace

namespace WilsonLoop

open LieSpace

/-- The ball `‖X‖ < log 2` of the exponential chart (`lem:haar-density`) is the operator-norm
ball of radius `log 2`. -/
theorem chartBall_eq_opBall {G : GaugeGroup N} (hG : G.LieInput) :
    chartBall hG = opBall hG (Real.log 2) :=
  rfl

/-! ### The neighbourhood `{‖v - id‖ < ε}` of `id` -/

section GaugeBall

variable (G : GaugeGroup N)

/-- **The neighbourhood `{v ∈ G | ‖v - id‖ < ε}` of `id`** (Core, `def:gauge-fixing`,
`lem:gauge-fixing-weight`), for the operator norm: the set on which the cutoff `χ` of the gauge
fixing is one. -/
def gaugeBall (ε : ℝ) : Set G.carrier := {v | ‖((v : GLN) : Mat) - 1‖ < ε}

variable {G} in
@[simp]
theorem mem_gaugeBall {ε : ℝ} {v : G.carrier} : v ∈ gaugeBall G ε ↔ ‖((v : GLN) : Mat) - 1‖ < ε :=
  Iff.rfl

theorem isOpen_gaugeBall (ε : ℝ) : IsOpen (gaugeBall G ε) :=
  isOpen_lt (by fun_prop) continuous_const

theorem measurableSet_gaugeBall (ε : ℝ) : MeasurableSet (gaugeBall G ε) :=
  (isOpen_gaugeBall G ε).measurableSet

theorem one_mem_gaugeBall {ε : ℝ} (hε : 0 < ε) : 1 ∈ gaugeBall G ε := by
  simpa using hε

variable {G} {hG : G.LieInput}

/-- **The image of the operator-norm ball `‖X‖ < ε` of `𝔤` lies in `{‖v - id‖ < ε}`**:
`‖e^{iX} - id‖ ≤ ‖X‖` (Core, `lem:logarithm`(iii)). -/
theorem image_expChart_subset_gaugeBall (ε : ℝ) :
    expChart '' opBall hG ε ⊆ gaugeBall G ε := by
  rintro _ ⟨X, hX, rfl⟩
  exact (norm_expChart_sub_one_le X).trans_lt hX

/-- **For `ε ≤ r_G`, `{‖v - id‖ < ε}` lies in the image of the operator-norm ball `‖X‖ < πε/2`
of `𝔤`** (Core, the proof of `lem:gauge-fixing-weight`(i)): `v = e^{iX}` with `X ∈ 𝔤`, `‖X‖ < π`
(`lem:logarithm`(ii)), and `‖X‖ ≤ (π/2) ‖e^{iX} - id‖` (`lem:logarithm`(iii)). -/
theorem gaugeBall_subset_image_expChart {r ε : ℝ} (hr : G.IsLogRadius r) (hε : ε ≤ r) :
    gaugeBall G ε ⊆ expChart '' opBall hG (Real.pi * ε / 2) := by
  intro v hv
  obtain ⟨A, hA, hπ, hexp, -, -⟩ := hr.chart v v.2 ((mem_gaugeBall.1 hv).le.trans hε)
  refine ⟨mk A hA, ?_, Subtype.ext (Units.ext ?_)⟩
  · have h := (ChartBounds.chart_iii hA.1 hπ.le).2.1
    rw [hexp] at h
    change ‖val (mk (hG := hG) A hA)‖ < _
    rw [val_mk]
    calc ‖A‖ ≤ Real.pi / 2 * ‖((v : GLN) : Mat) - 1‖ := h
      _ < Real.pi / 2 * ε := mul_lt_mul_of_pos_left (mem_gaugeBall.1 hv) (by positivity)
      _ = Real.pi * ε / 2 := by ring
  · rw [coe_expChart, expU_val, val_mk, hexp]

/-! ### `1 - re tr e^{iX}` against `|X|²` -/

/-- **`1 - re tr e^{iX} ≤ |X|²/2`** for `X ∈ 𝔤` with `‖X‖ ≤ π` and `N ≥ 1` (Core, the proof of
`lem:gauge-fixing-weight`(i)): `1 - re tr v = |v - id|²/2` for unitary `v` (`eq:plaquette-norm`)
and `|e^{iX} - id| ≤ |X|` (`lem:logarithm`(iii)). -/
theorem one_sub_re_ntr_expChart_le [NeZero N] {X : LieSpace hG} (hX : ‖val X‖ ≤ Real.pi) :
    1 - (ntr (((expChart X : G.carrier) : GLN) : Mat)).re ≤ ‖X‖ ^ 2 / 2 := by
  rw [plaquette_norm (NeZero.pos N) _ (G.unitary _ (expChart X).2), coe_expChart, expU_val,
    norm_eq_hs]
  have h := (ChartBounds.chart_iii (isHermitian_val X) hX).2.2.1
  have h0 : 0 ≤ hs (NormedSpace.exp (Complex.I • val X) - 1) := Real.sqrt_nonneg _
  nlinarith

/-- **`(2/π²)|X|² ≤ 1 - re tr e^{iX}`** for `X ∈ 𝔤` with `‖X‖ ≤ π` and `N ≥ 1` (Core, the proof of
`lem:gauge-fixing-weight`(i)): `1 - re tr v = |v - id|²/2` for unitary `v` (`eq:plaquette-norm`)
and `|X| ≤ (π/2)|e^{iX} - id|` (`lem:logarithm`(iii)). -/
theorem le_one_sub_re_ntr_expChart [NeZero N] {X : LieSpace hG} (hX : ‖val X‖ ≤ Real.pi) :
    2 / Real.pi ^ 2 * ‖X‖ ^ 2 ≤ 1 - (ntr (((expChart X : G.carrier) : GLN) : Mat)).re := by
  rw [plaquette_norm (NeZero.pos N) _ (G.unitary _ (expChart X).2), coe_expChart, expU_val,
    norm_eq_hs]
  have h := (ChartBounds.chart_iii (isHermitian_val X) hX).2.2.2
  have h0 : 0 ≤ hs (val X) := Real.sqrt_nonneg _
  have hπ := Real.pi_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end GaugeBall

/-! ### The Haar measure of images of the exponential chart -/

section Haar

variable {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {S : Set (LieSpace hG)}

omit [CompactSpace G.carrier] in
/-- The image of a Borel set of the ball `‖X‖ < log 2` under the exponential chart is a Borel
set. -/
theorem measurableSet_image_expChart (hS : MeasurableSet S) (hSB : S ⊆ chartBall hG) :
    MeasurableSet (expChart '' S) := by
  simpa [inter_eq_right.2 hSB] using measurableSet_image_expChart_chartBall_inter hG hS

/-- **The change of variables on a part of the ball `‖X‖ < log 2`** (Core, `lem:haar-density`):
for a Borel set `S` of the ball and every `F` on `G` with values in `[0, ∞]`,
`∫⁻_{e^{iS}} F dV = ∫⁻_S σ(X) F(e^{iX}) dX` (`setLIntegral_image_chartBall`, applied to the
indicator of `e^{iS}`).

TODO: derive `chartHaar_eq_withDensity` (`GaugeGroup/HaarDensity.lean`) from this statement, so
that the indicator argument is made once. -/
theorem setLIntegral_image_expChart (hS : MeasurableSet S) (hSB : S ⊆ chartBall hG)
    (F : G.carrier → ℝ≥0∞) :
    ∫⁻ V in expChart '' S, F V ∂haar G =
      ∫⁻ X in S, ENNReal.ofReal (haarDensity hG X) * F (expChart X) := by
  have hT := measurableSet_image_expChart hS hSB
  have h := setLIntegral_image_chartBall hG ((expChart '' S).indicator F)
  rw [setLIntegral_indicator hT, inter_eq_left.2 (image_mono hSB)] at h
  rw [h]
  conv_rhs => rw [← inter_eq_left.2 hSB, ← setLIntegral_indicator hS]
  refine setLIntegral_congr_fun (measurableSet_chartBall hG) fun X hX ↦ ?_
  by_cases hXS : X ∈ S
  · simp [hXS, mem_image_of_mem _ hXS]
  · have : expChart X ∉ expChart '' S := fun ⟨Y, hY, hYX⟩ ↦
      hXS (injOn_expChart_chartBall hG (hSB hY) hX hYX ▸ hY)
    simp [hXS, this]

/-- **The Haar measure of the image of a part of the ball `‖X‖ < log 2`** (Core,
`lem:haar-density`): `|e^{iS}| = ∫_S σ(X) dX` for a Borel set `S` of the ball, the Haar measure
read in the chart (`chartHaar_apply`) having the density `σ` (`chartHaar_eq_withDensity`). -/
theorem haar_image_expChart (hS : MeasurableSet S) (hSB : S ⊆ chartBall hG) :
    haar G (expChart '' S) = ∫⁻ X in S, ENNReal.ofReal (haarDensity hG X) := by
  have h := chartHaar_apply hG hS
  rw [chartHaar_eq_withDensity, withDensity_apply _ hS, Measure.restrict_restrict hS,
    inter_eq_left.2 hSB, inter_eq_right.2 hSB] at h
  exact h.symm

/-- **An upper bound of `σ` bounds the Haar measure of the image**: for a Borel set `S` of the
ball `‖X‖ < log 2` with `σ ≤ c` on `S`, `|e^{iS}| ≤ c |S|`. -/
theorem haar_image_expChart_le (hS : MeasurableSet S) (hSB : S ⊆ chartBall hG) {c : ℝ}
    (hc : ∀ X ∈ S, haarDensity hG X ≤ c) :
    haar G (expChart '' S) ≤ ENNReal.ofReal c * volume S := by
  rw [haar_image_expChart hS hSB, ← setLIntegral_const]
  exact setLIntegral_mono measurable_const fun X hX ↦ ENNReal.ofReal_le_ofReal (hc X hX)

/-- **A lower bound of `σ` bounds the Haar measure of the image from below**: for a Borel set `S`
of the ball `‖X‖ < log 2` with `c ≤ σ` on `S`, `c |S| ≤ |e^{iS}|`. -/
theorem le_haar_image_expChart (hS : MeasurableSet S) (hSB : S ⊆ chartBall hG) {c : ℝ}
    (hc : ∀ X ∈ S, c ≤ haarDensity hG X) :
    ENNReal.ofReal c * volume S ≤ haar G (expChart '' S) := by
  rw [haar_image_expChart hS hSB, ← setLIntegral_const]
  exact setLIntegral_mono (ENNReal.measurable_ofReal.comp (measurable_haarDensity hG))
    fun X hX ↦ ENNReal.ofReal_le_ofReal (hc X hX)

end Haar

end WilsonLoop

end CoreLean
