import CoreLean.WilsonLoop.GaugeGroup.AdExp
import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic
import CoreLean.WilsonLoop.GaugeGroup.LogChartContinuity
import CoreLean.WilsonLoop.Lattice.ConfigFamily

/-!
# The exponential chart of the gauge fields at a gauge field

Near a gauge field `V₀` of a lattice, every gauge field is `e^{ip} V₀` for a function `p` on the
positive bonds with values in `𝔤`, `p(b) = (1/i) log(V(b) V₀(b)⁻¹)`, continuous in `V` and `0` at
`V₀` (Core `lem:logarithm`).  So a function of the gauge field is continuous at `V₀` as soon as it
is continuous along the chart `p ↦ e^{ip} V₀` at `0`, and the chart is a real analytic family of
gauge fields.  This is the version with values in `G` of upstream's
`AverageHolo.continuousAt_comp_moveC_iff`, whose chart `e^{ip} V₀` with complex `p` leaves `G`: it
turns analyticity along the families of gauge fields (`GField.AnalyticFamilyAt`) into continuity in
the topology of the gauge fields.

## Main definitions

* `CoreLean.WilsonLoop.GField.chartAt`: the chart `p ↦ e^{ip} V₀` at `V₀`.
* `CoreLean.WilsonLoop.GField.logChartAt`: its inverse near `V₀`,
  `V ↦ (1/i) log(V V₀⁻¹)` on each bond.

## Main statements

* `CoreLean.WilsonLoop.GField.analyticFamilyAt_chartAt`: the chart is a real analytic family of
  gauge fields.
* `CoreLean.WilsonLoop.GField.eventually_chartAt_logChartAt`: `e^{i log(V V₀⁻¹)} V₀ = V` near
  `V₀`.
* `CoreLean.WilsonLoop.GField.continuousAt_comp_chartAt_iff`: **a function of the gauge field is
  continuous at `V₀` if and only if it is continuous along the chart at `0`**.

## References

* Core `lem:logarithm`.
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.GField

open _root_.CoreLean.GaugeGroup _root_.CoreLean.GaugeGroup.LieSpace

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The exponential chart of the gauge fields at `V₀`**: `p ↦ e^{ip} V₀`, the gauge field
`(μ, x) ↦ e^{ip(μ, x)} V₀(μ, x)` for a function `p` on the positive bonds with values in `𝔤`. -/
def chartAt (V₀ : GField G n) (p : Fin 4 × Site n → LieSpace hG) : GField G n :=
  fun μ x ↦ expChart (p (μ, x)) * V₀ μ x

omit [NeZero n] in
@[simp]
theorem chartAt_apply (V₀ : GField G n) (p : Fin 4 × Site n → LieSpace hG) (μ : Fin 4)
    (x : Site n) : chartAt V₀ p μ x = expChart (p (μ, x)) * V₀ μ x :=
  rfl

omit [NeZero n] in
@[simp]
theorem chartAt_zero (V₀ : GField G n) : chartAt V₀ (0 : Fin 4 × Site n → LieSpace hG) = V₀ := by
  funext μ x
  simp [expChart_zero]

omit [NeZero n] in
/-- The chart is continuous. -/
theorem continuous_chartAt (V₀ : GField G n) :
    Continuous (chartAt (hG := hG) V₀) :=
  continuous_pi fun μ ↦ continuous_pi fun x ↦
    (continuous_expChart.comp (continuous_apply (μ, x))).mul continuous_const

/-- **The chart is a real analytic family of gauge fields** (`analyticAt_coe_expChart`): its
values on the positive bonds `e^{ip(b)} V₀(b)` are real analytic in `p`. -/
theorem analyticFamilyAt_chartAt (V₀ : GField G n) (p₀ : Fin 4 × Site n → LieSpace hG) :
    AnalyticFamilyAt (chartAt V₀) p₀ := fun μ x ↦ by
  have hp : AnalyticAt ℝ (fun p : Fin 4 × Site n → LieSpace hG ↦ p (μ, x)) p₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 × Site n ↦ LieSpace hG)
      (μ, x)).analyticAt p₀
  have h := ((analyticAt_coe_expChart (hG := hG) (p₀ (μ, x))).comp
    (f := fun p : Fin 4 × Site n → LieSpace hG ↦ p (μ, x)) hp).mul
    (analyticAt_const (v := ((V₀ μ x : GLN) : Mat)))
  exact h

variable (hG) in
/-- **The inverse of the chart near `V₀`**: `V ↦ (b ↦ (1/i) log(V(b) V₀(b)⁻¹))`, with the
logarithm chart of `G` (`logChart`). -/
def logChartAt (V₀ V : GField G n) : Fin 4 × Site n → LieSpace hG :=
  fun b ↦ logChart hG (V b.1 b.2 * (V₀ b.1 b.2)⁻¹)

omit [NeZero n] in
@[simp]
theorem logChartAt_self (V₀ : GField G n) : logChartAt hG V₀ V₀ = 0 := by
  funext b
  simp [logChartAt]

omit [NeZero n] in
/-- The value of a gauge field at a positive bond is continuous in the field. -/
theorem continuous_eval_bond (b : Fin 4 × Site n) :
    Continuous fun V : GField G n ↦ V b.1 b.2 :=
  (continuous_apply b.2).comp (continuous_apply b.1)

omit [NeZero n] in
/-- **The inverse of the chart is continuous at `V₀`** (`continuousAt_logChart` at `1`). -/
theorem continuousAt_logChartAt (V₀ : GField G n) : ContinuousAt (logChartAt hG V₀) V₀ := by
  refine continuousAt_pi.2 fun b ↦ ?_
  have h1 : ‖(((V₀ b.1 b.2 * (V₀ b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ < 2 := by
    simp only [mul_inv_cancel, OneMemClass.coe_one, Units.val_one, sub_self, norm_zero]
    norm_num
  have hm : Continuous fun V : GField G n ↦ V b.1 b.2 * (V₀ b.1 b.2)⁻¹ :=
    (continuous_eval_bond b).mul continuous_const
  exact (continuousAt_logChart hG h1).comp
    (f := fun V : GField G n ↦ V b.1 b.2 * (V₀ b.1 b.2)⁻¹) (x := V₀) hm.continuousAt

/-- **The chart inverts its inverse near `V₀`** (Core `lem:logarithm`(ii)): for `V` near `V₀`,
every `V(b) V₀(b)⁻¹` lies in the ball `‖W - 1‖ ≤ r_G` of a logarithm radius, on which
`e^{i (1/i) log W} = W` (`expChart_logChart`). -/
theorem eventually_chartAt_logChartAt {r : ℝ} (hr : G.IsLogRadius r) (V₀ : GField G n) :
    ∀ᶠ V in 𝓝 V₀, chartAt V₀ (logChartAt hG V₀ V) = V := by
  have hb : ∀ b : Fin 4 × Site n, ∀ᶠ V in 𝓝 V₀,
      ‖(((V b.1 b.2 * (V₀ b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ r := fun b ↦ by
    have hm : Continuous fun V : GField G n ↦ V b.1 b.2 * (V₀ b.1 b.2)⁻¹ :=
      (continuous_eval_bond b).mul continuous_const
    have hc : Continuous fun V : GField G n ↦
        ‖(((V b.1 b.2 * (V₀ b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ :=
      (((Units.continuous_val.comp continuous_subtype_val).comp hm).sub continuous_const).norm
    refine (hc.continuousAt.eventually (Iic_mem_nhds ?_))
    simp only [mul_inv_cancel, OneMemClass.coe_one, Units.val_one, sub_self, norm_zero]
    exact hr.pos
  filter_upwards [eventually_all.2 hb] with V hV
  funext μ x
  rw [chartAt_apply, logChartAt, expChart_logChart hG hr (hV (μ, x)), inv_mul_cancel_right]

/-- **A function of the gauge field is continuous at `V₀` if and only if it is continuous along
the chart at `0`** (Core `lem:logarithm`): near `V₀` every gauge field is `e^{ip} V₀` with `p`
continuous in the field and `0` at `V₀` (`logChartAt`, `eventually_chartAt_logChartAt`), and the
chart is continuous.  The version with values in `G` of
`AverageHolo.continuousAt_comp_moveC_iff`. -/
theorem continuousAt_comp_chartAt_iff {r : ℝ} (hr : G.IsLogRadius r) {X : Type*}
    [TopologicalSpace X] {f : GField G n → X} {V₀ : GField G n} :
    ContinuousAt (fun p : Fin 4 × Site n → LieSpace hG ↦ f (chartAt V₀ p)) 0 ↔
      ContinuousAt f V₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦
    h.comp_of_eq (continuous_chartAt V₀).continuousAt (chartAt_zero V₀)⟩
  refine (h.comp_of_eq (continuousAt_logChartAt V₀) (logChartAt_self V₀)).congr ?_
  filter_upwards [eventually_chartAt_logChartAt (hG := hG) hr V₀] with V hV
  simp only [Function.comp_apply, hV]

end CoreLean.WilsonLoop.GField
