import CoreLean.WilsonLoop.Lattice.ComplexTransport
import CoreLean.WilsonLoop.Lattice.ConfigMove

/-!
# The logarithmic chart of the gauge fields near a gauge field

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:chart`(iv), `lem:logarithm`(ii)) reads
the configurations near `V₀` in the chart `V ↦ B(V) = (1/i) Log(V V₀⁻¹)` inverse to the moves
`B ↦ e^{iB}V₀` (`Config.logChart`, `Lattice/ConfigMove.lean`).  This file adds the two facts which
make the chart usable along families of gauge fields: it is real analytic along analytic families,
and for gauge fields `V` whose quotients `V V₀⁻¹` lie within a number `r_G` of `lem:logarithm`(ii)
of `1` its values lie in `𝔤`, are bounded by `(π/2)‖V V₀⁻¹ - 1‖`, and `V = e^{iB(V)}V₀`
(`GField.move`).  So a gauge field near `V₀` is a move of `V₀` by a small form with values in `𝔤`,
which is how `thm:background-field` (data `V_B = e^{iB}V₀`) is read along families of data.

## Main statements

* `CoreLean.Config.AnalyticFamilyAt.logChart`: the chart of an analytic family of configurations
  is analytic where the quotients lie within `1` of `1`.
* `CoreLean.WilsonLoop.GField.logChart_mem_lie`, `GField.norm_logChart_le`: near `V₀` the chart
  of a gauge field takes its values in `𝔤`, bounded by `(π/2)‖V V₀⁻¹ - 1‖`.
* `CoreLean.WilsonLoop.GField.move_logChart`: near `V₀` a gauge field is the move `e^{iB(V)}V₀`.
* `CoreLean.WilsonLoop.GField.ContinuousFamilyAt.eventually_norm_mul_inv_sub_one_lt`: along a
  continuous family through a small move of `V₀` the quotients by `V₀` stay near `1`.

## References

* Core `lem:chart`(iv), `lem:logarithm`(ii), (iii).
-/

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The chart of an analytic family is analytic** (Core, `lem:chart`(iv): `Log` is holomorphic
on the ball `‖W - 1‖ < 1`): if the values of the family `U` are real analytic at `p₀` and the
quotients `U(p₀)_μ(z) V₀_μ(z)⁻¹` lie within `1` of `1`, the exponents
`(1/i) Log(U(p) V₀⁻¹)` (`Config.logChart`) are real analytic at `p₀`. -/
theorem Config.AnalyticFamilyAt.logChart [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : E → Config N n} {p₀ : E} (hU : AnalyticFamilyAt U p₀) (V₀ : Config N n)
    (h : ∀ μ z, ‖((U p₀ μ z * (V₀ μ z)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    AnalyticAt ℝ (fun p ↦ Config.logChart V₀ (U p)) p₀ := by
  refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun z ↦ ?_
  simp only [Config.logChart, Units.val_mul]
  have hq : AnalyticAt ℝ (fun p ↦ ((U p μ z : GLN) : Mat) * (((V₀ μ z)⁻¹ : GLN) : Mat)) p₀ :=
    (hU μ z).mul analyticAt_const
  have hlog := ((analyticOnNhd_LogM (N := N) _ (by simpa using h μ z)).restrictScalars
    (𝕜 := ℝ)).comp_of_eq hq rfl
  exact hlog.fun_const_smul (c := (1 / Complex.I : ℂ))

namespace WilsonLoop.GField

open _root_.CoreLean.GaugeGroup

variable {G : GaugeGroup N} {r : ℝ}

/-- **Near `V₀` the chart of a gauge field takes its values in `𝔤`** (Core, `lem:logarithm`(ii)):
if the quotients `V_μ(z) V₀_μ(z)⁻¹ ∈ G` lie within a number `r_G` of `lem:logarithm`(ii) of `1`,
the exponents `(1/i) Log(V V₀⁻¹)` lie in `𝔤`. -/
theorem logChart_mem_lie (hr : G.IsLogRadius r) {V₀ V : GField G n}
    (h : ∀ μ z, ‖((V.toConfig μ z * (V₀.toConfig μ z)⁻¹ : GLN) : Mat) - 1‖ ≤ r) (μ : Fin 4)
    (z : Site n) : Config.logChart V₀.toConfig V.toConfig μ z ∈ G.lie :=
  hr.smul_logM_mem_lie (G.carrier.mul_mem (V μ z).2 (G.carrier.inv_mem (V₀ μ z).2)) (h μ z)

/-- **The chart of a gauge field near `V₀` is bounded by the distance of the quotients from `1`**
(Core, `lem:logarithm`(ii), (iii)): `‖(1/i) Log(V V₀⁻¹)‖ ≤ (π/2)‖V V₀⁻¹ - 1‖` on the bonds whose
quotient lies within `r_G` of `1`. -/
theorem norm_logChart_le (hr : G.IsLogRadius r) {V₀ V : GField G n} {μ : Fin 4} {z : Site n}
    (h : ‖((V.toConfig μ z * (V₀.toConfig μ z)⁻¹ : GLN) : Mat) - 1‖ ≤ r) :
    ‖Config.logChart V₀.toConfig V.toConfig μ z‖ ≤
      Real.pi / 2 * ‖((V.toConfig μ z * (V₀.toConfig μ z)⁻¹ : GLN) : Mat) - 1‖ :=
  hr.norm_smul_logM_le (G.carrier.mul_mem (V μ z).2 (G.carrier.inv_mem (V₀ μ z).2)) h

/-- **Near `V₀` a gauge field is a move of `V₀`** (Core, `lem:chart`(iv)): if the quotients
`V_μ(z) V₀_μ(z)⁻¹` lie within a number `r_G` of `lem:logarithm`(ii) of `1`, then
`V = e^{iB}V₀` (`GField.move`) with the exponents `B = (1/i) Log(V V₀⁻¹)` of the chart, which lie
in `𝔤` (`logChart_mem_lie`). -/
theorem move_logChart (hr : G.IsLogRadius r) {V₀ V : GField G n}
    (h : ∀ μ z, ‖((V.toConfig μ z * (V₀.toConfig μ z)⁻¹ : GLN) : Mat) - 1‖ ≤ r) :
    V₀.move (Config.logChart V₀.toConfig V.toConfig) (logChart_mem_lie hr h) = V := by
  funext μ z
  refine Subtype.ext (Units.ext ?_)
  rw [coe_move_apply, Units.val_mul, expU_val, Config.logChart, smul_smul,
    mul_one_div_cancel Complex.I_ne_zero, one_smul, exp_LogM ((h μ z).trans_lt hr.lt_one),
    ← Units.val_mul]
  simp only [toConfig_apply, inv_mul_cancel_right]

/-- **The quotient of a move by the field is within the size of the move of `1`**: for `B` with
values in `𝔤`, `‖(e^{iB}V₀)_μ(z) V₀_μ(z)⁻¹ - 1‖ = ‖e^{iB_μ(z)} - 1‖ ≤ ‖B_μ(z)‖`. -/
theorem norm_move_mul_inv_sub_one_le {hG : G.LieInput} (V₀ : GField G n) {B : Form1 N n}
    (hB : ∀ μ z, B μ z ∈ G.lie) (μ : Fin 4) (z : Site n) :
    ‖(((V₀.move B hB).toConfig μ z * (V₀.toConfig μ z)⁻¹ : GLN) : Mat) - 1‖ ≤ ‖B μ z‖ := by
  have e : (V₀.move B hB).toConfig μ z * (V₀.toConfig μ z)⁻¹ =
      ((LieSpace.expChart (LieSpace.mk (hG := hG) (B μ z) (hB μ z)) : G.carrier) : GLN) := by
    rw [toConfig_apply, toConfig_apply, coe_move_apply, LieSpace.coe_expChart, LieSpace.val_mk,
      mul_inv_cancel_right]
  rw [e]
  exact LieSpace.norm_expChart_sub_one_le (LieSpace.mk (hG := hG) (B μ z) (hB μ z))

/-- **Near a move `e^{iB₀}V₀` of `V₀` the quotients by `V₀` stay small**: along a family of gauge
fields continuous at `p₀`, with `V(p₀) = e^{iB₀}V₀`, `B₀` with values in `𝔤` and `‖B₀‖ < t`, the
quotients `V(q) V₀⁻¹` lie within `t` of `1` for `q` near `p₀`. -/
theorem ContinuousFamilyAt.eventually_norm_mul_inv_sub_one_lt [NeZero n] (hG : G.LieInput)
    {E : Type*} [TopologicalSpace E] {V : E → GField G n} {p₀ : E} (hV : ContinuousFamilyAt V p₀)
    {V₀ : GField G n} {B₀ : Form1 N n} (hB₀ : ∀ μ z, B₀ μ z ∈ G.lie)
    (h : V p₀ = V₀.move B₀ hB₀) {t : ℝ} (ht : ‖B₀‖ < t) :
    ∀ᶠ q in 𝓝 p₀, ∀ μ z, ‖(((V q).toConfig μ z * (V₀.toConfig μ z)⁻¹ : GLN) : Mat) - 1‖ < t := by
  refine Filter.eventually_all.2 fun μ ↦ Filter.eventually_all.2 fun z ↦ ?_
  have hc : ContinuousAt (fun q ↦ (((V q).toConfig μ z * (V₀.toConfig μ z)⁻¹ : GLN) : Mat))
      p₀ := by
    simp only [Units.val_mul]
    exact (hV μ z).mul continuousAt_const
  refine (hc.sub continuousAt_const).norm.eventually_lt continuousAt_const ?_
  change ‖(((V p₀).toConfig μ z * (V₀.toConfig μ z)⁻¹ : GLN) : Mat) - 1‖ < t
  rw [h]
  exact (norm_move_mul_inv_sub_one_le (hG := hG) V₀ hB₀ μ z).trans_lt
    (((norm_le_pi_norm (B₀ μ) z).trans (norm_le_pi_norm B₀ μ)).trans_lt ht)

end WilsonLoop.GField

end CoreLean
