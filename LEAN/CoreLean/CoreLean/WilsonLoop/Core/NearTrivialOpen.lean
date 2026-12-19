import CoreLean.ChartLog
import CoreLean.WilsonLoop.Core.UnitAverageNearTrivial
import CoreLean.WilsonLoop.Lattice.ConfigAnalytic

/-!
# The configurations near `1` satisfy the hypothesis of `lem:unit-average-bond`

The hypothesis of the Core's `lem:unit-average-bond` (`Continuum Limit Drafts/BALABAN_CORE.tex`) at
a bond `c` of `T^{(m)}` asks that the configuration be, after a gauge transformation, a small field
`e^{iA}` on the bonds of the two blocks of `c` (`IsNearTrivialWith`).  A configuration whose
values lie near `1` satisfies it with the trivial transformation and the logarithm
`A = (1/i) Log V` of its values.  So the hypothesis holds on a neighbourhood of `1` in the matrix
coordinates of the configurations (`Config.ofForm`), which is what the analytic statements along
complex families (`analyticOnNhd_unitD_apply_comp`) ask: the coordinates of the fluctuation and
the Jacobian of the step are read through it near the trivial reference field.

## Main definitions

* `CoreLean.WilsonLoop.logForm`: the form `(1/i) Log X` of the values of a `1`-form of matrices.

## Main statements

* `CoreLean.WilsonLoop.eventually_isNearTrivialWith_ofForm`: for every `ρ > 0` and every bond `c`,
  the configurations `ofForm X` of the matrices `X` near `1` satisfy the hypothesis of
  `lem:unit-average-bond` at `c` with the radius `ρ`, the transformation `1` and the form
  `logForm X`.

## References

* Core `lem:unit-average-bond`, `lem:logarithm`.
-/

open Filter NormedSpace
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The form `(1/i) Log X`** of a `1`-form of matrices: at every bond the principal logarithm
(`LogM`, the series of `log(1 + (X - 1))`) of the value divided by `i`.  For values within `1` of
`1`, `e^{i (1/i) Log X} = X` (`exp_LogM`). -/
def logForm {n : ℕ} (X : Form1 N n) : Form1 N n :=
  fun σ w ↦ (1 / Complex.I : ℂ) • LogM (X σ w)

@[simp]
theorem logForm_apply {n : ℕ} (X : Form1 N n) (σ : Fin 4) (w : Site n) :
    logForm X σ w = (1 / Complex.I : ℂ) • LogM (X σ w) :=
  rfl

/-- **The form `(1/i) Log X` is continuous at `1`**, where it vanishes: the logarithm is analytic
on the ball `‖W - 1‖ < 1` (`analyticOnNhd_LogM`) and `Log 1 = 0`. -/
theorem continuousAt_logForm_one {n : ℕ} [NeZero n] :
    ContinuousAt (logForm (N := N) (n := n)) 1 := by
  refine continuousAt_pi.2 fun σ ↦ continuousAt_pi.2 fun w ↦
    (show ContinuousAt (fun X : Form1 N n ↦ (1 / Complex.I : ℂ) • LogM (X σ w)) 1 from ?_)
  have h : ‖(1 : Form1 N n) σ w - 1‖ < 1 := by simp
  have hc : Continuous fun X : Form1 N n ↦ X σ w := by fun_prop
  exact ((analyticOnNhd_LogM _ h).continuousAt.comp (f := fun X : Form1 N n ↦ X σ w)
    (x := (1 : Form1 N n)) hc.continuousAt).const_smul (1 / Complex.I : ℂ)

/-- **The configurations near `1` satisfy the hypothesis of `lem:unit-average-bond`**: for every
`ρ > 0` and every bond `c` of `T^{(m)}`, the configurations `ofForm X` of the `1`-forms `X` near
`1` are, with the trivial gauge transformation, the fields `e^{iA}` of the forms `A = (1/i) Log X`
(`exp_LogM`), with `‖A‖_c ≤ ρ` by the continuity of the logarithm at `1`
(`continuousAt_logForm_one`). -/
theorem eventually_isNearTrivialWith_ofForm (G : GaugeGroup N) {m L : ℕ} [NeZero (L * m)]
    (c : Fin 4 × Site m)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ X in 𝓝 (1 : Form1 N (L * m)),
      IsNearTrivialWith L G (Config.ofForm X) c ρ 1 (logForm X) := by
  have hlog : ∀ᶠ X in 𝓝 (1 : Form1 N (L * m)), ‖logForm X‖ < ρ := by
    have h := continuousAt_logForm_one (N := N) (n := L * m)
    have h0 : logForm (1 : Form1 N (L * m)) = 0 := by
      funext σ w
      simp [LogM_one]
    rw [ContinuousAt, h0] at h
    exact h.norm.eventually (gt_mem_nhds (by rwa [norm_zero]))
  have hnear : ∀ᶠ X in 𝓝 (1 : Form1 N (L * m)), ∀ σ w, ‖X σ w - 1‖ < 1 := by
    refine eventually_all.2 fun σ ↦ eventually_all.2 fun w ↦ ?_
    have h : ContinuousAt (fun X : Form1 N (L * m) ↦ ‖X σ w - 1‖) 1 := by
      have hc : Continuous fun X : Form1 N (L * m) ↦ X σ w := by fun_prop
      exact (hc.sub continuous_const).norm.continuousAt
    exact h.eventually (gt_mem_nhds (by simp))
  filter_upwards [hlog, hnear] with X hX hX₁
  refine ⟨fun _ _ ↦ G.carrier.one_mem, rfl, ?_, fun σ w _ _ ↦ ?_⟩
  · exact (Form1.supNormOn_le_iff (norm_nonneg _)).2 (fun b _ ↦
      (norm_le_pi_norm (logForm X b.1) b.2).trans (norm_le_pi_norm (logForm X) b.1)) |>.trans
        hX.le
  · have hu : IsUnit (X σ w) := by
      rw [← exp_LogM (hX₁ σ w)]
      exact Matrix.isUnit_exp _
    ext1
    simp only [Config.gauge, Pi.one_apply, one_mul, inv_one, mul_one, Config.ofForm_apply,
      Units.val_unitOrOne_of_isUnit hu, expU_val, logForm_apply, smul_smul,
      mul_one_div_cancel Complex.I_ne_zero, one_smul, exp_LogM (hX₁ σ w)]

end CoreLean.WilsonLoop
