import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.VanishingOrder

/-!
# Local evenness and quadratic decay of a logarithm

## Main statements

* `fderiv_eq_zero_of_eventually_even` gives the vanishing derivative at the origin.
* `DifferentiableAt.isBigO_log_div_of_eventually_even` bounds the logarithm of an even
  function divided by its value at zero.

## Implementation notes

`ContDiffAt.isBigO_norm_sub_sq` assumes continuous second differentiability. Here the
derivative need only be differentiable at zero. Apply the same mean value estimate
`Convex.isBigO_pow_succ` to the function before taking the logarithm.

## References

* Core `prop:box-denominator`, “The integral”, applied to the density of `lem:haar-density`.
-/

open Filter Asymptotics
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local evenness at zero forces the derivative there to vanish
(Core `prop:box-denominator`). -/
theorem fderiv_eq_zero_of_eventually_even {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (he : ∀ᶠ x in 𝓝 0, f (-x) = f x) : fderiv ℝ f 0 = 0 := by
  have h : (fun x ↦ f ((-1 : ℝ) • x)) =ᶠ[𝓝 0] f := by simpa [EventuallyEq] using he
  have h' := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_smul, smul_zero, neg_one_smul] at h'
  have hz : (2 : ℝ) • fderiv ℝ f 0 = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact h'
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

/-- The logarithm of the ratio to the central value is of quadratic order for a locally
even function twice differentiable at zero (Core `prop:box-denominator`). -/
theorem DifferentiableAt.isBigO_log_div_of_eventually_even {f : E → ℝ}
    (h₂ : DifferentiableAt ℝ (fderiv ℝ f) 0) (hf : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ f x)
    (he : ∀ᶠ x in 𝓝 0, f (-x) = f x) (h₀ : f 0 ≠ 0) :
    (fun x ↦ Real.log (f x / f 0)) =O[𝓝 0] fun x ↦ ‖x‖ ^ 2 := by
  have hD : fderiv ℝ f =O[𝓝 0] fun x ↦ ‖x - 0‖ ^ 1 := by
    simpa only [fderiv_eq_zero_of_eventually_even he, sub_zero, pow_one] using
      h₂.isBigO_sub.norm_right
  obtain ⟨r, hr, hfr⟩ := Metric.eventually_nhds_iff_ball.mp hf
  have hn := Metric.isOpen_ball.nhdsWithin_eq (Metric.mem_ball_self hr : (0 : E) ∈ _)
  have h := (convex_ball (0 : E) r).isBigO_pow_succ (f' := fderiv ℝ f)
    (Metric.mem_ball_self hr) (fun x hx ↦ (hfr x hx).hasFDerivAt.hasFDerivWithinAt) (hn ▸ hD)
  rw [hn] at h
  have hc := hf.self_of_nhds.continuousAt
  have hl := (Real.differentiableAt_log h₀).isBigO_sub.comp_tendsto hc.tendsto
  refine (hl.trans h).congr' ?_ ?_
  · filter_upwards [hc.eventually_ne h₀] with x hx
    exact (Real.log_div hx h₀).symm
  · simp
