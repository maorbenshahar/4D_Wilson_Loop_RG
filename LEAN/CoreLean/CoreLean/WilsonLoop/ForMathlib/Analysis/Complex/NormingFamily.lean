module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.NormingFamily
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Holomorphy tested on a norming family of linear maps

Let the continuous linear maps `ℓ_i : W → E` norm `W` (`IsNormingFamily`), such as the
evaluations on a closed space of bounded functions.  A function `F : ℂ → W` is holomorphic on an
open set as soon as the functions `ℓ_i ∘ F` are holomorphic and uniformly bounded there: by Cauchy's
estimate `F` is continuous, so its Cauchy integral exists in `W`, and it agrees with `F` under every
`ℓ_i`.

## Main statements

* `ContinuousLinearMap.circleIntegral_comp_comm`: a continuous linear map commutes with an integral
  over a circle.
* `IsNormingFamily.differentiableOn`: the criterion.
* `DifferentiableOn.clm_apply_iteratedDeriv`: a continuous linear map commutes with the iterated
  derivatives of a holomorphic function.

## References

Supplement, "Choice of radii": the reading "with the other parameters still free" as a holomorphic
function of the variable which is differentiated.
-/

@[expose] public section

open Metric Set

open scoped Real

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- A continuous linear map commutes with an integral over a circle. -/
theorem ContinuousLinearMap.circleIntegral_comp_comm [CompleteSpace E] [CompleteSpace W]
    (L : W →L[ℂ] E) {f : ℂ → W} {c : ℂ} {R : ℝ} (hf : CircleIntegrable f c R) :
    (∮ z in C(c, R), L (f z)) = L (∮ z in C(c, R), f z) := by
  simp only [circleIntegral, ← map_smul]
  exact L.intervalIntegral_comp_comm hf.out

/-- A continuous linear map commutes with the iterated derivatives of a holomorphic function. -/
theorem DifferentiableOn.clm_apply_iteratedDeriv [CompleteSpace W] {F : ℂ → W} {U : Set ℂ}
    (hF : DifferentiableOn ℂ F U) (hU : IsOpen U) (L : W →L[ℂ] E) {z : ℂ} (hz : z ∈ U) (k : ℕ) :
    L (iteratedDeriv k F z) = iteratedDeriv k (fun z ↦ L (F z)) z := by
  have h := L.iteratedFDeriv_comp_left ((hF.contDiffOn (n := k) hU).contDiffAt (hU.mem_nhds hz))
    le_rfl
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  exact (congrArg (fun A ↦ A fun _ ↦ (1 : ℂ)) h).symm

/-- **Holomorphy tested on a norming family**: `F` is holomorphic on `U` if the functions `ℓ_i ∘ F`
are holomorphic and uniformly bounded on `U`, for a norming family of maps `ℓ_i`. -/
theorem IsNormingFamily.differentiableOn [CompleteSpace E] [CompleteSpace W] {ι : Type*}
    {ℓ : ι → W →L[ℂ] E} (hℓ : IsNormingFamily ℓ) {F : ℂ → W} {U : Set ℂ} {C : ℝ}
    (hU : IsOpen U) (hF : ∀ i, DifferentiableOn ℂ (fun z ↦ ℓ i (F z)) U)
    (hC : ∀ z ∈ U, ∀ i, ‖ℓ i (F z)‖ ≤ C) : DifferentiableOn ℂ F U := by
  intro z₀ hz₀
  obtain ⟨ε, hε, hεU⟩ := isOpen_iff.1 hU z₀ hz₀
  rw [← add_halves ε] at hεU
  obtain ⟨R, hR, hRε⟩ := exists_between (half_pos hε)
  lift R to NNReal using hR.le
  have hRU : closedBall z₀ R ⊆ U :=
    ((closedBall_subset_ball hRε).trans (ball_subset_ball (by linarith))).trans hεU
  have hlip : LipschitzOnWith (C / (ε / 2)).toNNReal F (ball z₀ (ε / 2)) :=
    LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ by
      rw [dist_eq_norm]
      refine hℓ.norm_le fun i ↦ ?_
      have h := lipschitzOnWith_of_forall_mem_ball_norm_le (half_pos hε) ((hF i).mono hεU)
        fun y hy ↦ hC y (hεU hy) i
      simpa [dist_eq_norm] using h.dist_le_mul z hz w hw
  have hcont : ContinuousOn F (closedBall z₀ R) :=
    hlip.continuousOn.mono (closedBall_subset_ball hRε)
  -- Cauchy's formula holds in `W`, since it holds under every `ℓ i`.
  have hcauchy : ∀ w ∈ ball z₀ (R : ℝ),
      F w = (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(z₀, R), (z - w)⁻¹ • F z := by
    intro w hw
    have hinv : ContinuousOn (fun z ↦ (z - w)⁻¹) (sphere z₀ (R : ℝ)) :=
      ContinuousOn.inv₀ (by fun_prop) fun z hz ↦ sub_ne_zero.2 fun h ↦
        (mem_ball.1 hw).ne (h ▸ mem_sphere.1 hz)
    have hint : CircleIntegrable (fun z ↦ (z - w)⁻¹ • F z) z₀ R :=
      (hinv.smul (hcont.mono sphere_subset_closedBall)).circleIntegrable R.2
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (hℓ.norm_le fun i ↦ ?_))
    rw [map_sub, map_smul, ← (ℓ i).circleIntegral_comp_comm hint]
    simp only [map_smul]
    rw [(((hF i).mono hRU).diffContOnCl_ball subset_rfl
      ).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw, sub_self, norm_zero]
  have hd := (hasFPowerSeriesOn_cauchy_integral
    ((hcont.mono sphere_subset_closedBall).circleIntegrable R.2) hR).differentiableOn
  rw [Metric.eball_coe] at hd
  exact ((hd.congr hcauchy).differentiableAt (ball_mem_nhds z₀ hR)).differentiableWithinAt
