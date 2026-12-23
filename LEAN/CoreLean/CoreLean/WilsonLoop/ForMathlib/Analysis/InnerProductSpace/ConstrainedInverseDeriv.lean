import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.WeakSecond
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Adjoint
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedInverse
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.EndRingInverse
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.FiniteDimensionalTendsto

/-!
# Derivatives of the constrained inverse

## Main definitions

We use `LinearMap.blockFormInverse`, `LinearMap.constrainedMinimiser` and
`LinearMap.constrainedCovariance` for a varying precision `T` and constraint `Q`.

## Main statements

* `LinearMap.fderiv_blockFormInverse_sub_apply` gives the first variation when the
  perturbation vanishes at the origin.
* `LinearMap.fderiv_fderiv_blockFormInverse_sub_apply` gives the mixed second variation.
  It includes both orders of the two directions through the constrained covariance.

## Implementation notes

The underlying spaces are real, as for `LinearMap.constrainedMinimiser`. The first-order
term in the perturbation retains the full dependence of both lifts on the parameter.
In the quadratic term the two perturbations vanish at zero, so neither the lifts nor
the intervening covariance are differentiated.

## References

* `LinearMap.blockFormInverse_sub` for the exact resolvent identity.
* `fderiv_fderiv_clm_comp_apply` for the mixed Leibniz rule.
-/

open Filter
open scoped Topology Ring

noncomputable section

namespace LinearMap

local notation "clm" => LinearMap.toContinuousLinearMap

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T K : X → E →ₗ[ℝ] E} {Q : X → E →ₗ[ℝ] F}

section Smooth

variable {n : WithTop ℕ∞} {x : X} (hT : ContDiffAt ℝ n (fun b ↦ clm (T b)) x)
  (hQ : ContDiffAt ℝ n (fun b ↦ clm (Q b)) x) (hu : IsUnit (T x))
  (hs : IsUnit ((T x).averageCovariance (Q x)))

include hT hu

private theorem contDiffAt_toContinuousLinearMap_ringInverse :
    ContDiffAt ℝ n (fun b ↦ clm ((T b)⁻¹ʳ)) x := by
  have := FiniteDimensional.completeSpace ℝ E
  have h : IsUnit (clm (T x)) := hu.map (Module.End.toContinuousLinearMap E)
  simp only [toContinuousLinearMap_ringInverse]
  exact (contDiffAt_ringInverse ℝ h.unit).comp x hT

include hQ

/-- Smooth dependence of the covariance of the constraint. -/
theorem contDiffAt_averageCovariance :
    ContDiffAt ℝ n (fun b ↦ clm ((T b).averageCovariance (Q b))) x := by
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.completeSpace ℝ F
  exact hQ.clm_comp ((contDiffAt_toContinuousLinearMap_ringInverse hT hu).clm_comp hQ.adjoint)

include hs

/-- Smooth dependence of the inverse of the average covariance. -/
theorem contDiffAt_blockFormInverse :
    ContDiffAt ℝ n (fun b ↦ clm ((T b).blockFormInverse (Q b))) x := by
  exact contDiffAt_toContinuousLinearMap_ringInverse (contDiffAt_averageCovariance hT hQ hu) hs

/-- Smooth dependence of the lift on the form and the constraint. -/
theorem contDiffAt_constrainedMinimiser :
    ContDiffAt ℝ n (fun b ↦ clm ((T b).constrainedMinimiser (Q b))) x := by
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.completeSpace ℝ F
  exact (contDiffAt_toContinuousLinearMap_ringInverse hT hu).clm_comp
    (hQ.adjoint.clm_comp (contDiffAt_blockFormInverse hT hQ hu hs))

private theorem contDiffAt_adjoint_constrainedMinimiser :
    ContDiffAt ℝ n (fun b ↦ clm ((T b).constrainedMinimiser (Q b)).adjoint) x := by
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.completeSpace ℝ F
  exact (contDiffAt_constrainedMinimiser hT hQ hu hs).adjoint

/-- Smooth dependence of the constrained covariance, even though the kernel moves. -/
theorem contDiffAt_constrainedCovariance :
    ContDiffAt ℝ n (fun b ↦ clm ((T b).constrainedCovariance (Q b))) x := by
  have hG := contDiffAt_toContinuousLinearMap_ringInverse hT hu
  exact hG.sub ((contDiffAt_constrainedMinimiser hT hQ hu hs).clm_comp (hQ.clm_comp hG))

end Smooth

private theorem eventually_isUnit_of_contDiffAt {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ n (fun b ↦ clm (T b)) 0) (ha : IsUnit (T 0)) :
    ∀ᶠ b in 𝓝 0, IsUnit (T b) :=
  eventually_isUnit_of_tendsto (fun _ ↦ (h.continuousAt.clm_apply continuousAt_const).tendsto) ha

private theorem eventuallyEq_blockFormInverse_sub {n : WithTop ℕ∞}
    (hT : ContDiffAt ℝ n (fun b ↦ clm (T b)) 0)
    (hQ : ContDiffAt ℝ n (fun b ↦ clm (Q b)) 0)
    (hK : ContDiffAt ℝ n (fun b ↦ clm (K b)) 0)
    (hu : IsUnit (T 0)) (hs : IsUnit ((T 0).averageCovariance (Q 0)))
    (hsym : ∀ᶠ b in 𝓝 0, (T b).IsSymmetric) (h0 : K 0 = 0) :
    (fun b ↦ clm ((T b - K b).blockFormInverse (Q b))) =ᶠ[𝓝 0] fun b ↦
      clm ((T b).blockFormInverse (Q b)) -
        clm ((T b).constrainedMinimiser (Q b)).adjoint ∘L clm (K b) ∘L
          clm ((T b).constrainedMinimiser (Q b)) -
        (clm ((T b).constrainedMinimiser (Q b)).adjoint ∘L clm (K b)) ∘L
          clm ((T b - K b).constrainedCovariance (Q b)) ∘L
            clm (K b) ∘L clm ((T b).constrainedMinimiser (Q b)) := by
  have hU : ContDiffAt ℝ n (fun b ↦ clm (T b - K b)) 0 := hT.sub hK
  have hU₀ : IsUnit (T 0 - K 0) := by rwa [h0, sub_zero]
  have hR₀ : IsUnit ((T 0 - K 0).averageCovariance (Q 0)) := by rwa [h0, sub_zero]
  filter_upwards [hsym, eventually_isUnit_of_contDiffAt hT hu,
    eventually_isUnit_of_contDiffAt (contDiffAt_averageCovariance hT hQ hu) hs,
    eventually_isUnit_of_contDiffAt hU hU₀,
    eventually_isUnit_of_contDiffAt (contDiffAt_averageCovariance hU hQ hU₀) hR₀]
      with b hb ht hs' hv hr
  rw [blockFormInverse_sub ht hs' hv hr, constrainedMinimiser, adjoint_comp, adjoint_comp,
    adjoint_adjoint, hb.ringInverse.adjoint_eq, (hb.blockFormInverse _).adjoint_eq]
  rfl

/-- First variation in any direction. The term with two perturbations has zero derivative
and the term with one perturbation only differentiates that factor. -/
theorem fderiv_blockFormInverse_sub_apply
    (hT : ContDiffAt ℝ 1 (fun b ↦ clm (T b)) 0)
    (hQ : ContDiffAt ℝ 1 (fun b ↦ clm (Q b)) 0)
    (hK : ContDiffAt ℝ 1 (fun b ↦ clm (K b)) 0)
    (hu : IsUnit (T 0)) (hs : IsUnit ((T 0).averageCovariance (Q 0)))
    (hsym : ∀ᶠ b in 𝓝 0, (T b).IsSymmetric) (h0 : K 0 = 0) (u : X) :
    fderiv ℝ (fun b ↦ clm ((T b - K b).blockFormInverse (Q b))) 0 u =
      fderiv ℝ (fun b ↦ clm ((T b).blockFormInverse (Q b))) 0 u -
        clm ((T 0).constrainedMinimiser (Q 0)).adjoint ∘L fderiv ℝ (fun b ↦ clm (K b)) 0 u ∘L
          clm ((T 0).constrainedMinimiser (Q 0)) := by
  have hS := (contDiffAt_blockFormInverse hT hQ hu hs).differentiableAt one_ne_zero
  have hH := (contDiffAt_constrainedMinimiser hT hQ hu hs).differentiableAt one_ne_zero
  have hL := (contDiffAt_adjoint_constrainedMinimiser hT hQ hu hs).differentiableAt one_ne_zero
  have hC := (contDiffAt_constrainedCovariance (T := fun b ↦ T b - K b) (hT.sub hK) hQ
    (by simpa [h0]) (by simpa [h0])).differentiableAt one_ne_zero
  have hk := hK.differentiableAt one_ne_zero
  have hA := hL.clm_comp hk
  have hD := hC.clm_comp (hk.clm_comp hH)
  have he := eventuallyEq_blockFormInverse_sub hT hQ hK hu hs hsym h0
  rw [he.fderiv_eq, fderiv_fun_sub (hS.fun_sub (hL.clm_comp (hk.clm_comp hH))) (hA.clm_comp hD),
    fderiv_clm_comp hA hD, fderiv_fun_sub hS (hL.clm_comp (hk.clm_comp hH)),
    fderiv_clm_comp hL (hk.clm_comp hH), fderiv_clm_comp hk hH]
  simp [h0, ContinuousLinearMap.compL_apply]

/-- Mixed second variation. In the term linear in the perturbation both lifts still
vary, whereas the term quadratic in it uses only the lifts and covariance at zero. -/
theorem fderiv_fderiv_blockFormInverse_sub_apply
    (hT : ContDiffAt ℝ 2 (fun b ↦ clm (T b)) 0)
    (hQ : ContDiffAt ℝ 2 (fun b ↦ clm (Q b)) 0)
    (hK : ContDiffAt ℝ 2 (fun b ↦ clm (K b)) 0)
    (hu : IsUnit (T 0)) (hs : IsUnit ((T 0).averageCovariance (Q 0)))
    (hsym : ∀ᶠ b in 𝓝 0, (T b).IsSymmetric) (h0 : K 0 = 0) (u v : X) :
    fderiv ℝ (fderiv ℝ fun b ↦ clm ((T b - K b).blockFormInverse (Q b))) 0 u v =
      fderiv ℝ (fderiv ℝ fun b ↦ clm ((T b).blockFormInverse (Q b)) -
        clm ((T b).constrainedMinimiser (Q b)).adjoint ∘L clm (K b) ∘L
          clm ((T b).constrainedMinimiser (Q b))) 0 u v -
        clm ((T 0).constrainedMinimiser (Q 0)).adjoint ∘L fderiv ℝ (fun b ↦ clm (K b)) 0 u ∘L
          clm ((T 0).constrainedCovariance (Q 0)) ∘L fderiv ℝ (fun b ↦ clm (K b)) 0 v ∘L
            clm ((T 0).constrainedMinimiser (Q 0)) -
        clm ((T 0).constrainedMinimiser (Q 0)).adjoint ∘L fderiv ℝ (fun b ↦ clm (K b)) 0 v ∘L
          clm ((T 0).constrainedCovariance (Q 0)) ∘L fderiv ℝ (fun b ↦ clm (K b)) 0 u ∘L
            clm ((T 0).constrainedMinimiser (Q 0)) := by
  have hS := contDiffAt_blockFormInverse hT hQ hu hs
  have hH := contDiffAt_constrainedMinimiser hT hQ hu hs
  have hL := contDiffAt_adjoint_constrainedMinimiser hT hQ hu hs
  have hC := contDiffAt_constrainedCovariance (T := fun b ↦ T b - K b) (hT.sub hK) hQ
    (by simpa [h0]) (by simpa [h0])
  have hB := hS.sub (hL.clm_comp (hK.clm_comp hH))
  have hA := hL.clm_comp hK
  have hD := hC.clm_comp (hK.clm_comp hH)
  have he := eventuallyEq_blockFormInverse_sub hT hQ hK hu hs hsym h0
  have hK' := hK.differentiableAt (by simp)
  have hH' := hH.differentiableAt (by simp)
  have hL' := hL.differentiableAt (by simp)
  rw [he.fderiv.fderiv_eq, fderiv_fderiv_sub hB (hA.clm_comp hD),
    _root_.sub_apply, _root_.sub_apply,
    fderiv_fderiv_clm_comp_apply hA hD, fderiv_clm_comp hL' hK',
    fderiv_clm_comp (hC.differentiableAt (by simp)) (hK'.clm_comp hH'),
    fderiv_clm_comp hK' hH']
  simp [h0, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_assoc, sub_sub]

end LinearMap
