module

public import CoreLean.WilsonLoop.Core.BlochFibreIntegrandFibres
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedInverseDeriv

/-!
# Vertices of a perturbed constrained inverse

## Main definitions

We use `complexVertex` and `complexVertex₂` for the weights of the two plane waves in
`S-eq:top-vertices`. The argument `T` is the precision `G⁻¹` and `K` denotes the full perturbation
`K'` of `S-eq:top-expansion`.

## Main statements

* `complexVertex_blockFormInverse_sub` gives either first vertex.
* `complexVertex₂_blockFormInverse_sub` separates the two orders of the first vertices of
  the perturbation through the covariance on the kernel.

## Implementation notes

Only the perturbation vanishes at zero. Thus the constant is the unperturbed block inverse,
and both lifts in the term linear in the perturbation depend on the background. Keeping
this product together allows cancellation of the gauge defect along the background before
taking its mixed vertex. The two quadratic paths use the full perturbation. For conjugate
and ordinary plane waves, respectively, their intermediate momenta are `p + p₀` and `p - p₀`.

## References

* Supplement `S-eq:pbg-propagators`, `S-prop:top-level` (b)–(c), `S-eq:top-expansion`,
  `S-eq:top-vertices`.
-/

@[expose] public section

open scoped Topology

namespace CoreLean.WilsonLoop

local notation "clm" => LinearMap.toContinuousLinearMap

variable {β X E F E' F' : Type*} [Fintype β] [DecidableEq β]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F'] [Module ℂ F']
  (e : RealForm E E') (f : RealForm F F')
  {T K : (β → X) → E →ₗ[ℝ] E} {Q : (β → X) → E →ₗ[ℝ] F}

/-- Either first vertex of the constrained inverse in `S-eq:top-expansion`. The term
quadratic in the perturbation contributes zero at both frequencies. -/
theorem complexVertex_blockFormInverse_sub
    (hT : ContDiffAt ℝ 1 (fun b ↦ clm (T b)) 0)
    (hQ : ContDiffAt ℝ 1 (fun b ↦ clm (Q b)) 0)
    (hK : ContDiffAt ℝ 1 (fun b ↦ clm (K b)) 0)
    (hu : IsUnit (T 0)) (hs : IsUnit ((T 0).averageCovariance (Q 0)))
    (hsym : ∀ᶠ b in 𝓝 0, (T b).IsSymmetric) (h0 : K 0 = 0) (a : X) (w : β → ℂ) :
    complexVertex f f (fun b ↦ clm ((T b - K b).blockFormInverse (Q b))) a w =
      complexVertex f f (fun b ↦ clm ((T b).blockFormInverse (Q b))) a w -
        e.extendHom f ((T 0).constrainedMinimiser (Q 0)).adjoint ∘ₗ
          complexVertex e e (fun b ↦ clm (K b)) a w ∘ₗ
            f.extendHom e ((T 0).constrainedMinimiser (Q 0)) := by
  ext z
  simp only [complexVertex_apply,
    LinearMap.fderiv_blockFormInverse_sub_apply hT hQ hK hu hs hsym h0,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.coe_toContinuousLinearMap, map_sub, RealForm.extendHom_comp _ e,
    smul_sub, Finset.sum_sub_distrib, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]

/-- The mixed vertex in `S-eq:top-expansion`, for arbitrary weights. The two orders of the
directions each occur once, as in `VertexSymbols.comp`. -/
theorem complexVertex₂_blockFormInverse_sub
    (hT : ContDiffAt ℝ 2 (fun b ↦ clm (T b)) 0)
    (hQ : ContDiffAt ℝ 2 (fun b ↦ clm (Q b)) 0)
    (hK : ContDiffAt ℝ 2 (fun b ↦ clm (K b)) 0)
    (hu : IsUnit (T 0)) (hs : IsUnit ((T 0).averageCovariance (Q 0)))
    (hsym : ∀ᶠ b in 𝓝 0, (T b).IsSymmetric) (h0 : K 0 = 0) (a : X) (w w' : β → ℂ) :
    complexVertex₂ f f (fun b ↦ clm ((T b - K b).blockFormInverse (Q b))) a w w' =
      complexVertex₂ f f (fun b ↦ clm ((T b).blockFormInverse (Q b)) -
        clm ((T b).constrainedMinimiser (Q b)).adjoint ∘L clm (K b) ∘L
          clm ((T b).constrainedMinimiser (Q b))) a w w' -
        e.extendHom f ((T 0).constrainedMinimiser (Q 0)).adjoint ∘ₗ
          complexVertex e e (fun b ↦ clm (K b)) a w ∘ₗ
            e.extendHom e ((T 0).constrainedCovariance (Q 0)) ∘ₗ
              complexVertex e e (fun b ↦ clm (K b)) a w' ∘ₗ
                f.extendHom e ((T 0).constrainedMinimiser (Q 0)) -
        e.extendHom f ((T 0).constrainedMinimiser (Q 0)).adjoint ∘ₗ
          complexVertex e e (fun b ↦ clm (K b)) a w' ∘ₗ
            e.extendHom e ((T 0).constrainedCovariance (Q 0)) ∘ₗ
              complexVertex e e (fun b ↦ clm (K b)) a w ∘ₗ
                f.extendHom e ((T 0).constrainedMinimiser (Q 0)) := by
  ext z
  simp only [complexVertex₂_apply, complexVertex_apply,
    LinearMap.fderiv_fderiv_blockFormInverse_sub_apply hT hQ hK hu hs hsym h0,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.coe_toContinuousLinearMap, map_sub, RealForm.extendHom_comp _ e,
    smul_sub, Finset.sum_sub_distrib, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [sub_left_inj, sub_right_inj, Finset.sum_comm]
  simp only [mul_comm]

end CoreLean.WilsonLoop
