module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Derivatives of functions with values in a closed submodule

If a function `f` takes its values in a closed submodule `K` along the line `x + ℝu`, its derivative
at `x` in the direction `u` lies in `K`: it is the limit of the slopes `t⁻¹ (f(x + tu) - f x)`,
which lie in `K` (`fderiv_apply_mem_of_forall_add_smul_mem`).  If `f` takes its values in `K` on
the plane `x + ℝu + ℝv`, its second derivative at `x` in the directions `u`, `v` lies in `K`
(`fderiv_fderiv_apply_mem_of_forall_add_smul_add_smul_mem`).  No differentiability is assumed:
where `f` is not differentiable, `fderiv` is `0`, which lies in `K`.

The typical application is to an identity `Λ (f y) = 0` on a subspace of the variable, for a
linear map `Λ` on a finite-dimensional space, whose kernel is closed: the derivatives of `f` along
the subspace lie in the kernel of `Λ`.

## Main statements

* `fderiv_apply_mem_of_forall_add_smul_mem`: `Df(x)[u] ∈ K` if `f(x + tu) ∈ K` for all `t`.
* `fderiv_fderiv_apply_mem_of_forall_add_smul_add_smul_mem`: `D²f(x)[u, v] ∈ K` if
  `f(x + tu + sv) ∈ K` for all `t`, `s`.
* `ContinuousLinearMap.comp_fderiv_eq_zero`,
  `ContinuousLinearMap.map_fderiv_fderiv_apply_eq_zero`: if `T ∘ f` vanishes near `x`, for a
  continuous linear map `T`, then so do `T ∘ Df(x)` and `T (D²f(x)[u, v])`.
-/

@[expose] public section

open Filter
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {K : Submodule 𝕜 F} {f : E → F} {x u v : E}

/-- **The derivative of a function with values in a closed submodule along a line lies in it**: if
`f(x + tu) ∈ K` for all `t`, then `Df(x)[u] ∈ K`, the limit of the slopes
`t⁻¹ (f(x + tu) - f x) ∈ K`. -/
theorem fderiv_apply_mem_of_forall_add_smul_mem (hK : IsClosed (K : Set F))
    (hf : ∀ t : 𝕜, f (x + t • u) ∈ K) : fderiv 𝕜 f x u ∈ K := by
  by_cases hd : DifferentiableAt 𝕜 f x
  · have hline : HasDerivAt (fun t : 𝕜 ↦ f (x + t • u)) (fderiv 𝕜 f x u) 0 := by
      have hl : HasDerivAt (fun t : 𝕜 ↦ x + t • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const u).const_add x
      have hd' : HasFDerivAt f (fderiv 𝕜 f x) (x + (0 : 𝕜) • u) := by
        simpa using hd.hasFDerivAt
      exact hd'.comp_hasDerivAt (0 : 𝕜) hl
    refine hK.mem_of_tendsto hline.tendsto_slope_zero (Eventually.of_forall fun t ↦ ?_)
    simpa using K.smul_mem t⁻¹ (K.sub_mem (hf t) (by simpa using hf 0))
  · rw [fderiv_zero_of_not_differentiableAt hd]
    exact K.zero_mem

/-- **The second derivative of a function with values in a closed submodule on a plane lies in
it**: if `f(x + tu + sv) ∈ K` for all `t`, `s`, then `D²f(x)[u, v] ∈ K`.  The derivatives
`Df(x + tu)[v]` lie in `K` (`fderiv_apply_mem_of_forall_add_smul_mem`), hence so does the
derivative of `y ↦ Df(y)[v]` at `x` in the direction `u`, which is `D²f(x)[u, v]` where `Df` is
differentiable at `x`. -/
theorem fderiv_fderiv_apply_mem_of_forall_add_smul_add_smul_mem (hK : IsClosed (K : Set F))
    (hf : ∀ t s : 𝕜, f (x + t • u + s • v) ∈ K) : fderiv 𝕜 (fderiv 𝕜 f) x u v ∈ K := by
  by_cases hd : DifferentiableAt 𝕜 (fderiv 𝕜 f) x
  · have hv (t : 𝕜) : fderiv 𝕜 f (x + t • u) v ∈ K :=
      fderiv_apply_mem_of_forall_add_smul_mem hK fun s ↦ hf t s
    have h := fderiv_apply_mem_of_forall_add_smul_mem (f := fun y ↦ fderiv 𝕜 f y v) hK hv
    rwa [fderiv_clm_apply hd (differentiableAt_const v), fderiv_const_apply,
      ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at h
  · rw [fderiv_zero_of_not_differentiableAt hd]
    exact K.zero_mem

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The derivative of a function which a continuous linear map kills near `x` is killed by it**:
if `T (f y) = 0` for `y` near `x`, then `T ∘ Df(x) = 0`.  No differentiability is assumed: where
`f` is not differentiable, `fderiv` is `0`. -/
theorem ContinuousLinearMap.comp_fderiv_eq_zero (T : F →L[𝕜] G) (h : ∀ᶠ y in 𝓝 x, T (f y) = 0) :
    T ∘L fderiv 𝕜 f x = 0 := by
  by_cases hd : DifferentiableAt 𝕜 f x
  · rw [← (T.hasFDerivAt.comp x hd.hasFDerivAt).fderiv,
      (show (T ∘ f) =ᶠ[𝓝 x] fun _ ↦ (0 : G) from h).fderiv_eq, fderiv_const_apply]
  · rw [fderiv_zero_of_not_differentiableAt hd, ContinuousLinearMap.comp_zero]

/-- **The second derivative of a function which a continuous linear map kills near `x` is killed by
it**: if `T (f y) = 0` for `y` near `x`, then `T (D²f(x)[u, v]) = 0`.  The derivatives `Df(y)` near
`x` are killed by `T` (`ContinuousLinearMap.comp_fderiv_eq_zero`), so `D(Df)(x)` is killed by
composition with `T`. -/
theorem ContinuousLinearMap.map_fderiv_fderiv_apply_eq_zero (T : F →L[𝕜] G)
    (h : ∀ᶠ y in 𝓝 x, T (f y) = 0) (u v : E) : T (fderiv 𝕜 (fderiv 𝕜 f) x u v) = 0 := by
  have h' : ∀ᶠ y in 𝓝 x, ContinuousLinearMap.compL 𝕜 E F G T (fderiv 𝕜 f y) = 0 :=
    h.eventually_nhds.mono fun y hy ↦ T.comp_fderiv_eq_zero hy
  simpa using congr($((ContinuousLinearMap.compL 𝕜 E F G T).comp_fderiv_eq_zero h') u v)
