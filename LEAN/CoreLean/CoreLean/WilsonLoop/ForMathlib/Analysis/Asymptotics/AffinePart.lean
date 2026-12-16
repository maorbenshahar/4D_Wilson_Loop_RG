import Mathlib.Analysis.Calculus.ContDiff.RCLike
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.MeanValue

/-!
# The affine part of a function at `0`

A function `f : E → F` has the affine part `a₀ + a₁ x` along a filter `l` if
`f x = a₀ + a₁ x + O(‖x‖²)` along `l` (`Asymptotics.HasAffinePart`); for `l = 𝓝 0` or
`l = 𝓝[≠] 0` this is a first-order Taylor expansion at `0` with a quadratic remainder.  Along
`𝓝[≠] 0` the affine part is unique (`Asymptotics.HasAffinePart.unique`), so that "the affine part
of `f`" is well defined, and a function of class `C²` at `0` has the affine part
`f 0 + Df(0) x` (`ContDiffAt.hasAffinePart`).

This is the language of the remark after `S-lem:angular-coefficient` of the Supplement: the
polarisation `Ψ_F` is its logarithmic part plus an affine part `a₀ + a₁ ξ` plus `O(|ξ|²)`, and the
affine part vanishes.  The terms of `Ψ_F` which carry no logarithm (the integrals with one
propagator, `S-lem:infrared`, last assertion, and the constants `I(0)`) are smooth, hence have
an affine part, which the functions `O(‖x‖²)` do not change
(`Asymptotics.HasAffinePart.add_isBigO`).

## Main definitions

* `Asymptotics.HasAffinePart f a₀ a₁ l`: `f x - a₀ - a₁ x = O(‖x‖²)` along `l`.

## Main statements

* `Asymptotics.hasAffinePart_zero_zero_iff`: the affine part is `0` iff `f = O(‖x‖²)`.
* `Asymptotics.HasAffinePart.add`, `.sub`, `.const_smul`, `.map`, `.add_isBigO`: the affine parts
  are additive, homogeneous, and do not see the functions `O(‖x‖²)`.
* `Asymptotics.HasAffinePart.unique`: along `𝓝[≠] 0`, in a nontrivial space, the affine part is
  unique.
* `ContDiffAt.hasAffinePart`: a function of class `C²` at `0` has the affine part
  `f 0 + Df(0) x` along `𝓝 0`.

## Implementation notes

The affine part is taken at `0`; the filter `l` is arbitrary, the definition being meaningful for
`l ≤ 𝓝 0`.  The remainder is measured by `‖x‖²`, the order to which the source expands; the
conclusion of a vanishing affine part is then `f = O(‖x‖²)`.
-/

open Filter Set
open scoped Topology

namespace Asymptotics

section Basic

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f g : E → F} {a₀ b₀ : F} {a₁ b₁ : E →L[𝕜] F} {l l' : Filter E}

variable (f a₀ a₁ l) in
/-- **`f` has the affine part `a₀ + a₁ x` along `l`**: `f x = a₀ + a₁ x + O(‖x‖²)` along `l`, a
first-order expansion at `0` with a quadratic remainder when `l ≤ 𝓝 0` (Supplement, the remark
after `S-lem:angular-coefficient`: "the affine part `a₀ + a₁ξ` of `Ψ_F`"). -/
def HasAffinePart : Prop :=
  (fun x ↦ f x - a₀ - a₁ x) =O[l] fun x ↦ ‖x‖ ^ 2

theorem HasAffinePart.isBigO (h : HasAffinePart f a₀ a₁ l) :
    (fun x ↦ f x - a₀ - a₁ x) =O[l] fun x ↦ ‖x‖ ^ 2 :=
  h

/-- **The affine part of `f` is `0` iff `f = O(‖x‖²)`.** -/
theorem hasAffinePart_zero_zero_iff :
    HasAffinePart f 0 (0 : E →L[𝕜] F) l ↔ f =O[l] fun x ↦ ‖x‖ ^ 2 := by
  simp only [HasAffinePart, sub_zero, _root_.zero_apply]

theorem HasAffinePart.mono (h : HasAffinePart f a₀ a₁ l) (hl : l' ≤ l) :
    HasAffinePart f a₀ a₁ l' :=
  IsBigO.mono h hl

theorem HasAffinePart.congr' (h : HasAffinePart f a₀ a₁ l) (hfg : f =ᶠ[l] g) :
    HasAffinePart g a₀ a₁ l :=
  IsBigO.congr' h (hfg.mono fun x hx ↦ by simp only [hx]) EventuallyEq.rfl

/-- **A function `O(‖x‖²)` does not change the affine part.** -/
theorem HasAffinePart.add_isBigO (h : HasAffinePart f a₀ a₁ l)
    (hg : g =O[l] fun x ↦ ‖x‖ ^ 2) : HasAffinePart (fun x ↦ f x + g x) a₀ a₁ l :=
  (IsBigO.add h hg).congr_left fun x ↦ by
    dsimp only
    abel

/-- **Functions which differ by `O(‖x‖²)` have the same affine parts.** -/
theorem HasAffinePart.congr_of_isBigO (h : HasAffinePart f a₀ a₁ l)
    (hfg : (fun x ↦ g x - f x) =O[l] fun x ↦ ‖x‖ ^ 2) : HasAffinePart g a₀ a₁ l :=
  (h.add_isBigO hfg).congr' (.of_eq (funext fun x ↦ add_sub_cancel (f x) (g x)))

/-- A constant is its own affine part. -/
theorem hasAffinePart_const (c : F) : HasAffinePart (fun _ : E ↦ c) c (0 : E →L[𝕜] F) l :=
  (isBigO_zero _ _).congr_left fun x ↦ by simp

/-- A continuous linear map is its own affine part. -/
theorem _root_.ContinuousLinearMap.hasAffinePart (L : E →L[𝕜] F) : HasAffinePart L 0 L l :=
  (isBigO_zero _ _).congr_left fun x ↦ by simp

theorem HasAffinePart.add (hf : HasAffinePart f a₀ a₁ l) (hg : HasAffinePart g b₀ b₁ l) :
    HasAffinePart (fun x ↦ f x + g x) (a₀ + b₀) (a₁ + b₁) l :=
  (IsBigO.add hf hg).congr_left fun x ↦ by
    simp only [_root_.add_apply]
    abel

theorem HasAffinePart.neg (hf : HasAffinePart f a₀ a₁ l) :
    HasAffinePart (fun x ↦ -f x) (-a₀) (-a₁) l :=
  (IsBigO.neg_left hf).congr_left fun x ↦ by
    simp only [_root_.neg_apply]
    abel

theorem HasAffinePart.sub (hf : HasAffinePart f a₀ a₁ l) (hg : HasAffinePart g b₀ b₁ l) :
    HasAffinePart (fun x ↦ f x - g x) (a₀ - b₀) (a₁ - b₁) l := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem HasAffinePart.const_smul (hf : HasAffinePart f a₀ a₁ l) (c : 𝕜) :
    HasAffinePart (fun x ↦ c • f x) (c • a₀) (c • a₁) l :=
  (IsBigO.const_smul_left hf c).congr_left fun x ↦ by
    simp only [Pi.smul_apply, _root_.smul_apply, smul_sub]

/-- The affine part of `L ∘ f` is `L` of that of `f`, for a continuous linear map `L`. -/
theorem HasAffinePart.map (hf : HasAffinePart f a₀ a₁ l) (L : F →L[𝕜] G) :
    HasAffinePart (fun x ↦ L (f x)) (L a₀) (L.comp a₁) l :=
  (L.isBigO_comp _ l).trans hf |>.congr_left fun x ↦ by
    simp only [map_sub, ContinuousLinearMap.comp_apply]

/-- **The affine part along `𝓝[≠] 0` is unique** in a nontrivial space: if
`a₀ + a₁ x + O(‖x‖²) = b₀ + b₁ x + O(‖x‖²)` for `x → 0`, `x ≠ 0`, then `a₀ = b₀` (the limit at
`0`) and `a₁ = b₁` (the derivative at `0`, `Asymptotics.IsBigO.hasFDerivAt`). -/
theorem HasAffinePart.unique [Nontrivial E] (hf : HasAffinePart f a₀ a₁ (𝓝[≠] 0))
    (hg : HasAffinePart f b₀ b₁ (𝓝[≠] 0)) : a₀ = b₀ ∧ a₁ = b₁ := by
  have := Module.punctured_nhds_neBot 𝕜 E 0
  have hd : (fun x ↦ (b₀ - a₀) + (b₁ - a₁) x) =O[𝓝[≠] 0] fun x ↦ ‖x‖ ^ 2 :=
    (IsBigO.sub hf hg).congr_left fun x ↦ by
      simp only [_root_.sub_apply]
      abel
  -- the constant term: the limit at `0`
  have hlim : Tendsto (fun x ↦ (b₀ - a₀) + (b₁ - a₁) x) (𝓝[≠] 0) (𝓝 0) := by
    refine hd.trans_tendsto ?_
    have hc : Continuous fun x : E ↦ ‖x‖ ^ 2 := by fun_prop
    have h : Tendsto (fun x : E ↦ ‖x‖ ^ 2) (𝓝 0) (𝓝 0) := hc.tendsto' 0 0 (by simp)
    exact h.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun x ↦ (b₀ - a₀) + (b₁ - a₁) x) (𝓝[≠] 0) (𝓝 (b₀ - a₀)) := by
    have hc : Continuous fun x ↦ (b₀ - a₀) + (b₁ - a₁) x := by fun_prop
    exact (hc.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have h₀ : b₀ - a₀ = 0 := tendsto_nhds_unique hc hlim
  -- the linear term: the derivative at `0`, the bound holding at `0` as well
  have hL : ⇑(b₁ - a₁) =O[𝓝 0] fun x ↦ ‖x - 0‖ ^ 2 := by
    obtain ⟨C, hC⟩ := hd.bound
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_nhdsWithin_iff.1 hC] with x hx
    rcases eq_or_ne x 0 with rfl | hx₀
    · simp
    · simpa [h₀] using hx hx₀
  have h₁ := (hL.hasFDerivAt one_lt_two).unique (b₁ - a₁).hasFDerivAt
  exact ⟨(sub_eq_zero.1 h₀).symm, (sub_eq_zero.1 h₁.symm).symm⟩

end Basic

/-! ### Functions of class `C²` -/

section ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F}

/-- **A function of class `C²` at `0` has the affine part `f 0 + Df(0) x`** along `𝓝 0`: near
`0` its derivative is Lipschitz (`ContDiffAt.exists_lipschitzOnWith`), and the first-order Taylor
estimate (`Convex.norm_image_sub_sub_le_of_lipschitzOnWith`) bounds the remainder by
`K/2 ‖x‖²`. -/
theorem _root_.ContDiffAt.hasAffinePart (hf : ContDiffAt ℝ 2 f 0) :
    HasAffinePart f (f 0) (fderiv ℝ f 0) (𝓝 0) := by
  obtain ⟨K, t, ht, hK⟩ := (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem ht (hf.eventually_differentiableAt (by norm_num)))
  refine IsBigO.of_bound (K / 2) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with x hx
  have hb := Convex.norm_image_sub_sub_le_of_lipschitzOnWith (convex_ball (0 : E) r)
    (fun z hz ↦ (hrt hz).2.hasFDerivAt.hasFDerivWithinAt) (hK.mono fun z hz ↦ (hrt hz).1)
    (Metric.mem_ball_self hr) hx
  rw [sub_zero] at hb
  rw [norm_pow, norm_norm]
  exact hb

end ContDiff

end Asymptotics
