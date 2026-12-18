import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.RealDeriv
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ComplexMatrixElements
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.SymmBilinear
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.NormingFamily

/-!
# Cauchy estimates at a real point, from holomorphic extensions of the tests

Cauchy's estimate bounds the derivatives at a point of a holomorphic function by its supremum on
a disc.  This file applies it to maps of a **real** variable: a map `f : X → W` between real
normed spaces whose restrictions to the lines `t ↦ f (x + t • v)`, `‖v‖ ≤ 1`, tested by a norming
family of real linear maps `φ i : W →L[ℝ] F` into a complex normed space (`IsNormingFamily`),
extend holomorphically to the disc of radius `ρ` with the bound `M`, has
`‖Df(x)‖ ≤ M / ρ` and `‖D²f(x)‖ ≤ 4 M / ρ²`.

No complexification of `X`, of `W`, or of `f` is needed, only of the scalar (or `F`-valued)
tests: for `W` the operators `E →L[ℝ] E'` between real inner product spaces, the tests are the
matrix elements `t ↦ ⟪u, f (x + t • v) w⟫`, `‖u‖, ‖w‖ ≤ 1`, which extend holomorphically when the
kernel of the operator does.  This is the form in which the Supplement applies Cauchy's estimate
to the operators of the renormalisation group, holomorphic in the field on a ball of the supremum
norm, on the discs `τ ↦ τ B`.

## Main definitions

* `HasBoundedHolomorphicExtension f x ρ M`: `f : ℝ → F` agrees near `x` with the restriction to
  `ℝ` of a map complex differentiable on the disc `ball (x : ℂ) ρ`, of norm at most `M` there.
* `HasBoundedHolomorphicMatrixElements f x ρ M`: the matrix elements
  `t ↦ ⟪u, f (x + t • v) w⟫`, `‖v‖, ‖u‖, ‖w‖ ≤ 1`, of a family of operators between real inner
  product spaces have bounded holomorphic extensions to the disc of radius `ρ`, with the bound `M`.

## Main statements

* `HasBoundedHolomorphicExtension.norm_iteratedDeriv_le`: then `‖f^{(k)}(x)‖ ≤ k! M / ρ^k`.
* `HasBoundedHolomorphicExtension.ofReal_re`: the real part of a complex function with an
  extension has one, by the reflection `½(g(z) + conj g(conj z))`.
* `norm_iteratedFDeriv_apply_le_of_hasBoundedHolomorphicExtension`: the estimate of the diagonal
  `‖D^k f(x)(v, …, v)‖ ≤ k! M / ρ^k` from the extensions of the tests along the line of `v`.
* `norm_fderiv_le_of_hasBoundedHolomorphicExtension`: `‖Df(x)‖ ≤ M / ρ`.
* `norm_fderiv_fderiv_le_of_hasBoundedHolomorphicExtension`: `‖D²f(x)‖ ≤ 4 M / ρ²` for `f` of
  class `C²` at `x`: the diagonal estimate and the polarisation bound
  (`ContinuousLinearMap.opNorm_le_two_mul_of_isSymm`).
* `HasBoundedHolomorphicMatrixElements.norm_fderiv_le` and
  `HasBoundedHolomorphicMatrixElements.norm_fderiv_fderiv_le`: the two estimates for a family of
  operators between real inner product spaces, from the extensions of its matrix elements.
* `HasBoundedHolomorphicMatrixElements.of_re`: the matrix elements have extensions if they are,
  near `x`, the real parts of bounded holomorphic functions on the disc.
* `HasBoundedHolomorphicMatrixElements.of_re_matrix`: they have extensions if the entries of the
  operators in an orthonormal basis are, near `x`, the real parts of the entries of holomorphic
  matrices bounded on `ℓ²`.

## Implementation notes

* The estimates in a complex normed space are in `CauchyEstimates.lean`; this file reduces to the
  estimate on a ball of `ℂ` (`AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_ball`) through
  `ContDiffAt.iteratedDeriv_comp_ofReal`.  Upstream's estimates
  (`CoreLean.RetainedSmallField.cauchy_iter`, `CoreLean.AnalyticSeries.norm_fderiv_le_center`,
  `CoreLean.RetainedNearAnalytic.cauchy_coeff`) are for maps of complex normed spaces.
* The extensions are hypotheses on the tests along each line separately: their existence for the
  operators of the levels is the holomorphy of the kernels in the field.

## References

* Supplement `S-lem:top-taylor`(i), (ii), proofs: "Cauchy's estimate on the circle
  `|τ| = ρ₀ / ‖b‖` bounds the kernels of their coefficients".
-/

open Metric Filter
open scoped Topology ComplexConjugate

section Scalar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **A bounded holomorphic extension**: `f : ℝ → F` agrees near `x` with the restriction to the
real line of a map `g : ℂ → F`, complex differentiable on the disc `ball (x : ℂ) ρ` with
`‖g‖ ≤ M` there. -/
def HasBoundedHolomorphicExtension (f : ℝ → F) (x ρ M : ℝ) : Prop :=
  ∃ g : ℂ → F, DifferentiableOn ℂ g (ball (x : ℂ) ρ) ∧ (∀ z ∈ ball (x : ℂ) ρ, ‖g z‖ ≤ M) ∧
    (fun t : ℝ ↦ g t) =ᶠ[𝓝 x] f

namespace HasBoundedHolomorphicExtension

variable {f f' : ℝ → F} {x ρ ρ' M M' : ℝ}

/-- The extension on a smaller disc, with a larger bound. -/
theorem mono (h : HasBoundedHolomorphicExtension f x ρ M) (hρ : ρ' ≤ ρ) (hM : M ≤ M') :
    HasBoundedHolomorphicExtension f x ρ' M' := by
  obtain ⟨g, hg, hgM, hfg⟩ := h
  exact ⟨g, hg.mono (ball_subset_ball hρ), fun z hz ↦ (hgM z (ball_subset_ball hρ hz)).trans hM,
    hfg⟩

/-- The extension of a map which agrees with `f` near `x`. -/
theorem congr (h : HasBoundedHolomorphicExtension f x ρ M) (hf : f =ᶠ[𝓝 x] f') :
    HasBoundedHolomorphicExtension f' x ρ M := by
  obtain ⟨g, hg, hgM, hfg⟩ := h
  exact ⟨g, hg, hgM, hfg.trans hf⟩

/-- The bound of an extension on a nonempty disc is nonnegative. -/
theorem nonneg (h : HasBoundedHolomorphicExtension f x ρ M) (hρ : 0 < ρ) : 0 ≤ M := by
  obtain ⟨g, -, hgM, -⟩ := h
  exact (norm_nonneg _).trans (hgM x (mem_ball_self hρ))

/-- **The real part of an extension**: if `h : ℝ → ℂ` has a holomorphic extension `g` to the
disc of radius `ρ` about the real point `x` with the bound `M`, then so has `t ↦ Re h(t)`, the
reflection `z ↦ ½(g(z) + conj g(conj z))`, which is holomorphic on the disc, symmetric about the
real axis, bounded by `M`, and equal to `Re h(t)` at the real points near `x`. -/
theorem ofReal_re {h : ℝ → ℂ} (H : HasBoundedHolomorphicExtension h x ρ M) :
    HasBoundedHolomorphicExtension (fun t ↦ ((h t).re : ℂ)) x ρ M := by
  obtain ⟨g, hg, hgM, hfg⟩ := H
  have hc : ∀ z ∈ ball (x : ℂ) ρ, conj z ∈ ball (x : ℂ) ρ := fun z hz ↦ by
    rwa [mem_ball, ← Complex.conj_ofReal x, Complex.dist_conj_conj]
  refine ⟨fun z ↦ (2⁻¹ : ℂ) * (g z + conj (g (conj z))), fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · have h1 : DifferentiableAt ℂ g z := hg.differentiableAt (isOpen_ball.mem_nhds hz)
    have h2 := (hg.differentiableAt (isOpen_ball.mem_nhds (hc z hz))).conj_conj
    rw [Complex.conj_conj] at h2
    exact ((h1.add h2).const_mul _).differentiableWithinAt
  · calc ‖(2⁻¹ : ℂ) * (g z + conj (g (conj z)))‖
        ≤ 2⁻¹ * (‖g z‖ + ‖conj (g (conj z))‖) := by
          rw [norm_mul]
          gcongr
          · simp
          · exact norm_add_le _ _
      _ ≤ 2⁻¹ * (M + M) := by
          rw [RCLike.norm_conj]
          gcongr
          exacts [hgM z hz, hgM _ (hc z hz)]
      _ = M := by ring
  · filter_upwards [hfg] with t ht
    simp only [Complex.conj_ofReal, ht]
    rw [Complex.add_conj]
    push_cast
    ring

/-- **Cauchy's estimate at a real point**: if `f : ℝ → F` has a holomorphic extension to the disc
of radius `ρ` about `x` with the bound `M`, then `‖f^{(k)}(x)‖ ≤ k! M / ρ^k`. -/
theorem norm_iteratedDeriv_le [CompleteSpace F] (h : HasBoundedHolomorphicExtension f x ρ M)
    (hρ : 0 < ρ) (k : ℕ) : ‖iteratedDeriv k f x‖ ≤ k.factorial * M / ρ ^ k := by
  obtain ⟨g, hg, hgM, hfg⟩ := h
  have ha : AnalyticOnNhd ℂ g (ball (x : ℂ) ρ) := hg.analyticOnNhd isOpen_ball
  rw [← hfg.iteratedDeriv_eq, (ha _ (mem_ball_self hρ)).contDiffAt.iteratedDeriv_comp_ofReal,
    iteratedDeriv_eq_iteratedFDeriv]
  simpa using ha.norm_iteratedFDeriv_apply_le_of_ball hρ hgM k 1

/-- **Cauchy's estimate at a real point, order one**: `‖f'(x)‖ ≤ M / ρ`. -/
theorem norm_deriv_le [CompleteSpace F] (h : HasBoundedHolomorphicExtension f x ρ M)
    (hρ : 0 < ρ) : ‖deriv f x‖ ≤ M / ρ := by
  simpa using h.norm_iteratedDeriv_le hρ 1

end HasBoundedHolomorphicExtension

end Scalar

section Tests

variable {X W F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {ι : Type*}
  {φ : ι → W →L[ℝ] F} {f : X → W} {x : X} {ρ M : ℝ}

/-- **Cauchy's estimate on the diagonal, from the tests along a line**: let `f : X → W` be of
class `C^k` at `x`, and let `φ` be a norming family.  If each test `t ↦ φ i (f (x + t • v))`
extends holomorphically to the disc of radius `ρ` about `0` with the bound `M`, then
`‖D^k f(x)(v, …, v)‖ ≤ k! M / ρ^k`. -/
theorem norm_iteratedFDeriv_apply_le_of_hasBoundedHolomorphicExtension (hφ : IsNormingFamily φ)
    {k : ℕ} (hf : ContDiffAt ℝ k f x) (hρ : 0 < ρ) {v : X}
    (hext : ∀ i, HasBoundedHolomorphicExtension (fun t : ℝ ↦ φ i (f (x + t • v))) 0 ρ M) :
    ‖iteratedFDeriv ℝ k f x fun _ ↦ v‖ ≤ k.factorial * M / ρ ^ k := by
  refine hφ.norm_le fun i ↦ ?_
  have hline := ((φ i).contDiff.contDiffAt.comp x hf).iteratedDeriv_comp_line v le_rfl
  rw [(φ i).iteratedFDeriv_comp_left hf le_rfl] at hline
  simp only [Function.comp_def, ContinuousLinearMap.compContinuousMultilinearMap_coe] at hline
  simpa [hline] using (hext i).norm_iteratedDeriv_le hρ k

/-- **Cauchy's estimate of order one, from the tests along the lines**: for a norming family `φ`,
if the tests `t ↦ φ i (f (x + t • v))`, `‖v‖ ≤ 1`, extend holomorphically to the disc of radius
`ρ` with the bound `M`, then `‖Df(x)‖ ≤ M / ρ`.  No differentiability of `f` is assumed: the
derivative is `0` where `f` is not differentiable, and the bound `M / ρ` is then nonnegative
because the hypothesis ranges over the closed ball `‖v‖ ≤ 1`, which contains `v = 0`: the
extension of a test along the line of `0` gives `0 ≤ M`. -/
theorem norm_fderiv_le_of_hasBoundedHolomorphicExtension (hφ : IsNormingFamily φ) (hρ : 0 < ρ)
    (hext : ∀ v : X, ‖v‖ ≤ 1 → ∀ i,
      HasBoundedHolomorphicExtension (fun t : ℝ ↦ φ i (f (x + t • v))) 0 ρ M) :
    ‖fderiv ℝ f x‖ ≤ M / ρ := by
  obtain ⟨i⟩ := hφ.nonempty
  have hM : 0 ≤ M / ρ := div_nonneg ((hext 0 (by simp) i).nonneg hρ) hρ.le
  by_cases hd : DifferentiableAt ℝ f x
  swap
  · simpa [fderiv_zero_of_not_differentiableAt hd] using hM
  refine (fderiv ℝ f x).opNorm_le_of_unit_norm hM fun v hv ↦ hφ.norm_le fun i ↦ ?_
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hD : HasDerivAt (fun t : ℝ ↦ φ i (f (x + t • v))) (φ i (fderiv ℝ f x v)) 0 :=
    (φ i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp))
  rw [← hD.deriv]
  exact (hext v hv.le i).norm_deriv_le hρ

/-- **Cauchy's estimate of order two, from the tests along the lines**: for `f` of class `C²` at
`x` and a norming family `φ`, if the tests `t ↦ φ i (f (x + t • v))`, `‖v‖ ≤ 1`, extend
holomorphically to the disc of radius `ρ` with the bound `M`, then `‖D²f(x)‖ ≤ 4 M / ρ²`.  The
diagonal is at most `2 M / ρ²` (`norm_iteratedFDeriv_apply_le_of_hasBoundedHolomorphicExtension`),
and the symmetric map `D²f(x)` at most twice its diagonal
(`ContinuousLinearMap.opNorm_le_two_mul_of_isSymm`). -/
theorem norm_fderiv_fderiv_le_of_hasBoundedHolomorphicExtension (hφ : IsNormingFamily φ)
    (hf : ContDiffAt ℝ 2 f x) (hρ : 0 < ρ)
    (hext : ∀ v : X, ‖v‖ ≤ 1 → ∀ i,
      HasBoundedHolomorphicExtension (fun t : ℝ ↦ φ i (f (x + t • v))) 0 ρ M) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 4 * M / ρ ^ 2 := by
  have h := ContinuousLinearMap.opNorm_le_two_mul_of_isSymm (hf.isSymmSndFDerivAt (by simp))
    (C := 2 * M / ρ ^ 2) fun v hv ↦ by
      simpa [iteratedFDeriv_two_apply] using
        norm_iteratedFDeriv_apply_le_of_hasBoundedHolomorphicExtension hφ hf hρ (hext v hv)
  exact h.trans_eq (by ring)

end Tests

section InnerProduct

variable {X E E' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  {f g : X → E →L[ℝ] E'} {x : X} {ρ ρ' M M' : ℝ}

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-- The matrix elements `T ↦ ⟪u, T w⟫`, `‖u‖, ‖w‖ ≤ 1`, as complex numbers, norm the operators
between real inner product spaces. -/
private theorem isNormingFamily_matrixElement :
    IsNormingFamily fun p : closedBall (0 : E') 1 × closedBall (0 : E) 1 ↦
      Complex.ofRealCLM.comp ((innerSL ℝ (p.1 : E')).comp
        (ContinuousLinearMap.apply ℝ E' (p.2 : E))) :=
  (isNormingFamily_inner_apply ℝ E E').comp_left _ fun y ↦ by simp

/-- **Bounded holomorphic extensions of the matrix elements** of a family of operators
`f : X → (E →L[ℝ] E')` between real inner product spaces at `x`: along every line
`t ↦ x + t • v`, `‖v‖ ≤ 1`, every matrix element `t ↦ ⟪u, f (x + t • v) w⟫`, `‖u‖, ‖w‖ ≤ 1`,
extends holomorphically to the disc of radius `ρ` about `0` with the bound `M`
(`HasBoundedHolomorphicExtension`).  The radius and the bound do not depend on the line nor on
the matrix element.  This is the hypothesis of Cauchy's estimates for the family
(`HasBoundedHolomorphicMatrixElements.norm_fderiv_le`,
`HasBoundedHolomorphicMatrixElements.norm_fderiv_fderiv_le`). -/
def HasBoundedHolomorphicMatrixElements (f : X → E →L[ℝ] E') (x : X) (ρ M : ℝ) : Prop :=
  ∀ v : X, ‖v‖ ≤ 1 → ∀ u : E', ‖u‖ ≤ 1 → ∀ w : E, ‖w‖ ≤ 1 →
    HasBoundedHolomorphicExtension (fun t : ℝ ↦ (⟪u, f (x + t • v) w⟫_ℝ : ℂ)) 0 ρ M

namespace HasBoundedHolomorphicMatrixElements

/-- The extensions on a smaller disc, with a larger bound. -/
theorem mono (h : HasBoundedHolomorphicMatrixElements f x ρ M) (hρ : ρ' ≤ ρ) (hM : M ≤ M') :
    HasBoundedHolomorphicMatrixElements f x ρ' M' :=
  fun v hv u hu w hw ↦ (h v hv u hu w hw).mono hρ hM

/-- The bound of the extensions on a nonempty disc is nonnegative. -/
theorem nonneg (h : HasBoundedHolomorphicMatrixElements f x ρ M) (hρ : 0 < ρ) : 0 ≤ M :=
  (h 0 (by simp) 0 (by simp) 0 (by simp)).nonneg hρ

/-- The extensions of a family which agrees with `f` near `x`. -/
theorem congr (h : HasBoundedHolomorphicMatrixElements f x ρ M) (hfg : f =ᶠ[𝓝 x] g) :
    HasBoundedHolomorphicMatrixElements g x ρ M := by
  refine fun v hv u hu w hw ↦ (h v hv u hu w hw).congr ?_
  have hl : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp))
  filter_upwards [hl.eventually hfg] with t ht
  rw [ht]

/-- **Matrix elements which are real parts of bounded holomorphic functions**: if along every
line `t ↦ x + t • v`, `‖v‖ ≤ 1`, there is a function `β z u w`, holomorphic in `z` on the disc of
radius `ρ` about `0` and of modulus at most `M` there for `‖u‖, ‖w‖ ≤ 1`, whose real part at the
real points `t` near `0` is the matrix element `⟪u, f (x + t • v) w⟫`, then the matrix elements of
`f` have bounded holomorphic extensions (`HasBoundedHolomorphicExtension.ofReal_re`).  This is the
form in which the extensions arise from the kernels of operators of complex fields: the matrix
elements are the real parts of complex bilinear forms, which need not be real on the real line. -/
theorem of_re (h : ∀ v : X, ‖v‖ ≤ 1 → ∃ β : ℂ → E' → E → ℂ,
      (∀ u w, DifferentiableOn ℂ (fun z ↦ β z u w) (ball 0 ρ)) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, ∀ u : E', ‖u‖ ≤ 1 → ∀ w : E, ‖w‖ ≤ 1 → ‖β z u w‖ ≤ M) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ u w, (β t u w).re = ⟪u, f (x + t • v) w⟫_ℝ) :
    HasBoundedHolomorphicMatrixElements f x ρ M := by
  intro v hv u hu w hw
  obtain ⟨β, hd, hb, hre⟩ := h v hv
  have H : HasBoundedHolomorphicExtension (fun t : ℝ ↦ β t u w) 0 ρ M := by
    refine ⟨fun z ↦ β z u w, ?_, fun z hz ↦ hb z ?_ u hu w hw, EventuallyEq.rfl⟩
    · simpa using hd u w
    · simpa using hz
  refine H.ofReal_re.congr ?_
  filter_upwards [hre] with t ht
  rw [ht u w]

/-- **Matrix elements which are real parts of the entries of bounded holomorphic matrices**: let
`b` be an orthonormal basis of `E`.  If along every line `t ↦ x + t • v`, `‖v‖ ≤ 1`, there is a
family `A(z)` of complex matrices, analytic in its entries and of `ℓ²` operator norm at most `M` on
the disc of radius `ρ` about `0`, whose entries at the real points `t` near `0` have the real parts
`Re A(t)_{ij} = ⟪b_i, f (x + t • v) b_j⟫`, then the matrix elements of `f` have bounded
holomorphic extensions: the bilinear forms `x_u ⬝ᵥ A(z) x_w` in the coordinates of `b`
(`OrthonormalBasis.re_ofReal_repr_dotProduct_mulVec`,
`OrthonormalBasis.norm_ofReal_repr_dotProduct_mulVec_le`, `of_re`). -/
theorem of_re_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    {f : X → E →L[ℝ] E}
    (h : ∀ v : X, ‖v‖ ≤ 1 → ∃ A : ℂ → Matrix ι ι ℂ,
      (∀ z ∈ ball (0 : ℂ) ρ, ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) z) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, ‖A z‖ ≤ M) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, (A t i j).re = ⟪b i, f (x + t • v) (b j)⟫_ℝ) :
    HasBoundedHolomorphicMatrixElements f x ρ M := by
  refine of_re fun v hv ↦ ?_
  obtain ⟨A, hA, hAM, hre⟩ := h v hv
  refine ⟨fun z u w ↦ (fun i ↦ (b.repr u i : ℂ)) ⬝ᵥ (A z *ᵥ fun j ↦ (b.repr w j : ℂ)),
    fun u w z hz ↦
      (Matrix.analyticAt_dotProduct_mulVec (hA z hz) _ _).differentiableAt.differentiableWithinAt,
    fun z hz u hu w hw ↦ ?_, ?_⟩
  · refine (b.norm_ofReal_repr_dotProduct_mulVec_le _ u w).trans ?_
    calc ‖A z‖ * ‖u‖ * ‖w‖ ≤ ‖A z‖ * 1 * 1 := by gcongr
      _ ≤ M := by simpa using hAM z hz
  · filter_upwards [hre] with t ht u w
    exact b.re_ofReal_repr_dotProduct_mulVec (K := (f (x + t • v) : E →ₗ[ℝ] E)) ht u w

/-- **Cauchy's estimate of order one for a family of operators**: if the matrix elements of
`f : X → (E →L[ℝ] E')` along the lines through `x` extend holomorphically to the disc of radius
`ρ` with the bound `M`, then `‖Df(x)‖ ≤ M / ρ`. -/
theorem norm_fderiv_le (h : HasBoundedHolomorphicMatrixElements f x ρ M) (hρ : 0 < ρ) :
    ‖fderiv ℝ f x‖ ≤ M / ρ :=
  norm_fderiv_le_of_hasBoundedHolomorphicExtension isNormingFamily_matrixElement hρ
    fun v hv p ↦ by
      simpa using h v hv p.1 (mem_closedBall_zero_iff.1 p.1.2) p.2
        (mem_closedBall_zero_iff.1 p.2.2)

/-- **Cauchy's estimate of order two for a family of operators**: if `f : X → (E →L[ℝ] E')` is of
class `C²` at `x` and its matrix elements along the lines through `x` extend holomorphically to
the disc of radius `ρ` with the bound `M`, then `‖D²f(x)‖ ≤ 4 M / ρ²`. -/
theorem norm_fderiv_fderiv_le (h : HasBoundedHolomorphicMatrixElements f x ρ M)
    (hf : ContDiffAt ℝ 2 f x) (hρ : 0 < ρ) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 4 * M / ρ ^ 2 :=
  norm_fderiv_fderiv_le_of_hasBoundedHolomorphicExtension isNormingFamily_matrixElement hf hρ
    fun v hv p ↦ by
      simpa using h v hv p.1 (mem_closedBall_zero_iff.1 p.1.2) p.2
        (mem_closedBall_zero_iff.1 p.2.2)

end HasBoundedHolomorphicMatrixElements

end InnerProduct
