module

public import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Algebra.Star.Module
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealForm

/-!
# The two constants lemma at real points

A holomorphic function which is bounded by `M` on a polydisc and by `m` at the real points of a
smaller polydisc is bounded by `m ^ θ * M ^ (1 - θ)` on a still smaller polydisc, with a universal
exponent `θ ∈ (0, 1)`.

## Main definitions

* `Complex.twoConstantsExponent`: the exponent `θ_c = 1 - (2 / 3) arsinh 1 ≈ 0.412`.

## Main statements

* `Complex.norm_le_rpow_mul_rpow_of_disc`: the case of one variable, for `φ` holomorphic on the
  disc of radius `3`, bounded by `m` on `[-1, 1]`, evaluated at `i`.
* `Submodule.norm_le_rpow_mul_rpow_of_seminorm`: the points `x + i y` with `x`, `y` in a real
  subspace, for the product of the balls of a family of complex seminorms.
* `Complex.norm_le_rpow_mul_rpow_of_line`: the reduction to the disc along `t ↦ x + t y`.
* `Complex.norm_le_rpow_mul_rpow_of_seminorm_star`: every point of the smaller product of balls, for
  seminorms invariant under the conjugation `star` of a complex star module.
* `Complex.norm_le_rpow_mul_rpow_of_ball`, `Complex.norm_le_rpow_mul_rpow_of_pi_ball`,
  `Complex.norm_le_rpow_mul_rpow_of_polydisc`, `RealForm.norm_le_rpow_mul_rpow_of_seminorm`:
  a ball of a conjugation invariant norm, a product of such balls, the polydisc of `ℂ^D`, and a
  real form.

## Implementation notes

The source bounds the harmonic measure of the segment `[-1, 1]` in the disc of radius `3`. We use
Hadamard's three lines theorem instead (`Complex.HadamardThreeLines`): `z ↦ φ (cosh z)` is bounded
on the strip `0 ≤ re z ≤ 3 / 2`, since `‖cosh z‖ ≤ cosh (3 / 2) < 3` there; on `re z = 0` it takes
the values of `φ` on `[-1, 1]`, and `cosh (arsinh 1 + i π / 2) = i`. For a point `x + i y` the map
`t ↦ f (x + t y)` reduces the general statements to the disc.

`Submodule.norm_le_of_real_slice` (Core, `lem:holomorphic-estimates`(v)) is a companion estimate
with the exponent `1 / 4`, proved by interpolation on a square, for bounds on the components of the
points.

The results of one variable would go next to the three lines theorem in
`Mathlib/Analysis/Complex/Hadamard.lean`; `Seminorm.map_realPart_le` and
`Seminorm.map_imaginaryPart_le` next to `realPart.norm_le` in `Mathlib/Analysis/Complex/Basic.lean`.

## References

* Supplement, `lem:two-constants-real`.
-/

public section

open Complex Metric Set

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace Complex

/-- **The exponent of the two constants lemma** (Supplement, `lem:two-constants-real`):
`θ_c = 1 - (2 / 3) arsinh 1 ≈ 0.412`. -/
noncomputable def twoConstantsExponent : ℝ :=
  1 - 2 / 3 * Real.arsinh 1

/-- `1 - θ_c = (2 / 3) arsinh 1`, the position of `arsinh 1 + i π / 2` in the strip
`0 ≤ re z ≤ 3 / 2`. -/
theorem one_sub_twoConstantsExponent : 1 - twoConstantsExponent = 2 / 3 * Real.arsinh 1 := by
  rw [twoConstantsExponent]; ring

private theorem arsinh_one_lt_three_halves : Real.arsinh 1 < 3 / 2 := by
  rw [← Real.arsinh_sinh (3 / 2), Real.arsinh_lt_arsinh]
  linarith [Real.self_lt_sinh_iff.mpr (by norm_num : (0 : ℝ) < 3 / 2)]

/-- `θ_c > 0`, since `arsinh 1 < 3 / 2`. -/
theorem twoConstantsExponent_pos : 0 < twoConstantsExponent := by
  rw [twoConstantsExponent]; linarith [arsinh_one_lt_three_halves]

/-- `θ_c < 1`, since `arsinh 1 > 0`. -/
theorem twoConstantsExponent_lt_one : twoConstantsExponent < 1 := by
  rw [twoConstantsExponent]; linarith [Real.arsinh_pos_iff.mpr one_pos]

/-- The modulus of `cosh z` is at most `cosh (re z)`. -/
theorem norm_cosh_le_cosh_re (z : ℂ) : ‖cosh z‖ ≤ Real.cosh z.re := by
  have h : ‖2 * cosh z‖ ≤ 2 * Real.cosh z.re := by
    rw [two_cosh, Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_exp, norm_exp, neg_re]
  rw [norm_mul, Complex.norm_two] at h
  linarith

private theorem cosh_three_halves_lt_three : Real.cosh (3 / 2) < 3 := by
  have h5 : Real.exp (3 / 2) < 5 := by
    have h3 : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have he : Real.exp 1 ^ 3 < 25 := calc
      _ < (2.7182818286 : ℝ) ^ 3 := by gcongr; exact Real.exp_one_lt_d9
      _ < 25 := by norm_num
    nlinarith [Real.exp_pos (3 / 2)]
  have h1 : Real.exp (-(3 / 2)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [Real.cosh_eq]
  linarith

/-- `cosh (arsinh 1 + i π / 2) = i`. -/
theorem cosh_arsinh_one_add_pi_div_two_mul_I : cosh (Real.arsinh 1 + Real.pi / 2 * I) = I := by
  rw [cosh_add, cosh_mul_I, sinh_mul_I, cos_pi_div_two, sin_pi_div_two, ← ofReal_sinh,
    Real.sinh_arsinh]
  simp

open HadamardThreeLines in
/-- **The two constants lemma in one variable** (Supplement, `lem:two-constants-real`, the case
of one variable). Let `φ` be holomorphic on the disc of radius `3`, bounded by `M` there and by
`m` on the real segment `[-1, 1]`. Then `‖φ i‖ ≤ m ^ θ_c * M ^ (1 - θ_c)`. The values may lie in
any complex normed space; `m ≤ M` is not assumed. -/
theorem norm_le_rpow_mul_rpow_of_disc {φ : ℂ → F} {m M : ℝ}
    (hφ : DifferentiableOn ℂ φ (ball 0 3)) (hM : ∀ t ∈ ball (0 : ℂ) 3, ‖φ t‖ ≤ M)
    (hm : ∀ t : ℝ, |t| ≤ 1 → ‖φ t‖ ≤ m) :
    ‖φ I‖ ≤ m ^ twoConstantsExponent * M ^ (1 - twoConstantsExponent) := by
  have hcosh : MapsTo cosh (verticalClosedStrip 0 (3 / 2)) (ball 0 3) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    refine (norm_cosh_le_cosh_re z).trans_lt (lt_of_le_of_lt ?_ cosh_three_halves_lt_three)
    rw [Real.cosh_le_cosh, abs_of_nonneg hz.1, abs_of_pos (by norm_num)]
    exact hz.2
  have hd : DifferentiableOn ℂ (φ ∘ cosh) (verticalClosedStrip 0 (3 / 2)) :=
    hφ.comp differentiable_cosh.differentiableOn hcosh
  have hre : (Real.arsinh 1 + Real.pi / 2 * I).re = Real.arsinh 1 := by simp
  have key := norm_le_interp_of_mem_verticalClosedStrip' (f := φ ∘ cosh)
    (z := Real.arsinh 1 + Real.pi / 2 * I) (a := m) (b := M) (l := 0) (u := 3 / 2)
    (by norm_num) ?_ (hd.mono <| closure_minimal (preimage_mono Ioo_subset_Icc_self)
      (isClosed_Icc.preimage continuous_re)).diffContOnCl
    ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hM _ (hcosh hz)⟩ ?_
    (fun z hz ↦ hM _ (hcosh ⟨by rw [hz]; norm_num, by rw [hz]⟩))
  · have e : Real.arsinh 1 / (3 / 2) = 1 - twoConstantsExponent := by
      rw [one_sub_twoConstantsExponent]; ring
    rwa [Function.comp_apply, cosh_arsinh_one_add_pi_div_two_mul_I, hre, sub_zero, sub_zero, e,
      sub_sub_cancel] at key
  · rw [verticalClosedStrip, mem_preimage, hre]
    exact ⟨Real.arsinh_nonneg_iff.mpr zero_le_one, arsinh_one_lt_three_halves.le⟩
  · intro z hz
    have hz : z = (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [show z.re = 0 from hz]
    rw [Function.comp_apply, hz, cosh_mul_I, ← ofReal_cos]
    exact hm _ (Real.abs_cos_le_one _)

/-- **The two constants lemma on a complex line** (Supplement, `lem:two-constants-real`, the step
of the proof which restricts to `t ↦ x + t y`). If `f` is holomorphic and bounded by `M` on a set
containing the points `x + t y` with `|t| < 3`, and bounded by `m` at the points `x + t y` with
real `t ∈ [-1, 1]`, then `‖f (x + i y)‖ ≤ m ^ θ_c * M ^ (1 - θ_c)`. -/
theorem norm_le_rpow_mul_rpow_of_line {f : X → F} {U : Set X} {m M : ℝ} {x y : X}
    (hf : DifferentiableOn ℂ f U) (hM : ∀ z ∈ U, ‖f z‖ ≤ M)
    (hU : ∀ t ∈ ball (0 : ℂ) 3, x + t • y ∈ U) (hm : ∀ t : ℝ, |t| ≤ 1 → ‖f (x + (t : ℂ) • y)‖ ≤ m) :
    ‖f (x + I • y)‖ ≤ m ^ twoConstantsExponent * M ^ (1 - twoConstantsExponent) :=
  norm_le_rpow_mul_rpow_of_disc (φ := fun t : ℂ ↦ f (x + t • y)) (hf.comp (by fun_prop) hU)
    (fun t ht ↦ hM _ (hU t ht)) hm

end Complex

/-- **The two constants lemma for a real subspace** (Supplement, `lem:two-constants-real`). Let
`p i` be complex seminorms and `r i > 0`. Let `f` be holomorphic and bounded by `M` on the product
of the balls `p i z < 2 r i`, and bounded by `m` at the points `u` of the real subspace `V` with
`p i u ≤ r i`. Then `‖f (x + i y)‖ ≤ m ^ θ_c * M ^ (1 - θ_c)` for `x, y ∈ V` with
`p i x, p i y ≤ r i / 2`. The family of seminorms may be infinite and `V` need not span. -/
theorem Submodule.norm_le_rpow_mul_rpow_of_seminorm (V : Submodule ℝ X) {ι : Type*}
    (p : ι → Seminorm ℂ X) {r : ι → ℝ} (hr : ∀ i, 0 < r i) {f : X → F} {m M : ℝ}
    (hf : DifferentiableOn ℂ f {z | ∀ i, p i z < 2 * r i})
    (hM : ∀ z, (∀ i, p i z < 2 * r i) → ‖f z‖ ≤ M)
    (hm : ∀ u ∈ V, (∀ i, p i u ≤ r i) → ‖f u‖ ≤ m)
    {x y : X} (hx : x ∈ V) (hy : y ∈ V) (hxr : ∀ i, p i x ≤ r i / 2) (hyr : ∀ i, p i y ≤ r i / 2) :
    ‖f (x + I • y)‖ ≤ m ^ twoConstantsExponent * M ^ (1 - twoConstantsExponent) := by
  have hp (i : ι) (t : ℂ) : p i (x + t • y) ≤ r i / 2 + ‖t‖ * (r i / 2) := by
    refine (map_add_le_add _ _ _).trans ?_
    rw [map_smul_eq_mul]
    gcongr
    exacts [hxr i, hyr i]
  refine norm_le_rpow_mul_rpow_of_line hf hM (fun t ht i ↦ (hp i t).trans_lt ?_) fun t ht ↦ ?_
  · have := mem_ball_zero_iff.mp ht
    nlinarith [hr i]
  · refine hm _ ?_ fun i ↦ (hp i t).trans ?_
    · rw [Complex.coe_smul]
      exact V.add_mem hx (V.smul_mem t hy)
    · rw [norm_real, Real.norm_eq_abs]
      nlinarith [hr i, abs_nonneg t]

/-- **The two constants lemma for a real form** (Supplement, `lem:two-constants-real`): the
points `x + i y` with `x, y` in a real form `E` of `X`. See
`Submodule.norm_le_rpow_mul_rpow_of_seminorm`; for a polydisc in the coordinates of a real form,
take for `p i` the moduli of the complex coordinates. -/
theorem RealForm.norm_le_rpow_mul_rpow_of_seminorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : RealForm E X) {ι : Type*} (p : ι → Seminorm ℂ X) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {f : X → F} {m M : ℝ} (hf : DifferentiableOn ℂ f {z | ∀ i, p i z < 2 * r i})
    (hM : ∀ z, (∀ i, p i z < 2 * r i) → ‖f z‖ ≤ M)
    (hm : ∀ u : E, (∀ i, p i (e.incl u) ≤ r i) → ‖f (e.incl u)‖ ≤ m)
    {x y : E} (hxr : ∀ i, p i (e.incl x) ≤ r i / 2) (hyr : ∀ i, p i (e.incl y) ≤ r i / 2) :
    ‖f (e.incl x + I • e.incl y)‖ ≤ m ^ twoConstantsExponent * M ^ (1 - twoConstantsExponent) := by
  refine (LinearMap.range e.incl).norm_le_rpow_mul_rpow_of_seminorm p hr hf hM ?_ ⟨x, rfl⟩
    ⟨y, rfl⟩ hxr hyr
  rintro _ ⟨u, rfl⟩
  exact hm u

section Star

variable [StarAddMonoid X] [StarModule ℂ X]

/-- A seminorm which does not increase under `star` does not increase under the real part. -/
theorem Seminorm.map_realPart_le (p : Seminorm ℂ X) (hp : ∀ z, p (star z) ≤ p z) (z : X) :
    p (realPart z : X) ≤ p z := by
  calc p (realPart z : X) = ‖((2⁻¹ : ℝ) : ℂ)‖ * p (z + star z) := by
        rw [realPart_apply_coe, ← Complex.coe_smul, map_smul_eq_mul]
    _ ≤ 2⁻¹ * (p z + p z) := by
        rw [norm_real, Real.norm_of_nonneg (by norm_num)]
        gcongr
        exact (map_add_le_add _ _ _).trans (add_le_add le_rfl (hp z))
    _ = p z := by ring

/-- A seminorm which does not increase under `star` does not increase under the imaginary
part. -/
theorem Seminorm.map_imaginaryPart_le (p : Seminorm ℂ X) (hp : ∀ z, p (star z) ≤ p z) (z : X) :
    p (imaginaryPart z : X) ≤ p z := by
  calc p (imaginaryPart z : X) = p (realPart (I • z) : X) := by
        rw [realPart_I_smul, NegMemClass.coe_neg, map_neg_eq_map]
    _ ≤ p (I • z) := p.map_realPart_le hp _
    _ = p z := by rw [map_smul_eq_mul, norm_I, one_mul]

end Star

namespace Complex

section Star

variable [StarAddMonoid X] [StarModule ℂ X]

/-- **The two constants lemma for conjugation invariant seminorms** (Supplement,
`lem:two-constants-real`). Let `p i` be complex seminorms which `star` does not increase and
`r i > 0`. Let `f` be holomorphic and bounded by `M` on the product of the balls `p i z < 2 r i`,
and bounded by `m` at the self-adjoint `u` with `p i u ≤ r i`. Then
`‖f z‖ ≤ m ^ θ_c * M ^ (1 - θ_c)` where `p i z ≤ r i / 2`. -/
theorem norm_le_rpow_mul_rpow_of_seminorm_star {ι : Type*} (p : ι → Seminorm ℂ X)
    (hp : ∀ i z, p i (star z) ≤ p i z) {r : ι → ℝ} (hr : ∀ i, 0 < r i) {f : X → F} {m M : ℝ}
    (hf : DifferentiableOn ℂ f {z | ∀ i, p i z < 2 * r i})
    (hM : ∀ z, (∀ i, p i z < 2 * r i) → ‖f z‖ ≤ M)
    (hm : ∀ u, IsSelfAdjoint u → (∀ i, p i u ≤ r i) → ‖f u‖ ≤ m)
    {z : X} (hz : ∀ i, p i z ≤ r i / 2) :
    ‖f z‖ ≤ m ^ twoConstantsExponent * M ^ (1 - twoConstantsExponent) := by
  rw [← realPart_add_I_smul_imaginaryPart z]
  exact (selfAdjoint.submodule ℝ X).norm_le_rpow_mul_rpow_of_seminorm p hr hf hM
    (fun u hu ↦ hm u hu) (realPart z).2 (imaginaryPart z).2
    (fun i ↦ ((p i).map_realPart_le (hp i) z).trans (hz i))
    (fun i ↦ ((p i).map_imaginaryPart_le (hp i) z).trans (hz i))

/-- **The two constants lemma on a ball** (Supplement, `lem:two-constants-real`, a ball of a norm
invariant under the conjugation of a real form). Let `f` be holomorphic and bounded by `M` on the
ball of radius `2 r`, and bounded by `m` at the self-adjoint points of the closed ball of radius
`r`. Then `‖f z‖ ≤ m ^ θ_c * M ^ (1 - θ_c)` on the closed ball of radius `r / 2`. -/
theorem norm_le_rpow_mul_rpow_of_ball [NormedStarGroup X] {r : ℝ} (hr : 0 < r) {f : X → F}
    {m M : ℝ} (hf : DifferentiableOn ℂ f (ball 0 (2 * r)))
    (hM : ∀ z ∈ ball (0 : X) (2 * r), ‖f z‖ ≤ M)
    (hm : ∀ u, IsSelfAdjoint u → u ∈ closedBall (0 : X) r → ‖f u‖ ≤ m)
    {z : X} (hz : z ∈ closedBall (0 : X) (r / 2)) :
    ‖f z‖ ≤ m ^ twoConstantsExponent * M ^ (1 - twoConstantsExponent) := by
  have hU : {z : X | ∀ _ : Unit, normSeminorm ℂ X z < 2 * r} = ball 0 (2 * r) := by
    ext; simp
  refine norm_le_rpow_mul_rpow_of_seminorm_star (fun _ : Unit ↦ normSeminorm ℂ X)
    (fun _ z ↦ (norm_star z).le) (fun _ ↦ hr) (hU ▸ hf) (fun z hz ↦ hM z ?_)
    (fun u hu hur ↦ hm u hu ?_) fun _ ↦ ?_
  · simpa using hz ()
  · simpa using hur ()
  · simpa using hz

end Star

/-- **The two constants lemma on a product of balls** (Supplement, `lem:two-constants-real`, a
product of balls of the radii `2 r i` of norms invariant under the conjugations of real forms).
Let `f` be holomorphic and bounded by `M` on the product of the balls of the radii `2 r i`, and
bounded by `m` at the self-adjoint points of the product of the closed balls of the radii `r i`.
Then `‖f z‖ ≤ m ^ θ_c * M ^ (1 - θ_c)` on the product of the closed balls of the radii `r i / 2`.
The factors need not be finite dimensional. -/
theorem norm_le_rpow_mul_rpow_of_pi_ball {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, StarAddMonoid (X i)]
    [∀ i, StarModule ℂ (X i)] [∀ i, NormedStarGroup (X i)] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {f : (∀ i, X i) → F} {m M : ℝ} (hf : DifferentiableOn ℂ f (univ.pi fun i ↦ ball 0 (2 * r i)))
    (hM : ∀ z ∈ univ.pi fun i ↦ ball (0 : X i) (2 * r i), ‖f z‖ ≤ M)
    (hm : ∀ u, IsSelfAdjoint u → u ∈ univ.pi (fun i ↦ closedBall (0 : X i) (r i)) → ‖f u‖ ≤ m)
    {z : ∀ i, X i} (hz : z ∈ univ.pi fun i ↦ closedBall (0 : X i) (r i / 2)) :
    ‖f z‖ ≤ m ^ twoConstantsExponent * M ^ (1 - twoConstantsExponent) := by
  have := Fintype.ofFinite ι
  let p (i : ι) : Seminorm ℂ (∀ i, X i) := (normSeminorm ℂ (X i)).comp (LinearMap.proj i)
  have hp (i : ι) (z : ∀ i, X i) : p i z = ‖z i‖ := rfl
  have hU : {z | ∀ i, p i z < 2 * r i} = univ.pi fun i ↦ ball (0 : X i) (2 * r i) := by
    ext; simp [hp]
  refine norm_le_rpow_mul_rpow_of_seminorm_star p (fun i z ↦ by simp [hp]) hr (hU ▸ hf)
    (fun z hz ↦ hM z ?_) (fun u hu hur ↦ hm u hu ?_) fun i ↦ ?_
  · simpa [hp] using hz
  · simpa [hp] using hur
  · simpa [hp] using hz i (mem_univ i)

/-- **The two constants lemma on a polydisc** (Supplement, `lem:two-constants-real`). Let `f` be
holomorphic and bounded by `M` on the polydisc `max_i |z_i| < 2 r` of `ℂ^D`, and bounded by `m` at
the real points `x` with `max_i |x_i| ≤ r`. Then `‖f z‖ ≤ m ^ θ_c * M ^ (1 - θ_c)` for
`max_i |z_i| ≤ r / 2`. The values may lie in any complex normed space. -/
theorem norm_le_rpow_mul_rpow_of_polydisc {D : Type*} [Finite D] {r : ℝ} (hr : 0 < r)
    {f : (D → ℂ) → F} {m M : ℝ} (hf : DifferentiableOn ℂ f (univ.pi fun _ ↦ ball 0 (2 * r)))
    (hM : ∀ z ∈ univ.pi fun _ : D ↦ ball (0 : ℂ) (2 * r), ‖f z‖ ≤ M)
    (hm : ∀ x : D → ℝ, (∀ i, |x i| ≤ r) → ‖f fun i ↦ (x i : ℂ)‖ ≤ m)
    {z : D → ℂ} (hz : z ∈ univ.pi fun _ ↦ closedBall (0 : ℂ) (r / 2)) :
    ‖f z‖ ≤ m ^ twoConstantsExponent * M ^ (1 - twoConstantsExponent) := by
  refine norm_le_rpow_mul_rpow_of_pi_ball (fun _ ↦ hr) hf hM (fun u hu hur ↦ ?_) hz
  have hre : (fun i ↦ ((u i).re : ℂ)) = u :=
    funext fun i ↦ conj_eq_iff_re.mp (congrFun hu i)
  rw [← hre]
  exact hm _ fun i ↦ (abs_re_le_norm _).trans (by simpa using hur i (mem_univ i))

end Complex
