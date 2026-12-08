import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# Compressions of operators, and minima of positive forms on cosets

For an operator `A` of a finite-dimensional inner product space `E` and a subspace `K`, the
*compression* of `A` to `K` is the operator `ι_K^* A ι_K` of `K`, `ι_K` the inclusion: the operator
of the form `(x, y) ↦ ⟪x, A y⟫` restricted to `K`.  Its determinant is the determinant of the
restricted form relative to the inner product, the `det(h|_W)` of Gaussian integrals.

A positive (symmetric, nonnegative) operator `h` of a finite-dimensional real inner product space
attains the minimum of its form `⟪x, h x⟫` on every coset `x + K` of a subspace, at a point
`x + m x` which depends linearly on `x`.  This is the source of the quadratic forms defined by
minima, such as the forms of the levels of the Balaban Supplement (`S-def:level-functionals`).

## Main definitions

* `LinearMap.compress A K`: the compression `ι_K^* A ι_K` of `A` to `K`.

## Main statements

* `LinearMap.inner_compress`: `⟪x, A.compress K y⟫ = ⟪x, A y⟫` for `x y ∈ K`.
* `LinearMap.coe_compress_apply`: `A.compress K x = P_K (A x)`;
  `LinearMap.compress_eq_restrict`: the compression of an operator preserving `K` is its
  restriction.
* `LinearMap.IsSymmetric.compress`, `LinearMap.IsPositive.compress`.
* `LinearMap.IsPositive.apply_eq_zero_of_inner_self_eq_zero`: `⟪x, h x⟫ = 0` forces `h x = 0` for
  a positive operator `h`.
* `LinearMap.IsPositive.exists_linear_forall_le`: **the minimum of a positive form on the cosets
  of a subspace** is attained at a point which depends linearly on the coset representative.
* `LinearMap.IsSymmetric.det_add_comp_adjoint`: **the determinant of a form completed on the
  range of an injective map**, `det (Δ + B Bᵀ) = det (Bᵀ B) det (Δ|_{(ran B)^⊥})` for symmetric `Δ`
  with `Δ B = 0`.  With `Δ = h` and `B = D` it is `det Δ_F = det(Dᵀ D) det_⊥ h`, Supplement
  `S-eq:feynman-determinant` (`BALABAN_SUPPLEMENT.tex`) in general form.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/InnerProductSpace/Positive.lean`.
-/

open Module Submodule
open scoped InnerProductSpace RealInnerProductSpace

namespace LinearMap

section Compress

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **The compression** `ι_K^* A ι_K : K → K` of an operator `A` of `E` to a subspace `K`, `ι_K`
the inclusion: the operator of the form `(x, y) ↦ ⟪x, A y⟫` on `K` (`inner_compress`), and
`P_K A` read on `K` (`coe_compress_apply`).  It is the restriction of `A` when `A` preserves `K`
(`compress_eq_restrict`).  The adjoint needs `E` finite-dimensional.  In Mathlib's terms it is
`K.orthogonalProjectionOnto ∘L T ∘L K.subtypeL` for a continuous `T`; upstream's
`CompressedInverse.ckern` (`P T P + 1 - P` for an idempotent `P`) and our
`Core/CompressedInverseRetract.lean` are algebraic versions without an inner product. -/
noncomputable def compress (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) : K →ₗ[𝕜] K :=
  K.subtype.adjoint ∘ₗ A ∘ₗ K.subtype

theorem compress_apply (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) (x : K) :
    A.compress K x = K.subtype.adjoint (A x) :=
  rfl

@[simp]
theorem inner_compress (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) (x y : K) :
    ⟪x, A.compress K y⟫_𝕜 = ⟪(x : E), A y⟫_𝕜 := by
  simp [compress, adjoint_inner_right]

@[simp]
theorem inner_compress_left (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) (x y : K) :
    ⟪A.compress K x, y⟫_𝕜 = ⟪A x, (y : E)⟫_𝕜 := by
  simp [compress, adjoint_inner_left]

@[simp]
theorem coe_compress_apply (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) (x : K) :
    (A.compress K x : E) = K.starProjection (A x) := by
  have : A.compress K x = K.orthogonalProjectionOnto (A x) := by
    refine ext_inner_left 𝕜 fun u ↦ ?_
    rw [inner_compress, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [this, Submodule.starProjection_apply]

/-- The compression of an operator which preserves `K` is its restriction to `K`. -/
theorem compress_eq_restrict (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) (hA : ∀ x ∈ K, A x ∈ K) :
    A.compress K = A.restrict hA := by
  ext x
  rw [coe_compress_apply, coe_restrict_apply, K.starProjection_eq_self_iff.2 (hA x x.2)]

theorem IsSymmetric.compress {A : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (K : Submodule 𝕜 E) :
    (A.compress K).IsSymmetric := fun x y ↦ by
  rw [inner_compress_left, inner_compress, hA]

theorem IsPositive.compress {A : E →ₗ[𝕜] E} (hA : A.IsPositive) (K : Submodule 𝕜 E) :
    (A.compress K).IsPositive :=
  hA.adjoint_conj K.subtype

end Compress

section Minimum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {h : E →ₗ[ℝ] E}

/-- **A positive operator vanishes where its form vanishes**: `⟪x, h x⟫ = 0` forces `h x = 0`.
The form `t ↦ ⟪x + t y, h (x + t y)⟫ = 2t ⟪y, h x⟫ + t² ⟪y, h y⟫` is nonnegative for every `t`, so
`⟪y, h x⟫ = 0` for every `y`. -/
theorem IsPositive.apply_eq_zero_of_inner_self_eq_zero (hh : h.IsPositive) {x : E}
    (hx : ⟪x, h x⟫ = 0) : h x = 0 := by
  have key (t : ℝ) (y : E) : 0 ≤ 2 * t * ⟪h x, y⟫ + t ^ 2 * ⟪y, h y⟫ := by
    have := hh.inner_nonneg_right (x + t • y)
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, ← hh.isSymmetric x y, hx,
      real_inner_comm (h x) y] at this
    simp only [conj_trivial] at this
    nlinarith
  set a := ⟪h x, h x⟫ with ha
  set b := ⟪h x, h (h x)⟫
  have hb : 0 ≤ b := hh.inner_nonneg_right _
  set t := -a / (b + 1)
  have ht : t * (b + 1) = -a := by simp only [t]; field_simp
  have h₁ : (b + 1) ^ 2 * (2 * t * a + t ^ 2 * b) = -a ^ 2 * (b + 2) := by
    linear_combination (b * t * (b + 1) + a * b + 2 * a) * ht
  have h₂ := mul_nonneg (sq_nonneg (b + 1)) (key t (h x))
  rw [h₁] at h₂
  have ha0 : a = 0 := by nlinarith [sq_nonneg a]
  exact inner_self_eq_zero.1 ha0

variable [FiniteDimensional ℝ E]

/-- **The minimum of a positive form on the cosets of a subspace**: for a positive operator `h`
and a subspace `K`, there is a linear map `m` with values in `K` such that `x + m x` minimises
`⟪·, h ·⟫` on the coset `x + K`, for every `x`.

On the complement `K'` of `K ⊓ ker h` in `K` the compression of `h` is positive definite, and
`m x = -h_{K'}⁻¹ ι_{K'}^* h x` makes `h (x + m x)` orthogonal to `K'`; the directions of
`K ⊓ ker h` do not change the form. -/
theorem IsPositive.exists_linear_forall_le (hh : h.IsPositive) (K : Submodule ℝ E) :
    ∃ m : E →ₗ[ℝ] E, (∀ x, m x ∈ K) ∧
      ∀ x, ∀ k ∈ K, ⟪x + m x, h (x + m x)⟫ ≤ ⟪x + k, h (x + k)⟫ := by
  let N : Submodule ℝ E := K ⊓ ker h
  let K' : Submodule ℝ E := K ⊓ Nᗮ
  -- the compression of `h` to `K'` is injective, hence has a right inverse `g`
  have hinj : Function.Injective (h.compress K') := by
    refine (injective_iff_map_eq_zero _).2 fun k hk ↦ ?_
    have h0 : ⟪(k : E), h k⟫ = 0 := by rw [← inner_compress, hk, inner_zero_right]
    have hkN : (k : E) ∈ N := ⟨k.2.1, hh.apply_eq_zero_of_inner_self_eq_zero h0⟩
    exact Subtype.ext (inner_self_eq_zero.1 (k.2.2 _ hkN))
  obtain ⟨g, hg⟩ := (h.compress K').exists_rightInverse_of_surjective
    (range_eq_top.2 (injective_iff_surjective.1 hinj))
  let m : E →ₗ[ℝ] E := -(K'.subtype ∘ₗ g ∘ₗ K'.subtype.adjoint ∘ₗ h)
  have hmK' (x : E) : m x ∈ K' := by simp [m, K'.neg_mem, (g _).2]
  refine ⟨m, fun x ↦ (hmK' x).1, fun x k hk ↦ ?_⟩
  -- `h (x + m x)` is orthogonal to `K'`
  have hy (d : K') : ⟪(d : E), h (x + m x)⟫ = 0 := by
    have hc : h.compress K' (g (K'.subtype.adjoint (h x))) = K'.subtype.adjoint (h x) :=
      LinearMap.congr_fun hg _
    have hm : K'.subtype.adjoint (h (m x)) = -K'.subtype.adjoint (h x) := by
      change K'.subtype.adjoint (h (-K'.subtype (g (K'.subtype.adjoint (h x))))) = _
      rw [map_neg, map_neg]
      exact congrArg Neg.neg hc
    rw [← Submodule.coe_subtype, ← adjoint_inner_right, map_add, map_add, hm, add_neg_cancel,
      inner_zero_right]
  -- decompose `x + k = (x + m x) + d + n` with `d ∈ K'` and `n ∈ K ⊓ ker h`
  have hkm : k - m x ∈ K := K.sub_mem hk (hmK' x).1
  have hn : N.starProjection (k - m x) ∈ N := N.starProjection_apply_mem _
  have hd : k - m x - N.starProjection (k - m x) ∈ K' :=
    ⟨K.sub_mem hkm hn.1, N.sub_starProjection_mem_orthogonal _⟩
  have hxk : x + k = x + m x + (k - m x - N.starProjection (k - m x)) +
      N.starProjection (k - m x) := by abel
  have hdy : ⟪k - m x - N.starProjection (k - m x), h (x + m x)⟫ = 0 := hy ⟨_, hd⟩
  rw [hxk]
  generalize x + m x = y at hdy ⊢
  generalize k - m x - N.starProjection (k - m x) = d at hdy ⊢
  generalize N.starProjection (k - m x) = n at hn ⊢
  have hhn : h n = 0 := hn.2
  rw [map_add h (y + d) n, hhn, add_zero, inner_add_left, ← hh.isSymmetric n, hhn,
    inner_zero_left, add_zero, map_add, inner_add_left, inner_add_right, inner_add_right,
    ← hh.isSymmetric y d, real_inner_comm d (h y), hdy]
  linarith [hh.inner_nonneg_right d]

end Minimum

section Determinant

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The determinant of a form completed on the range of an injective map**: if a symmetric `Δ`
vanishes on the range of an injective `B`, then `Δ + B Bᵀ` is block diagonal for
`E = ran B ⊕ (ran B)^⊥`, with the blocks `B Bᵀ ≅ Bᵀ B` and the compression of `Δ`, so that
`det (Δ + B Bᵀ) = det (Bᵀ B) det (Δ|_{(ran B)^⊥})`. -/
theorem IsSymmetric.det_add_comp_adjoint {Δ : E →ₗ[ℝ] E} (hΔ : Δ.IsSymmetric) {B : V →ₗ[ℝ] E}
    (hB : Function.Injective B) (hΔB : Δ ∘ₗ B = 0) :
    LinearMap.det (Δ + B ∘ₗ B.adjoint) =
      LinearMap.det (B.adjoint ∘ₗ B) * LinearMap.det (Δ.compress (range B)ᗮ) := by
  have hΔB' (y : V) : Δ (B y) = 0 := LinearMap.congr_fun hΔB y
  have hBw {w : E} (hw : w ∈ (range B)ᗮ) : B.adjoint w = 0 :=
    ext_inner_left ℝ fun y ↦ by
      rw [adjoint_inner_right, inner_zero_right, hw _ (mem_range_self B y)]
  have hΔw {w : E} (hw : w ∈ (range B)ᗮ) : Δ w ∈ (range B)ᗮ := by
    rintro _ ⟨y, rfl⟩
    rw [← hΔ, hΔB', inner_zero_left]
  have hres := compress_eq_restrict Δ _ fun w hw ↦ hΔw hw
  -- the splitting `V × (ran B)^⊥ ≃ E`, `(y, w) ↦ B y + w`
  have hbij : Function.Bijective (B.coprod (range B)ᗮ.subtype) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨y, w⟩ hyw ↦ ?_, fun z ↦ ?_⟩
    · simp only [coprod_apply, Submodule.subtype_apply] at hyw
      have hw : (w : E) = 0 := by
        have h0 := w.2 _ (mem_range_self B y)
        rwa [eq_neg_of_add_eq_zero_left hyw, inner_neg_left, neg_eq_zero,
          inner_self_eq_zero] at h0
      have hy : y = 0 := hB (by rw [map_zero]; simpa [hw] using hyw)
      refine Prod.ext hy ?_
      ext
      simpa using hw
    · obtain ⟨y, hy⟩ := (range B).starProjection_apply_mem z
      exact ⟨(y, ⟨_, (range B).sub_starProjection_mem_orthogonal z⟩), by simp [hy]⟩
  let Φ := LinearEquiv.ofBijective _ hbij
  have hTΦ : (Δ + B ∘ₗ B.adjoint) ∘ₗ (Φ : V × (range B)ᗮ →ₗ[ℝ] E) =
      (Φ : V × (range B)ᗮ →ₗ[ℝ] E) ∘ₗ (B.adjoint ∘ₗ B).prodMap (Δ.compress (range B)ᗮ) := by
    ext y
    · simp [Φ, hΔB']
    · simp [Φ, hBw y.2, hres]
  have hconj : Δ + B ∘ₗ B.adjoint =
      (Φ : V × (range B)ᗮ →ₗ[ℝ] E) ∘ₗ (B.adjoint ∘ₗ B).prodMap (Δ.compress (range B)ᗮ) ∘ₗ
        (Φ.symm : E →ₗ[ℝ] V × (range B)ᗮ) := by
    ext z
    obtain ⟨p, rfl⟩ := Φ.surjective z
    simpa using LinearMap.congr_fun hTΦ p
  rw [hconj, det_conj, det_prodMap]

end Determinant

end LinearMap
