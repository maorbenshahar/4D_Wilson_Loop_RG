import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The test of Schur for the `L²` operator norm of a matrix

If the rows and the columns of a matrix `A` have absolute sums at most `R` and `C`,
`Σ_j ‖A_{ij}‖ ≤ R` and `Σ_i ‖A_{ij}‖ ≤ C`, then its `L²` operator norm
(`Matrix.Norms.L2Operator`) is at most `√(R C)`.  In particular a matrix whose entries are
bounded by a kernel `w` with uniformly summable rows and columns, such as an exponentially
decaying kernel on a lattice, has an `L²` operator norm bounded by the sums of `w`, independently
of the size of the matrix.  The bilinear form `x ⬝ᵥ A y` is then bounded by
`‖A‖ ‖x‖₂ ‖y‖₂`.

## Main statements

* `Matrix.l2_opNorm_le_sqrt_mul_of_sum_norm_apply_le`: the test of Schur,
  `Σ_j ‖A_{ij}‖ ≤ R`, `Σ_i ‖A_{ij}‖ ≤ C` give `‖A‖ ≤ √(R C)`.
* `Matrix.l2_opNorm_le_of_sum_norm_apply_le`: for a square matrix with row and column sums at
  most `R ≥ 0`, `‖A‖ ≤ R`.
* `Matrix.norm_dotProduct_mulVec_le`: `‖x ⬝ᵥ A y‖ ≤ ‖A‖ ‖x‖₂ ‖y‖₂`, the bilinear form (without
  complex conjugation) of a matrix.

## Implementation notes

Mathlib bounds the `L^∞` operator norm by the row sums (`Matrix.linfty_opNorm_def`) and the `L²`
operator norm by the Frobenius norm (here `Matrix.l2_opNorm_le_sqrt_sum_norm_apply_sq`), but has
no test of Schur.  The proof is the usual one: by the inequality of Cauchy–Schwarz with the
weights `‖A_{ij}‖`, `‖(Ax)_i‖² ≤ (Σ_j ‖A_{ij}‖) (Σ_j ‖A_{ij}‖ ‖x_j‖²)`.  Upstream's CoreLean has
several forms of the same argument for its kernels (`CoreLean.Schur.schur`, `SFBounds.schur_scalar`,
`SFProjComp`'s `schur_L2`); this is the form for Mathlib's matrices, a Mathlib candidate for
`Mathlib/Analysis/CStarAlgebra/Matrix.lean`.
-/

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜] [DecidableEq n]

/-- **The test of Schur**: if the rows and the columns of `A` have absolute sums at most `R` and
`C`, `Σ_j ‖A_{ij}‖ ≤ R` for every `i` and `Σ_i ‖A_{ij}‖ ≤ C` for every `j`, then the `L²` operator
norm of `A` is at most `√(R C)`. -/
theorem l2_opNorm_le_sqrt_mul_of_sum_norm_apply_le (A : Matrix m n 𝕜) {R C : ℝ}
    (hrow : ∀ i, ∑ j, ‖A i j‖ ≤ R) (hcol : ∀ j, ∑ i, ‖A i j‖ ≤ C) : ‖A‖ ≤ √(R * C) := by
  -- a matrix with no rows or no columns is `0`
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i₀⟩⟩
  · rw [Subsingleton.elim A 0, norm_zero]
    exact Real.sqrt_nonneg _
  rcases isEmpty_or_nonempty n with hn | ⟨⟨j₀⟩⟩
  · rw [Subsingleton.elim A 0, norm_zero]
    exact Real.sqrt_nonneg _
  have hR : 0 ≤ R := (Finset.sum_nonneg fun j _ ↦ norm_nonneg (A i₀ j)).trans (hrow i₀)
  have hC : 0 ≤ C := (Finset.sum_nonneg fun i _ ↦ norm_nonneg (A i j₀)).trans (hcol j₀)
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  change ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 ≤ _
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hR hC), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  -- one row: `‖(Ax)_i‖² ≤ R Σ_j ‖A_{ij}‖ ‖x_j‖²`, by Cauchy–Schwarz with the weights `‖A_{ij}‖`
  have hrow' : ∀ i, ‖(A *ᵥ x.ofLp) i‖ ^ 2 ≤ R * ∑ j, ‖A i j‖ * ‖x j‖ ^ 2 := fun i ↦ by
    have h1 : ‖(A *ᵥ x.ofLp) i‖ ≤ ∑ j, ‖A i j‖ * ‖x j‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
    have h2 : (∑ j, ‖A i j‖ * ‖x j‖) ^ 2 ≤ (∑ j, ‖A i j‖) * ∑ j, ‖A i j‖ * ‖x j‖ ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ ↦ norm_nonneg _)
        (fun j _ ↦ by positivity) (fun j _ ↦ le_of_eq (by ring))
    calc ‖(A *ᵥ x.ofLp) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖x j‖) ^ 2 := by gcongr
      _ ≤ (∑ j, ‖A i j‖) * ∑ j, ‖A i j‖ * ‖x j‖ ^ 2 := h2
      _ ≤ R * ∑ j, ‖A i j‖ * ‖x j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun j _ ↦ by positivity)
  calc ∑ i, ‖(A *ᵥ x.ofLp) i‖ ^ 2 ≤ ∑ i, R * ∑ j, ‖A i j‖ * ‖x j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow' i
    _ = R * ∑ j, (∑ i, ‖A i j‖) * ‖x j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ R * ∑ j, C * ‖x j‖ ^ 2 := by gcongr with j; exact hcol j
    _ = R * C * ∑ j, ‖x j‖ ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

/-- **The test of Schur for a square matrix**: if the rows and the columns of `A` have absolute
sums at most `R ≥ 0`, then `‖A‖ ≤ R`.  This is the case of a kernel bounded by a symmetric
kernel `w`, `‖A_{ij}‖ ≤ w(i, j) = w(j, i)`, with `Σ_j w(i, j) ≤ R`. -/
theorem l2_opNorm_le_of_sum_norm_apply_le (A : Matrix n n 𝕜) {R : ℝ} (hR : 0 ≤ R)
    (hrow : ∀ i, ∑ j, ‖A i j‖ ≤ R) (hcol : ∀ j, ∑ i, ‖A i j‖ ≤ R) : ‖A‖ ≤ R :=
  (l2_opNorm_le_sqrt_mul_of_sum_norm_apply_le A hrow hcol).trans_eq (Real.sqrt_mul_self hR)

omit [DecidableEq n] in
/-- **The inequality of Cauchy–Schwarz for the dot product**: `‖x ⬝ᵥ y‖ ≤ ‖x‖₂ ‖y‖₂`. -/
theorem norm_dotProduct_le (x y : n → 𝕜) :
    ‖x ⬝ᵥ y‖ ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  calc ‖x ⬝ᵥ y‖ = ‖inner 𝕜 (WithLp.toLp 2 (star x)) (WithLp.toLp 2 y)‖ := by
        rw [EuclideanSpace.inner_toLp_toLp, star_star, dotProduct_comm]
    _ ≤ ‖WithLp.toLp 2 (star x)‖ * ‖WithLp.toLp 2 y‖ := norm_inner_le_norm _ _
    _ = ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
        simp only [EuclideanSpace.norm_eq, Pi.star_apply, norm_star]

/-- **The bilinear form of a matrix is bounded by its `L²` operator norm**:
`‖x ⬝ᵥ A y‖ ≤ ‖A‖ ‖x‖₂ ‖y‖₂`, for the bilinear form `x ⬝ᵥ A y = Σ_{ij} x_i A_{ij} y_j`
(without complex conjugation). -/
theorem norm_dotProduct_mulVec_le (A : Matrix m n 𝕜) (x : m → 𝕜) (y : n → 𝕜) :
    ‖x ⬝ᵥ (A *ᵥ y)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  rw [mul_comm ‖A‖, mul_assoc]
  exact (norm_dotProduct_le x _).trans
    (mul_le_mul_of_nonneg_left (l2_opNorm_mulVec A (WithLp.toLp 2 y)) (norm_nonneg _))

end Matrix
