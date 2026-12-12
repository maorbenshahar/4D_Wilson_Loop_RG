import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.HilbertSchmidt
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The `L²` operator norm of a matrix is at most its Frobenius norm

The matrix forms of `OrthonormalBasis.opNorm_le_sqrt_sum_norm_inner_sq` and
`OrthonormalBasis.opNorm_le_of_norm_inner_le`, for the `L²` operator norm of matrices
(`Matrix.Norms.L2Operator`): `‖A‖ ≤ √(Σ_{ij} ‖A_{ij}‖²)`, and `‖A‖ ≤ √(card m · card n) · c` when
every entry has norm at most `c`.

## Main statements

* `Matrix.l2_opNorm_le_sqrt_sum_norm_apply_sq`: `‖A‖ ≤ √(Σ_{ij} ‖A_{ij}‖²)`.
* `Matrix.l2_opNorm_le_of_norm_apply_le`: `‖A_{ij}‖ ≤ c` for all `i, j` gives
  `‖A‖ ≤ √(card m · card n) · c`.

## Implementation notes

Mathlib has the converse bound of an entry by the Frobenius norm
(`Matrix.norm_apply_le_frobenius_norm`), but not these.  Mathlib candidates, for
`Mathlib/Analysis/CStarAlgebra/Matrix.lean`.
-/

open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜] [DecidableEq n]

/-- **The `L²` operator norm of a matrix is at most its Frobenius norm**:
`‖A‖ ≤ √(Σ_{ij} ‖A_{ij}‖²)`. -/
theorem l2_opNorm_le_sqrt_sum_norm_apply_sq (A : Matrix m n 𝕜) :
    ‖A‖ ≤ √(∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  rw [l2_opNorm_def]
  refine ((EuclideanSpace.basisFun n 𝕜).opNorm_le_sqrt_sum_norm_inner_sq
    (EuclideanSpace.basisFun m 𝕜) _).trans_eq ?_
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **A bound on the entries of a matrix bounds its `L²` operator norm**: if `‖A_{ij}‖ ≤ c` for all
`i, j`, then `‖A‖ ≤ √(card m · card n) · c`. -/
theorem l2_opNorm_le_of_norm_apply_le (A : Matrix m n 𝕜) {c : ℝ} (h : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A‖ ≤ √(Fintype.card m * Fintype.card n) * c := by
  rw [l2_opNorm_def]
  refine (EuclideanSpace.basisFun n 𝕜).opNorm_le_of_norm_inner_le
    (EuclideanSpace.basisFun m 𝕜) _ fun i j ↦ ?_
  simpa [EuclideanSpace.inner_single_left, Matrix.mulVec, dotProduct, Pi.single_apply] using h i j

end Matrix
