import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The squared norm of the wedge of two vectors, and Lagrange's identity

For two vectors `x y : ι → 𝕜` over `𝕜 = ℝ` or `ℂ`, the **wedge norm**
`wedgeNormSq x y = ½ Σ_{i,j} ‖x_i y_j - x_j y_i‖²` is the squared norm `‖x ∧ y‖²` of their wedge,
the sum over the unordered pairs `i < j` written as half the sum over all pairs.  On the lattice it
is the squared norm `|∂a|² = ½ Σ_{μν} |∂_μ a_ν - ∂_ν a_μ|²` of the curvature (the curl) of the
plane wave `a e^{ip·x}` with the difference symbol `∂`.

**Lagrange's identity** (`wedgeNormSq_eq`) expresses it through the Euclidean norms and the inner
product, `‖x ∧ y‖² = ‖x‖² ‖y‖² - |⟨x, y⟩|²`; this file proves it, in coordinates and on
`EuclideanSpace 𝕜 ι` (`wedgeNormSq_eq_norm_sq_mul_norm_sq_sub`), with the API that the uses need:
nonnegativity, symmetry, the homogeneity in each argument, the blindness to the multiples of the
other argument, the value on orthogonal vectors, the vanishing exactly on linearly dependent pairs,
and the agreement with the cross product of `ℝ³`.

Mathlib has the Cauchy–Schwarz inequality (`norm_inner_le_norm`,
`Finset.inner_mul_le_norm_mul_norm`, `Finset.sum_mul_sq_le_sq_mul_sq`) and the two-, four- and
eight-square identities (`Mathlib/Algebra/Ring/Identities.lean`), but not Lagrange's identity for a
finite family, nor the norm of a wedge in coordinates.  Mathlib candidate, for
`Mathlib/Analysis/InnerProductSpace/PiL2.lean`.

## Main definitions

* `wedgeNormSq x y`: `½ Σ_{i,j} ‖x_i y_j - x_j y_i‖²`.

## Main statements

* `wedgeNormSq_eq`: Lagrange's identity,
  `wedgeNormSq x y = (Σ_i ‖x_i‖²)(Σ_i ‖y_i‖²) - ‖x^* y‖²`.
* `wedgeNormSq_eq_norm_sq_mul_norm_sq_sub`: the same on `EuclideanSpace 𝕜 ι`,
  `‖x ∧ y‖² = ‖x‖² ‖y‖² - ‖⟪x, y⟫‖²`.
* `wedgeNormSq_smul_left`, `wedgeNormSq_smul_right`: `‖(c x) ∧ y‖² = ‖c‖² ‖x ∧ y‖²`.
* `wedgeNormSq_add_smul_right`, `wedgeNormSq_add_smul_left`: `(x + c y) ∧ y = x ∧ y`.
* `wedgeNormSq_le`, `wedgeNormSq_eq_of_inner_eq_zero`: `‖x ∧ y‖² ≤ ‖x‖² ‖y‖²`, with equality for
  orthogonal vectors.
* `wedgeNormSq_eq_zero_iff`, `wedgeNormSq_eq_zero_iff_not_linearIndependent`: `x ∧ y = 0` iff all
  the minors `x_i y_j - x_j y_i` vanish, iff `x` and `y` are linearly dependent.
* `wedgeNormSq_eq_cross_dotProduct_cross`: in `ℝ³`, `‖x ∧ y‖² = (x × y) ⬝ (x × y)`.
* `Mathlib.Meta.Positivity.evalWedgeNormSq`: the `positivity` extension, `0 ≤ wedgeNormSq x y`.

## References

* [J. M. Steele, *The Cauchy–Schwarz Master Class*, Cambridge University Press, 2004]: Lagrange's
  identity.
* <https://en.wikipedia.org/wiki/Lagrange%27s_identity>
-/

open Finset RCLike

open scoped ComplexConjugate

noncomputable section

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- **The wedge norm** `‖x ∧ y‖² = ½ Σ_{i,j} ‖x_i y_j - x_j y_i‖²` of two vectors of `ι → 𝕜`: the
squared norm of their wedge, the sum over the pairs `i < j` written as half the sum over all pairs.
For a difference symbol `x = ∂` and an amplitude `y = a` it is the squared norm of the curvature
`∂_μ a_ν - ∂_ν a_μ` of the plane wave `a e^{ip·x}`. -/
def wedgeNormSq (x y : ι → 𝕜) : ℝ :=
  1 / 2 * ∑ i, ∑ j, ‖x i * y j - x j * y i‖ ^ 2

/-- `‖x ∧ y‖² ≥ 0`. -/
theorem wedgeNormSq_nonneg (x y : ι → 𝕜) : 0 ≤ wedgeNormSq x y :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `y ∧ x = -(x ∧ y)`: the wedge norm is symmetric. -/
theorem wedgeNormSq_comm (x y : ι → 𝕜) : wedgeNormSq y x = wedgeNormSq x y := by
  unfold wedgeNormSq
  rw [sum_comm]
  congr! 4 with j - i -
  rw [mul_comm (y j), mul_comm (y i)]

/-- `x ∧ x = 0`. -/
@[simp]
theorem wedgeNormSq_self (x : ι → 𝕜) : wedgeNormSq x x = 0 := by
  simp [wedgeNormSq, mul_comm]

/-- `0 ∧ y = 0`. -/
@[simp]
theorem wedgeNormSq_zero_left (y : ι → 𝕜) : wedgeNormSq 0 y = 0 := by
  simp [wedgeNormSq]

/-- `x ∧ 0 = 0`. -/
@[simp]
theorem wedgeNormSq_zero_right (x : ι → 𝕜) : wedgeNormSq x 0 = 0 := by
  simp [wedgeNormSq]

/-- **Homogeneity in the first argument**: `‖(c x) ∧ y‖² = ‖c‖² ‖x ∧ y‖²`. -/
theorem wedgeNormSq_smul_left (c : 𝕜) (x y : ι → 𝕜) :
    wedgeNormSq (c • x) y = ‖c‖ ^ 2 * wedgeNormSq x y := by
  simp only [wedgeNormSq, mul_left_comm _ (1 / 2 : ℝ), mul_sum, ← mul_pow, ← norm_mul, mul_sub,
    Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- **Homogeneity in the second argument**: `‖x ∧ (c y)‖² = ‖c‖² ‖x ∧ y‖²`. -/
theorem wedgeNormSq_smul_right (c : 𝕜) (x y : ι → 𝕜) :
    wedgeNormSq x (c • y) = ‖c‖ ^ 2 * wedgeNormSq x y := by
  rw [← wedgeNormSq_comm, wedgeNormSq_smul_left, wedgeNormSq_comm]

/-- `‖(-x) ∧ y‖² = ‖x ∧ y‖²`. -/
@[simp]
theorem wedgeNormSq_neg_left (x y : ι → 𝕜) : wedgeNormSq (-x) y = wedgeNormSq x y := by
  simpa using wedgeNormSq_smul_left (-1 : 𝕜) x y

/-- `‖x ∧ (-y)‖² = ‖x ∧ y‖²`. -/
@[simp]
theorem wedgeNormSq_neg_right (x y : ι → 𝕜) : wedgeNormSq x (-y) = wedgeNormSq x y := by
  simpa using wedgeNormSq_smul_right (-1 : 𝕜) x y

/-- **The wedge norm does not see the multiples of the first argument in the second**:
`x ∧ (y + c x) = x ∧ y`. -/
@[simp]
theorem wedgeNormSq_add_smul_right (x y : ι → 𝕜) (c : 𝕜) :
    wedgeNormSq x (y + c • x) = wedgeNormSq x y := by
  unfold wedgeNormSq
  congr! 5 with i - j -
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The wedge norm does not see the multiples of the second argument in the first**:
`(x + c y) ∧ y = x ∧ y`. -/
@[simp]
theorem wedgeNormSq_add_smul_left (x y : ι → 𝕜) (c : 𝕜) :
    wedgeNormSq (x + c • y) y = wedgeNormSq x y := by
  rw [← wedgeNormSq_comm, wedgeNormSq_add_smul_right, wedgeNormSq_comm]

/-- `x ∧ (y - c x) = x ∧ y`. -/
@[simp]
theorem wedgeNormSq_sub_smul_right (x y : ι → 𝕜) (c : 𝕜) :
    wedgeNormSq x (y - c • x) = wedgeNormSq x y := by
  rw [sub_eq_add_neg, ← neg_smul, wedgeNormSq_add_smul_right]

/-- `(x - c y) ∧ y = x ∧ y`. -/
@[simp]
theorem wedgeNormSq_sub_smul_left (x y : ι → 𝕜) (c : 𝕜) :
    wedgeNormSq (x - c • y) y = wedgeNormSq x y := by
  rw [sub_eq_add_neg, ← neg_smul, wedgeNormSq_add_smul_left]

/-- **Lagrange's identity**: `‖x ∧ y‖² = ‖x‖² ‖y‖² - |⟨x, y⟩|²`, in coordinates,
`½ Σ_{i,j} ‖x_i y_j - x_j y_i‖² = (Σ_i ‖x_i‖²)(Σ_i ‖y_i‖²) - ‖x^* y‖²`. -/
theorem wedgeNormSq_eq (x y : ι → 𝕜) :
    wedgeNormSq x y = (∑ i, ‖x i‖ ^ 2) * (∑ i, ‖y i‖ ^ 2) - ‖star x ⬝ᵥ y‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def]
  apply ofReal_injective (K := 𝕜)
  -- in `𝕜`, `‖z‖² = z̄ z`, and the double sum is the symmetrisation of `g`
  set g : ι → ι → 𝕜 := fun i j ↦
    conj (x i) * x i * (conj (y j) * y j) - x i * conj (y i) * (conj (x j) * y j)
  have h (i j : ι) : ((‖x i * y j - x j * y i‖ ^ 2 : ℝ) : 𝕜) = g i j + g j i := by
    rw [ofReal_pow, ← RCLike.conj_mul]
    simp only [g, map_sub, map_mul]
    ring
  have hg : ∑ i, ∑ j, g j i = ∑ i, ∑ j, g i j := sum_comm
  simp only [wedgeNormSq, ofReal_mul, ofReal_sum, h, sum_add_distrib, hg]
  simp only [ofReal_sub, ofReal_pow, ← RCLike.conj_mul, sum_mul_sum, map_sum, map_mul, conj_conj, g,
    sum_sub_distrib]
  push_cast
  ring

/-- **Lagrange's identity** on `EuclideanSpace 𝕜 ι`: `‖x ∧ y‖² = ‖x‖² ‖y‖² - ‖⟪x, y⟫‖²`. -/
theorem wedgeNormSq_eq_norm_sq_mul_norm_sq_sub (x y : EuclideanSpace 𝕜 ι) :
    wedgeNormSq x.ofLp y.ofLp = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖inner 𝕜 x y‖ ^ 2 := by
  rw [wedgeNormSq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- `‖x ∧ y‖² ≤ ‖x‖² ‖y‖²`. -/
theorem wedgeNormSq_le (x y : ι → 𝕜) :
    wedgeNormSq x y ≤ (∑ i, ‖x i‖ ^ 2) * ∑ i, ‖y i‖ ^ 2 := by
  rw [wedgeNormSq_eq]
  exact sub_le_self _ (sq_nonneg _)

/-- **For orthogonal vectors**, `‖x ∧ y‖² = ‖x‖² ‖y‖²`. -/
theorem wedgeNormSq_eq_of_inner_eq_zero {x y : ι → 𝕜} (h : star x ⬝ᵥ y = 0) :
    wedgeNormSq x y = (∑ i, ‖x i‖ ^ 2) * ∑ i, ‖y i‖ ^ 2 := by
  rw [wedgeNormSq_eq, h, norm_zero, sq, mul_zero, sub_zero]

/-- **`x ∧ y = 0` iff all the minors vanish**: `x_i y_j = x_j y_i` for all `i, j`. -/
theorem wedgeNormSq_eq_zero_iff {x y : ι → 𝕜} :
    wedgeNormSq x y = 0 ↔ ∀ i j, x i * y j = x j * y i := by
  have h (i : ι) : 0 ≤ ∑ j, ‖x i * y j - x j * y i‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  simp [wedgeNormSq, sum_eq_zero_iff_of_nonneg, h, sub_eq_zero]

/-- **`x ∧ y = 0` iff `x` and `y` are linearly dependent.** -/
theorem wedgeNormSq_eq_zero_iff_not_linearIndependent {x y : ι → 𝕜} :
    wedgeNormSq x y = 0 ↔ ¬LinearIndependent 𝕜 ![x, y] := by
  rw [wedgeNormSq_eq_zero_iff, LinearIndependent.pair_iff]
  push Not
  constructor
  · intro h
    by_cases hx : x = 0
    · exact ⟨1, 0, by simp [hx], fun h ↦ absurd h one_ne_zero⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      refine ⟨y i, -x i, funext fun j ↦ ?_, fun _ ↦ neg_ne_zero.2 hi⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination -h i j
  · rintro ⟨s, t, hst, hne⟩ i j
    have hk (k : ι) : s * x k + t * y k = 0 := by simpa using congrFun hst k
    have hs : s * (x i * y j - x j * y i) = 0 := by linear_combination y j * hk i - y i * hk j
    have ht : t * (x i * y j - x j * y i) = 0 := by linear_combination x i * hk j - x j * hk i
    rw [← sub_eq_zero]
    by_cases h0 : s = 0
    · exact (mul_eq_zero.1 ht).resolve_left (hne h0)
    · exact (mul_eq_zero.1 hs).resolve_left h0

/-- **In `ℝ³`, the wedge is the cross product**: `‖x ∧ y‖² = (x × y) ⬝ (x × y)`. -/
theorem wedgeNormSq_eq_cross_dotProduct_cross (x y : Fin 3 → ℝ) :
    wedgeNormSq x y = crossProduct x y ⬝ᵥ crossProduct x y := by
  rw [wedgeNormSq_eq]
  simp [Fin.sum_univ_three, crossProduct, dotProduct, Real.norm_eq_abs, sq_abs]
  ring

end

namespace Mathlib.Meta.Positivity

open Lean Meta Qq

/-- The `positivity` extension for `wedgeNormSq x y`: it is nonnegative. -/
@[positivity wedgeNormSq _ _]
def evalWedgeNormSq : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@wedgeNormSq $ι $𝕜 $instι $inst𝕜 $x $y) =>
    assertInstancesCommute
    pure (.nonnegative q(wedgeNormSq_nonneg $x $y))
  | _, _, _ => throwError "not wedgeNormSq"

end Mathlib.Meta.Positivity
