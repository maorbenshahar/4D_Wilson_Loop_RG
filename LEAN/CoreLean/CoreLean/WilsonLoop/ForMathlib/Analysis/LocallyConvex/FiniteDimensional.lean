import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Seminorms on finite-dimensional normed spaces

A seminorm on a finite-dimensional normed space over a complete nontrivially normed field is
bounded by a multiple of the norm, hence continuous: writing `x = Σ_i x_i b_i` in a basis,
`p x ≤ Σ_i |x_i| p(b_i)`, and the coordinates are continuous linear maps.

## Main statements

* `Seminorm.exists_le_mul_norm_of_finiteDimensional`: `p x ≤ C‖x‖`.
* `Seminorm.continuous_of_finiteDimensional`: `p` is continuous.
-/

namespace Seminorm

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **A seminorm on a finite-dimensional normed space is bounded by a multiple of the norm.** -/
theorem exists_le_mul_norm_of_finiteDimensional (p : Seminorm 𝕜 E) :
    ∃ C, ∀ x, p x ≤ C * ‖x‖ := by
  set b := Module.finBasis 𝕜 E
  set e : E →L[𝕜] (Fin (Module.finrank 𝕜 E) → 𝕜) := b.equivFunL.toContinuousLinearMap
  refine ⟨(∑ i, p (b i)) * ‖e‖, fun x ↦ ?_⟩
  have hx : ∀ i, ‖b.equivFun x i‖ ≤ ‖e‖ * ‖x‖ := fun i ↦
    (norm_le_pi_norm (e x) i).trans (e.le_opNorm x)
  calc p x = p (∑ i, b.equivFun x i • b i) := by rw [b.sum_equivFun]
    _ ≤ ∑ i, p (b.equivFun x i • b i) :=
      Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
    _ = ∑ i, ‖b.equivFun x i‖ * p (b i) := by simp only [map_smul_eq_mul]
    _ ≤ ∑ i, ‖e‖ * ‖x‖ * p (b i) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hx i) (apply_nonneg p _)
    _ = (∑ i, p (b i)) * ‖e‖ * ‖x‖ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **A seminorm on a finite-dimensional normed space is continuous.** -/
theorem continuous_of_finiteDimensional (p : Seminorm 𝕜 E) : Continuous p := by
  obtain ⟨C, hC⟩ := p.exists_le_mul_norm_of_finiteDimensional
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  calc |p x - p y| ≤ p (x - y) := abs_sub_map_le_sub p x y
    _ ≤ C * ‖x - y‖ := hC _
    _ ≤ C.toNNReal * ‖x - y‖ := by gcongr; exact Real.le_coe_toNNReal C

end Seminorm
