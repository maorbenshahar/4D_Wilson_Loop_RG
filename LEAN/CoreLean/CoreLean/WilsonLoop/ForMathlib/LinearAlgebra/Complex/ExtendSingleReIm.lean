import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.ExtendSingle

/-!
# The extension to complex coefficients through real and imaginary parts

`LinearMap.extendSingle L X` is the complex linear extension of a real linear map `L` of the fields
`β → E`, read at the fields `w ⊗ X` with `w : β → ℂ`.  It is determined by the values of `L` at the
two real fields `Re w ⊗ X` and `Im w ⊗ X`.

## Main statements

* `LinearMap.extendSingle_re_im`: `L̃(w ⊗ X) = L(Re w ⊗ X) + i L(Im w ⊗ X)`.
-/

namespace LinearMap

/-- **The extension at a complex field**: `L̃(w ⊗ X) = L(Re w ⊗ X) + i L(Im w ⊗ X)`. -/
theorem extendSingle_re_im {β E M : Type*} [Fintype β] [DecidableEq β]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup M] [Module ℝ M] [Module ℂ M]
    [IsScalarTower ℝ ℂ M] (L : (β → E) →ₗ[ℝ] M) (X : E) (w : β → ℂ) :
    L.extendSingle X w =
      L (fun b ↦ (w b).re • X) + Complex.I • L (fun b ↦ (w b).im • X) := by
  rw [← extendSingle_ofReal, ← extendSingle_ofReal, ← map_smul, ← map_add]
  congr 1
  funext b
  simp [mul_comm Complex.I]

end LinearMap
