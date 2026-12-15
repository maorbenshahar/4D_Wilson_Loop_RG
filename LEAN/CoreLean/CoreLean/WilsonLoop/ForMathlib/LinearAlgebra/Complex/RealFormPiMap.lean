import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormMap
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPi

/-!
# Complex extensions of maps between real forms of function spaces

A real linear map `T` between the `ℓᵖ` functions `X → E` and `X' → E'` with values in real forms
`E`, `E'` of `V`, `V'` extends to a complex linear map `T̃` of the complex functions `X → V`,
`X' → V'` (`RealForm.piLp`, `RealForm.extendHom`).  If the value of `T a` at a point `x'` is given
by a kernel, `Σ_k M_k (a (σ k))`, the value of `T̃ g` at `x'` is given by the extended kernel,
`Σ_k M̃_k (g (σ k))` (`RealForm.piLp_extendHom_apply_eq_sum`).  This computes the extensions of
stencils, whose kernels are their coefficients.

## Main statements

* `RealForm.piLp_extendHom_apply_eq_sum`: the extension of a map with a kernel at a point.
-/

open scoped ENNReal

namespace RealForm

variable {X X' ι E E' V V' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (e : RealForm E V)
  (e' : RealForm E' V')

/-- **The extension of a map between `ℓᵖ` functions with a kernel at a point**: if the value of
`T a` at `x'` is `Σ_k M_k (a (σ k))` for every real function `a`, the value of the complex
extension `T̃ g` at `x'` is `Σ_k M̃_k (g (σ k))` for every complex function `g`. -/
theorem piLp_extendHom_apply_eq_sum [Fintype ι] {p p' : ℝ≥0∞}
    {T : WithLp p (X → E) →ₗ[ℝ] WithLp p' (X' → E')} {x' : X'} (σ : ι → X) (M : ι → E →ₗ[ℝ] E')
    (hT : ∀ a, (T a).ofLp x' = ∑ k, M k (a.ofLp (σ k))) (g : X → V) :
    (piLp (fun _ : X ↦ e) p).extendHom (piLp (fun _ : X' ↦ e') p') T g x' =
      ∑ k, e.extendHom e' (M k) (g (σ k)) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (piLp (fun _ : X ↦ e) p).equiv.surjective g
  rw [extendHom_equiv]
  simp only [equiv_apply, Pi.add_apply, Pi.smul_apply, piLp_incl_apply, hT, map_add, map_smul,
    extendHom_incl, map_sum, Finset.smul_sum, Finset.sum_add_distrib]

end RealForm
