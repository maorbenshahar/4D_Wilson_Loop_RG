import Mathlib.LinearAlgebra.Complex.Module

/-!
# The complex-linear extension of a real-linear map from the self-adjoint elements

On a complex star module `A`, every element is `a = ℜ a + i ℑ a` with self-adjoint real and
imaginary parts.  A real-linear map `f : A →ₗ[ℝ] W` into a complex module therefore has a unique
complex-linear map which agrees with it on the self-adjoint elements,
`a ↦ f (ℜ a) + i f (ℑ a)`.  For the Lie algebra `Lie G` of a compact matrix group, read on the
Hermitian matrices `𝔤 = i Lie G`, this is the passage from a real-linear map on `𝔤` to its
complex-linear extension to `𝔤^c = 𝔤 ⊕ i𝔤`.

## Main definitions

* `LinearMap.extendSelfAdjoint f`: the complex-linear map `a ↦ f (ℜ a) + i f (ℑ a)`.

## Main statements

* `LinearMap.extendSelfAdjoint_apply_of_isSelfAdjoint`: it agrees with `f` on the self-adjoint
  elements; `LinearMap.extendSelfAdjoint_apply_add_I_smul`: its value at `a + i b`, for `a`, `b`
  self-adjoint, is `f a + i f b`.
* `LinearMap.extendSelfAdjoint_unique`: it is the only complex-linear map agreeing with `f` on the
  self-adjoint elements.
-/

open Complex

open scoped ComplexStarModule

variable {A W : Type*} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
  [AddCommGroup W] [Module ℂ W]

/-- `(x + iy)(p + iq) = (xp - yq) + i(xq + yp)` in a complex module. -/
private theorem smul_re_sub_add_I_smul (z : ℂ) (p q : W) :
    z.re • p - z.im • q + I • (z.re • q + z.im • p) = z • (p + I • q) := by
  simp only [← Complex.coe_smul]
  conv_rhs => rw [← re_add_im z]
  match_scalars
  · ring
  · rw [add_mul, mul_assoc, I_mul_I]
    ring

namespace LinearMap

/-- **The complex-linear extension of a real-linear map from the self-adjoint elements**:
`a ↦ f (ℜ a) + i f (ℑ a)`, the complex-linear map which agrees with `f` on the self-adjoint
elements (`LinearMap.extendSelfAdjoint_apply_of_isSelfAdjoint`,
`LinearMap.extendSelfAdjoint_unique`).  The values of `f` off the self-adjoint elements do not
enter. -/
noncomputable def extendSelfAdjoint (f : A →ₗ[ℝ] W) : A →ₗ[ℂ] W where
  toFun a := f (ℜ a : A) + I • f (ℑ a : A)
  map_add' a b := by
    simp only [map_add, AddSubgroup.coe_add, smul_add]
    abel
  map_smul' z a := by
    simp only [realPart_smul, imaginaryPart_smul, AddSubgroup.coe_sub, AddSubgroup.coe_add,
      selfAdjoint.val_smul, map_sub, map_add, map_smul, RingHom.id_apply]
    exact smul_re_sub_add_I_smul _ _ _

theorem extendSelfAdjoint_apply (f : A →ₗ[ℝ] W) (a : A) :
    f.extendSelfAdjoint a = f (ℜ a : A) + I • f (ℑ a : A) :=
  rfl

/-- The extension agrees with `f` on the self-adjoint elements. -/
theorem extendSelfAdjoint_apply_of_isSelfAdjoint (f : A →ₗ[ℝ] W) {a : A}
    (ha : IsSelfAdjoint a) : f.extendSelfAdjoint a = f a := by
  simp [extendSelfAdjoint_apply, ha.coe_realPart, ha.imaginaryPart]

/-- The value of the extension at `a + i b`, for `a` and `b` self-adjoint, is `f a + i f b`. -/
theorem extendSelfAdjoint_apply_add_I_smul (f : A →ₗ[ℝ] W) {a b : A} (ha : IsSelfAdjoint a)
    (hb : IsSelfAdjoint b) : f.extendSelfAdjoint (a + I • b) = f a + I • f b := by
  rw [map_add, map_smul, f.extendSelfAdjoint_apply_of_isSelfAdjoint ha,
    f.extendSelfAdjoint_apply_of_isSelfAdjoint hb]

/-- **The extension is unique**: a complex-linear map agreeing with `f` on the self-adjoint
elements is `f.extendSelfAdjoint`. -/
theorem extendSelfAdjoint_unique (f : A →ₗ[ℝ] W) {g : A →ₗ[ℂ] W}
    (hg : ∀ a, IsSelfAdjoint a → g a = f a) : g = f.extendSelfAdjoint := by
  ext a
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart a]
  rw [map_add, map_smul, hg _ (ℜ a).2, hg _ (ℑ a).2, extendSelfAdjoint_apply]

end LinearMap
