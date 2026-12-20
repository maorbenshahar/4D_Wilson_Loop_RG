import CoreLean.WilsonLoop.Core.VertexChainRule
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.MapInverse
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Complexification

/-!
# The derivatives of families of maps at the complex fields

Supplement `S-eq:vertex-symbols`, `S-sec:symbols` ("Symbols"), `S-prop:bare-polarisation`
(Step 2): the operators of the steps are composites and inverses of families `G(z)` of maps of a
field `z`, whose vertices are the derivatives of `G` at `0` extended to the complex fields
(`complexDerivMap`, `complexDeriv₂Map`).  This file gives these derivatives for composites and
inverses from those of the factors:

* the Leibniz rules `(ΓF)~₁[z] = Γ̃₁[z] F̃(0) + Γ̃(0) F̃₁[z]` (`complexDerivMap_comp`) and
  `(ΓF)~₂[z, z'] = Γ̃₂[z, z'] F̃(0) + Γ̃₁[z] F̃₁[z'] + Γ̃₁[z'] F̃₁[z] + Γ̃(0) F̃₂[z, z']`
  (`complexDeriv₂Map_comp`);
* the expansion of the inverse, for `a = A(0)` invertible: `(A⁻¹)~₁[z] = -ã⁻¹ Ã₁[z] ã⁻¹`
  (`complexDerivMap_inverse`) and
  `(A⁻¹)~₂[z, z'] = ã⁻¹ Ã₁[z] ã⁻¹ Ã₁[z'] ã⁻¹ + ã⁻¹ Ã₁[z'] ã⁻¹ Ã₁[z] ã⁻¹ - ã⁻¹ Ã₂[z, z'] ã⁻¹`
  (`complexDeriv₂Map_inverse`).

The vertices `complexVertex`, `complexVertex₂` of the families of maps of the fields `β → E` at
the fields `w ⊗ X` are these derivatives at the fields `b ↦ w(b) X`
(`complexVertex_eq_complexDerivMap`, `complexVertex₂_eq_complexDeriv₂Map`), so their Leibniz rules
and their expansions of the inverse (`complexVertex_comp`, `complexVertex_inverse`) are corollaries.

## Main statements

* `complexVertex₂_eq_complexDeriv₂Map`: the vertex of second order is the second derivative at the
  complex fields.
* `complexDerivMap_comp`, `complexDeriv₂Map_comp`: the Leibniz rules.
* `complexDerivMap_inverse`, `complexDeriv₂Map_inverse`: the derivatives of the inverses.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-eq:vertex-symbols`, `S-sec:symbols` ("Symbols"),
  `S-prop:bare-polarisation` (Step 2).
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The vertices are the derivatives at the complex fields -/

section Vertex

variable {β E E' V W V₁ W₁ : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [AddCommGroup E'] [Module ℂ E'] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁]
  [Module ℂ W₁] (e : RealForm V V₁) (e' : RealForm W W₁)

/-- **The vertex of second order of a family of maps of the fields is its second derivative at the
complex fields** `w ⊗ X`, `w' ⊗ X`: `Ã₂[w ⊗ X, w' ⊗ X] = Ã''(0)[w ⊗ X, w' ⊗ X]`, the fields
`β → E` being a real form of the complex fields `β → E'` (`RealForm.extendLinear_pi_smul_incl`). -/
theorem complexVertex₂_eq_complexDeriv₂Map (eE : RealForm E E') (A : (β → E) → V →L[ℝ] W)
    (X : E) (w w' : β → ℂ) :
    complexVertex₂ e e' A X w w' =
      complexDeriv₂Map (RealForm.pi fun _ : β ↦ eE) e e' A (fun b ↦ w b • eE.incl X)
        fun b ↦ w' b • eE.incl X := by
  rw [complexDeriv₂Map, RealForm.extendLinear₂, RealForm.extendLinear_pi_smul_incl,
    LinearMap.extendSingle_apply, LinearMap.sum_apply, complexVertex₂_apply]
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.compr₂_apply,
    LinearEquiv.coe_coe, LinearMap.coe_restrictScalars, RealForm.extendLinearEquiv_apply,
    RealForm.extendLinear_pi_smul_incl, LinearMap.extendSingle_apply, smul_sum, mul_smul]
  rfl

end Vertex

/-! ### The Leibniz rules at the complex fields -/

section Leibniz

variable {Z Vz V W U V₁ W₁ U₁ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [AddCommGroup Vz]
  [Module ℂ Vz] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁]
  [Module ℂ W₁] [AddCommGroup U₁] [Module ℂ U₁]
  (ez : RealForm Z Vz) (e : RealForm V V₁) (e' : RealForm W W₁) (e'' : RealForm U U₁)
  {F : Z → V →L[ℝ] W} {Γ : Z → W →L[ℝ] U}

/-- **The Leibniz rule for the derivatives at the complex fields** (Supplement
`S-eq:vertex-symbols`): the derivative of the composite `z ↦ Γ(z) F(z)` at the complex field `z̃`
is `Γ̃₁[z̃] F̃(0) + Γ̃(0) F̃₁[z̃]`. -/
theorem complexDerivMap_comp (hΓ : DifferentiableAt ℝ Γ 0) (hF : DifferentiableAt ℝ F 0)
    (z : Vz) :
    complexDerivMap ez e e'' (fun x ↦ (Γ x).comp (F x)) z =
      complexDerivMap ez e' e'' Γ z ∘ₗ e.extendHom e' (F 0 : V →ₗ[ℝ] W) +
        e'.extendHom e'' (Γ 0 : W →ₗ[ℝ] U) ∘ₗ complexDerivMap ez e e' F z := by
  have h : complexDerivMap ez e e'' (fun x ↦ (Γ x).comp (F x)) =
      LinearMap.lcomp ℂ U₁ (e.extendHom e' (F 0 : V →ₗ[ℝ] W)) ∘ₗ complexDerivMap ez e' e'' Γ +
        LinearMap.llcomp ℂ V₁ W₁ U₁ (e'.extendHom e'' (Γ 0 : W →ₗ[ℝ] U)) ∘ₗ
          complexDerivMap ez e e' F :=
    ez.ext_incl fun x ↦ by
      simp only [complexDerivMap_incl, fderiv_clm_comp hΓ hF, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.toLinearMap_add,
        ContinuousLinearMap.toLinearMap_comp, map_add, RealForm.extendHom_comp _ e',
        LinearMap.add_apply, LinearMap.comp_apply]
      exact add_comm _ _
  rw [h]
  rfl

/-- **The Leibniz rule for the second derivatives at the complex fields** (Supplement
`S-eq:vertex-symbols`): the second derivative of the composite `z ↦ Γ(z) F(z)` at the complex
fields `z̃`, `z̃'` is
`Γ̃₂[z̃, z̃'] F̃(0) + Γ̃₁[z̃] F̃₁[z̃'] + Γ̃₁[z̃'] F̃₁[z̃] + Γ̃(0) F̃₂[z̃, z̃']`
(`fderiv_fderiv_clm_comp_apply`). -/
theorem complexDeriv₂Map_comp (hΓ : ContDiffAt ℝ 2 Γ 0) (hF : ContDiffAt ℝ 2 F 0) (z z' : Vz) :
    complexDeriv₂Map ez e e'' (fun x ↦ (Γ x).comp (F x)) z z' =
      complexDeriv₂Map ez e' e'' Γ z z' ∘ₗ e.extendHom e' (F 0 : V →ₗ[ℝ] W) +
        complexDerivMap ez e' e'' Γ z ∘ₗ complexDerivMap ez e e' F z' +
        complexDerivMap ez e' e'' Γ z' ∘ₗ complexDerivMap ez e e' F z +
        e'.extendHom e'' (Γ 0 : W →ₗ[ℝ] U) ∘ₗ complexDeriv₂Map ez e e' F z z' := by
  set c : (W₁ →ₗ[ℂ] U₁) →ₗ[ℂ] (V₁ →ₗ[ℂ] W₁) →ₗ[ℂ] V₁ →ₗ[ℂ] U₁ := LinearMap.llcomp ℂ V₁ W₁ U₁
  set m := c.compl₁₂ (complexDerivMap ez e' e'' Γ) (complexDerivMap ez e e' F)
  have h : complexDeriv₂Map ez e e'' (fun x ↦ (Γ x).comp (F x)) =
      (complexDeriv₂Map ez e' e'' Γ).compr₂ (LinearMap.lcomp ℂ U₁
        (e.extendHom e' (F 0 : V →ₗ[ℝ] W))) + m + m.flip +
        (complexDeriv₂Map ez e e' F).compr₂ (c (e'.extendHom e'' (Γ 0 : W →ₗ[ℝ] U))) :=
    ez.ext_incl fun x ↦ ez.ext_incl fun y ↦ by
      simp only [m, c, complexDeriv₂Map_incl_incl, complexDerivMap_incl,
        fderiv_fderiv_clm_comp_apply hΓ hF, ContinuousLinearMap.toLinearMap_add,
        ContinuousLinearMap.toLinearMap_comp, map_add, RealForm.extendHom_comp _ e',
        LinearMap.add_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
        LinearMap.flip_apply]
      rfl
  rw [h]
  rfl

end Leibniz

/-! ### The derivatives of the inverses -/

section Inverse

variable {Z Vz V W V₁ W₁ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [AddCommGroup Vz]
  [Module ℂ Vz] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁]
  [Module ℂ W₁] (ez : RealForm Z Vz) (e : RealForm V V₁) (e' : RealForm W W₁)
  {A : Z → V →L[ℝ] W}

/-- **The derivative of the inverses at the complex fields** (Supplement
`S-prop:bare-polarisation`, Step 2): for a family with `a = A(0)` invertible,
`(A⁻¹)~₁[z̃] = -ã⁻¹ Ã₁[z̃] ã⁻¹` (`fderiv_clm_inverse_apply`). -/
theorem complexDerivMap_inverse (hA : DifferentiableAt ℝ A 0) (h₀ : (A 0).IsInvertible)
    (z : Vz) :
    complexDerivMap ez e' e (fun x ↦ (A x).inverse) z =
      -(e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) ∘ₗ complexDerivMap ez e e' A z ∘ₗ
        e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V)) := by
  set a := e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V)
  have h : complexDerivMap ez e' e (fun x ↦ (A x).inverse) =
      -(LinearMap.llcomp ℂ W₁ W₁ V₁ a ∘ₗ LinearMap.lcomp ℂ W₁ a ∘ₗ complexDerivMap ez e e' A) :=
    ez.ext_incl fun x ↦ by
      simp only [a, complexDerivMap_incl, fderiv_clm_inverse_apply hA h₀,
        ContinuousLinearMap.toLinearMap_neg, ContinuousLinearMap.toLinearMap_comp, map_neg,
        RealForm.extendHom_comp _ e', RealForm.extendHom_comp _ e, LinearMap.neg_apply,
        LinearMap.comp_apply]
      rfl
  rw [h]
  rfl

/-- **The second derivative of the inverses at the complex fields** (Supplement
`S-prop:bare-polarisation`, Step 2): for a family of class `C²` at `0` with `a = A(0)`
invertible, `(A⁻¹)~₂[z̃, z̃'] = ã⁻¹ Ã₁[z̃] ã⁻¹ Ã₁[z̃'] ã⁻¹ + ã⁻¹ Ã₁[z̃'] ã⁻¹ Ã₁[z̃] ã⁻¹ -
ã⁻¹ Ã₂[z̃, z̃'] ã⁻¹` (`fderiv_fderiv_clm_inverse_apply`). -/
theorem complexDeriv₂Map_inverse (hA : ContDiffAt ℝ 2 A 0) (h₀ : (A 0).IsInvertible)
    (z z' : Vz) :
    complexDeriv₂Map ez e' e (fun x ↦ (A x).inverse) z z' =
      e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) ∘ₗ complexDerivMap ez e e' A z ∘ₗ
          e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) ∘ₗ complexDerivMap ez e e' A z' ∘ₗ
            e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) +
        e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) ∘ₗ complexDerivMap ez e e' A z' ∘ₗ
          e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) ∘ₗ complexDerivMap ez e e' A z ∘ₗ
            e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) -
        e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) ∘ₗ complexDeriv₂Map ez e e' A z z' ∘ₗ
          e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V) := by
  set a := e'.extendHom e ((A 0).inverse : W →ₗ[ℝ] V)
  -- `(D, D') ↦ a D a D' a`, bilinear
  set m : (V₁ →ₗ[ℂ] W₁) →ₗ[ℂ] (V₁ →ₗ[ℂ] W₁) →ₗ[ℂ] W₁ →ₗ[ℂ] V₁ :=
    LinearMap.mk₂ ℂ (fun D D' ↦ a ∘ₗ D ∘ₗ a ∘ₗ D' ∘ₗ a)
      (fun _ _ _ ↦ by simp [LinearMap.add_comp, LinearMap.comp_add])
      (fun _ _ _ ↦ by simp [LinearMap.smul_comp, LinearMap.comp_smul])
      (fun _ _ _ ↦ by simp [LinearMap.add_comp, LinearMap.comp_add])
      (fun _ _ _ ↦ by simp [LinearMap.smul_comp, LinearMap.comp_smul])
  set n := m.compl₁₂ (complexDerivMap ez e e' A) (complexDerivMap ez e e' A)
  have h : complexDeriv₂Map ez e' e (fun x ↦ (A x).inverse) = n + n.flip -
      (complexDeriv₂Map ez e e' A).compr₂
        (LinearMap.llcomp ℂ W₁ W₁ V₁ a ∘ₗ LinearMap.lcomp ℂ W₁ a) :=
    ez.ext_incl fun x ↦ ez.ext_incl fun y ↦ by
      simp only [n, m, a, complexDeriv₂Map_incl_incl, complexDerivMap_incl,
        fderiv_fderiv_clm_inverse_apply hA h₀, ContinuousLinearMap.toLinearMap_add,
        ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_comp, map_add,
        map_sub, RealForm.extendHom_comp _ e', RealForm.extendHom_comp _ e, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
        LinearMap.flip_apply, LinearMap.mk₂_apply, LinearMap.comp_apply]
      rfl
  rw [h]
  rfl

end Inverse

end CoreLean.WilsonLoop
