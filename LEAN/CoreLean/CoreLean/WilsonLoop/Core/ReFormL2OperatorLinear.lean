import CoreLean.WilsonLoop.Core.StarGammaFactor
import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap

/-!
# The operator of the real part of a form is real linear in the form

Core `def:unit-form`(ii), `eq:unit-form`; Supplement `S-sec:symbols` ("Symbols"): the operator
`M_β` of the real part of a complex bilinear form `β` of the `1`-forms on the `𝔤`-valued `ℓ²`
`1`-forms (`reFormL2Operator`) is real linear in `β`, and the operator of the transposed form
`βᵀ(f, f') = β(f', f)` is the transpose of `M_β`.  The form `Δ` of the unit lattice is the
symmetrisation `½(β + βᵀ)` of the sum `β` of its three terms (`unitForm`, `unitFormSum`), so

`M_Δ = ½ (M_β + M_βᵀ)`, `M_β = M_block - 2 M_current + M_gauge`

(`reFormL2Operator_unitForm`, `reFormL2Operator_unitFormSum`): the operator `M_Δ` is a real
linear combination of the operators of the terms and their transposes, and the symbols of its
vertices follow from those of the terms by the rules of the Bloch vertex families for linear
combinations and transposes (`IsBlochVertexFamilyAlong.add`, `IsBlochVertexFamilyAlong.const_smul`,
`IsBlochVertexFamilyAlong.adjoint`).

## Main statements

* `reFormL2Operator_add`, `reFormL2Operator_neg`, `reFormL2Operator_sub`,
  `reFormL2Operator_ofReal_smul`, `reFormL2Operator_zero`: `β ↦ M_β` is real linear.
* `reFormL2Operator_flip`: `M_{βᵀ} = M_βᵀ`.
* `analyticAt_reFormL2Operator`: the operators of an analytic family of forms are analytic.
* `UnitFormData.reFormL2Operator_unitFormSum`, `UnitFormData.reFormL2Operator_unitForm`: the
  operator of the form of the unit lattice from those of its terms.

## References

* Core `def:unit-form`(ii), `eq:unit-form`; Supplement `S-sec:symbols` ("Symbols").
-/

open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup LieSpace
open scoped LieSpace

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

/-- Two operators of the `𝔤`-valued `ℓ²` `1`-forms with the same matrix elements are equal. -/
private theorem ext_inner_L2 {T T' : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site n))}
    (h : ∀ f f', ⟪T f, f'⟫ = ⟪T' f, f'⟫) : T = T' :=
  LinearMap.ext fun f ↦ ext_inner_right ℝ (h f)

/-- **`M_{β + β'} = M_β + M_{β'}`.** -/
theorem reFormL2Operator_add (β β' : LinearMap.BilinForm ℂ (Form1 N n)) :
    reFormL2Operator hG (β + β') = reFormL2Operator hG β + reFormL2Operator hG β' :=
  ext_inner_L2 hG fun f f' ↦ by
    simp only [inner_reFormL2Operator_apply, LinearMap.add_apply, inner_add_left,
      Complex.add_re]

/-- **`M_0 = 0`.** -/
@[simp]
theorem reFormL2Operator_zero : reFormL2Operator hG (0 : LinearMap.BilinForm ℂ (Form1 N n)) = 0 :=
  ext_inner_L2 hG fun f f' ↦ by
    simp only [inner_reFormL2Operator_apply, LinearMap.zero_apply, Complex.zero_re, inner_zero_left]

/-- **`M_{-β} = -M_β`.** -/
@[simp]
theorem reFormL2Operator_neg (β : LinearMap.BilinForm ℂ (Form1 N n)) :
    reFormL2Operator hG (-β) = -reFormL2Operator hG β :=
  ext_inner_L2 hG fun f f' ↦ by
    simp only [inner_reFormL2Operator_apply, LinearMap.neg_apply, inner_neg_left, Complex.neg_re]

/-- **`M_{β - β'} = M_β - M_{β'}`.** -/
theorem reFormL2Operator_sub (β β' : LinearMap.BilinForm ℂ (Form1 N n)) :
    reFormL2Operator hG (β - β') = reFormL2Operator hG β - reFormL2Operator hG β' := by
  rw [sub_eq_add_neg, reFormL2Operator_add, reFormL2Operator_neg, sub_eq_add_neg]

/-- **`M_{r β} = r M_β` for a real `r`.** -/
theorem reFormL2Operator_ofReal_smul (r : ℝ) (β : LinearMap.BilinForm ℂ (Form1 N n)) :
    reFormL2Operator hG ((r : ℂ) • β) = r • reFormL2Operator hG β :=
  ext_inner_L2 hG fun f f' ↦ by
    simp only [inner_reFormL2Operator_apply, LinearMap.smul_apply, smul_eq_mul,
      Complex.re_ofReal_mul, inner_smul_left, RCLike.conj_to_real]

/-- **The operator of the transposed form is the transpose**: `M_{βᵀ} = M_βᵀ`, where
`βᵀ(f, f') = β(f', f)` (`LinearMap.flip`). -/
theorem reFormL2Operator_flip (β : LinearMap.BilinForm ℂ (Form1 N n)) :
    reFormL2Operator hG β.flip = (reFormL2Operator hG β).adjoint :=
  ext_inner_L2 hG fun f f' ↦ by
    rw [inner_reFormL2Operator_apply, LinearMap.BilinForm.flip_apply, LinearMap.adjoint_inner_left,
      real_inner_comm, inner_reFormL2Operator_apply]

/-- **The operators of the real parts of an analytic family of forms are analytic**: the matrix
elements of `M_{β_t}` are the real parts `Re β_t(f, f')` of the values of the forms
(`inner_reFormL2Operator_apply`, `analyticAt_toContinuousLinearMap_iff_inner`). -/
theorem analyticAt_reFormL2Operator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : E → LinearMap.BilinForm ℂ (Form1 N n)} {t₀ : E}
    (hβ : ∀ X X', AnalyticAt ℝ (fun t ↦ β t X X') t₀) :
    AnalyticAt ℝ (fun t ↦ LinearMap.toContinuousLinearMap (reFormL2Operator hG (β t))) t₀ := by
  refine analyticAt_toContinuousLinearMap_iff_inner.2 fun f f' ↦ ?_
  simp only [real_inner_comm _ f', inner_reFormL2Operator_apply]
  exact (Complex.reCLM.analyticAt _).comp (hβ _ _)

/-! ### The operator of the form of the unit lattice -/

namespace UnitFormData

variable [NeZero N] {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m)

/-- **The operator of the sum `β` of the terms of `Δ`** (Core `eq:unit-form`):
`M_β = M_block - 2 M_current + M_gauge`, the operators of the real parts of the three terms
`⟨B, ((Q G₁ Q^*)⁻¹ - 𝖺) B'⟩` (`unitFormBlock`), `⟨H₁ h C̃^{(2)}(B, B'), 𝐉⟩` (`unitFormCurrent`)
and `𝐆^{(2)}` (`unitGaugeForm`). -/
theorem reFormL2Operator_unitFormSum :
    reFormL2Operator hG (unitFormSum hG d) =
      reFormL2Operator hG (unitFormBlock hG d) -
          (2 : ℝ) • reFormL2Operator hG (unitFormCurrent hG d) +
        reFormL2Operator hG (unitGaugeForm L d.config d.gaugeSites) := by
  rw [unitFormSum, reFormL2Operator_add, reFormL2Operator_sub, ← reFormL2Operator_ofReal_smul]
  norm_num

/-- **The operator `M_Δ` of the form of the unit lattice** (Core `def:unit-form`(ii)): `Δ` is the
symmetrisation `½(β + βᵀ)` of the sum `β` of its terms (`unitForm`), so `M_Δ = ½(M_β + M_βᵀ)`
(`reFormL2Operator_flip`). -/
theorem reFormL2Operator_unitForm :
    reFormL2Operator hG (unitForm hG d) =
      (2 : ℝ)⁻¹ • (reFormL2Operator hG (unitFormSum hG d) +
        (reFormL2Operator hG (unitFormSum hG d)).adjoint) := by
  rw [unitForm, ← reFormL2Operator_flip, ← reFormL2Operator_add, ← reFormL2Operator_ofReal_smul]
  norm_num

end UnitFormData

end CoreLean.WilsonLoop
