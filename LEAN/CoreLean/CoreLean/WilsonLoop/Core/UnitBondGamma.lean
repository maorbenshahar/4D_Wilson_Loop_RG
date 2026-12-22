import CoreLean.WilsonLoop.Core.FormOperatorExtendByZero
import CoreLean.WilsonLoop.Core.LieFormExtendByZero
import CoreLean.WilsonLoop.Core.UnitDataTranslation
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.WithLp
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPiFunLeft

/-!
# The operator `Γ = C^* β C` on all the bonds

The operator `Γ_β = C^* β C` of Core `def:unit-walks`(iii) acts on the `𝔤`-valued functions on the
star bonds `𝖻'^*` (`UnitFormData.starGammaOf`): it is the operator of the real quadratic form
`B̃ ↦ Re β(C B̃, C B̃)` of the functions on `𝖻'^*`, extended by zero to forms (`lieQuadForm`).
The same form on the functions on all the bonds (`bondQuadForm`, a
`LinearMap.BilinForm.reQuadForm`) has an operator `UnitFormData.bondGammaOf β` on the `ℓ²`
functions on all the bonds, and `Γ_β` is its compression `B̃ ↦ (Γ_β^{bonds} (ext B̃))|_{𝖻'^*}`
(`LinearMap.piCompress`, `UnitFormData.starGammaOf_eq_piCompress_bondGammaOf`,
`formOperator_comp_extendByZero`), with the extension by zero `ext`.  So are the complex
extensions (`UnitFormData.piLp_extend_starGammaOf`).

On all the bonds the operator is formed from operators which commute with the translations of the
lattice, with no boundary: the symbols of Supplement `S-sec:symbols` are read on it, and the
symbols on the star bonds are their compressions (`HasFibreSymbol.piCompress`).

## Main definitions

* `CoreLean.WilsonLoop.bondQuadForm hG β P`: the form `B ↦ Re β(P B, P B)` of the `𝔤`-valued
  functions on all the bonds.
* `CoreLean.WilsonLoop.UnitFormData.bondGammaOf hG β`, `UnitFormData.bondGamma hG`: its operator
  at `P = C` on `ℓ²`, and its instance at the form of the unit lattice.

## Main statements

* `CoreLean.WilsonLoop.bondQuadForm_comp_extendByZero`: `lieQuadForm` is the restriction of
  `bondQuadForm`.
* `CoreLean.WilsonLoop.UnitFormData.starGammaOf_eq_piCompress_bondGammaOf`,
  `UnitFormData.piLp_extend_starGammaOf`: `Γ_β` and its complex extension are the compressions of
  the operator on all the bonds; `UnitFormData.starGamma_eq_piCompress_bondGamma`,
  `UnitFormData.piLp_extend_starGamma`: so are `Γ` and its complex extension.

## Implementation notes

`bondGammaOf` is the conjugate of the operator of the form by `WithLp.linearEquiv`, as
`starGammaOf` is; this is `LinearMap.withLpMap` (`WithLp.linearEquiv_symm_conj`).

## References

* Core (`BALABAN_CORE.tex`) `def:unit-walks`(iii), `def:unit-form`(iii).
* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

open Function

noncomputable section

namespace CoreLean

open GaugeGroup GaugeGroup.LieSpace

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}

/-- **The real quadratic form of a complex bilinear form on the `𝔤`-valued functions on all the
bonds**: `B ↦ Re β(P B, P B)`, the functions read as forms (`valForm1L2`), for a complex bilinear
form `β` and a complex linear map `P` of the forms.  On the functions on a set `T` of bonds,
extended by zero, it is `lieQuadForm hG β P T` (`bondQuadForm_comp_extendByZero`). -/
def bondQuadForm (β : LinearMap.BilinForm ℂ (Form1 N n)) (P : Form1 N n →ₗ[ℂ] Form1 N n) :
    QuadraticForm ℝ (Fin 4 × Site n → LieSpace hG) :=
  β.reQuadForm (P.restrictScalars ℝ ∘ₗ valForm1L2 hG n ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin 4 × Site n → LieSpace hG)).symm.toLinearMap)

variable {hG}

theorem bondQuadForm_apply (β : LinearMap.BilinForm ℂ (Form1 N n))
    (P : Form1 N n →ₗ[ℂ] Form1 N n) (B : Fin 4 × Site n → LieSpace hG) :
    bondQuadForm hG β P B =
      (β (P (valForm1L2 hG n (WithLp.toLp 2 B))) (P (valForm1L2 hG n (WithLp.toLp 2 B)))).re :=
  rfl

/-- **`lieQuadForm` is the restriction of `bondQuadForm`** to the functions on a set of bonds,
extended by zero. -/
theorem bondQuadForm_comp_extendByZero (β : LinearMap.BilinForm ℂ (Form1 N n))
    (P : Form1 N n →ₗ[ℂ] Form1 N n) (T : Finset (Fin 4 × Site n)) :
    (bondQuadForm hG β P).comp
        (ExtendByZero.linearMap ℝ (LieSpace hG) (Subtype.val : T → Fin 4 × Site n)) =
      lieQuadForm hG β P T := by
  rw [bondQuadForm, LinearMap.BilinForm.reQuadForm_comp, lieQuadForm_eq_reQuadForm,
    lieForm_eq_valForm1L2_comp_extendByZero]
  rfl

namespace UnitFormData

variable (hG) {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m)

/-- **The operator `Γ_β = C^* β C` on all the bonds**: the operator of the real quadratic form
`B ↦ Re β(C B, C B)` (`bondQuadForm`, `C = d.proj`) on the `ℓ²` functions on all the bonds of the
unit lattice.  The operator `Γ_β` on the star bonds is its compression
(`starGammaOf_eq_piCompress_bondGammaOf`). -/
def bondGammaOf (β : LinearMap.BilinForm ℂ (Form1 N (L * m))) :
    Module.End ℝ (PiLp 2 fun _ : Fin 4 × Site (L * m) ↦ LieSpace hG) :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 × Site (L * m) → LieSpace hG)).symm.conj
    (formOperator (bondQuadForm hG β d.proj))

/-- **The operator `Γ = C^* Δ C` on all the bonds**: `bondGammaOf` at the form of the unit lattice,
whose compression to the star bonds is `starGamma` (`starGamma_eq_piCompress_bondGamma`). -/
def bondGamma [NeZero N] : Module.End ℝ (PiLp 2 fun _ : Fin 4 × Site (L * m) ↦ LieSpace hG) :=
  d.bondGammaOf hG (unitForm hG d)

variable {hG}

/-- **`Γ_β` on the star bonds is the compression of `Γ_β` on all the bonds**:
`Γ_β B̃ = (Γ_β^{bonds} (ext B̃))|_{𝖻'^*}` (`formOperator_comp_extendByZero`), on the functions. -/
theorem starGammaOf_eq_piCompress_bondGammaOf (β : LinearMap.BilinForm ℂ (Form1 N (L * m))) :
    d.starGammaOf hG β = (WithLp.linearEquiv 2 ℝ (d.sets.starBonds → LieSpace hG)).symm.conj
      (LinearMap.piCompress ℝ (LieSpace hG) (LieSpace hG)
        (Subtype.val : d.sets.starBonds → Fin 4 × Site (L * m)) Subtype.val
        ((WithLp.linearEquiv 2 ℝ (Fin 4 × Site (L * m) → LieSpace hG)).conj
          (d.bondGammaOf hG β))) := by
  rw [bondGammaOf, LinearEquiv.conj_conj_symm, ← formOperator_comp_extendByZero
    Subtype.val_injective, bondQuadForm_comp_extendByZero]
  rfl

/-- **`Γ` on the star bonds is the compression of `Γ` on all the bonds.** -/
theorem starGamma_eq_piCompress_bondGamma [NeZero N] :
    d.starGamma hG = (WithLp.linearEquiv 2 ℝ (d.sets.starBonds → LieSpace hG)).symm.conj
      (LinearMap.piCompress ℝ (LieSpace hG) (LieSpace hG)
        (Subtype.val : d.sets.starBonds → Fin 4 × Site (L * m)) Subtype.val
        ((WithLp.linearEquiv 2 ℝ (Fin 4 × Site (L * m) → LieSpace hG)).conj (d.bondGamma hG))) :=
  d.starGammaOf_eq_piCompress_bondGammaOf _

/-- **The complex extension of `Γ_β` on the star bonds is the compression of the complex
extension of `Γ_β` on all the bonds**, for every real form `e` of a complex space `V` by `𝔤`
(`RealForm.pi_extendHom_piCompress`). -/
theorem piLp_extend_starGammaOf {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : RealForm (LieSpace hG) V) (β : LinearMap.BilinForm ℂ (Form1 N (L * m))) :
    (RealForm.piLp (fun _ : d.sets.starBonds ↦ e) 2).extend (d.starGammaOf hG β) =
      LinearMap.piCompress ℂ V V (Subtype.val : d.sets.starBonds → Fin 4 × Site (L * m))
        Subtype.val
        ((RealForm.piLp (fun _ : Fin 4 × Site (L * m) ↦ e) 2).extend (d.bondGammaOf hG β)) := by
  rw [starGammaOf_eq_piCompress_bondGammaOf, bondGammaOf, LinearEquiv.conj_conj_symm,
    WithLp.linearEquiv_symm_conj, WithLp.linearEquiv_symm_conj, ← RealForm.extendHom_self,
    ← RealForm.extendHom_self, RealForm.piLp_extendHom_withLpMap,
    RealForm.piLp_extendHom_withLpMap, RealForm.pi_extendHom_piCompress]

/-- **The complex extension of `Γ` on the star bonds is the compression of the complex extension
of `Γ` on all the bonds.** -/
theorem piLp_extend_starGamma [NeZero N] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : RealForm (LieSpace hG) V) :
    (RealForm.piLp (fun _ : d.sets.starBonds ↦ e) 2).extend (d.starGamma hG) =
      LinearMap.piCompress ℂ V V (Subtype.val : d.sets.starBonds → Fin 4 × Site (L * m))
        Subtype.val
        ((RealForm.piLp (fun _ : Fin 4 × Site (L * m) ↦ e) 2).extend (d.bondGamma hG)) :=
  d.piLp_extend_starGammaOf e _

end UnitFormData

end CoreLean.WilsonLoop
