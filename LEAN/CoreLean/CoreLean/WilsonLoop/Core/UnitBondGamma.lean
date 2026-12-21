import CoreLean.WilsonLoop.Core.FormOperatorL2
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
symbols on the star bonds are their compressions (`HasFibreSymbol.piCompress`).  The operator
`A_{β, P}` of `Re β(P B, P B)` (`bondFormOperator`) is linear in `β`, and for a `P` which preserves
the `𝔤`-valued forms it is `P_ℝ^† A_{β, id} P_ℝ`, with the compression `P_ℝ` of `P`
(`bondFormOperator_eq_adjoint_comp`).  So in a real average `Γ_β = C_ℝ^† A_β C_ℝ`
(`UnitFormData.bondGammaOf_eq_adjoint_comp`), and `A_Δ` is the combination of the operators of
the three terms of `eq:unit-form` (`UnitFormData.bondFormOperator_unitForm`): the symbol of `Γ` is
read from those of `C` and of the terms.

## Main definitions

* `CoreLean.WilsonLoop.bondQuadForm hG β P`: the form `B ↦ Re β(P B, P B)` of the `𝔤`-valued
  functions on all the bonds.
* `CoreLean.WilsonLoop.bondFormOperator hG β P`: its operator on `ℓ²`.
* `CoreLean.WilsonLoop.UnitFormData.bondGammaOf hG β`, `UnitFormData.bondGamma hG`: the operator
  at `P = C`, and its instance at the form of the unit lattice.
* `CoreLean.WilsonLoop.UnitFormData.bondProj hG`: the projection `C_ℝ` on `ℓ²`.

## Main statements

* `CoreLean.WilsonLoop.bondQuadForm_comp_extendByZero`: `lieQuadForm` is the restriction of
  `bondQuadForm`.
* `CoreLean.WilsonLoop.UnitFormData.starGammaOf_eq_piCompress_bondGammaOf`,
  `UnitFormData.piLp_extend_starGammaOf`: `Γ_β` and its complex extension are the compressions of
  the operator on all the bonds; `UnitFormData.starGamma_eq_piCompress_bondGamma`,
  `UnitFormData.piLp_extend_starGamma`: so are `Γ` and its complex extension.
* `CoreLean.WilsonLoop.bondFormOperator_eq_adjoint_comp`: `A_{β, P} = P_ℝ^† A_{β, id} P_ℝ`;
  `bondFormOperator_add`, `bondFormOperator_sub`, `bondFormOperator_ofReal_smul`: it is linear in
  `β`.
* `CoreLean.WilsonLoop.UnitFormData.bondGammaOf_eq_adjoint_comp`: `Γ_β = C_ℝ^† A_β C_ℝ` in a real
  average; `UnitFormData.bondFormOperator_unitForm`: the operators of the terms of `eq:unit-form`;
  `UnitFormData.bondGamma_eq_adjoint_comp_of_J_eq_zero`: `Γ = C_ℝ^† (A_block + A_gauge) C_ℝ` at
  the current `0`.

## Implementation notes

`bondFormOperator` is the conjugate of the operator of the form by `WithLp.linearEquiv`, as
`starGammaOf` is; this is `LinearMap.withLpMap` (`WithLp.linearEquiv_symm_conj`).

## References

* Core (`BALABAN_CORE.tex`) `def:unit-walks`(iii), `def:unit-form`(ii)–(iii), `eq:unit-form`.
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

/-- **The form of a map which preserves the `𝔤`-valued forms is the form of `id` along its
compression**: `Re β(P B, P B) = Re β(P_ℝ B, P_ℝ B)`, `P_ℝ = proj ∘ P ∘ val` the compression of
`P` to the `𝔤`-valued `ℓ²` forms (`compressForm1L2`), when `P` maps the `𝔤`-valued forms to
`𝔤`-valued forms (`valForm1L2_compressForm1L2_of_mapsTo`). -/
theorem bondQuadForm_eq_comp_compressForm1L2 (β : LinearMap.BilinForm ℂ (Form1 N n))
    {P : Form1 N n →ₗ[ℂ] Form1 N n} (hP : ∀ f μ x, P (valForm1L2 hG n f) μ x ∈ G.lie) :
    bondQuadForm hG β P = (bondQuadForm hG β LinearMap.id).comp
      ((WithLp.linearEquiv 2 ℝ (Fin 4 × Site n → LieSpace hG)).toLinearMap ∘ₗ
        compressForm1L2 hG (P.restrictScalars ℝ) ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin 4 × Site n → LieSpace hG)).symm.toLinearMap) :=
  QuadraticMap.ext fun B ↦ congrArg (fun X ↦ (β X X).re)
    (valForm1L2_compressForm1L2_of_mapsTo (T := P.restrictScalars ℝ) hP (WithLp.toLp 2 B)).symm

theorem bondQuadForm_congr {β β' : LinearMap.BilinForm ℂ (Form1 N n)} (h : ∀ X, β X X = β' X X)
    (P : Form1 N n →ₗ[ℂ] Form1 N n) : bondQuadForm hG β P = bondQuadForm hG β' P :=
  LinearMap.BilinForm.reQuadForm_congr h _

theorem bondQuadForm_add (β β' : LinearMap.BilinForm ℂ (Form1 N n))
    (P : Form1 N n →ₗ[ℂ] Form1 N n) :
    bondQuadForm hG (β + β') P = bondQuadForm hG β P + bondQuadForm hG β' P :=
  LinearMap.BilinForm.reQuadForm_add _ _ _

theorem bondQuadForm_sub (β β' : LinearMap.BilinForm ℂ (Form1 N n))
    (P : Form1 N n →ₗ[ℂ] Form1 N n) :
    bondQuadForm hG (β - β') P = bondQuadForm hG β P - bondQuadForm hG β' P :=
  LinearMap.BilinForm.reQuadForm_sub _ _ _

theorem bondQuadForm_ofReal_smul (r : ℝ) (β : LinearMap.BilinForm ℂ (Form1 N n))
    (P : Form1 N n →ₗ[ℂ] Form1 N n) :
    bondQuadForm hG ((r : ℂ) • β) P = r • bondQuadForm hG β P :=
  LinearMap.BilinForm.reQuadForm_ofReal_smul _ _ _

/-! ### The operator of the form on `ℓ²` -/

variable [NeZero n]

variable (hG) in
/-- **The operator of `Re β(P B, P B)` on the `ℓ²` functions on all the bonds**: the operator of
`bondQuadForm hG β P` for the scalar product of `ℓ²` (`formOperator`, read on `ℓ²` through
`WithLp.linearEquiv`).  At `P = C` it is `Γ_β` on all the bonds (`UnitFormData.bondGammaOf`); for a
`P` which preserves the `𝔤`-valued forms it is `P_ℝ^† A_β P_ℝ`, `A_β` its value at `P = id`
(`bondFormOperator_eq_adjoint_comp`). -/
def bondFormOperator (β : LinearMap.BilinForm ℂ (Form1 N n)) (P : Form1 N n →ₗ[ℂ] Form1 N n) :
    Module.End ℝ (PiLp 2 fun _ : Fin 4 × Site n ↦ LieSpace hG) :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 × Site n → LieSpace hG)).symm.conj
    (formOperator (bondQuadForm hG β P))

/-- **The operator of the form is the operator of `id` between the compressions** (Core
`def:unit-walks`(iii): `Γ_β = C^* β C`): if `P` maps the `𝔤`-valued forms to `𝔤`-valued forms,
`A_{β, P} = P_ℝ^† A_{β, id} P_ℝ`, with the compression `P_ℝ = proj ∘ P ∘ val` of `P`
(`compressForm1L2`) and its adjoint on `ℓ²` (`bondQuadForm_eq_comp_compressForm1L2`,
`withLpMap_formOperator_comp`). -/
theorem bondFormOperator_eq_adjoint_comp (β : LinearMap.BilinForm ℂ (Form1 N n))
    {P : Form1 N n →ₗ[ℂ] Form1 N n} (hP : ∀ f μ x, P (valForm1L2 hG n f) μ x ∈ G.lie) :
    bondFormOperator hG β P =
      LinearMap.adjoint (compressForm1L2 hG (P.restrictScalars ℝ)) ∘ₗ
        bondFormOperator hG β LinearMap.id ∘ₗ compressForm1L2 hG (P.restrictScalars ℝ) := by
  rw [bondFormOperator, bondQuadForm_eq_comp_compressForm1L2 β hP, WithLp.linearEquiv_symm_conj,
    withLpMap_formOperator_comp]
  rfl

theorem bondFormOperator_congr {β β' : LinearMap.BilinForm ℂ (Form1 N n)}
    (h : ∀ X, β X X = β' X X) (P : Form1 N n →ₗ[ℂ] Form1 N n) :
    bondFormOperator hG β P = bondFormOperator hG β' P := by
  rw [bondFormOperator, bondFormOperator, bondQuadForm_congr h]

@[simp]
theorem bondFormOperator_flip (β : LinearMap.BilinForm ℂ (Form1 N n))
    (P : Form1 N n →ₗ[ℂ] Form1 N n) : bondFormOperator hG β.flip P = bondFormOperator hG β P :=
  bondFormOperator_congr (fun _ ↦ rfl) P

theorem bondFormOperator_add (β β' : LinearMap.BilinForm ℂ (Form1 N n))
    (P : Form1 N n →ₗ[ℂ] Form1 N n) :
    bondFormOperator hG (β + β') P = bondFormOperator hG β P + bondFormOperator hG β' P := by
  rw [bondFormOperator, bondQuadForm_add, formOperator_add, map_add]
  rfl

theorem bondFormOperator_sub (β β' : LinearMap.BilinForm ℂ (Form1 N n))
    (P : Form1 N n →ₗ[ℂ] Form1 N n) :
    bondFormOperator hG (β - β') P = bondFormOperator hG β P - bondFormOperator hG β' P := by
  rw [bondFormOperator, bondQuadForm_sub, formOperator_sub, map_sub]
  rfl

theorem bondFormOperator_ofReal_smul (r : ℝ) (β : LinearMap.BilinForm ℂ (Form1 N n))
    (P : Form1 N n →ₗ[ℂ] Form1 N n) :
    bondFormOperator hG ((r : ℂ) • β) P = r • bondFormOperator hG β P := by
  rw [bondFormOperator, bondQuadForm_ofReal_smul, formOperator_smul, map_smul]
  rfl

@[simp]
theorem bondFormOperator_zero (P : Form1 N n →ₗ[ℂ] Form1 N n) :
    bondFormOperator hG (0 : LinearMap.BilinForm ℂ (Form1 N n)) P = 0 := by
  rw [bondFormOperator, bondQuadForm, LinearMap.BilinForm.reQuadForm_zero, formOperator_zero,
    map_zero]

namespace UnitFormData

variable (hG) {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m)

/-- **The operator `Γ_β = C^* β C` on all the bonds**: the operator of the real quadratic form
`B ↦ Re β(C B, C B)` (`bondQuadForm`, `C = d.proj`) on the `ℓ²` functions on all the bonds of the
unit lattice.  The operator `Γ_β` on the star bonds is its compression
(`starGammaOf_eq_piCompress_bondGammaOf`). -/
def bondGammaOf (β : LinearMap.BilinForm ℂ (Form1 N (L * m))) :
    Module.End ℝ (PiLp 2 fun _ : Fin 4 × Site (L * m) ↦ LieSpace hG) :=
  bondFormOperator hG β d.proj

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
  rw [bondGammaOf, bondFormOperator, LinearEquiv.conj_conj_symm, ← formOperator_comp_extendByZero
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
  rw [starGammaOf_eq_piCompress_bondGammaOf, bondGammaOf, bondFormOperator,
    LinearEquiv.conj_conj_symm,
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

/-! ### `Γ_β = C_ℝ^† A_β C_ℝ` -/

variable (hG) in
/-- **The projection `C` on the `ℓ²` functions on all the bonds**: the compression
`C_ℝ = proj ∘ C ∘ val` of the projection `C` of the data (`proj`, `compressForm1L2`), which is `C`
itself on the `𝔤`-valued forms in a real average (`valForm1L2_bondProj`). -/
def bondProj : Module.End ℝ (PiLp 2 fun _ : Fin 4 × Site (L * m) ↦ LieSpace hG) :=
  compressForm1L2 hG (d.proj.restrictScalars ℝ)

/-- In a real average, `C_ℝ` is `C` on the `𝔤`-valued forms
(`IsRealUnitAverage.unitProj_apply_mem_lie`). -/
theorem valForm1L2_bondProj (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse)
    (f : PiLp 2 fun _ : Fin 4 × Site (L * m) ↦ LieSpace hG) :
    valForm1L2 hG (L * m) (d.bondProj hG f) = d.proj (valForm1L2 hG (L * m) f) :=
  valForm1L2_compressForm1L2_of_mapsTo (T := d.proj.restrictScalars ℝ)
    (fun f ↦ hV.unitProj_apply_mem_lie hG (valForm1L2_apply_mem f)) f

/-- **`Γ_β = C_ℝ^† A_β C_ℝ` on all the bonds** (Core `def:unit-walks`(iii): `Γ_β = C^* β C`): in
a real average, `C` maps the `𝔤`-valued forms to `𝔤`-valued forms, and `Γ_β` is the operator
`A_β` of `Re β(B, B)` (`bondFormOperator` at `P = id`) between the projection `C_ℝ` (`bondProj`)
and its adjoint on `ℓ²` (`bondFormOperator_eq_adjoint_comp`). -/
theorem bondGammaOf_eq_adjoint_comp (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse)
    (β : LinearMap.BilinForm ℂ (Form1 N (L * m))) :
    d.bondGammaOf hG β =
      LinearMap.adjoint (d.bondProj hG) ∘ₗ bondFormOperator hG β LinearMap.id ∘ₗ d.bondProj hG :=
  bondFormOperator_eq_adjoint_comp β fun f ↦ hV.unitProj_apply_mem_lie hG (valForm1L2_apply_mem f)

/-- **The operator of the form of the unit lattice is the combination of the operators of its
terms** (Core `eq:unit-form`): `A_{Δ, P} = A_{block, P} - 2 A_{current, P} + A_{gauge, P}` for the
three terms `⟨B, ((Q G_1 Q^*)^{-1} - 𝖺) B⟩`, `⟨H_1 h C̃^{(2)}(B), 𝐉⟩` and `𝐆^{(2)}(B)`
(`unitFormBlock`, `unitFormCurrent`, `unitGaugeForm`): the form of the unit lattice and the sum
`unitFormSum` of its terms have the same diagonal (`unitForm_apply`), and the operator is linear in
the form (`bondFormOperator_add`). -/
theorem bondFormOperator_unitForm [NeZero N] (P : Form1 N (L * m) →ₗ[ℂ] Form1 N (L * m)) :
    bondFormOperator hG (unitForm hG d) P =
      bondFormOperator hG (unitFormBlock hG d) P -
          (2 : ℝ) • bondFormOperator hG (unitFormCurrent hG d) P +
        bondFormOperator hG (unitGaugeForm L d.config d.gaugeSites) P := by
  rw [bondFormOperator_congr (β' := unitFormSum hG d) (fun X ↦ by rw [unitForm_apply]; ring),
    unitFormSum, bondFormOperator_add, bondFormOperator_sub, ← Complex.ofReal_ofNat,
    bondFormOperator_ofReal_smul]

/-- **The term of the current vanishes at the current `0`**: `⟨H_1 h C̃^{(2)}(B, B'), 𝐉⟩ = 0` at
`𝐉 = 0`. -/
theorem unitFormCurrent_eq_zero [NeZero N] (hJ : d.J = 0) : unitFormCurrent hG d = 0 :=
  LinearMap.ext₂ fun B B' ↦ by
    rw [unitFormCurrent_apply, hJ, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

/-- **`Γ = C_ℝ^† (A_block + A_gauge) C_ℝ` at the current `0`** (Core `eq:unit-form`,
`def:unit-walks`(iii)): in a real average and at `𝐉 = 0`, the term of the current vanishes
(`unitFormCurrent_eq_zero`), and `Γ` on all the bonds is the operator of the first and the third
terms of `eq:unit-form` between `C_ℝ` and its adjoint (`bondGammaOf_eq_adjoint_comp`,
`bondFormOperator_unitForm`). -/
theorem bondGamma_eq_adjoint_comp_of_J_eq_zero [NeZero N]
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse) (hJ : d.J = 0) :
    d.bondGamma hG = LinearMap.adjoint (d.bondProj hG) ∘ₗ
      (bondFormOperator hG (unitFormBlock hG d) LinearMap.id +
        bondFormOperator hG (unitGaugeForm L d.config d.gaugeSites) LinearMap.id) ∘ₗ
      d.bondProj hG := by
  rw [bondGamma, d.bondGammaOf_eq_adjoint_comp hV, bondFormOperator_unitForm,
    d.unitFormCurrent_eq_zero hJ, bondFormOperator_zero, smul_zero, sub_zero]

end UnitFormData

end CoreLean.WilsonLoop
