import CoreLean.WilsonLoop.Core.LevelBlockFormCosets
import CoreLean.WilsonLoop.Core.StarGammaFactor

/-!
# The operator of a bilinear form on the star bonds

The operator `Γ_β = Cᵀ ½(M_β + M_βᵀ) C` of `Core/StarGammaFactor.lean` is that of the quadratic
form `Re β(C B̃, C B̃)`.  The products of two insertions of the current (Supplement
`S-prop:current-terms`(d)) are forms which are not symmetric: exchanging the two fields exchanges
the order of the insertions.  Their operator is `O_β = Cᵀ M_β C`, not symmetrised.

## Main definitions

* `UnitFormData.starFormOperator`: `O_β`.

## Main statements

* `UnitFormData.inner_starFormOperator`: `⟪O_β x, y⟫ = Re β(C x, C y)`.
* `UnitFormData.starFormOperator_starRep`: the operator of a translated form is the translated
  operator.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(d); Core `def:unit-walks`(iii).
-/

open LinearMap (BilinForm)
open Finset
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup StraightExtension Lattices MultiscaleAverages

namespace UnitFormData

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  (d : UnitFormData N L m)

/-- **The operator `Cᵀ M_β C` on the star bonds** of a complex bilinear form `β` of the unit
lattice, not symmetrised: `⟪O_β x, y⟫ = Re β(C x, C y)` (`inner_starFormOperator`).  For a
symmetric `β` it is `Γ_β` (`starGammaOf_eq_adjoint_comp_of_isSymm`); for the ordered insertions
of two currents it keeps the two orders apart. -/
def starFormOperator (β : BilinForm ℂ (Form1 N (L * m))) :
    Module.End ℝ (PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) :=
  (lieFormProj hG d.proj d.sets.starBonds).adjoint ∘ₗ reFormL2Operator hG β ∘ₗ
    lieFormProj hG d.proj d.sets.starBonds

variable {hG d}

/-- `⟪O_β x, y⟫ = Re β(C x, C y)`, at data with a real invertible average. -/
theorem inner_starFormOperator (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse)
    (β : BilinForm ℂ (Form1 N (L * m)))
    (x y : PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) :
    ⟪d.starFormOperator hG β x, y⟫ =
      (β (d.proj (lieForm hG _ x.ofLp)) (d.proj (lieForm hG _ y.ofLp))).re := by
  have hP (B : d.sets.starBonds → LieSpace hG) (μ : Fin 4) (z : Site (L * m)) :
      d.proj (lieForm hG d.sets.starBonds B) μ z ∈ G.lie :=
    hV.unitProj_apply_mem_lie hG (lieForm_apply_mem B) μ z
  rw [starFormOperator, LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.comp_apply,
    inner_reFormL2Operator_apply, valForm1L2_lieFormProj hP, valForm1L2_lieFormProj hP]

variable [NeZero N] [NeZero m]

/-- **The operator of a translated form is the translated operator** (Supplement
`S-sec:symbols`): `O_{β'} T = T O_β` for the translation `T` of the star bonds, if the pull-back
of the forms along the translation carries `β'` to `β` and leaves the data invariant. -/
theorem starFormOperator_starRep (hS : d.sets.IsTranslationInvariant)
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse)
    (hVG : LatticeKappa.IsGField G d.config) {a : Site m}
    (ha : d.IsInvariant hG (LatticeSymm.translation a)) (hL : Odd L)
    {β β' : BilinForm ℂ (Form1 N (L * m))}
    (hβ : ∀ X X' : Form1 N (L * m),
      β' (((LatticeSymm.translation a).scale L).formPullback d.config X)
        (((LatticeSymm.translation a).scale L).formPullback d.config X') = β X X')
    {H : Type*} [AddCommGroup H] (φ : H →+ Site m) {g : Multiplicative H} (hg : φ g.toAdd = a)
    (f : PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) :
    d.starFormOperator hG β' (d.sets.starRep hS φ _ g f) =
      d.sets.starRep hS φ _ g (d.starFormOperator hG β f) := by
  have hu := d.sets.isUnitary_starRep hS φ (E := LieSpace hG)
  refine ext_inner_right ℝ fun y ↦ ?_
  obtain ⟨y, rfl⟩ : ∃ y', d.sets.starRep hS φ (LieSpace hG) g y' = y :=
    ⟨d.sets.starRep hS φ _ g⁻¹ y, by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]⟩
  rw [hu.inner_map_map, inner_starFormOperator hV, inner_starFormOperator hV,
    proj_lieForm_starRep hS hVG ha hL φ hg, proj_lieForm_starRep hS hVG ha hL φ hg, hβ]

end UnitFormData

end CoreLean.WilsonLoop
