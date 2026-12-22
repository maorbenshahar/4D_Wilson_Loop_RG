import CoreLean.WilsonLoop.Core.LayerRowsTranslation
import CoreLean.WilsonLoop.Core.LevelOperators
import CoreLean.WilsonLoop.Core.UnitBondGamma
import CoreLean.WilsonLoop.Core.UnitChartLatticeSymm

/-!
# The operator `Γ_β` on all the bonds commutes with the translations

Supplement `S-sec:symbols`, "Cosets": the operators of a step are covariant functions of the
background.  On all the bonds of the unit lattice, with no boundary, the operator
`Γ_β = C^* β C` (`UnitFormData.bondGammaOf`) commutes with the translations by `L a` of the
functions on the bonds whenever the data are invariant under the translation by `a` of the block
lattice and `β` is invariant under the pull-back along it
(`UnitFormData.bondGammaOf_commute_bondTranslationRep`): the pull-back of the forms along a
translation is the translation of the forms (`LatticeSymm.formPullback_translation`,
`valForm1L2_bondTranslationRep`), the projection `C` commutes with it
(`UnitFormData.proj_formPullback`), so the quadratic form `B ↦ Re β(C B, C B)` is invariant, and
its operator commutes with the translations, which preserve the pairing (`formOperator_map`).
This is the statement on the star bonds (`UnitFormData.starGammaOf_commute_starRep`) without the
compression.

## Main statements

* `CoreLean.WilsonLoop.valForm1L2_bondTranslationRep`: the translation of the `ℓ²` functions on the
  bonds, read as forms, is the pull-back along the translation.
* `CoreLean.WilsonLoop.UnitFormData.inner_bondGammaOf_toLp_eq_associated`: `⟪Γ_β B, B'⟫` is the
  polar form of `bondQuadForm`.
* `CoreLean.WilsonLoop.UnitFormData.bondQuadForm_bondTranslationRep`: the form
  `B ↦ Re β(C B, C B)` is invariant under the translations which fix the data and `β`.
* `CoreLean.WilsonLoop.UnitFormData.bondGammaOf_commute_bondTranslationRep`,
  `UnitFormData.bondGamma_commute_bondTranslationRep`: `Γ_β` and `Γ` on all the bonds commute with
  the translations which fix the data and `β`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets").
* Core (`BALABAN_CORE.tex`) `def:unit-walks`(iii), `def:grid-maps`(iii) (the transports of the
  forms), `lem:permuted-grid-maps`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- **The translation of the `ℓ²` functions on the bonds is the pull-back of the forms along the
translation** (Core `def:grid-maps`(iii), the transport of the `1`-forms by a translation;
`LatticeSymm.formPullback_translation`), at every configuration: for `φ g = s`,
the function `B(μ, s + ·)`, read as a form, is `(θ_s)^*_V` of the form of `B`. -/
theorem valForm1L2_bondTranslationRep {n : ℕ} {H : Type*} [AddCommGroup H] (φ : H →+ Site n)
    {g : Multiplicative H} {s : Site n} (hg : φ g.toAdd = s) (V : Config N n)
    (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    LieSpace.valForm1L2 hG n (bondTranslationRep φ hG g f) =
      (LatticeSymm.translation s).formPullback V (LieSpace.valForm1L2 hG n f) := by
  rw [LatticeSymm.formPullback_translation]
  funext μ x
  change _ = LieSpace.valForm1L2 hG n f μ (x - -s)
  rw [LieSpace.valForm1L2_apply, ofLp_bondTranslationRep_apply, LieSpace.valForm1L2_apply, hg,
    sub_neg_eq_add, add_comm]

namespace UnitFormData

variable [NeZero N] {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m)

omit [NeZero N] in
/-- **The form of `Γ_β` on all the bonds**: `⟪Γ_β B, B'⟫` is the polar form of
`B ↦ Re β(C B, C B)` (`bondQuadForm`). -/
theorem inner_bondGammaOf_toLp_eq_associated (β : LinearMap.BilinForm ℂ (Form1 N (L * m)))
    (x y : Fin 4 × Site (L * m) → LieSpace hG) :
    inner ℝ (d.bondGammaOf hG β (WithLp.toLp 2 x)) (WithLp.toLp 2 y) =
      QuadraticMap.associated (bondQuadForm hG β d.proj) x y := by
  rw [← fluctPairing_formOperator, fluctPairing_apply_eq_inner]
  rfl

variable [NeZero m] {d} {a : Site m} (hS : d.sets.IsTranslationInvariant) (hL : Odd L)
  (ha : d.IsInvariant hG (LatticeSymm.translation a))
include hS hL ha

/-- **The form `B ↦ Re β(C B, C B)` on all the bonds is invariant under the translations which fix
the data and `β`** (Supplement `S-sec:symbols`, "Cosets"; Core `lem:permuted-grid-maps`,
`def:grid-maps`(iii)): for `φ g = L a`, it takes the same value at `B` and at `B(μ, L a + ·)` (the
pull-back along the translation, `valForm1L2_bondTranslationRep`; `C` commutes with it,
`proj_formPullback`). -/
theorem bondQuadForm_bondTranslationRep {β : LinearMap.BilinForm ℂ (Form1 N (L * m))}
    (hβa : ∀ X X' : Form1 N (L * m),
      β (((LatticeSymm.translation a).scale L).formPullback d.config X)
        (((LatticeSymm.translation a).scale L).formPullback d.config X') = β X X')
    {H : Type*} [AddCommGroup H] (φ : H →+ Site (L * m)) {g : Multiplicative H}
    (hg : φ g.toAdd = scaleSite L a) (f : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    bondQuadForm hG β d.proj (bondTranslationRep φ hG g f).ofLp =
      bondQuadForm hG β d.proj f.ofLp := by
  rw [bondQuadForm_apply, bondQuadForm_apply, WithLp.toLp_ofLp, WithLp.toLp_ofLp,
    valForm1L2_bondTranslationRep φ hg d.config,
    show LatticeSymm.translation (scaleSite L a) = (LatticeSymm.translation a).scale L from rfl,
    proj_formPullback hL (isUnitAvgLogCovariant_translation _ _ a) rfl ha.act_config.symm
      (hS.imageBond_mem_coarse_iff a), hβa]

/-- **`Γ_β` on all the bonds commutes with the translations which fix the data and `β`**
(Supplement `S-sec:symbols`, "Cosets"; Core `lem:permuted-grid-maps`): for data invariant under the
translation by `a` of the block lattice and a form `β` invariant under the pull-back along it,
`Γ_β` commutes with the translation by `L a` of the `ℓ²` functions on the bonds.  Its form is
invariant (`bondQuadForm_bondTranslationRep`) and the translations preserve the pairing, so the
operator of the form commutes with them (`formOperator_map`).  Neither a real setting nor the
symmetry of `β` is needed. -/
theorem bondGammaOf_commute_bondTranslationRep {β : LinearMap.BilinForm ℂ (Form1 N (L * m))}
    (hβa : ∀ X X' : Form1 N (L * m),
      β (((LatticeSymm.translation a).scale L).formPullback d.config X)
        (((LatticeSymm.translation a).scale L).formPullback d.config X') = β X X')
    {H : Type*} [AddCommGroup H] (φ : H →+ Site (L * m)) {g : Multiplicative H}
    (hg : φ g.toAdd = scaleSite L a) :
    Commute (d.bondGammaOf hG β) (bondTranslationRep φ hG g) := by
  let e : (Fin 4 × Site (L * m) → LieSpace hG) ≃ₗ[ℝ] _ :=
    (WithLp.linearEquiv 2 ℝ _).symm ≪≫ₗ
      ((isUnitary_bondTranslationRep (φ := φ)).linearIsometryEquiv g).toLinearEquiv ≪≫ₗ
      WithLp.linearEquiv 2 ℝ _
  refine LinearMap.ext fun v ↦ congrArg (WithLp.toLp 2) (formOperator_map e (fun B B' ↦ ?_)
    (fun B ↦ bondQuadForm_bondTranslationRep hS hL ha hβa φ hg (WithLp.toLp 2 B)) v.ofLp)
  rw [fluctPairing_apply_eq_inner, fluctPairing_apply_eq_inner]
  exact isUnitary_bondTranslationRep.inner_map_map g _ _

/-- **`Γ` on all the bonds commutes with the translations which fix the data**
(`bondGammaOf_commute_bondTranslationRep` at the form of the data, invariant by
`IsInvariant.unitForm_formPullback`). -/
theorem bondGamma_commute_bondTranslationRep {H : Type*} [AddCommGroup H]
    (φ : H →+ Site (L * m)) {g : Multiplicative H} (hg : φ g.toAdd = scaleSite L a) :
    Commute (d.bondGamma hG) (bondTranslationRep φ hG g) :=
  bondGammaOf_commute_bondTranslationRep hS hL ha ha.unitForm_formPullback φ hg

end UnitFormData

end WilsonLoop

end CoreLean
