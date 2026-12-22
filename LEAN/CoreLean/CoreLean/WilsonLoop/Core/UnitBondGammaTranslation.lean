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
its operator commutes with the unitary translations
(`Representation.IsUnitary.commute_of_inner_map_map`).  This is the statement on the star bonds
(`UnitFormData.starGammaOf_commute_starRep`) without the compression.

## Main statements

* `CoreLean.WilsonLoop.valForm1L2_bondTranslationRep`: the translation of the `ℓ²` functions on the
  bonds, read as forms, is the pull-back along the translation.
* `CoreLean.WilsonLoop.UnitFormData.inner_bondGammaOf_toLp_eq_associated`: `⟪Γ_β B, B'⟫` is the
  polar form of `bondQuadForm`.
* `CoreLean.WilsonLoop.UnitFormData.bondGammaOf_commute_bondTranslationRep`: `Γ_β` on all the bonds
  commutes with the translations which fix the data and `β`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets").
* Core (`BALABAN_CORE.tex`) `def:unit-walks`(iii), `lem:permuted-grid-maps`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- **The translation of the `ℓ²` functions on the bonds is the pull-back of the forms along the
translation** (`LatticeSymm.formPullback_translation`), at every configuration: for `φ g = s`,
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
the data and `β`**: for `φ g = L a`, it takes the same value at `B` and at `B(μ, L a + ·)` (the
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
invariant (`bondQuadForm_bondTranslationRep`, `inner_bondGammaOf_toLp_eq_associated`) and the
translations are unitary.  Neither a real setting nor the symmetry of `β` is needed. -/
theorem bondGammaOf_commute_bondTranslationRep {β : LinearMap.BilinForm ℂ (Form1 N (L * m))}
    (hβa : ∀ X X' : Form1 N (L * m),
      β (((LatticeSymm.translation a).scale L).formPullback d.config X)
        (((LatticeSymm.translation a).scale L).formPullback d.config X') = β X X')
    {H : Type*} [AddCommGroup H] (φ : H →+ Site (L * m)) {g : Multiplicative H}
    (hg : φ g.toAdd = scaleSite L a) :
    Commute (d.bondGammaOf hG β) (bondTranslationRep φ hG g) := by
  let τ : (Fin 4 × Site (L * m) → LieSpace hG) →ₗ[ℝ] Fin 4 × Site (L * m) → LieSpace hG :=
    (WithLp.linearEquiv 2 ℝ _).toLinearMap ∘ₗ bondTranslationRep φ hG g ∘ₗ
      (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap
  have hQ : (bondQuadForm hG β d.proj).comp τ = bondQuadForm hG β d.proj :=
    QuadraticMap.ext fun x ↦ bondQuadForm_bondTranslationRep hS hL ha hβa φ hg (WithLp.toLp 2 x)
  refine isUnitary_bondTranslationRep.commute_of_inner_map_map fun v w ↦ ?_
  obtain ⟨x, rfl⟩ : ∃ x, WithLp.toLp 2 x = v := ⟨v.ofLp, WithLp.toLp_ofLp 2 v⟩
  obtain ⟨y, rfl⟩ : ∃ y, WithLp.toLp 2 y = w := ⟨w.ofLp, WithLp.toLp_ofLp 2 w⟩
  have hx : bondTranslationRep φ hG g (WithLp.toLp 2 x) = WithLp.toLp 2 (τ x) := rfl
  have hy : bondTranslationRep φ hG g (WithLp.toLp 2 y) = WithLp.toLp 2 (τ y) := rfl
  rw [hx, hy, inner_bondGammaOf_toLp_eq_associated, inner_bondGammaOf_toLp_eq_associated]
  conv_rhs => rw [← hQ]
  rw [QuadraticMap.associated_comp, LinearMap.compl₁₂_apply]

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
