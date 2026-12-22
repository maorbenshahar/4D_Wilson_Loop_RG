import CoreLean.WilsonLoop.Core.LevelFormOperators
import CoreLean.WilsonLoop.Core.LevelNormalisationCovariance

/-!
# The map `C` of the star bonds of translated data

Supplement `S-sec:symbols` ("Cosets": "every operator above is a translation-covariant function of
the background"), for the map `C` of the star bonds (Core `def:unit-walks`(iii)), the projection
`C` of the data restricted to the `𝔤`-valued functions on the star bonds (`lieFormProj`).

The extension by zero along an equivariant injection commutes with the translations
(`GaugeGroup.LieSpace.extendL2_comp_translationL2`), and the compression of a projection which
commutes with a translation commutes with it (`compressForm1L2_comp_bondTranslationRep`).  So if
the projections `C, C'` of two data satisfy `C' (B(·, L t + ·)) = (C B)(·, L t + ·)`, the maps of
the star bonds satisfy `C' ∘ ρ(g) = σ(g) ∘ C`, `ρ` the translations of the star bonds by `L t`
and `σ` those of the bonds (`lieFormProj_comp_starRep`).  This holds for the data `d'` translated
from `d` by `t` (`UnitFormData.IsTranslate.proj_translateForm`; `proj_formPullback`).

On the torus, the data of a step at the translate of a fine configuration by the reading `ψ_0 g`
of a translation of `T^{(n+1)}` are the translate of the data by `ψ_{j+1} g`
(`ZeroCouplingSetting.isTranslate_levelUnitDataAt_translate`).

## Main statements

* `GaugeGroup.LieSpace.extendL2_comp_translationL2`: the extension by zero commutes with the
  translations.
* `lieFormProj_comp_starRep`: the maps of the star bonds of two projections commuting with a
  translation are intertwined by it.
* `UnitFormData.IsTranslate.proj_translateForm`: the projections of translated data commute with
  the translation.
* `ZeroCouplingSetting.isTranslate_levelUnitDataAt_translate`: the data of a step at a translated
  fine configuration.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets").
* Core `def:unit-walks`(iii), `def:unit-average`(iii), `lem:permuted-grid-maps`.
-/

open Function Representation

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The extension by zero along an injective equivariant map commutes with the translations**
of the `𝔤`-valued `ℓ²` functions (`Representation.extendByZero_comp_translation`). -/
theorem _root_.CoreLean.GaugeGroup.LieSpace.extendL2_comp_translationL2 {H κ ι : Type*}
    [AddCommGroup H] [AddAction H κ] [AddAction H ι] {f : κ → ι} (hfi : Injective f)
    (hf : ∀ (g : H) x, f (g +ᵥ x) = g +ᵥ f x) (g : Multiplicative H) :
    LieSpace.extendL2 hG f ∘ₗ translationL2 ℝ (LieSpace hG) H κ g =
      translationL2 ℝ (LieSpace hG) H ι g ∘ₗ LieSpace.extendL2 hG f :=
  LinearMap.ext fun F ↦ WithLp.ofLp_injective 2 <|
    LinearMap.congr_fun (extendByZero_comp_translation (k := ℝ) (V := LieSpace hG) hfi hf g) F.ofLp

/-- **The maps of the star bonds of two projections commuting with a translation are intertwined
by it** (Core `def:unit-walks`(iii); Supplement `S-sec:symbols`, "Cosets"): if
`C' (B(·, L φ g + ·)) = (C B)(·, L φ g + ·)` for all the `1`-forms `B`, then the maps of the star
bonds `C̃ = C ∘ ext` (`lieFormProj`) satisfy `C̃' ∘ ρ(g) = σ(g) ∘ C̃`, `ρ` the translations of the
star bonds by `L φ g` (`CoordinateSets.starRep`) and `σ` those of the bonds
(`bondTranslationRep`): the extension by zero commutes with the translations
(`GaugeGroup.LieSpace.extendL2_comp_translationL2`), and so do the compressions
(`compressForm1L2_comp_bondTranslationRep`). -/
theorem lieFormProj_comp_starRep {L m : ℕ} [NeZero m] [NeZero (L * m)] (S : CoordinateSets L m)
    (hS : S.IsTranslationInvariant) {H : Type*} [AddCommGroup H] (φ : H →+ Site m)
    {C C' : Form1 N (L * m) →ₗ[ℂ] Form1 N (L * m)} (g : Multiplicative H)
    (hC : ∀ B, C' (fun μ x ↦ B μ (scaleSite L (φ g.toAdd) + x)) =
      fun μ x ↦ C B μ (scaleSite L (φ g.toAdd) + x)) :
    lieFormProj hG C' S.starBonds ∘ₗ S.starRep hS φ (LieSpace hG) g =
      bondTranslationRep ((scaleSiteHom L).comp φ) hG g ∘ₗ lieFormProj hG C S.starBonds := by
  let := S.starAddAction hS φ
  let := bondAddAction ((scaleSiteHom L).comp φ)
  have he := LieSpace.extendL2_comp_translationL2 hG
    (f := ((↑) : S.starBonds → Fin 4 × Site (L * m))) Subtype.val_injective
    (fun g b ↦ Prod.ext rfl (add_comm _ _)) g
  have hc := compressForm1L2_comp_bondTranslationRep (hG := hG) (T := C.restrictScalars ℝ)
    (T' := C'.restrictScalars ℝ) ((scaleSiteHom L).comp φ) ((scaleSiteHom L).comp φ) g hC
  simp only [lieFormProj]
  rw [LinearMap.comp_assoc, show S.starRep hS φ (LieSpace hG) g =
    translationL2 ℝ (LieSpace hG) H S.starBonds g from rfl, he, ← LinearMap.comp_assoc]
  exact congrArg (· ∘ₗ _) hc

namespace UnitFormData

variable {hG} [NeZero N] {L m : ℕ} [NeZero m] [NeZero (L * m)] {d d' : UnitFormData N L m}
  {t : Site m}

/-- **The projections of translated data commute with the translation**
(`UnitFormData.proj_formPullback`): for the data `d'` translated from `d` by `t`,
`C' (B(·, L t + ·)) = (C B)(·, L t + ·)`, the pull-back along the translation by `L t` being the
translation of the forms (`LatticeSymm.formPullback_translation`). -/
theorem IsTranslate.proj_translateForm (hd : d.IsTranslate hG d' t)
    (hS : d.sets.IsTranslationInvariant) (hL : Odd L) (B : Form1 N (L * m)) :
    d'.proj (fun μ x ↦ B μ (scaleSite L t + x)) = fun μ x ↦ d.proj B μ (scaleSite L t + x) := by
  have h := proj_formPullback hL (isUnitAvgLogCovariant_translation _ _ t) hd.r_eq hd.config_eq
    (hd.imageBond_mem_coarse_iff hS) B
  have e (F : Form1 N (L * m)) : StraightExtension.translateForm (-scaleSite L t) F =
      fun μ x ↦ F μ (scaleSite L t + x) := by
    funext μ x
    rw [StraightExtension.translateForm_apply, sub_neg_eq_add, add_comm]
  rw [show (LatticeSymm.translation t).scale L = LatticeSymm.translation (scaleSite L t) from rfl,
    LatticeSymm.formPullback_translation] at h
  simpa only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, e] using h

end UnitFormData

namespace ZeroCouplingSetting

variable [NeZero N] [CompactSpace G.carrier] {L : ℕ} (P : ZeroCouplingSetting G L)

/-- **The data of a step at a translated fine configuration are the translate of the data**
(Supplement `S-sec:symbols`, "Cosets"): for a fine configuration `V` with values in `G`, read on
the lattice `T^{(0)}` of the tower, and a translation `g` of `T^{(n+1)}`, the data of the step
`j + 1` at `θ_{-ψ_0 g} V` are the translate by `ψ_{j+1} g` of the data at `V`: the translate is
the lift of the translation by `ψ_{j+1} g` (`towerConfig_translate_fineTranslationHom`,
`translate_neg_fineTranslationHom_eq_act`), at which the data are translated
(`isTranslate_torusUnitData_liftTranslation`). -/
theorem isTranslate_levelUnitDataAt_translate (n m j : ℕ) (hj : j ≤ n)
    (g : Site ((P.chainScales n m).cellNum (n + 1))) {V : Config N (P.levelSize n m 0)}
    (hV : LatticeKappa.IsGField G V) :
    (P.levelUnitDataAt n m j hj V).IsTranslate G.lieInput_of_compactSpace
      (P.levelUnitDataAt n m j hj (StraightExtension.translate V (-P.towerTranslationHom n m 0 g)))
      (P.levelTranslationHom n m j g) := by
  set U := V.cast (P.chainScales n m).size_eq_nn.symm
  have hVU : V = P.towerConfig n m U := by
    rw [towerConfig, Config.cast_cast, Config.cast_rfl]
  have hT : StraightExtension.translate V (-P.towerTranslationHom n m 0 g) =
      P.towerConfig n m (StraightExtension.translate U (-P.fineTranslationHom n m g)) := by
    rw [hVU, ← map_neg, ← map_neg, towerConfig_translate_fineTranslationHom]
  rw [hT, levelUnitDataAt_towerConfig, P.translate_neg_fineTranslationHom_eq_act n m ⟨j, by omega⟩]
  exact isTranslate_torusUnitData_liftTranslation G.lieInput_of_compactSpace P.isLogRadius
    ((LatticeKappa.isGField_cast _).2 hV) _

end ZeroCouplingSetting

end CoreLean.WilsonLoop
