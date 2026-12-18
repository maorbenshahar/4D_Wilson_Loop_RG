import CoreLean.WilsonLoop.Core.BlochNormalisation
import CoreLean.WilsonLoop.Core.TorusStepFormTranslation
import CoreLean.WilsonLoop.Core.UnitChartLatticeSymm
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochGaussianIsometry

/-!
# The restrictions of `log Z` to the Bloch blocks are invariant under the translations

Supplement `S-sec:symbols` ("Cosets"), Step 2 of `S-prop:one-loop-window`: the restrictions
`log Z_O = -log |det (L q)_O| + log ∫_{X_O} e^{-⟨B̃, Γ_O B̃⟩/2} dB̃` of `log Z`
(`UnitFormData.blochLogNormalisation`) to the Bloch blocks of the translations `T_p` agree at data
`d`, `d'` whose averages are related by a translation `t` of the block lattice, `V' = θ_{L t} V`,
with the same radius and the form of `d'` the pull-back of that of `d`
(`UnitFormData.blochLogNormalisation_translation`):

* the pull-backs along the translation of the `ℓ²` functions on the coarse bonds and on the star
  bonds (`LatticeSymm.lieFormPullbackL2`, plain translations: the weights are trivial) commute with
  `T_p`, translations commuting with each other
  (`CoordinateSets.isKerIntertwining_lieFormPullbackL2_coarse`, `..._starBonds`);
* they conjugate the maps of the central bonds and the forms `Γ` of the two data
  (`UnitFormData.centralMap_lieFormPullbackL2_translation`,
  `UnitFormData.starGammaOf_lieFormPullbackL2`), so the determinants of the blocks have equal
  absolute values and the Gaussian integrals of the blocks agree
  (`Representation.abs_det_blochBlockMap_of_apply_eq`,
  `Representation.blochGaussianIntegral_of_apply_eq`).

On the torus the data of a step at `U` and at the pull-back of `U` along the lift of a translation
of `T^{(n+1)}` are so related: the average is the pull-back (`config_torusUnitData_act`) and so is
the form, at every configuration in the domain of the form
(`unitForm_torusUnitData_liftTranslation`: the operators of the pairs are carried by the
translations of the fine lattice with no condition at the moved configuration,
`transport_torusUnitData_translate`).  Hence
`blochLogNormalisation_torusUnitData_liftTranslation`, the invariance on which the restrictions of
`log Z^{(j)}` to the cosets rest (`ZeroCouplingSetting.levelBlochLogNormalisation_liftTranslate`).

## Main statements

* `CoreLean.WilsonLoop.UnitFormData.blochLogNormalisation_translation`.
* `CoreLean.WilsonLoop.unitForm_torusUnitData_liftTranslation`,
  `CoreLean.WilsonLoop.blochLogNormalisation_torusUnitData_liftTranslation`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:one-loop-window` (Step 2).
* Core `def:unit-form`, `def:unit-average`, `def:grid-maps`(iii), `lem:permuted-grid-maps`.
-/

open Representation

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup

/-! ### The translations commute with `T_p` -/

namespace CoordinateSets

variable {L m : ℕ} [NeZero m] {S S' : CoordinateSets L m}

/-- **The translations preserve the star bonds** of translation invariant sets: the image of a
bond `b` of the unit lattice under the translation by `L a` is a star bond iff `b` is. -/
theorem IsTranslationInvariant.imageBond_mem_starBonds_iff (hS : S.IsTranslationInvariant)
    (a : Site m) (b : Fin 4 × Site (L * m)) :
    ((LatticeSymm.translation a).scale L).imageBond b ∈ S.starBonds ↔ b ∈ S.starBonds := by
  rw [LatticeSymm.scale_translation, LatticeSymm.imageBond_translation, hS.add_mem_starBonds_iff]

variable (hS : S.IsTranslationInvariant) (hS' : S'.IsTranslationInvariant) {H : Type*}
  [AddCommGroup H] (φ : H →+ Site m) (ψ₀ : AddChar H ℂ) {G : GaugeGroup N} (hG : G.LieInput)

omit [NeZero m] in
/-- **The pull-back along a translation of the `ℓ²` functions on the coarse bonds commutes with
`T_p`**: it is the translation of the functions (`LatticeSymm.pullbackWeight_translation`), and
translations commute. -/
theorem isKerIntertwining_lieFormPullbackL2_coarse {V : Config N m}
    (hV : LatticeKappa.IsGField G V) (t : Site m)
    (hT : ∀ c, (LatticeSymm.translation t).imageBond c ∈ S.coarse ↔ c ∈ S'.coarse) :
    (S.coarseRep hS φ (LieSpace hG)).IsKerIntertwining (S'.coarseRep hS' φ (LieSpace hG)) ψ₀
      ((LatticeSymm.translation t).lieFormPullbackL2 hG hV S.coarse S'.coarse
        hT).toLinearEquiv := by
  let := S.coarseAddAction hS φ
  let := S'.coarseAddAction hS' φ
  have he (g : H) (c : S'.coarse) : (LatticeSymm.translation t).bondPermOn _ _ hT (g +ᵥ c) =
      g +ᵥ (LatticeSymm.translation t).bondPermOn _ _ hT c := by
    refine Subtype.ext ?_
    change (LatticeSymm.translation t).imageBond (c.1.1, c.1.2 + φ g) =
      (((LatticeSymm.translation t).imageBond c.1).1,
        ((LatticeSymm.translation t).imageBond c.1).2 + φ g)
    rw [LatticeSymm.imageBond_translation, LatticeSymm.imageBond_translation]
    exact Prod.ext rfl (add_right_comm _ _ _)
  exact isIntertwiningMap_translationL2_piLpCongr (𝕜 := ℝ) (V := LieSpace hG) (W := LieSpace hG)
    (ι := S.coarse) (ι' := S'.coarse) ψ₀.ker.subtype.toMultiplicative
    (e := ((LatticeSymm.translation t).bondPermOn _ _ hT).symm)
    (w := fun b ↦ (LatticeSymm.translation t).pullbackWeight hG hV b) (fun _ _ ↦ he _ _)
    fun _ _ ↦ by simp only [LatticeSymm.pullbackWeight_translation]

/-- **The pull-back along a translation of the `ℓ²` functions on the star bonds commutes with
`T_p`**: it is the translation of the functions by `L t` (`LatticeSymm.pullbackWeight_translation`),
and translations commute. -/
theorem isKerIntertwining_lieFormPullbackL2_starBonds [NeZero (L * m)] {V : Config N (L * m)}
    (hV : LatticeKappa.IsGField G V) (t : Site m)
    (hT : ∀ b, ((LatticeSymm.translation t).scale L).imageBond b ∈ S.starBonds ↔
      b ∈ S'.starBonds) :
    (S.starRep hS φ (LieSpace hG)).IsKerIntertwining (S'.starRep hS' φ (LieSpace hG)) ψ₀
      (((LatticeSymm.translation t).scale L).lieFormPullbackL2 hG hV S.starBonds S'.starBonds
        hT).toLinearEquiv := by
  let := S.starAddAction hS φ
  let := S'.starAddAction hS' φ
  have he (g : H) (b : S'.starBonds) :
      ((LatticeSymm.translation t).scale L).bondPermOn _ _ hT (g +ᵥ b) =
        g +ᵥ ((LatticeSymm.translation t).scale L).bondPermOn _ _ hT b := by
    refine Subtype.ext ?_
    change ((LatticeSymm.translation t).scale L).imageBond (b.1.1, b.1.2 + scaleSite L (φ g)) =
      ((((LatticeSymm.translation t).scale L).imageBond b.1).1,
        (((LatticeSymm.translation t).scale L).imageBond b.1).2 + scaleSite L (φ g))
    rw [LatticeSymm.scale_translation, LatticeSymm.imageBond_translation,
      LatticeSymm.imageBond_translation]
    exact Prod.ext rfl (add_right_comm _ _ _)
  exact isIntertwiningMap_translationL2_piLpCongr (𝕜 := ℝ) (V := LieSpace hG) (W := LieSpace hG)
    (ι := S.starBonds) (ι' := S'.starBonds) ψ₀.ker.subtype.toMultiplicative
    (e := (((LatticeSymm.translation t).scale L).bondPermOn _ _ hT).symm)
    (w := fun b ↦ ((LatticeSymm.translation t).scale L).pullbackWeight hG hV b)
    (fun _ _ ↦ he _ _) fun _ _ ↦ by
      simp only [LatticeSymm.scale_translation, LatticeSymm.pullbackWeight_translation]

end CoordinateSets

/-! ### The restrictions of `log Z` at data related by a translation -/

namespace UnitFormData

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero m] [NeZero (L * m)]
  {d d' : UnitFormData N L m} (hS : d.sets.IsTranslationInvariant)
  (hS' : d'.sets.IsTranslationInvariant) {H : Type*} [AddCommGroup H] [Fintype H]
  (φ : H →+ Site m) (ψ₀ : AddChar H ℂ)

/-- **The restrictions of `log Z` to the Bloch blocks agree at data related by a translation**
(Supplement `S-sec:symbols`, "Cosets"; Step 2 of `S-prop:one-loop-window`): for blocks of an odd
side `L`, if the average of `d'` is the translate by `L t` of that of `d` (`k = θ_t.scale L`), a
gauge field with values in `G` whose loops lie strictly inside the ball, the two data have the
same radius, the sets of `d'` are the pre-images of those of `d`, and the form of `d'` is the
pull-back of that of `d`, then `log Z_O(d') = log Z_O(d)` for every block `O`.  The pull-backs of
the `ℓ²` functions on the coarse and on the star bonds commute with `T_p` and conjugate the maps
of the central bonds and the forms `Γ` of the two data
(`centralMap_lieFormPullbackL2_translation`, `starGammaOf_lieFormPullbackL2`). -/
theorem blochLogNormalisation_translation (hr : G.IsLogRadius d.r) (hL : Odd L)
    (hV : LatticeKappa.IsGField G d.config) (hl : d.config.AvgLoopsLtIn d.r L) {t : Site m}
    (hrr : d'.r = d.r)
    (hcfg : d'.config = AverageHolo.act ((LatticeSymm.translation t).scale L).bond d.config)
    (hT' : ∀ c, (LatticeSymm.translation t).imageBond c ∈ d.sets.coarse ↔ c ∈ d'.sets.coarse)
    (hTs : ∀ b, ((LatticeSymm.translation t).scale L).imageBond b ∈ d.sets.starBonds ↔
      b ∈ d'.sets.starBonds)
    (hform : ∀ X X' : Form1 N (L * m),
      unitForm hG d' (((LatticeSymm.translation t).scale L).formPullback d.config X)
        (((LatticeSymm.translation t).scale L).formPullback d.config X') = unitForm hG d X X')
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    d'.blochLogNormalisation hG hS' φ ψ₀ O = d.blochLogNormalisation hG hS φ ψ₀ O := by
  have hVc := hV.blockAverage hG hr
  have hc := d.sets.isUnitary_coarseRep hS φ (E := LieSpace hG)
  have hc' := d'.sets.isUnitary_coarseRep hS' φ (E := LieSpace hG)
  have hs := d.sets.isUnitary_starRep hS φ (E := LieSpace hG)
  have hs' := d'.sets.isUnitary_starRep hS' φ (E := LieSpace hG)
  have hPc := CoordinateSets.isKerIntertwining_lieFormPullbackL2_coarse hS hS' φ ψ₀ hG hVc t hT'
  have hdet := abs_det_blochBlockMap_of_apply_eq (f' := d'.centralMap hG) _ _ hPc hPc hc hc'
    (centralMap_lieFormPullbackL2_translation hG hr hL hV hl hrr hcfg hT') O
  have hint := blochGaussianIntegral_of_apply_eq (A' := d'.starGamma hG) _
    (CoordinateSets.isKerIntertwining_lieFormPullbackL2_starBonds hS hS' φ ψ₀ hG hV t hTs) hs hs'
    (starGammaOf_lieFormPullbackL2 hG hr hL hV hl hrr hcfg hT' hTs hform) O
  exact congrArg₂ (fun a b ↦ -Real.log a + Real.log b) hdet hint

end UnitFormData

/-! ### The data of the torus at the lift of a translation -/

section Torus

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {r : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k} [CompactSpace G.carrier]
  (hr : G.IsLogRadius r)

omit [NeZero N] [CompactSpace G.carrier] in
/-- The coordinate sets of the torus data are those of the step of the torus sequence, whatever
the configuration. -/
theorem sets_torusUnitData (U : Config N S.size) :
    (torusUnitData hG S e he R r n hn U).sets =
      (DomainSeq.torus S e he R (n + 1) hn).stepCoordinateSets n hn :=
  rfl

include hr in
/-- **The form of the torus data is carried by the lifts of the translations of `T^{(n+1)}`**
(Core `def:unit-form`, `lem:permuted-grid-maps`; Supplement `S-sec:symbols`, "Cosets": "every
operator above is a translation-covariant function of the background"): at a gauge field `U` with
values in `G` at which the loops of `V = V^{(n)}(U)` lie strictly inside the ball and the
transports read by the form are means, for the lift `ĥ` of the translation by `b`,
`Δ^{(n)}_{ĥU}(k^*_V X, k^*_V X') = Δ^{(n)}_U(X, X')`, `k = θ_b.scale L`.  Unlike the other
symmetries (`unitForm_torusUnitData_act`), nothing is assumed at `ĥU`: the operators of the pairs
are carried by the translations of the fine lattice at every configuration
(`transport_torusUnitData_translate`; `unitForm_torusUnitData_act_of_transport`). -/
theorem unitForm_torusUnitData_liftTranslation {U : Config N S.size}
    (hU : LatticeKappa.IsGField G U)
    (hl : (torusUnitData hG S e he R r n hn U).config.AvgLoopsLtIn r S.L)
    (hd : (torusUnitData hG S e he R r n hn U).HasMeanTransports) (b : Site (S.cellNum (n + 1)))
    (X X' : Form1 N (S.L * S.cellNum (n + 1))) :
    unitForm hG (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm
          (LatticeSymm.translation b : LatticeSymm (S.cellNum (n + 1)))).bond U))
        (((LatticeSymm.translation b).scale S.L).formPullback
          (torusUnitData hG S e he R r n hn U).config X)
        (((LatticeSymm.translation b).scale S.L).formPullback
          (torusUnitData hG S e he R r n hn U).config X') =
      unitForm hG (torusUnitData hG S e he R r n hn U) X X' := by
  have ht := transport_torusUnitData_translate hG r
    (isoData_torusFineSymm_translation S e he R n hn b)
    (translate_shift_inv_torusFineSymm_translation_eq_act b U)
  rw [← torusFinePullback_translation b U, ← torusLayerPullback_translation (r := r) b U] at ht
  exact unitForm_torusUnitData_act_of_transport hG hr hU hl hd _ ht X X'

include hr in
/-- **The restrictions of `log Z` to the Bloch blocks are invariant under the lifts of the
translations of `T^{(n+1)}`** (Supplement `S-sec:symbols`, "Cosets"; Step 2 of
`S-prop:one-loop-window`): at a gauge field `U` with values in `G` at which the loops of
`V^{(n)}(U)` lie strictly inside the ball and the transports read by the form are means, the
restrictions of `log Z` at `ĥU`, `ĥ` the lift of the translation by `b`, are those at `U`.  The
data at `ĥU` have the translated average (`config_torusUnitData_act`), the same sets, and the
pulled-back form (`unitForm_torusUnitData_liftTranslation`), so
`UnitFormData.blochLogNormalisation_translation` applies. -/
theorem blochLogNormalisation_torusUnitData_liftTranslation {U : Config N S.size}
    (hU : LatticeKappa.IsGField G U)
    (hl : (torusUnitData hG S e he R r n hn U).config.AvgLoopsLtIn r S.L)
    (hd : (torusUnitData hG S e he R r n hn U).HasMeanTransports) (b : Site (S.cellNum (n + 1)))
    {H : Type*} [AddCommGroup H] [Fintype H] (φ : H →+ Site (S.cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (hS : (torusUnitData hG S e he R r n hn U).sets.IsTranslationInvariant)
    (hS' : (torusUnitData hG S e he R r n hn
      (AverageHolo.act ((S.cells (n + 1) hn).liftSymm
          (LatticeSymm.translation b : LatticeSymm (S.cellNum (n + 1)))).bond U)).sets
        |>.IsTranslationInvariant)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm
          (LatticeSymm.translation b : LatticeSymm (S.cellNum (n + 1)))).bond U)
      ).blochLogNormalisation hG hS' φ ψ₀ O =
      (torusUnitData hG S e he R r n hn U).blochLogNormalisation hG hS φ ψ₀ O :=
  UnitFormData.blochLogNormalisation_translation hG hS hS' φ ψ₀ hr S.odd_L
    (isGField_config_torusUnitData hG hr hU) hl
    ((r_torusUnitData hG _).trans (r_torusUnitData hG U).symm)
    (config_torusUnitData_act hG hr hU (LatticeSymm.translation b))
    (fun c ↦ by rw [hS.imageBond_mem_coarse_iff, sets_torusUnitData, sets_torusUnitData])
    (fun c ↦ by rw [hS.imageBond_mem_starBonds_iff, sets_torusUnitData, sets_torusUnitData])
    (unitForm_torusUnitData_liftTranslation hG hr hU hl hd b) O

end Torus

end WilsonLoop

end CoreLean
