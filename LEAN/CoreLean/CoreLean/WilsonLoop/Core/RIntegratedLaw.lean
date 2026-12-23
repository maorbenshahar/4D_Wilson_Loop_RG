import CoreLean.WilsonLoop.Core.BoxWeightLocality
import CoreLean.WilsonLoop.Core.RIntegratedFields
import CoreLean.WilsonLoop.Core.RLabelVariables
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiWithDensity
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ProdProdProdComm
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.WithDensityMap
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiComp

/-!
# The law of the old fields over the fields of the new term

The part `(𝒳, 𝒳₁)` of the operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:r-operation`) on a term `τ_t`, the old fields of the first class `𝒳₁` integrated out, has the
fields `y` of `Core/RIntegratedFields.lean`; over `y` and the coordinates `β` of the integrals
`𝐓'_n(X)`, `X ∈ 𝒳₁`, lies the old field `oldPoint y β` of `τ_t`.  If these integrals are changes of
variables (`eq:stage-jacobian`), the reference measure of the fields `y`, times that of the
coordinates with the product `J` of the densities, is carried by `(y, β) ↦ oldPoint y β` to the
measure of `τ_t` on the fields whose parts near the components of the first class lie in the sets of
the changes of variables.  It is the part of the identity of the measures (`lem:r-integrals`) which
the integrals of `thm:r-operation`(v) add: the boxes are treated by `lem:box-slice`.

## Main definitions

* `DensityTerm.ComponentForm.fieldLaw`: the laws of the variables of the new field `V_n`.
* `DensityTerm.ComponentForm.firstSplit`: the fields of `τ_t`, split into those near the components
  of the first class and the rest.

## Main statements

* `DensityTerm.ComponentForm.ROperationData.measurePreserving_rBlock_comp`: on a family of bonds
  with variables, off the boxes of the second class, the new field `V_n` is Haar distributed and
  independent of the kept old fields.
* `DensityTerm.ComponentForm.ROperationData.map_oldPoint`: the law of the old fields.
* `DensityTerm.ComponentForm.ROperationData.ae_ae_oldPoint`: what holds at almost every field of
  `τ_t` holds at almost every old field over almost every field of the new term.

## Implementation notes

`ρ.treated` and `ρ.first` are `𝒳` and `𝒳₁`.  The variables of `V_n` in the new term are indexed by
`Label.RChoice.FieldIndex` (`Core/RLabelVariables.lean`).  The bonds of the components of the first
class off their boxes and the far Haar distributed bonds are different bonds with variables off the
boxes of the second class (`readBond`), which gives the independence of the arguments of the
integrals (`measurePreserving_lawArgs`).

## References

* Core, `def:r-operation`, `lem:r-integrals`, `lem:stage-coordinates`(iii), `eq:stage-jacobian`,
  `thm:r-operation`(v), `def:density`(iv).
-/

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm

variable {t : DensityTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  {hL : 28 ≤ C.L} {ρ : t.label.RChoice}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)}

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

/-- The new label of the operation. -/
local notation "ℓ⁺" => Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

variable (P hL ρ r) in
/-- The laws of the variables of the new field `V_n`: the Haar measure off the sets `G_r` of the
boxes of the second class, and the Dirac mass at `1` on these sets. -/
def fieldLaw : ρ.FieldIndex P hL → Measure G.carrier :=
  Sum.elim (fun _ ↦ haar G) fun b ↦
    if b.2.1 ∈ t.label.boxGaugeTreeAt P b.1 (r b.1) then .dirac 1 else haar G

instance (i : ρ.FieldIndex P hL) : IsProbabilityMeasure (fieldLaw (G := G) P hL ρ r i) := by
  rcases i with i | i
  · exact inferInstanceAs (IsProbabilityMeasure (haar G))
  · rw [fieldLaw, Sum.elim_inr]
    split_ifs <;> infer_instance

/-- The variables of the new field `V_n` are independent, with the laws `fieldLaw`. -/
theorem measurePreserving_fieldLaw :
    MeasurePreserving (fun q : (ℓ⁺.haarBonds → G.carrier) ×
        (∀ Y : ℓ⁺.largeComponents, ρ.fieldBonds P Y → G.carrier) ↦
        (Sum.elim q.1 fun b ↦ q.2 b.1 b.2 : ρ.FieldIndex P hL → G.carrier))
      ((Measure.pi fun _ ↦ haar G).prod (Measure.pi fun Y ↦
        Measure.piDiracOn {b | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} 1 (haar G)))
      (Measure.pi (fieldLaw P hL ρ r)) := by
  have hY (Y : ℓ⁺.largeComponents) :
      Measure.piDiracOn {b : ρ.fieldBonds P Y | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} 1
        (haar G) = Measure.pi fun b : ρ.fieldBonds P Y ↦ fieldLaw P hL ρ r (.inr ⟨Y, b⟩) :=
    Measure.piDiracOn_eq_pi_of _ _ _ (fun b hb ↦ ite_eq_left hb) fun b hb ↦ ite_eq_right hb
  simp_rw [hY]
  have h := (measurePreserving_sumPiEquivProdPi_symm (fieldLaw (G := G) P hL ρ r)).comp
    ((MeasurePreserving.id _).prod (measurePreserving_piCurry
      (fun (Y : ℓ⁺.largeComponents) (b : ρ.fieldBonds P Y) ↦
        fieldLaw (G := G) P hL ρ r (.inr ⟨Y, b⟩))).symm)
  convert h using 1
  · funext q i
    rcases i <;> rfl
  · rfl

namespace ROperationData

variable (D : f.ROperationData P)

/-- On a bond with a variable the new field `V_n` is this variable. -/
theorem rBlock_eq (y : f.RSpace P hL ρ) {b : Fin 4 × Site (C.cellNum n)}
    (hb : ρ.IsFieldBond P hL b) : D.rBlock y b.1 b.2 =
      (Sum.elim y.1 fun b ↦ (y.2 b.1).2 b.2 : ρ.FieldIndex P hL → G.carrier)
        (Label.RChoice.fieldIndex hb) := by
  unfold Label.RChoice.fieldIndex
  split_ifs with h
  · exact GField.glue_of_mem h
  · exact (GField.glue_of_notMem h).trans (rRest_of_mem y.2 _ (hb.resolve_left h).choose_spec)

/-- **The new field `V_n` on a family of bonds**, together with the old fields of the components
which the new label keeps: on a family `κ` of different bonds on which `V_n` is a variable, none in
the box of a component of the second class, the new field is independent of the kept old fields and
Haar distributed. -/
theorem measurePreserving_rBlock_comp {K : Type*} [Fintype K] {κ : K → Fin 4 × Site (C.cellNum n)}
    (hκ : κ.Injective) (h : ∀ k, ρ.IsFieldBond P hL (κ k))
    (hbox : ∀ k, ∀ Y ∈ ρ.treated \ ρ.first, κ k ∉ t.label.treatedBoxBonds P Y) :
    MeasurePreserving (fun y : f.RSpace P hL ρ ↦
        ((fun k ↦ D.rBlock y (κ k).1 (κ k).2), fun Y ↦ (y.2 Y).1)) (f.rRefMeasure P hL ρ r)
      ((Measure.pi fun _ ↦ haar G).prod
        (Measure.pi fun Y : ℓ⁺.largeComponents ↦ f.τ Y)) := by
  have he : Function.Injective fun k ↦ Label.RChoice.fieldIndex (h k) := fun k k' hk ↦ hκ <| by
    simpa using congrArg Label.RChoice.FieldIndex.bond hk
  have hlaw (k : K) : fieldLaw P hL ρ r (Label.RChoice.fieldIndex (h k)) = haar G := by
    unfold Label.RChoice.fieldIndex
    split_ifs with hk
    · rfl
    · refine ite_eq_right fun hb ↦ ?_
      have hY := (h k).resolve_left hk
      exact hbox k _ (mem_sdiff.2 ⟨(Label.RChoice.mem_fieldBonds.1 hY.choose_spec).1,
        (Label.mem_largeComponents_rLabel.1 hY.choose.2).2⟩)
          (C.gaugeTree_pointsIn_subset_bondsMeeting _ _ hb)
  have h₁ := measurePreserving_pi_comp (fieldLaw (G := G) P hL ρ r) he
  simp_rw [hlaw] at h₁
  have h₂ := (MeasurePreserving.id (Measure.pi fun _ : ℓ⁺.haarBonds ↦
    haar G)).prod (measurePreserving_piProd
      (fun Y : ℓ⁺.largeComponents ↦ f.τ Y) fun Y ↦
        Measure.piDiracOn {b : ρ.fieldBonds P Y | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} 1
          (haar G))
  have h₃ := (measurePreserving_prodLeftComm _ _ _).comp h₂
  have h₄ := ((h₁.comp measurePreserving_fieldLaw).prod (.id _)).comp
    (Measure.measurePreserving_swap.comp h₃)
  convert h₄ using 1
  · funext y
    exact Prod.ext (funext fun k ↦ D.rBlock_eq y (h k)) rfl
  · rfl

variable (hL) in
/-- **The arguments of the integrals over the first class** at a field of the new term and at
coordinates, with the rest of the field of `τ_t` which the integrals do not change: the field `V_n`
on the far Haar distributed bonds, and the old fields of the components of the new label. -/
def lawArgs (p : f.RSpace P hL ρ × D.RCoord ρ) :
    (∀ X : ρ.first, (t.label.offBoxBonds P X → G.carrier) × (D.firstIntegral X.2).Coord) ×
      (ρ.farHaarBonds → G.carrier) × ∀ Y : ℓ⁺.largeComponents, f.Φ Y :=
  (fun X ↦ D.rArg X (D.rBlock p.1) p.2, GField.restrict ρ.farHaarBonds (D.rBlock p.1),
    fun Y ↦ (p.1.2 Y).1)

/-- **The arguments of the integrals are independent**: the fields on the bonds off the boxes of the
components of the first class, which are Haar distributed, the coordinates, and the rest of the
field of `τ_t`. -/
theorem measurePreserving_lawArgs (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    MeasurePreserving (D.lawArgs hL (ρ := ρ)) ((f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ))
      ((Measure.pi fun X : ρ.first ↦ (Measure.pi fun _ ↦ haar G).prod (D.firstIntegral X.2).ν).prod
        ((Measure.pi fun _ ↦ haar G).prod
          (Measure.pi fun Y : ℓ⁺.largeComponents ↦ f.τ Y))) := by
  have h₁ := D.measurePreserving_rBlock_comp (hL := hL) (r := r)
    (Label.RChoice.readBond_injective (ρ := ρ) (P := P)) Label.RChoice.isFieldBond_readBond
    fun k Y hY ↦ hρ.readBond_notMem_treatedBoxBonds k hY
  have h₂ : MeasurePreserving
      (fun V : (Σ X : ρ.first, t.label.offBoxBonds P X) ⊕ ρ.farHaarBonds → G.carrier ↦
        ((fun (X : ρ.first) (b : t.label.offBoxBonds P X) ↦ V (.inl ⟨X, b⟩)),
          fun b ↦ V (.inr b))) (Measure.pi fun _ ↦ haar G)
      ((Measure.pi fun _ ↦ Measure.pi fun _ ↦ haar G).prod (Measure.pi fun _ ↦ haar G)) :=
    ((measurePreserving_piCurry fun (X : ρ.first) (_ : t.label.offBoxBonds P X) ↦ haar G).prod
      (.id _)).comp (measurePreserving_sumPiEquivProdPi fun _ ↦ haar G)
  have h₃ := (measurePreserving_prodAssoc _ _ _).comp
    (((h₂.prod (.id _)).comp h₁).prod (.id (D.coordMeasure ρ)))
  have h₄ := (measurePreserving_prodProdProdComm _ _ _ _).comp
    (((MeasurePreserving.id _).prod Measure.measurePreserving_swap).comp h₃)
  exact ((measurePreserving_piProd (fun X : ρ.first ↦ Measure.pi fun _ : t.label.offBoxBonds P X ↦
    haar G) fun X ↦ (D.firstIntegral X.2).ν).symm.prod (.id _)).comp h₄

/-- The integrals over the first class on their arguments: the old fields near the components of the
first class (`ComponentIntegral.oldFields`). -/
def lawOldFields (q : (∀ X : ρ.first,
    (t.label.offBoxBonds P X → G.carrier) × (D.firstIntegral X.2).Coord)) (X : ρ.first) :
    f.NearFields P X :=
  (D.firstIntegral X.2).oldFields (q X)

end ROperationData

variable (f ρ P hL) in
/-- **The fields of `τ_t`, split along the first class**: the old fields near each component of the
first class (`nearFields`), and the rest, the Haar distributed field on the far bonds and the fields
of the components which the new label keeps. -/
def firstSplit (hρ : ρ.TreatsSmallOld P.toOperationParams) : t.Field ≃ᵐ
    (∀ X : ρ.first, f.NearFields P X) ×
      (ρ.farHaarBonds → G.carrier) × ∀ Y : ℓ⁺.largeComponents, f.Φ Y :=
  f.split.trans <|
    (((MeasurableEquiv.piSplit _ hρ.bijective_haarBonds).trans
      ((MeasurableEquiv.piCurry fun (X : ρ.first)
        (_ : t.label.nearHaarBonds P X) ↦
          G.carrier).prodCongr (.refl _))).prodCongr
      (MeasurableEquiv.piSplit (fun X : t.label.largeComponents ↦ f.Φ X)
        (Label.RChoice.bijective_largeComponents (ρ := ρ) (hL := hL)))).trans <|
    MeasurableEquiv.prodProdProdComm.trans <|
      (MeasurableEquiv.piProd
        (fun X : ρ.first ↦ t.label.nearHaarBonds P X → G.carrier)
        fun X ↦ f.Φ X).symm.prodCongr (.refl _)

/-- The first part of the splitting: the old fields near the components of the first class. -/
theorem firstSplit_fst (hρ : ρ.TreatsSmallOld P.toOperationParams) (x : t.Field) (X : ρ.first) :
    (f.firstSplit P hL ρ hρ x).1 X =
      f.nearFields P ⟨X, ρ.first_subset_largeComponents X.2⟩ x :=
  rfl

/-- The second part of the splitting: the far Haar distributed field and the kept old fields. -/
theorem firstSplit_snd (hρ : ρ.TreatsSmallOld P.toOperationParams) (x : t.Field) :
    (f.firstSplit P hL ρ hρ x).2 =
      ((fun b : ρ.farHaarBonds ↦
          (f.split x).1 ⟨b, (Label.RChoice.mem_farHaarBonds.1 b.2).1⟩),
        fun Y : ℓ⁺.largeComponents ↦
          (f.split x).2 ⟨Y, (Label.mem_largeComponents_rLabel.1 Y.2).1⟩) :=
  rfl

/-- The splitting of the fields carries the measure of `τ_t` to the product of the measures. -/
theorem measurePreserving_firstSplit (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    MeasurePreserving (f.firstSplit P hL ρ hρ) t.measure
      ((Measure.pi fun X : ρ.first ↦ (Measure.pi fun _ ↦ haar G).prod (f.τ X)).prod
        ((Measure.pi fun _ ↦ haar G).prod
          (Measure.pi fun Y : ℓ⁺.largeComponents ↦ f.τ Y))) := by
  have h₁ := ((measurePreserving_piCurry fun (X : ρ.first)
    (_ : t.label.nearHaarBonds P X) ↦ haar G).prod (.id _)).comp
      (measurePreserving_piSplit (fun _ ↦ haar G) hρ.bijective_haarBonds)
  have h₂ := measurePreserving_piSplit (fun X : t.label.largeComponents ↦ f.τ X)
    (Label.RChoice.bijective_largeComponents (ρ := ρ) (hL := hL))
  have h₃ := (measurePreserving_prodProdProdComm _ _ _ _).comp
    ((h₁.prod h₂).comp f.measurePreserving_split)
  exact ((measurePreserving_piProd (fun X : ρ.first ↦ Measure.pi
    fun _ : t.label.nearHaarBonds P X ↦ haar G) fun X ↦ f.τ X).symm.prod
      (.id _)).comp h₃

namespace ROperationData

variable (D : f.ROperationData P)

/-- **The old field over a field of the new term, split along the first class**: near the components
of the first class it is given by the integrals, and the rest is that of the new term. -/
theorem firstSplit_oldPoint (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (p : f.RSpace P hL ρ × D.RCoord ρ) :
    f.firstSplit P hL ρ hρ (D.oldPoint p.1 p.2) =
      (D.lawOldFields (D.lawArgs hL p).1, (D.lawArgs hL p).2) := by
  refine Prod.ext (funext fun X ↦ ?_) ?_
  · rw [firstSplit_fst, nearFields, oldPoint, split_fibrePoint]
    exact Prod.ext rfl (p.1.2.joinAt_of_mem
      (fun X hX ↦ (D.firstIntegral hX).point (D.rArg ⟨X, hX⟩ (D.rBlock p.1) p.2)) _ X.2)
  · rw [firstSplit_snd, oldPoint, split_fibrePoint]
    exact Prod.ext rfl (funext fun Y ↦ p.1.2.joinAt_of_notMem
      (fun X hX ↦ (D.firstIntegral hX).point (D.rArg ⟨X, hX⟩ (D.rBlock p.1) p.2)) _
        (Label.mem_largeComponents_rLabel.1 Y.2).2)

/-- **The law of the old fields over the fields of the new term** (Core, `thm:r-operation`(v), with
`eq:stage-jacobian`), for a choice which treats small and old components: if the integral over the
old fields of every component `X` of the first class is a change of variables on a set `S X`, the
reference measure of the fields of the new term times the measure of the coordinates, with the
density of the integrals, is carried by `oldPoint` to the measure of `τ_t`, restricted to the fields
whose part near `X` is in `S X`. -/
theorem map_oldPoint (hρ : ρ.TreatsSmallOld P.toOperationParams)
    {S : ∀ X : ρ.first, Set (f.NearFields P X)}
    (hS : ∀ X : ρ.first, (D.firstIntegral X.2).IsChangeOfVariables (S X)) :
    (((f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ)).withDensity fun p ↦
        (D.density (D.rBlock p.1) p.2 : ℝ≥0∞)).map (fun p ↦ D.oldPoint p.1 p.2) =
      t.measure.restrict
        {x | ∀ X : ρ.first, f.nearFields P ⟨X, ρ.first_subset_largeComponents X.2⟩ x ∈ S X} := by
  have hE := f.measurePreserving_firstSplit (hL := hL) hρ
  have hA := D.measurePreserving_lawArgs (hL := hL) (r := r) hρ
  have hF : Measurable (D.lawOldFields (ρ := ρ)) := measurable_pi_iff.2 fun X ↦
    (D.firstIntegral X.2).measurable_oldFields.comp (measurable_pi_apply X)
  have hd (X : ρ.first) : Measurable fun q ↦ ((D.firstIntegral X.2).dens q : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (D.firstIntegral X.2).measurable_dens
  let g : (∀ X : ρ.first, (t.label.offBoxBonds P X → G.carrier) ×
      (D.firstIntegral X.2).Coord) → ℝ≥0∞ := fun q ↦ ∏ X, ((D.firstIntegral X.2).dens (q X) : ℝ≥0∞)
  have hg : Measurable g :=
    Finset.measurable_fun_prod _ fun X _ ↦ (hd X).comp (measurable_pi_apply X)
  have hSm : MeasurableSet (Set.univ.pi S) :=
    MeasurableSet.univ_pi fun X ↦ (hS X).measurableSet
  refine (f.firstSplit P hL ρ hρ).map_measurableEquiv_injective ?_
  have hset : {x | ∀ X : ρ.first,
        f.nearFields P ⟨X, ρ.first_subset_largeComponents X.2⟩ x ∈ S X} =
      f.firstSplit P hL ρ hρ ⁻¹' (Set.univ.pi S ×ˢ Set.univ) := by
    ext x
    simp [firstSplit_fst]
  rw [hset, ← Measure.restrict_map (MeasurableEquiv.measurable _) (hSm.prod .univ), hE.map_eq,
    ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_pi_pi,
    Measure.map_map (MeasurableEquiv.measurable _) (D.measurable_oldPoint hL ρ)]
  have hcomp : (f.firstSplit P hL ρ hρ ∘ fun p : f.RSpace P hL ρ × D.RCoord ρ ↦
      D.oldPoint p.1 p.2) = Prod.map (D.lawOldFields (ρ := ρ)) id ∘ D.lawArgs hL :=
    funext fun p ↦ D.firstSplit_oldPoint hρ p
  have hdens : (fun p : f.RSpace P hL ρ × D.RCoord ρ ↦ (D.density (D.rBlock p.1) p.2 : ℝ≥0∞)) =
      (fun q ↦ g q.1) ∘ D.lawArgs hL (ρ := ρ) :=
    funext fun p ↦ ENNReal.ofNNReal_finsetProd _ _
  rw [hcomp, hdens, ← Measure.map_map (hF.prodMap measurable_id) hA.measurable,
    Measure.map_withDensity_comp _ hA.measurable (f := fun q ↦ g q.1) (hg.comp measurable_fst),
    hA.map_eq, ← prod_withDensity_left hg, ← Measure.pi_withDensity hd,
    ← Measure.map_prod_map _ _ hF measurable_id, Measure.map_id]
  congr 1
  have hmap (X : ρ.first) := (hS X).map_oldFields
  have hfin (X : ρ.first) : SigmaFinite ((((Measure.pi fun _ ↦ haar G).prod
      (D.firstIntegral X.2).ν).withDensity fun q ↦ ((D.firstIntegral X.2).dens q : ℝ≥0∞)).map
        (D.firstIntegral X.2).oldFields) := by
    rw [hmap X]
    infer_instance
  exact (Measure.pi_map_pi fun X ↦ (D.firstIntegral X.2).measurable_oldFields.aemeasurable).trans
    (congrArg Measure.pi (funext hmap))

/-- **A property of almost every field of `τ_t` holds at almost every old field over the fields of
the new term** (Core, `thm:r-operation`(v)), at the coordinates where the density of the integrals
over the first class does not vanish. -/
theorem ae_ae_oldPoint (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hD : ∀ X : ρ.first, ∃ S, (D.firstIntegral X.2).IsChangeOfVariables S) {p : t.Field → Prop}
    (hp : ∀ᵐ x ∂t.measure, p x) :
    ∀ᵐ y ∂f.rRefMeasure P hL ρ r, ∀ᵐ β ∂D.coordMeasure ρ,
      D.density (D.rBlock y) β ≠ 0 → p (D.oldPoint y β) := by
  choose S hS using hD
  have h₁ : ∀ᵐ x ∂(((f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ)).withDensity fun q ↦
      (D.density (D.rBlock q.1) q.2 : ℝ≥0∞)).map (fun q ↦ D.oldPoint q.1 q.2), p x := by
    rw [D.map_oldPoint hρ hS]
    exact ae_restrict_of_ae hp
  have h₂ : ∀ᵐ q ∂((f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ)).withDensity fun q ↦
      (D.density (D.rBlock q.1) q.2 : ℝ≥0∞), p (D.oldPoint q.1 q.2) :=
    ae_of_ae_map (D.measurable_oldPoint hL ρ).aemeasurable h₁
  have h₃ : ∀ᵐ y ∂f.rRefMeasure P hL ρ r, ∀ᵐ β ∂D.coordMeasure ρ,
      (D.density (D.rBlock y) β : ℝ≥0∞) ≠ 0 → p (D.oldPoint y β) :=
    Measure.ae_ae_of_ae_prod
      ((ae_withDensity_iff (D.measurable_density_rBlock hL ρ).coe_nnreal_ennreal).1 h₂)
  simpa only [ne_eq, ENNReal.coe_eq_zero] using h₃

/-- **The new field `V_n` on the bonds of a component of the first class off its box** has a law
which is absolutely continuous with respect to the Haar measure. -/
theorem quasiMeasurePreserving_restrict_offBoxBonds (hρ : ρ.TreatsSmallOld P.toOperationParams)
    {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ ρ.first) :
    QuasiMeasurePreserving (fun y : f.RSpace P hL ρ ↦
      GField.restrict (t.label.offBoxBonds P X) (D.rBlock y)) (f.rRefMeasure P hL ρ r)
        (Measure.pi fun _ ↦ haar G) :=
  Measure.quasiMeasurePreserving_fst.comp (D.measurePreserving_rBlock_comp (hL := hL) (r := r)
    (κ := ((↑) : t.label.offBoxBonds P X → Fin 4 × Site (C.cellNum n))) Subtype.val_injective
    (fun b ↦ Label.RChoice.isFieldBond_readBond (.inl ⟨⟨X, hX⟩, b⟩))
    fun b _ hY ↦ hρ.readBond_notMem_treatedBoxBonds
      (.inl ⟨⟨X, hX⟩, b⟩) hY).quasiMeasurePreserving

end ROperationData

end DensityTerm.ComponentForm

end WilsonLoop

end CoreLean
