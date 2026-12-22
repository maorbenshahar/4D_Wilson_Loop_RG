import CoreLean.WilsonLoop.Core.BoxWeightLocality
import CoreLean.WilsonLoop.Core.RIntegratedFields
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
variables (`eq:stage-jacobian`), the measure of the new term, times that of the coordinates with the
product `J` of the densities, is carried by `(y, β) ↦ oldPoint y β` to the measure of `τ_t` on the
fields whose parts near the components of the first class lie in the sets of the changes of
variables.  It is the part of the identity of the measures (`lem:r-integrals`) which the integrals
of `thm:r-operation`(v) add: the boxes are treated by `lem:box-slice`.

## Main definitions

* `Label.RChoice.IsFieldBond`: the bonds on which the new field `V_n` is a variable of the new term,
  a Haar distributed bond or a bond with a new field of a component.
* `Label.RChoice.farHaarBonds`: the old Haar distributed bonds which meet no component of `𝒳₁`.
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
`Label.RChoice.FieldIndex`.  The bonds of the components of the first class off
their boxes and the far Haar distributed bonds are different bonds with variables off the boxes of
the second class (`readBond`), which gives the independence of the arguments of the integrals
(`measurePreserving_lawArgs`).

## References

* Core, `def:r-operation`, `lem:r-integrals`, `lem:stage-coordinates`(iii), `eq:stage-jacobian`,
  `thm:r-operation`(v), `def:density`(iv).
-/

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The bonds on which the new field is a variable -/

namespace Label.RChoice

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} (ρ : ℓ.RChoice) (P : ROperationParams)
  (hLR : 27 < C.L * C.R n)

/-- **The old Haar distributed bonds which meet no component of the first class.** -/
def farHaarBonds : Finset (Fin 4 × Site (C.cellNum n)) :=
  {b ∈ ℓ.haarBonds | ∀ X ∈ ρ.first, b ∉ ℓ.regionBonds X}

/-- **The variables of the new field `V_n`** (Core, `def:density`(iv) for the new label,
`thm:r-operation`(v)): its Haar distributed bonds, and the bonds with a new field of a component. -/
abbrev FieldIndex : Type :=
  (ℓ.rLabel ρ hLR).haarBonds ⊕ Σ Y : (ℓ.rLabel ρ hLR).largeComponents, ρ.fieldBonds P Y

/-- The new field `V_n` is a variable on the bond `b`. -/
def IsFieldBond (b : Fin 4 × Site (C.cellNum n)) : Prop :=
  b ∈ (ℓ.rLabel ρ hLR).haarBonds ∨
    ∃ Y : (ℓ.rLabel ρ hLR).largeComponents, b ∈ ρ.fieldBonds P Y

variable {ρ P hLR} {b : Fin 4 × Site (C.cellNum n)}

theorem mem_farHaarBonds :
    b ∈ ρ.farHaarBonds ↔ b ∈ ℓ.haarBonds ∧ ∀ X ∈ ρ.first, b ∉ ℓ.regionBonds X :=
  mem_filter

/-- The new field `V_n` is a variable on the bonds which meet a component of the first class. -/
theorem isFieldBond_of_mem_first {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.first)
    (hb : b ∈ ℓ.regionBonds X) : ρ.IsFieldBond P hLR b :=
  .inl (regionBonds_subset_haarBonds_rLabel hX hb)

/-- The new field `V_n` is a variable on the old Haar distributed bonds. -/
theorem isFieldBond_of_mem_haarBonds (hb : b ∈ ℓ.haarBonds) : ρ.IsFieldBond P hLR b := by
  by_cases h : b ∈ (ℓ.rLabel ρ hLR).haarBonds
  · exact .inl h
  · obtain ⟨Y, hY, hbY⟩ := exists_mem_regionBonds_of_notMem_haarBonds_rLabel hb h
    obtain ⟨hYt, hYf⟩ := mem_sdiff.1 hY
    have hYl := ρ.treated_subset hYt
    exact .inr ⟨⟨Y, mem_largeComponents_rLabel.2 ⟨hYl, hYf⟩⟩,
      mem_fieldBonds_of_mem_haarBonds hYl hbY hb h⟩

open Classical in
/-- The variable which the new field `V_n` is on the bond `b`. -/
def fieldIndex (hb : ρ.IsFieldBond P hLR b) : ρ.FieldIndex P hLR :=
  if h : b ∈ (ℓ.rLabel ρ hLR).haarBonds then .inl ⟨b, h⟩
  else .inr ⟨(hb.resolve_left h).choose, b, (hb.resolve_left h).choose_spec⟩

/-- The bond of a variable of the new field `V_n`. -/
def FieldIndex.bond : ρ.FieldIndex P hLR → Fin 4 × Site (C.cellNum n) :=
  Sum.elim (fun b ↦ b) fun b ↦ b.2

@[simp]
theorem bond_fieldIndex (hb : ρ.IsFieldBond P hLR b) : (fieldIndex hb).bond = b := by
  unfold fieldIndex
  split_ifs <;> rfl

/-! ### The bonds and the components of the old label -/

-- The unifier must not unfold the new label.
attribute [local irreducible] Label.rLabel

/-- A bond is given by a component `X` of the first class and a bond which meets `X`, or it is far
from the first class, in one way. -/
theorem injective_sumElim_farHaarBonds {B : ρ.first → Finset (Fin 4 × Site (C.cellNum n))}
    (hB : ∀ X, B X ⊆ ℓ.regionBonds X) :
    (Sum.elim (fun b : Σ X, B X ↦ b.2.1) fun b : ρ.farHaarBonds ↦ b.1).Injective := by
  rintro (⟨X, b, hb⟩ | ⟨b, hb⟩) (⟨X', b', hb'⟩ | ⟨b', hb'⟩) (rfl : b = b')
  · obtain rfl : X = X' := Subtype.ext <| eq_of_mem_regionBonds
      (ρ.first_subset_largeComponents X.2) (ρ.first_subset_largeComponents X'.2) (hB X hb)
      (hB X' hb')
    rfl
  · exact absurd (hB X hb) ((mem_farHaarBonds.1 hb').2 X X.2)
  · exact absurd (hB X' hb') ((mem_farHaarBonds.1 hb).2 X' X'.2)
  · rfl

variable (ρ P) in
/-- The bonds on which the integrals over the first class and the rest of the old field read `V_n`:
the bond of a pair of a component `X` of the first class and a bond of `X` off its box, or of a
far Haar distributed bond. -/
def readBond : (Σ X : ρ.first, ℓ.offBoxBonds P X) ⊕ ρ.farHaarBonds → Fin 4 × Site (C.cellNum n) :=
  Sum.elim (fun b ↦ b.2) fun b ↦ b

/-- The bonds `readBond` are different. -/
theorem readBond_injective : (ρ.readBond P).Injective :=
  injective_sumElim_farHaarBonds fun _ ↦ offBoxBonds_subset_regionBonds

/-- The new field `V_n` is a variable on the bonds `readBond`. -/
theorem isFieldBond_readBond (k : (Σ X : ρ.first, ℓ.offBoxBonds P X) ⊕ ρ.farHaarBonds) :
    ρ.IsFieldBond P hLR (ρ.readBond P k) := by
  rcases k with ⟨X, b⟩ | b
  · exact isFieldBond_of_mem_first X.2 (offBoxBonds_subset_regionBonds b.2)
  · exact isFieldBond_of_mem_haarBonds (mem_farHaarBonds.1 b.2).1

/-- The bonds `readBond` have no end in the boxes of the components of the second class. -/
theorem TreatsSmallOld.readBond_notMem_treatedBoxBonds (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (k : (Σ X : ρ.first, ℓ.offBoxBonds P X) ⊕ ρ.farHaarBonds) {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : Y ∈ ρ.treated \ ρ.first) : ρ.readBond P k ∉ ℓ.treatedBoxBonds P Y := fun hb ↦ by
  obtain ⟨hYt, hYf⟩ := mem_sdiff.1 hY
  rcases k with ⟨X, b⟩ | b
  · exact hYf (eq_of_mem_regionBonds (ρ.first_subset_largeComponents X.2) (ρ.treated_subset hYt)
      (offBoxBonds_subset_regionBonds b.2) ((hρ Y hYt).treatedBoxBonds_subset_regionBonds hb) ▸ X.2)
  · exact disjoint_left.1 (hρ Y hYt).disjoint_treatedBoxBonds_haarBonds hb
      (mem_farHaarBonds.1 b.2).1

/-- **The old Haar distributed bonds** are those near a component of the first class, and the far
ones. -/
theorem TreatsSmallOld.bijective_haarBonds (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    (Sum.elim
      (fun b : Σ X : ρ.first, ↥(ℓ.offBoxBonds P X ∩ ℓ.haarBonds) ↦ ⟨b.2, (mem_inter.1 b.2.2).2⟩)
      fun b : ρ.farHaarBonds ↦ ⟨b, (mem_farHaarBonds.1 b.2).1⟩ :
      _ → ℓ.haarBonds).Bijective := by
  constructor
  · refine Function.Injective.of_comp (f := Subtype.val) ?_
    convert injective_sumElim_farHaarBonds (ρ := ρ)
      (B := fun X ↦ ℓ.offBoxBonds P X ∩ ℓ.haarBonds)
      fun _ ↦ inter_subset_left.trans offBoxBonds_subset_regionBonds using 1
    funext b
    rcases b with b | b <;> rfl
  · intro b
    by_cases hb : ∃ X ∈ ρ.first, b.1 ∈ ℓ.regionBonds X
    · obtain ⟨X, hX, hbX⟩ := hb
      exact ⟨.inl ⟨⟨X, hX⟩, b, mem_inter.2 ⟨mem_offBoxBonds.2 ⟨hbX, fun h ↦
        disjoint_left.1 (hρ X (ρ.first_subset hX)).disjoint_treatedBoxBonds_haarBonds h b.2⟩,
          b.2⟩⟩, rfl⟩
    · push Not at hb
      exact ⟨.inr ⟨b, mem_farHaarBonds.2 ⟨b.2, hb⟩⟩, rfl⟩

/-- **The components of the old label** are those of the first class and the components of the new
label. -/
theorem bijective_largeComponents :
    (Sum.elim (fun X : ρ.first ↦ ⟨X, ρ.first_subset_largeComponents X.2⟩)
      fun Y : (ℓ.rLabel ρ hLR).largeComponents ↦ ⟨Y, (mem_largeComponents_rLabel.1 Y.2).1⟩ :
      _ → ℓ.largeComponents).Bijective := by
  constructor
  · rintro (⟨X, hX⟩ | ⟨Y, hY⟩) (⟨X', hX'⟩ | ⟨Y', hY'⟩) h <;>
      obtain rfl := congrArg Subtype.val h
    · rfl
    · exact absurd hX (mem_largeComponents_rLabel.1 hY').2
    · exact absurd hX' (mem_largeComponents_rLabel.1 hY).2
    · rfl
  · intro X
    by_cases hX : X.1 ∈ ρ.first
    · exact ⟨.inl ⟨X, hX⟩, rfl⟩
    · exact ⟨.inr ⟨X, mem_largeComponents_rLabel.2 ⟨X.2, hX⟩⟩, rfl⟩

end Label.RChoice

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm

variable {t : DensityTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  {hLR : 27 < C.L * C.R n} {ρ : t.label.RChoice}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)}

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable (P hLR ρ r) in
/-- The laws of the variables of the new field `V_n`: the Haar measure off the sets `G_r` of the
boxes of the second class, and the Dirac mass at `1` on these sets. -/
def fieldLaw : ρ.FieldIndex P hLR → Measure G.carrier :=
  Sum.elim (fun _ ↦ haar G) fun b ↦
    if b.2.1 ∈ t.label.boxGaugeTreeAt P b.1 (r b.1) then .dirac 1 else haar G

instance (i : ρ.FieldIndex P hLR) : IsProbabilityMeasure (fieldLaw (G := G) P hLR ρ r i) := by
  rcases i with i | i
  · exact inferInstanceAs (IsProbabilityMeasure (haar G))
  · rw [fieldLaw, Sum.elim_inr]
    split_ifs <;> infer_instance

/-- The variables of the new field `V_n` are independent, with the laws `fieldLaw`. -/
theorem measurePreserving_fieldLaw :
    MeasurePreserving (fun q : ((t.label.rLabel ρ hLR).haarBonds → G.carrier) ×
        (∀ Y : (t.label.rLabel ρ hLR).largeComponents, ρ.fieldBonds P Y → G.carrier) ↦
        (Sum.elim q.1 fun b ↦ q.2 b.1 b.2 : ρ.FieldIndex P hLR → G.carrier))
      ((Measure.pi fun _ ↦ haar G).prod (Measure.pi fun Y ↦
        Measure.piDiracOn {b | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} 1 (haar G)))
      (Measure.pi (fieldLaw P hLR ρ r)) := by
  have hY (Y : (t.label.rLabel ρ hLR).largeComponents) :
      Measure.piDiracOn {b : ρ.fieldBonds P Y | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} 1
        (haar G) = Measure.pi fun b : ρ.fieldBonds P Y ↦ fieldLaw P hLR ρ r (.inr ⟨Y, b⟩) :=
    Measure.piDiracOn_eq_pi_of _ _ _ (fun b hb ↦ ite_eq_left hb) fun b hb ↦ ite_eq_right hb
  simp_rw [hY]
  have h := (measurePreserving_sumPiEquivProdPi_symm (fieldLaw (G := G) P hLR ρ r)).comp
    ((MeasurePreserving.id _).prod (measurePreserving_piCurry
      (fun (Y : (t.label.rLabel ρ hLR).largeComponents) (b : ρ.fieldBonds P Y) ↦
        fieldLaw (G := G) P hLR ρ r (.inr ⟨Y, b⟩))).symm)
  convert h using 1
  · funext q i
    rcases i <;> rfl
  · rfl

namespace ROperationData

variable (D : f.ROperationData P)

/-- On a bond with a variable the new field `V_n` is this variable. -/
theorem rBlock_eq (y : f.RSpace P hLR ρ) {b : Fin 4 × Site (C.cellNum n)}
    (hb : ρ.IsFieldBond P hLR b) : D.rBlock y b.1 b.2 =
      (Sum.elim y.1 fun b ↦ (y.2 b.1).2 b.2 : ρ.FieldIndex P hLR → G.carrier)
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
    (hκ : κ.Injective) (h : ∀ k, ρ.IsFieldBond P hLR (κ k))
    (hbox : ∀ k, ∀ Y ∈ ρ.treated \ ρ.first, κ k ∉ t.label.treatedBoxBonds P Y) :
    MeasurePreserving (fun y : f.RSpace P hLR ρ ↦
        ((fun k ↦ D.rBlock y (κ k).1 (κ k).2), fun Y ↦ (y.2 Y).1)) (f.rMeasure P hLR ρ r)
      ((Measure.pi fun _ ↦ haar G).prod
        (Measure.pi fun Y : (t.label.rLabel ρ hLR).largeComponents ↦ f.τ Y)) := by
  have he : Function.Injective fun k ↦ Label.RChoice.fieldIndex (h k) := fun k k' hk ↦ hκ <| by
    simpa using congrArg Label.RChoice.FieldIndex.bond hk
  have hlaw (k : K) : fieldLaw P hLR ρ r (Label.RChoice.fieldIndex (h k)) = haar G := by
    unfold Label.RChoice.fieldIndex
    split_ifs with hk
    · rfl
    · refine ite_eq_right fun hb ↦ ?_
      have hY := (h k).resolve_left hk
      exact hbox k _ (mem_sdiff.2 ⟨(Label.RChoice.mem_fieldBonds.1 hY.choose_spec).1,
        (Label.mem_largeComponents_rLabel.1 hY.choose.2).2⟩)
          (C.gaugeTree_pointsIn_subset_bondsMeeting _ _ hb)
  have h₁ := measurePreserving_pi_comp (fieldLaw (G := G) P hLR ρ r) he
  simp_rw [hlaw] at h₁
  have h₂ := (MeasurePreserving.id (Measure.pi fun _ : (t.label.rLabel ρ hLR).haarBonds ↦
    haar G)).prod (measurePreserving_piProd
      (fun Y : (t.label.rLabel ρ hLR).largeComponents ↦ f.τ Y) fun Y ↦
        Measure.piDiracOn {b : ρ.fieldBonds P Y | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} 1
          (haar G))
  have h₃ := (measurePreserving_prodLeftComm _ _ _).comp h₂
  have h₄ := ((h₁.comp measurePreserving_fieldLaw).prod (.id _)).comp
    (Measure.measurePreserving_swap.comp h₃)
  convert h₄ using 1
  · funext y
    exact Prod.ext (funext fun k ↦ D.rBlock_eq y (h k)) rfl
  · rfl

variable (hLR) in
/-- **The arguments of the integrals over the first class** at a field of the new term and at
coordinates, with the rest of the field of `τ_t` which the integrals do not change: the field `V_n`
on the far Haar distributed bonds, and the old fields of the components of the new label. -/
def lawArgs (p : f.RSpace P hLR ρ × D.RCoord ρ) :
    (∀ X : ρ.first, (t.label.offBoxBonds P X → G.carrier) × (D.first X.2).Coord) ×
      (ρ.farHaarBonds → G.carrier) × ∀ Y : (t.label.rLabel ρ hLR).largeComponents, f.Φ Y :=
  (fun X ↦ D.rArg X (D.rBlock p.1) p.2, GField.restrict ρ.farHaarBonds (D.rBlock p.1),
    fun Y ↦ (p.1.2 Y).1)

/-- **The arguments of the integrals are independent**: the fields on the bonds off the boxes of the
components of the first class, which are Haar distributed, the coordinates, and the rest of the
field of `τ_t`. -/
theorem measurePreserving_lawArgs (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    MeasurePreserving (D.lawArgs hLR (ρ := ρ)) ((f.rMeasure P hLR ρ r).prod (D.rν ρ))
      ((Measure.pi fun X : ρ.first ↦ (Measure.pi fun _ ↦ haar G).prod (D.first X.2).ν).prod
        ((Measure.pi fun _ ↦ haar G).prod
          (Measure.pi fun Y : (t.label.rLabel ρ hLR).largeComponents ↦ f.τ Y))) := by
  have h₁ := D.measurePreserving_rBlock_comp (hLR := hLR) (r := r)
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
    (((h₂.prod (.id _)).comp h₁).prod (.id (D.rν ρ)))
  have h₄ := (measurePreserving_prodProdProdComm _ _ _ _).comp
    (((MeasurePreserving.id _).prod Measure.measurePreserving_swap).comp h₃)
  exact ((measurePreserving_piProd (fun X : ρ.first ↦ Measure.pi fun _ : t.label.offBoxBonds P X ↦
    haar G) fun X ↦ (D.first X.2).ν).symm.prod (.id _)).comp h₄

/-- The integrals over the first class on their arguments: the old fields near the components of the
first class (`ComponentIntegral.oldFields`). -/
def lawOldFields (q : (∀ X : ρ.first, (t.label.offBoxBonds P X → G.carrier) × (D.first X.2).Coord))
    (X : ρ.first) : f.NearFields P X :=
  (D.first X.2).oldFields (q X)

end ROperationData

variable (f ρ P hLR) in
/-- **The fields of `τ_t`, split along the first class**: the old fields near each component of the
first class (`nearFields`), and the rest, the Haar distributed field on the far bonds and the fields
of the components which the new label keeps. -/
def firstSplit (hρ : ρ.TreatsSmallOld P.toOperationParams) : t.Field ≃ᵐ
    (∀ X : ρ.first, f.NearFields P X) ×
      (ρ.farHaarBonds → G.carrier) × ∀ Y : (t.label.rLabel ρ hLR).largeComponents, f.Φ Y :=
  f.split.trans <|
    (((MeasurableEquiv.piSplit _ hρ.bijective_haarBonds).trans
      ((MeasurableEquiv.piCurry fun (X : ρ.first)
        (_ : ↥(t.label.offBoxBonds P X ∩ t.label.haarBonds)) ↦
          G.carrier).prodCongr (.refl _))).prodCongr
      (MeasurableEquiv.piSplit (fun X : t.label.largeComponents ↦ f.Φ X)
        (Label.RChoice.bijective_largeComponents (ρ := ρ) (hLR := hLR)))).trans <|
    MeasurableEquiv.prodProdProdComm.trans <|
      (MeasurableEquiv.piProd
        (fun X : ρ.first ↦ ↥(t.label.offBoxBonds P X ∩ t.label.haarBonds) → G.carrier)
        fun X ↦ f.Φ X).symm.prodCongr (.refl _)

/-- The first part of the splitting: the old fields near the components of the first class. -/
theorem firstSplit_fst (hρ : ρ.TreatsSmallOld P.toOperationParams) (x : t.Field) (X : ρ.first) :
    (f.firstSplit P hLR ρ hρ x).1 X =
      f.nearFields P ⟨X, ρ.first_subset_largeComponents X.2⟩ x :=
  rfl

/-- The second part of the splitting: the far Haar distributed field and the kept old fields. -/
theorem firstSplit_snd (hρ : ρ.TreatsSmallOld P.toOperationParams) (x : t.Field) :
    (f.firstSplit P hLR ρ hρ x).2 =
      ((fun b : ρ.farHaarBonds ↦
          (f.split x).1 ⟨b, (Label.RChoice.mem_farHaarBonds.1 b.2).1⟩),
        fun Y : (t.label.rLabel ρ hLR).largeComponents ↦
          (f.split x).2 ⟨Y, (Label.mem_largeComponents_rLabel.1 Y.2).1⟩) :=
  rfl

/-- The splitting of the fields carries the measure of `τ_t` to the product of the measures. -/
theorem measurePreserving_firstSplit (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    MeasurePreserving (f.firstSplit P hLR ρ hρ) t.measure
      ((Measure.pi fun X : ρ.first ↦ (Measure.pi fun _ ↦ haar G).prod (f.τ X)).prod
        ((Measure.pi fun _ ↦ haar G).prod
          (Measure.pi fun Y : (t.label.rLabel ρ hLR).largeComponents ↦ f.τ Y))) := by
  have h₁ := ((measurePreserving_piCurry fun (X : ρ.first)
    (_ : ↥(t.label.offBoxBonds P X ∩ t.label.haarBonds)) ↦ haar G).prod (.id _)).comp
      (measurePreserving_piSplit (fun _ ↦ haar G) hρ.bijective_haarBonds)
  have h₂ := measurePreserving_piSplit (fun X : t.label.largeComponents ↦ f.τ X)
    (Label.RChoice.bijective_largeComponents (ρ := ρ) (hLR := hLR))
  have h₃ := (measurePreserving_prodProdProdComm _ _ _ _).comp
    ((h₁.prod h₂).comp f.measurePreserving_split)
  exact ((measurePreserving_piProd (fun X : ρ.first ↦ Measure.pi
    fun _ : ↥(t.label.offBoxBonds P X ∩ t.label.haarBonds) ↦ haar G) fun X ↦ f.τ X).symm.prod
      (.id _)).comp h₃

namespace ROperationData

variable (D : f.ROperationData P)

/-- **The old field over a field of the new term, split along the first class**: near the components
of the first class it is given by the integrals, and the rest is that of the new term. -/
theorem firstSplit_oldPoint (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (p : f.RSpace P hLR ρ × D.RCoord ρ) :
    f.firstSplit P hLR ρ hρ (D.oldPoint p.1 p.2) =
      (D.lawOldFields (D.lawArgs hLR p).1, (D.lawArgs hLR p).2) := by
  refine Prod.ext (funext fun X ↦ ?_) ?_
  · rw [firstSplit_fst, nearFields, oldPoint, split_fibrePoint]
    exact Prod.ext rfl (p.1.2.joinAt_of_mem
      (fun X hX ↦ (D.first hX).point (D.rArg ⟨X, hX⟩ (D.rBlock p.1) p.2)) _ X.2)
  · rw [firstSplit_snd, oldPoint, split_fibrePoint]
    exact Prod.ext rfl (funext fun Y ↦ p.1.2.joinAt_of_notMem
      (fun X hX ↦ (D.first hX).point (D.rArg ⟨X, hX⟩ (D.rBlock p.1) p.2)) _
        (Label.mem_largeComponents_rLabel.1 Y.2).2)

/-- **The law of the old fields over the fields of the new term** (Core, `thm:r-operation`(v), with
`eq:stage-jacobian`), for a choice which treats small and old components: if the integral over the
old fields of every component `X` of the first class is a change of variables on a set `S X`, the
measure of the new term times that of the coordinates, with the density of the integrals, is carried
by `oldPoint` to the measure of `τ_t`, restricted to the fields whose part near `X` is in `S X`. -/
theorem map_oldPoint (hρ : ρ.TreatsSmallOld P.toOperationParams)
    {S : ∀ X : ρ.first, Set (f.NearFields P X)}
    (hS : ∀ X : ρ.first, (D.first X.2).IsChangeOfVariables (S X)) :
    (((f.rMeasure P hLR ρ r).prod (D.rν ρ)).withDensity fun p ↦
        (D.rDens (D.rBlock p.1) p.2 : ℝ≥0∞)).map (fun p ↦ D.oldPoint p.1 p.2) =
      t.measure.restrict
        {x | ∀ X : ρ.first, f.nearFields P ⟨X, ρ.first_subset_largeComponents X.2⟩ x ∈ S X} := by
  have hE := f.measurePreserving_firstSplit (hLR := hLR) hρ
  have hA := D.measurePreserving_lawArgs (hLR := hLR) (r := r) hρ
  have hF : Measurable (D.lawOldFields (ρ := ρ)) := measurable_pi_iff.2 fun X ↦
    (D.first X.2).measurable_oldFields.comp (measurable_pi_apply X)
  have hd (X : ρ.first) : Measurable fun q ↦ ((D.first X.2).dens q : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (D.first X.2).measurable_dens
  let g : (∀ X : ρ.first, (t.label.offBoxBonds P X → G.carrier) × (D.first X.2).Coord) → ℝ≥0∞ :=
    fun q ↦ ∏ X, ((D.first X.2).dens (q X) : ℝ≥0∞)
  have hg : Measurable g :=
    Finset.measurable_fun_prod _ fun X _ ↦ (hd X).comp (measurable_pi_apply X)
  have hSm : MeasurableSet (Set.univ.pi S) :=
    MeasurableSet.univ_pi fun X ↦ (hS X).measurableSet
  refine (f.firstSplit P hLR ρ hρ).map_measurableEquiv_injective ?_
  have hset : {x | ∀ X : ρ.first,
        f.nearFields P ⟨X, ρ.first_subset_largeComponents X.2⟩ x ∈ S X} =
      f.firstSplit P hLR ρ hρ ⁻¹' (Set.univ.pi S ×ˢ Set.univ) := by
    ext x
    simp [firstSplit_fst]
  rw [hset, ← Measure.restrict_map (MeasurableEquiv.measurable _) (hSm.prod .univ), hE.map_eq,
    ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_pi_pi,
    Measure.map_map (MeasurableEquiv.measurable _) (D.measurable_oldPoint hLR ρ)]
  have hcomp : (f.firstSplit P hLR ρ hρ ∘ fun p : f.RSpace P hLR ρ × D.RCoord ρ ↦
      D.oldPoint p.1 p.2) = Prod.map (D.lawOldFields (ρ := ρ)) id ∘ D.lawArgs hLR :=
    funext fun p ↦ D.firstSplit_oldPoint hρ p
  have hdens : (fun p : f.RSpace P hLR ρ × D.RCoord ρ ↦ (D.rDens (D.rBlock p.1) p.2 : ℝ≥0∞)) =
      (fun q ↦ g q.1) ∘ D.lawArgs hLR (ρ := ρ) :=
    funext fun p ↦ ENNReal.ofNNReal_finsetProd _ _
  rw [hcomp, hdens, ← Measure.map_map (hF.prodMap measurable_id) hA.measurable,
    Measure.map_withDensity_comp _ hA.measurable (f := fun q ↦ g q.1) (hg.comp measurable_fst),
    hA.map_eq, ← prod_withDensity_left hg, ← Measure.pi_withDensity hd,
    ← Measure.map_prod_map _ _ hF measurable_id, Measure.map_id]
  congr 1
  have hmap (X : ρ.first) := (hS X).map_oldFields
  have hfin (X : ρ.first) : SigmaFinite ((((Measure.pi fun _ ↦ haar G).prod
      (D.first X.2).ν).withDensity fun q ↦ ((D.first X.2).dens q : ℝ≥0∞)).map
        (D.first X.2).oldFields) := by
    rw [hmap X]
    infer_instance
  exact (Measure.pi_map_pi fun X ↦ (D.first X.2).measurable_oldFields.aemeasurable).trans
    (congrArg Measure.pi (funext hmap))

/-- **A property of almost every field of `τ_t` holds at almost every old field over the fields of
the new term** (Core, `thm:r-operation`(v)), at the coordinates where the density of the integrals
over the first class does not vanish. -/
theorem ae_ae_oldPoint (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hD : ∀ X : ρ.first, ∃ S, (D.first X.2).IsChangeOfVariables S) {p : t.Field → Prop}
    (hp : ∀ᵐ x ∂t.measure, p x) :
    ∀ᵐ y ∂f.rMeasure P hLR ρ r, ∀ᵐ β ∂D.rν ρ,
      D.rDens (D.rBlock y) β ≠ 0 → p (D.oldPoint y β) := by
  choose S hS using hD
  have hV : Measurable fun q : f.RSpace P hLR ρ × D.RCoord ρ ↦ D.rBlock q.1 :=
    (D.measurable_rBlock hLR ρ).comp measurable_fst
  have hd := (D.measurable_rDens ρ).comp (hV.prodMk measurable_snd)
  have h₁ : ∀ᵐ x ∂(((f.rMeasure P hLR ρ r).prod (D.rν ρ)).withDensity fun q ↦
      (D.rDens (D.rBlock q.1) q.2 : ℝ≥0∞)).map (fun q ↦ D.oldPoint q.1 q.2), p x := by
    rw [D.map_oldPoint hρ hS]
    exact ae_restrict_of_ae hp
  have h₂ : ∀ᵐ q ∂((f.rMeasure P hLR ρ r).prod (D.rν ρ)).withDensity fun q ↦
      (D.rDens (D.rBlock q.1) q.2 : ℝ≥0∞), p (D.oldPoint q.1 q.2) :=
    ae_of_ae_map (D.measurable_oldPoint hLR ρ).aemeasurable h₁
  have h₃ : ∀ᵐ y ∂f.rMeasure P hLR ρ r, ∀ᵐ β ∂D.rν ρ,
      (D.rDens (D.rBlock y) β : ℝ≥0∞) ≠ 0 → p (D.oldPoint y β) :=
    Measure.ae_ae_of_ae_prod
      ((ae_withDensity_iff (measurable_coe_nnreal_ennreal.comp hd)).1 h₂)
  simpa only [ne_eq, ENNReal.coe_eq_zero] using h₃

/-- **The new field `V_n` on the bonds of a component of the first class off its box** has a law
which is absolutely continuous with respect to the Haar measure. -/
theorem quasiMeasurePreserving_restrict_offBoxBonds (hρ : ρ.TreatsSmallOld P.toOperationParams)
    {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ ρ.first) :
    QuasiMeasurePreserving (fun y : f.RSpace P hLR ρ ↦
      GField.restrict (t.label.offBoxBonds P X) (D.rBlock y)) (f.rMeasure P hLR ρ r)
        (Measure.pi fun _ ↦ haar G) :=
  Measure.quasiMeasurePreserving_fst.comp (D.measurePreserving_rBlock_comp (hLR := hLR) (r := r)
    (κ := ((↑) : t.label.offBoxBonds P X → Fin 4 × Site (C.cellNum n))) Subtype.val_injective
    (fun b ↦ Label.RChoice.isFieldBond_readBond (.inl ⟨⟨X, hX⟩, b⟩))
    fun b _ hY ↦ hρ.readBond_notMem_treatedBoxBonds
      (.inl ⟨⟨X, hX⟩, b⟩) hY).quasiMeasurePreserving

end ROperationData

end DensityTerm.ComponentForm

end WilsonLoop

end CoreLean
