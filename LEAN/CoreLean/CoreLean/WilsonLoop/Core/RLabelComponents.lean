import CoreLean.WilsonLoop.Core.BoxWeightLocality
import CoreLean.WilsonLoop.Core.LabelComponents
import CoreLean.WilsonLoop.Core.ROperationOrder

/-!
# The components and the bonds of the new label of the operation `𝐑`

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`) forms
from a label of the order `n` and a set `𝒳` of treated components with the subset `𝒳₁` of the first
class the *new label* (the text after `lem:r-integrals`; `Label.rLabel`): the components of the
first class join the region of small fields, those of the second class become relic regions of the
scale `n`, and every other component stays.  This file says what that means for the product
structure `def:density`(iv) of a term: which components the new region of large fields has, and on
which bonds the new field `V_n` is distributed by the Haar measure.

For a component `X` with the box `Λ_X` the bonds which meet `X` are of three kinds: those with an
end in `Λ_X`, the old Haar distributed bonds, and the others, the *slab* of `X`.  On the slab the
old field `V_n` is a function of the old fields of the component (averages of fields of lower
scales); in the new label of a component of the first class it is a Haar distributed field.

## Main definitions

* `CoreLean.WilsonLoop.Label.regionBonds`: the bonds of `T^{(n)}` which meet a component.
* `CoreLean.WilsonLoop.Label.outerBonds`: those with no end in the box `Λ_X`.
* `CoreLean.WilsonLoop.Label.slabBonds`, `CoreLean.WilsonLoop.Label.nearHaarBonds`: the outer bonds
  which are not, and those which are, Haar distributed in the old label.
* `CoreLean.WilsonLoop.Label.RChoice.fieldBonds`: the bonds of a component of the new label on which
  the field `V_n` is a new field of the component: for a treated component all its bonds off the
  slab, for an untreated one none.

## Main statements

* `CoreLean.WilsonLoop.Label.largeComponents_rLabel`: the components of the new region of large
  fields are the old ones which are not of the first class.
* `CoreLean.WilsonLoop.Label.mem_haarBonds_rLabel`: the Haar distributed bonds of the new label are
  the old ones and the bonds which meet a treated component, without those which meet a component of
  the second class.
* `CoreLean.WilsonLoop.Label.IsSmallOld.disjoint_treatedBoxBonds_haarBonds`: no bond with an end in
  the box of a small and old component is Haar distributed in the old label.

## References

* Core, `def:density`(iv), `def:label`, `def:r-operation`, the text after `lem:r-integrals`,
  `thm:r-operation`(v), `lem:reduced-regions`(ii).
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-! ### The components of a union of cubes without some of its components -/

namespace Cubes

variable {m : ℕ} [NeZero m] {X : Finset (Fin 4 → ZMod m)} {F : Finset (Finset (Fin 4 → ZMod m))}

/-- **Removing components keeps the others**: a cube which lies in none of the components `F` of `X`
has the same component in `X` and in `X` without the components `F`. -/
theorem component_sdiff_biUnion (hF : F ⊆ components X) {c : Fin 4 → ZMod m}
    (hc : c ∈ X \ F.biUnion id) : component (X \ F.biUnion id) c = component X c := by
  obtain ⟨hcX, hcF⟩ := mem_sdiff.1 hc
  refine subset_antisymm (fun d hd ↦ ?_) ?_
  · exact mem_component.2 ⟨(mem_sdiff.1 (mem_component.1 hd).1).1,
      (mem_component.1 hd).2.mono sdiff_subset⟩
  · refine (isConn_component hcX).subset_component (fun d hd ↦ mem_sdiff.2
      ⟨component_subset _ _ hd, fun hdF ↦ hcF ?_⟩) (self_mem_component hcX)
    obtain ⟨Y, hY, hdY⟩ := mem_biUnion.1 hdF
    refine mem_biUnion.2 ⟨Y, hY, ?_⟩
    rw [id, ← (component_eq_iff (hF hY)).2 hdY, component_eq_of_mem hd]
    exact self_mem_component hcX

/-- **The components of `X` without the components `F` are the components of `X` not in `F`.** -/
theorem components_sdiff_biUnion (hF : F ⊆ components X) :
    components (X \ F.biUnion id) = components X \ F := by
  ext Y
  simp only [mem_components, mem_sdiff (s := components X)]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [component_sdiff_biUnion hF hc]
    have hcX := (mem_sdiff.1 hc).1
    exact ⟨⟨c, hcX, rfl⟩, fun h ↦ (mem_sdiff.1 hc).2
      (mem_biUnion.2 ⟨_, h, self_mem_component hcX⟩)⟩
  · rintro ⟨⟨c, hcX, rfl⟩, hY⟩
    have hc : c ∈ X \ F.biUnion id := mem_sdiff.2 ⟨hcX, fun h ↦ by
      obtain ⟨Y, hYF, hcY⟩ := mem_biUnion.1 h
      exact hY ((component_eq_iff (hF hYF)).2 hcY ▸ hYF)⟩
    exact ⟨c, hc, component_sdiff_biUnion hF hc⟩

end Cubes

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The components of the new label -/

section Components

variable (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)

/-- The components of the first class are components of `Z_n`. -/
theorem RChoice.first_subset_largeComponents : ρ.first ⊆ ℓ.largeComponents :=
  ρ.first_subset.trans ρ.treated_subset

/-- **The components of the region of large fields of the new label** (Core, the new label after
`lem:r-integrals`) are the old components which are not of the first class: the untreated ones and
those of the second class. -/
theorem largeComponents_rLabel :
    (ℓ.rLabel ρ hLR).largeComponents = ℓ.largeComponents \ ρ.first := by
  have h : (ℓ.rLabel ρ hLR).largeCubes n (ℓ.rLabel ρ hLR).ord_le =
      ℓ.largeCubes n ℓ.ord_le \ ρ.first.biUnion id := by
    ext c
    rw [mem_largeCubes, rLabel_Z_self, mem_sdiff, mem_largeCubes, subset_sdiff,
      RChoice.firstRegion]
    refine and_congr_right fun _ ↦ ⟨fun h hc ↦ ?_, fun h ↦ ?_⟩
    · exact disjoint_left.1 h (centre_mem_sites c)
        (mem_unionSites.2 (by rwa [cubeOf_centre]))
    · exact disjoint_left.2 fun x hx hx' ↦ h (mem_sites.1 hx ▸ mem_unionSites.1 hx')
  rw [largeComponents, h]
  exact components_sdiff_biUnion ρ.first_subset_largeComponents

variable {ρ hLR}

theorem mem_largeComponents_rLabel {X : Finset (C.pi n ℓ.ord_le).Idx} :
    X ∈ (ℓ.rLabel ρ hLR).largeComponents ↔ X ∈ ℓ.largeComponents ∧ X ∉ ρ.first := by
  rw [largeComponents_rLabel]
  exact mem_sdiff

end Components

/-! ### The bonds of a component -/

section Bonds

variable (ℓ) in
/-- **The bonds of `T^{(n)}` which meet a component** `X` (Core, `def:density`(iv)). -/
abbrev regionBonds (X : Finset (C.pi n ℓ.ord_le).Idx) : Finset (Fin 4 × Site (C.cellNum n)) :=
  C.bondsMeeting n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)

variable (ℓ) in
/-- **The outer bonds of a component** `X` (Core, `def:box-weight`(iv), `lem:stage-coordinates`):
the bonds of `T^{(n)}` which meet `X` and have no end in its box `Λ_X`.  The field `V_n` on them is
what the integral `𝐓'_n(X)` over the old fields of `X` reads. -/
def outerBonds (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) :
    Finset (Fin 4 × Site (C.cellNum n)) :=
  ℓ.regionBonds X \ ℓ.treatedBoxBonds P X

variable (ℓ) in
/-- **The slab of a component** `X`: the outer bonds which are not Haar distributed in the label.
On them the field `V_n` of a term is a function of the fields of `X` (`def:density`(iv)). -/
def slabBonds (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) :
    Finset (Fin 4 × Site (C.cellNum n)) :=
  ℓ.outerBonds P X \ ℓ.haarBonds

variable (ℓ) in
/-- **The Haar distributed bonds near a component** `X`: the outer bonds which are not in the slab.
-/
def nearHaarBonds (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) :
    Finset (Fin 4 × Site (C.cellNum n)) :=
  ℓ.outerBonds P X ∩ ℓ.haarBonds

variable {P : ROperationParams} {X Y : Finset (C.pi n ℓ.ord_le).Idx}
  {b : Fin 4 × Site (C.cellNum n)}

theorem mem_outerBonds :
    b ∈ ℓ.outerBonds P X ↔ b ∈ ℓ.regionBonds X ∧ b ∉ ℓ.treatedBoxBonds P X :=
  mem_sdiff

theorem mem_slabBonds : b ∈ ℓ.slabBonds P X ↔ b ∈ ℓ.outerBonds P X ∧ b ∉ ℓ.haarBonds :=
  mem_sdiff

theorem mem_nearHaarBonds : b ∈ ℓ.nearHaarBonds P X ↔ b ∈ ℓ.outerBonds P X ∧ b ∈ ℓ.haarBonds :=
  mem_inter

theorem nearHaarBonds_subset_outerBonds : ℓ.nearHaarBonds P X ⊆ ℓ.outerBonds P X :=
  inter_subset_left

theorem nearHaarBonds_subset_haarBonds : ℓ.nearHaarBonds P X ⊆ ℓ.haarBonds :=
  inter_subset_right

theorem outerBonds_subset_regionBonds : ℓ.outerBonds P X ⊆ ℓ.regionBonds X :=
  sdiff_subset

theorem slabBonds_subset_outerBonds : ℓ.slabBonds P X ⊆ ℓ.outerBonds P X :=
  sdiff_subset

/-- The bonds with an end in the box of a small and old component meet the component. -/
theorem IsSmallOld.treatedBoxBonds_subset_regionBonds
    (hX : ℓ.IsSmallOld P.toOperationParams X) : ℓ.treatedBoxBonds P X ⊆ ℓ.regionBonds X :=
  hX.treatedBoxBonds_subset_bondsWithin.trans (Scales.bondsWithin_subset_bondsMeeting _)

/-- **No bond with an end in the box `Λ_X` is Haar distributed in the old label** (Core,
`lem:reduced-regions`(ii)): the box is at a distance of at least `4 M a_n` from `Ω_n`. -/
theorem IsSmallOld.disjoint_treatedBoxBonds_haarBonds (hX : ℓ.IsSmallOld P.toOperationParams X) :
    Disjoint (ℓ.treatedBoxBonds P X) ℓ.haarBonds := by
  have hd := hX.distGE_treatedBox_Ω
  have hM : 0 < C.M := pow_pos C.L_pos C.eM
  have hsub : ℓ.treatedBox P.toOperationParams X ⊆ (ℓ.Ω n)ᶜ := fun x hx ↦ mem_compl.2 fun hΩ ↦
    disjoint_left.1 (hd.disjoint (by have := C.L_pos; positivity)) hx hΩ
  have h := Scales.bondsMeeting_subset_bondsWithin ℓ.ord_le hsub (by rwa [compl_compl]) (by
    calc C.L ^ n ≤ C.M * C.L ^ n := Nat.le_mul_of_pos_left _ hM
      _ ≤ 4 * (C.M * C.L ^ n) := Nat.le_mul_of_pos_left _ (by norm_num))
  refine disjoint_left.2 fun b hb hb' ↦ ?_
  have hw := Scales.mem_bondsWithin.1 (h hb)
  rcases Scales.mem_bondsMeeting.1 (ℓ.haarBonds_subset_innerBonds hb') with h' | h'
  exacts [mem_compl.1 hw.1 h', mem_compl.1 hw.2 h']

/-- A bond meets at most one component of `Z_n`. -/
theorem eq_of_mem_regionBonds (hX : X ∈ ℓ.largeComponents) (hY : Y ∈ ℓ.largeComponents)
    (hbX : b ∈ ℓ.regionBonds X) (hbY : b ∈ ℓ.regionBonds Y) : X = Y :=
  eq_of_mem_bondsMeeting_largeComponents le_rfl hX hY hbX hbY

/-! ### The Haar distributed bonds of the new label -/

variable (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)

/-- The bonds which meet the union `𝒵` of the treated components are those which meet one of
them. -/
theorem RChoice.mem_bondsMeeting_region :
    b ∈ C.bondsMeeting n ℓ.ord_le ρ.region ↔ ∃ X ∈ ρ.treated, b ∈ ℓ.regionBonds X := by
  simp only [Scales.mem_bondsMeeting, ρ.mem_region, ← exists_or, ← and_or_left]

/-- **The Haar distributed bonds of the new label** (Core, `def:density`(iv) for the new label after
`lem:r-integrals`): the old ones and the bonds which meet a treated component, without those which
meet a component of the second class, a relic region of the new label. -/
theorem mem_haarBonds_rLabel :
    b ∈ (ℓ.rLabel ρ hLR).haarBonds ↔
      (b ∈ ℓ.haarBonds ∨ ∃ X ∈ ρ.treated, b ∈ ℓ.regionBonds X) ∧
        ∀ Y ∈ ρ.treated \ ρ.first, b ∉ ℓ.regionBonds Y := by
  have hrel : b ∈ (ℓ.rLabel ρ hLR).relicBonds ↔ (∃ Y ∈ ρ.treated \ ρ.first, b ∈ ℓ.regionBonds Y) ∨
      ∃ r ∈ ℓ.relics, r.1 = n ∧ ¬ r.2 ⊆ ρ.region ∧ b ∈ C.bondsMeeting n ℓ.ord_le r.2 := by
    rw [mem_relicBonds]
    constructor
    · rintro ⟨r, hr, hrn, hb⟩
      rcases (mem_rLabel_relics ρ hLR).1 hr with ⟨Y, hY, rfl⟩ | ⟨hr, hrρ⟩
      exacts [.inl ⟨Y, hY, hb⟩, .inr ⟨r, hr, hrn, hrρ, hb⟩]
    · rintro (⟨Y, hY, hb⟩ | ⟨r, hr, hrn, hrρ, hb⟩)
      exacts [⟨_, (mem_rLabel_relics ρ hLR).2 (.inl ⟨Y, hY, rfl⟩), rfl, hb⟩,
        ⟨r, (mem_rLabel_relics ρ hLR).2 (.inr ⟨hr, hrρ⟩), hrn, hb⟩]
  have hkey {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) (hbX : b ∈ ℓ.regionBonds X)
      {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics)
      (hbr : b ∈ C.bondsMeeting n ℓ.ord_le r.2) : r.2 ⊆ ρ.region := by
    refine (ρ.relic_subset_or_disjoint hr).resolve_right fun hd ↦ ?_
    have hrZ : r.2 ⊆ ℓ.Z n := fun x hx ↦ ℓ.Z_mono (ℓ.relic_scale r hr).2
      (mem_compl.2 fun h ↦ disjoint_left.1 (ℓ.relic_disjoint_Λ r hr) hx h)
    have hXZ := unionSites_subset_Z_of_mem_largeComponents (ρ.treated_subset hX)
    have hXρ := ρ.unionSites_subset_region hX
    have hin (h : b ∈ C.bondsWithin n ℓ.ord_le (ℓ.Z n)) := Scales.mem_bondsWithin.1
      (mem_bondsWithin_unionSites_of_mem_largeComponents le_rfl (ρ.treated_subset hX) h hbX)
    rcases Scales.mem_bondsMeeting.1 hbX with h | h <;>
      rcases Scales.mem_bondsMeeting.1 hbr with h' | h'
    · exact disjoint_left.1 hd h' (hXρ h)
    · exact disjoint_left.1 hd h' (hXρ (hin (Scales.mem_bondsWithin.2 ⟨hXZ h, hrZ h'⟩)).2)
    · exact disjoint_left.1 hd h' (hXρ (hin (Scales.mem_bondsWithin.2 ⟨hrZ h', hXZ h⟩)).1)
    · exact disjoint_left.1 hd h' (hXρ h)
  rw [mem_haarBonds, mem_haarBonds, rLabel_innerBonds, mem_union, ρ.mem_bondsMeeting_region, hrel,
    mem_relicBonds]
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨?_, fun Y hY hb ↦ hn (.inl ⟨Y, hY, hb⟩)⟩
    by_cases hX : ∃ X ∈ ρ.treated, b ∈ ℓ.regionBonds X
    · exact .inr hX
    · refine .inl ⟨h.resolve_right hX, fun ⟨r, hr, hrn, hb⟩ ↦ hn (.inr ⟨r, hr, hrn, ?_, hb⟩)⟩
      exact fun hrρ ↦ hX (ρ.mem_bondsMeeting_region.1 (Scales.bondsMeeting_mono hrρ hb))
  · rintro ⟨h, hn⟩
    refine ⟨h.imp_left And.left, ?_⟩
    rintro (⟨Y, hY, hb⟩ | ⟨r, hr, hrn, hrρ, hb⟩)
    · exact hn Y hY hb
    · rcases h with h | ⟨X, hX, hbX⟩
      · exact h.2 ⟨r, hr, hrn, hb⟩
      · exact hrρ (hkey hX hbX hr hb)

variable {ρ hLR}

/-- **The bonds which meet a component of the first class are Haar distributed in the new label.**
-/
theorem regionBonds_subset_haarBonds_rLabel (hX : X ∈ ρ.first) :
    ℓ.regionBonds X ⊆ (ℓ.rLabel ρ hLR).haarBonds := fun b hb ↦ by
  refine (mem_haarBonds_rLabel ρ hLR).2 ⟨.inr ⟨X, ρ.first_subset hX, hb⟩, fun Y hY hbY ↦ ?_⟩
  obtain ⟨hYt, hYf⟩ := mem_sdiff.1 hY
  exact hYf (eq_of_mem_regionBonds (ρ.first_subset_largeComponents hX) (ρ.treated_subset hYt)
    hb hbY ▸ hX)

/-- **A bond which meets a component of the second class is not Haar distributed in the new
label**. -/
theorem notMem_haarBonds_rLabel (hY : Y ∈ ρ.treated \ ρ.first) (hb : b ∈ ℓ.regionBonds Y) :
    b ∉ (ℓ.rLabel ρ hLR).haarBonds :=
  fun h ↦ ((mem_haarBonds_rLabel ρ hLR).1 h).2 Y hY hb

/-- A Haar distributed bond of the old label which is not one of the new label meets a component of
the second class. -/
theorem exists_mem_regionBonds_of_notMem_haarBonds_rLabel (hb : b ∈ ℓ.haarBonds)
    (hb' : b ∉ (ℓ.rLabel ρ hLR).haarBonds) : ∃ Y ∈ ρ.treated \ ρ.first, b ∈ ℓ.regionBonds Y := by
  by_contra! h
  exact hb' ((mem_haarBonds_rLabel ρ hLR).2 ⟨.inl hb, h⟩)

/-! ### The bonds with a new field of a component -/

open Classical in
variable (P ρ) in
/-- **The bonds on which `V_n` becomes a field of the component** `Y` of the new label (Core,
`thm:r-operation`(v): "the measure of `Y` in the new term [is] a measure on the field `V_n` on the
bonds with an end in `Y` and on the pending variables"): for a treated `Y` the bonds which meet `Y`
off its slab, on which `V_n` is a function of the old fields of `Y`, that is the bonds with an end
in the box and the old Haar distributed bonds near `Y`; for an untreated `Y` there are none. -/
def RChoice.fieldBonds (Y : Finset (C.pi n ℓ.ord_le).Idx) : Finset (Fin 4 × Site (C.cellNum n)) :=
  if Y ∈ ρ.treated then ℓ.regionBonds Y \ ℓ.slabBonds P Y else ∅

theorem RChoice.mem_fieldBonds :
    b ∈ ρ.fieldBonds P Y ↔ Y ∈ ρ.treated ∧ b ∈ ℓ.regionBonds Y ∧ b ∉ ℓ.slabBonds P Y := by
  rw [fieldBonds]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The bonds with a new field of `Y` meet `Y`. -/
theorem RChoice.fieldBonds_subset_regionBonds : ρ.fieldBonds P Y ⊆ ℓ.regionBonds Y :=
  fun _ h ↦ (mem_fieldBonds.1 h).2.1

/-- **A Haar distributed bond of the old label which meets a component of the new label and is not
Haar distributed there carries a new field of the component.** -/
theorem RChoice.mem_fieldBonds_of_mem_haarBonds (hY : Y ∈ ℓ.largeComponents)
    (hbY : b ∈ ℓ.regionBonds Y) (hb : b ∈ ℓ.haarBonds)
    (hb' : b ∉ (ℓ.rLabel ρ hLR).haarBonds) : b ∈ ρ.fieldBonds P Y := by
  obtain ⟨Y', hY', hbY'⟩ := exists_mem_regionBonds_of_notMem_haarBonds_rLabel hb hb'
  have hYt := (mem_sdiff.1 hY').1
  obtain rfl := eq_of_mem_regionBonds hY (ρ.treated_subset hYt) hbY hbY'
  exact mem_fieldBonds.2 ⟨hYt, hbY, fun h ↦ (mem_slabBonds.1 h).2 hb⟩

end Bonds

end Label

end WilsonLoop

end CoreLean
