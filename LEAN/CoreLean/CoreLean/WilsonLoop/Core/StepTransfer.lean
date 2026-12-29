module

public import CoreLean.WilsonLoop.Core.CubeUnionTwoGrids
public import CoreLean.WilsonLoop.Core.LinearSizeBounds
public import CoreLean.WilsonLoop.Core.StepGluing
public import CoreLean.WilsonLoop.Core.StepTermIndex

/-!
# The choices of a step from a label without large fields at its order — `def:step-regions`

A step `n → n + 1` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-regions`)
reads the label of the order `n` only through `Z'_n`, the cubes of `𝗋_{n+1}` which meet its region
`Z_n` of large fields: the sets `D₁`, `D₂`, `D₃`, the regions `Ω_{n+1} = Ω(𝖯, 𝖰)`, the cubes `𝖱` and
the regions `Λ_{n+1}` of the cascade are formed from `Z'_n` and the choices `𝖯`, `𝖰`, `𝖱` and the
failing bonds.  This file shows that

* two labels with the same `Z_n` have the same choices of a step (`Label.newRegions_eq_of_Zp_eq`);
* a label **without large fields at its order** can make every choice of the step of any label
  (`Label.newRegions_subset_of_Zp_eq_empty`): the region `Ω(𝖯, 𝖰)` depends on `(𝖯, Z'_n)` only
  through `D₂ = 𝕋 \ (𝖯'^∼ ∪ Z'^{∼5}_n)`, and with `Z'_n = ∅` the choice `𝖯 ∪ (Z'^{∼3}_n)^{(n+1)}`,
  which adds the cubes of `𝗌_{n+1}` in `Z'^{∼3}_n`, gives the same `D₂`
  (`Label.D₂_union_refine_of_Zp_eq_empty`), because `((Z'^{∼3})^{(n+1)})' = Z'^{∼4}`
  (`CubeGrid.meet_refine`, `Core/CubeUnionTwoGrids.lean`).

So a step can create, at the scale `n + 1`, every region which the step of a label with large
fields at the scale `n` creates there: a region of large fields can be *born* at the step `n + 1`
with the shape which it has in another term at that scale.  The index of the step with the same
sets is `Label.StepTermIndex.transfer`.

## Main statements

* `CoreLean.WilsonLoop.Label.newRegions_eq_of_Zp_eq`, `Label.newRegions_subset_of_Zp_eq_empty`,
  `Label.newRegions_subset_of_Z`: the regions `Ω_{n+1}` of two steps.
* `Label.StepTermIndex.transfer`: the index with the same three sets.

## Implementation notes

[WL] `lem:matched-decomposition` does not say how the step is replayed.  A first sketch of the twin
terms (a component of the second class with the old order `h ≥ 2` is the region of a term in which
it is born at the step `h`) added to `𝖯` the cubes of `𝗌` in `Z'^{∼4}`.  With the closed cubes of
`def:step-regions`, where `𝖯'` is the set of the cubes of `𝗋_{n+1}` which *meet* `𝖯`, that gives
`Z'^{∼6}` in `D₂`; the cubes of `Z'^{∼3}` give `Z'^{∼5}`, as needed.

## References

* Core `def:step-regions`, `eq:new-omega`, `def:step-operation`.
* [WL] `lem:matched-decomposition`; MathePhysics/4D_Wilson_Loop_RG#81.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes

/-! ### The regions of two steps -/

namespace Label

open CubeGrid

variable {C : CubeSystem} {ord : ℕ} {ℓ ℓ' : Label C ord} {hk : ord < C.k}

/-- **`Z'_n` is read from `Z_n`.** -/
theorem Zp_eq_of_Z_eq (h : ℓ'.Z ord = ℓ.Z ord) : ℓ'.Zp hk = ℓ.Zp hk := by
  simp only [Zp, largeCubes, h]

/-- Without large fields at the order `n`, `Z'_n` is empty. -/
theorem Zp_eq_empty_of_Z_eq_empty (h : ℓ.Z ord = ∅) : ℓ.Zp hk = ∅ := by
  simp only [Zp, largeCubes, h]
  rw [eq_empty_iff_forall_notMem]
  intro Q hQ
  obtain ⟨q, -, c, hc, -⟩ := mem_meet.1 hQ
  exact notMem_empty _ (mem_inner.1 hc (centre_mem_sites c))

/-- **Two labels with the same `Z_n` have the same regions `Ω_{n+1}` of a step** (Core,
`def:step-regions`): the step reads the label only through `Z'_n`. -/
theorem newRegions_eq_of_Zp_eq (h : ℓ'.Zp hk = ℓ.Zp hk) : ℓ'.newRegions hk = ℓ.newRegions hk := by
  simp only [newRegions, D₁, D₃, D₂, newΩ, h]

/-- **`D₂` of a step from a label without large fields at its order** (Core,
`def:step-regions`(ii)): with the cubes of `𝗌_{n+1}` in `Z'^{∼3}_n` of another label added to
`𝖯`, it is `D₂` of the other label for `𝖯`, since `((Z'^{∼3})^{(n+1)})'^∼ = Z'^{∼5}`
(`CubeGrid.meet_refine`). -/
theorem D₂_union_refine_of_Zp_eq_empty (ℓ : Label C ord) (h : ℓ'.Zp hk = ∅)
    (P : Finset (C.s (ord + 1) hk).Idx) :
    ℓ'.D₂ hk (P ∪ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (enlargeIter 3 (ℓ.Zp hk))) =
      ℓ.D₂ hk P := by
  rw [D₂, D₂, meet_union, meet_refine (C.s_side_dvd_r hk), h, enlarge_union,
    ← enlargeIter_succ, ← enlargeIter_succ, enlargeIter_empty, union_empty]

/-- **A label without large fields at its order can make every choice of a step of another label**
(Core, `def:step-regions`): every region `Ω_{n+1} = Ω(𝖯, 𝖰)` of the step of `ℓ` is the region
`Ω(𝖯 ∪ (Z'^{∼3}_n)^{(n+1)}, 𝖰)` of the step of `ℓ'`, which has the same `D₂`
(`D₂_union_refine_of_Zp_eq_empty`), hence the same `D₃`, and `𝖯 ∪ (Z'^{∼3}_n)^{(n+1)}` lies in
`D₁ = 𝕋` of `ℓ'`. -/
theorem newRegions_subset_of_Zp_eq_empty (h : ℓ'.Zp hk = ∅) :
    ℓ.newRegions hk ⊆ ℓ'.newRegions hk := by
  intro Ω hΩ
  obtain ⟨P, -, Q, hQ, rfl⟩ := mem_newRegions.1 hΩ
  have hD := D₂_union_refine_of_Zp_eq_empty ℓ h P
  have hΩ' : ℓ'.newΩ hk (P ∪ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk)
      (enlargeIter 3 (ℓ.Zp hk))) Q = ℓ.newΩ hk P Q := by
    rw [newΩ, newΩ, hD]
  rw [← hΩ']
  refine newΩ_mem_newRegions _ _ (fun c _ ↦ mem_refine.2 ?_) ?_
  · rw [D₁, h, enlargeIter_empty, compl_empty]
    exact mem_univ _
  · rwa [D₃, hD]

/-- **The regions `Ω_{n+1}` of a step of `ℓ` are regions of a step of `ℓ'`** if `ℓ'` has no large
fields at the order `n`, or the same as `ℓ`. -/
theorem newRegions_subset_of_Z (h : ℓ'.Z ord = ∅ ∨ ℓ'.Z ord = ℓ.Z ord) :
    ℓ.newRegions hk ⊆ ℓ'.newRegions hk := by
  rcases h with h | h
  · exact newRegions_subset_of_Zp_eq_empty (Zp_eq_empty_of_Z_eq_empty h)
  · exact (newRegions_eq_of_Zp_eq (Zp_eq_of_Z_eq h)).superset

/-! ### The index with the same sets -/

namespace StepTermIndex

variable (h : ℓ.newRegions hk ⊆ ℓ'.newRegions hk) (p : ℓ.StepTermIndex hk)

/-- **The index of a new term of the step of `ℓ'` with the three sets `(Ω_{n+1}, 𝖱, Λ_{n+1})` of an
index of the step of `ℓ`**, when every region `Ω_{n+1}` of the step of `ℓ` is one of `ℓ'`: the
cubes `𝖱` and the regions of the cascade depend only on `Ω_{n+1}`. -/
def transfer : ℓ'.StepTermIndex hk :=
  ⟨⟨p.region, h p.region.2⟩, ⟨p.R, mem_powerset.2 p.R_subset⟩, ⟨p.newΛ, p.newΛ_mem_cascadeRegions⟩⟩

/- The three projections unfold `transfer` before closing by `rfl`: a term-mode `rfl` makes the
kernel unfold the regions `newRegions` of the two labels, and times out. -/

@[simp]
theorem region_transfer :
    ((p.transfer h).region : Finset (C.r (ord + 1) hk).Idx) = p.region := by
  unfold transfer
  exact Subtype.coe_mk _ _

@[simp]
theorem R_transfer : (p.transfer h).R = p.R := by
  unfold transfer; rfl

@[simp]
theorem newΛ_transfer : (p.transfer h).newΛ = p.newΛ := by
  unfold transfer; rfl

/-- The index with the same sets has the same answers (`def:local-density`). -/
@[simp]
theorem answers_transfer : (p.transfer h).answers = p.answers := by
  unfold answers
  rw [region_transfer, R_transfer, newΛ_transfer]

end StepTermIndex

end Label

end WilsonLoop

end CoreLean
