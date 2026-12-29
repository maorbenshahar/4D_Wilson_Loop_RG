module

public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.CollarFlow

/-!
# Nested supports and field domains across a common hole

## Main definitions

`LocalisedSetting.IsNested` compares the two supports and the two field domains separately.

## Main statements

`IsNested.of_common_hole` applies to refinements on `Y₁ ∖ W` and `Y₂ ∖ W` when the
enlargement of `Y₂` lies in `Y₁`. For two refinements as in (G2),
`IsHoleRefinement.isNested` derives the comparison from that of the given sequences.

## Implementation notes

The proof of Core `lem:frame-base` (i) reads the same fields on the two enlargements,
including the plaquettes defining the current and the sites of the Hölder comparison.
The minimiser restriction in (ii) only compares the supports. This distinction matters
in Core `lem:stage-frame` (a), since the enlarged field domain meets the deleted hole.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.LocalisedSetting

variable {S : Scales} {e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' : ℕ} {he₁ : e₁ ≤ S.mT}
  {he₁' : e₁' ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT}
  {𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂'} {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'}

/-- The inclusions used in Core `lem:frame-base` (i)–(ii), allowing a common hole as
in `lem:stage-frame`. The field domain of the smaller setting may leave the larger support. -/
structure IsNested (𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂') (𝔖 : LocalisedSetting he₁ R₁ he₁' R₁') :
    Prop where
  Y_subset : 𝔖₂.Y ⊆ 𝔖.Y
  X_subset_X : 𝔖₂.X ⊆ 𝔖.X
  Ω_subset : ∀ i, 𝔖₂.D'.Ω i ⊆ 𝔖.D'.Ω i
  unit_le : ∀ x ∈ 𝔖₂.Y, 𝔖₂.D.spacingAt x ≤ 𝔖.D.spacingAt x

/-- Delete the same hole from the two domains in Core `lem:stage-frame` (a).
The fields remain on the unpunctured enlargements. -/
theorem IsNested.of_common_hole {Y₁ Y₂ W : Finset (Site S.size)}
    (h₁ : 𝔖.Y = Y₁ \ W) (h₂ : 𝔖₂.Y = Y₂ \ W)
    (hX : 𝔖₂.X ⊆ Y₁) (hY : Y₁ ⊆ 𝔖.X)
    (hΩ : ∀ i, 𝔖₂.D'.Ω i ⊆ 𝔖.D'.Ω i) (hu : ∀ i, 𝔖₂.D.Ω i ⊆ 𝔖.D.Ω i) :
    𝔖₂.IsNested 𝔖 where
  Y_subset := by
    rw [h₁]
    exact fun x hx ↦ mem_sdiff.2 ⟨hX (𝔖₂.Y_subset_X hx), (mem_sdiff.1 (h₂.subset hx)).2⟩
  X_subset_X := hX.trans hY
  Ω_subset := hΩ
  unit_le x _ := DomainSeq.spacingAt_le_of_Ω_subset hu x

/-- The comparison of spacings in Core `lem:frame-base` holds everywhere. -/
theorem IsNested.spacing_le (h : 𝔖₂.IsNested 𝔖) (x : Site S.size) :
    𝔖₂.D'.spacingAt x ≤ 𝔖.D'.spacingAt x :=
  DomainSeq.spacingAt_le_of_Ω_subset h.Ω_subset x

/-- Comparison of the radii of the Hölder tests in Core `lem:frame-base` (i). -/
theorem IsNested.sc_le (h : 𝔖₂.IsNested 𝔖) (x : Site S.size) :
    𝔖₂.D'.toDomSeq.sc x ≤ 𝔖.D'.toDomSeq.sc x :=
  (𝔖.D'.toDomSeq.mem_iff x _).1 (h.Ω_subset _ (𝔖₂.D'.toDomSeq.mem_sc x))

/-- For two refinements in the example after (G2), use the same grid, hole and
cutoff order. The enlarged domain may meet the hole (Core `lem:stage-frame` (a)). -/
theorem IsHoleRefinement.isNested {𝔗 : LocalisedSetting he₂ R₂ he₁' R₂'}
    {M₁ n h : ℕ} {g : CubeGrid S.size} {Y₁ Y₂ W : Finset (Site S.size)}
    (h₂ : 𝔗.IsHoleRefinement M₁ n g Y₂ h W) (h₁ : 𝔖.IsHoleRefinement M₁ n g Y₁ h W)
    (hn : n ≤ S.k) (hY : g.enlargeSites 1 Y₂ ⊆ Y₁) (hu : ∀ i, 𝔗.D.Ω i ⊆ 𝔖.D.Ω i) :
    𝔗.IsNested 𝔖 := by
  refine IsNested.of_common_hole h₁.Y_eq h₂.Y_eq (h₂.X_eq.subset.trans hY)
    ((g.subset_enlargeSites 1 _).trans h₁.X_eq.symm.subset) (fun i ↦ ?_) hu
  rw [h₂.Ω_eq, h₁.Ω_eq]
  exact inter_subset_inter (inter_subset_inter (hu i)
    (minimalSeq_Ω_mono (he := he₁') (hn := hn) (M₁ := M₁)
      ((g.subset_enlargeSites 1 _).trans hY) i)) Subset.rfl

end CoreLean.WilsonLoop.LocalisedSetting
