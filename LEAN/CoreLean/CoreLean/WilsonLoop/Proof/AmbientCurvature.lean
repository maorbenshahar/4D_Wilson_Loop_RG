module

public import CoreLean.WilsonLoop.Core.UnitSizeLayers
import CoreLean.WilsonLoop.Core.ChangeOfBaseDefectSplit
import CoreLean.WilsonLoop.Core.CutoffForms
import CoreLean.WilsonLoop.Core.SupportRestriction
import CoreLean.WilsonLoop.Proof.SecondEntryCurvature

/-!
# Curvature pairs from a receiving layer into the ambient domain

## Main statements

* `exists_isOfSizeOn_curv_on_ambient` gives the five bounds for the curvature triple
  in a fixed old unit. The first site of each Hölder pair is in `Y`, the second in `X`.
* `exists_isOfSizeOn_curv_of_unit_collar` takes the incoming bounds in site units
  when the sites around `Y` have spacing at least that of the receiving layer.

## Implementation notes

In fine steps the pair has length at most `L^j`. Two more steps cover the cells, even
for coincident plaquette directions. We apply the curvature estimate on that collar.
Two further steps inside `X` suffice for the interior bonds and plaquettes there.

The conclusion concerns the size of the strong B triple refreshed after `eq:data-error`.
The projection and the difference of the two currents in `eq:cut-equal` are separate.

## References

Supplement `eq:cut-holder`, `eq:cut-equal`, `eq:data-error`. Core `eq:local-divergence-size`,
`def:evaluation-pairs`, `def:chain-fields`, `lem:glued-admissible`.
-/

public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Blocks LatticePaths

/-- **Locality in the second endpoint** of Core `eq:local-divergence-size`.
For cells with offsets in `[0, 2]` in each coordinate, a bound on pairs from `Y`
into `Z` suffices for pairs from `Y` into `X` if `Z` contains the part of `X` within
`s + 2` steps of `Y`. The same shortest path is tested in both bounds. -/
theorem HolderBoundOn.of_local {N n : ℕ} [NeZero n] {U : Config N n}
    {X Y Z : Finset (Site n)} {s : ℕ} {ι : Type*} {cell : ι → Set (Fin 4 → ℤ)}
    {f : ι → Form0 N n} {c β : ℝ} (h : HolderBoundOn U Z Y s cell f c β)
    (hcell : ∀ i, ∀ o ∈ cell i, ∀ ν, o ν ∈ Set.Icc 0 2)
    (hZ : X ∩ siteNbhd Y (s + 2) ⊆ Z) :
    HolderBoundOn U X Y s cell f c β := by
  intro i x x' γ hx hx' hγ h0 hd hbox
  have hx'Z : x' ∈ Z := by
    refine hZ (mem_inter.mpr ⟨hx', mem_siteNbhd.mpr ⟨x, hx, ?_⟩⟩)
    rw [dinf_comm]
    exact (dinf_le_d1 x x').trans (hd.trans (Nat.le_add_right _ 2))
  refine h i x x' γ hx hx'Z hγ h0 hd fun z hz ↦ ?_
  exact hZ (mem_inter.mpr ⟨hbox z hz,
    siteNbhd_mono (singleton_subset_iff.mpr hx) (Nat.add_le_add_right hd 2)
      (ofs_mem_siteNbhd_of_mem_boxHull (hcell i) hz)⟩)

/-- **The five bounds of the curvature triple on a receiving layer** for Supplement
`eq:cut-equal`. The current representation in its own connection, the size of its forms
and the plaquette bound are assumed here (expected from Core `lem:glued-admissible`
and the change of reference in `eq:cut-holder`). The two bounds on the collar use the
single spacing `a_j`, even if the collar crosses a change of scale.

For the room around `Y` (Core `def:chain-fields`) we assume a full collar of `L^j + 4`
fine steps in `X`. The size and plaquette bounds are needed only through `L^j + 2`.
All pairs counted in `X` with first site in `Y` are included. The constant is uniform
in the scale, field and domains for inputs bounded by `Θ`. -/
theorem exists_isOfSizeOn_curv_on_ambient {D : ℝ} (hD : 0 < D) (hD' : D < 1)
    (N : ℕ) [NeZero N] (Θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : GaugeGroup N} (hG : G.LieInput) (S : Scales)
      (j : ℕ), j ≤ S.k →
      ∀ (U : Config N S.size), LatticeKappa.IsGField G U → ∀ {η : ℝ}, 0 ≤ η → η ≤ Θ →
      ∀ (X Y : Finset (Site S.size)) (F : SecondEntryForms N S.size),
      F.IsFormOf G (S.spacing 0) U X
        (fun b ↦ current (S.spacing 0) hG U b.1.1 b.1.2) →
      F.IsOfSizeOn U X (siteNbhd Y (S.L ^ j + 2)) j D η →
      siteNbhd Y (S.L ^ j + 4) ⊆ X →
      (∀ μ ν, ∀ y ∈ siteNbhd Y (S.L ^ j + 2), ‖(plaq U μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        η * (S.spacing 0 / S.spacing j) ^ 2) →
      (⟨curv (S.spacing 0) hG U, 0, 0⟩ : SecondEntryForms N S.size).IsOfSizeOn
        U X Y j D (C * η) := by
  obtain ⟨C, hC, H⟩ := exists_holder_curv_of_secondEntryForms hD hD' N Θ
  refine ⟨C, hC, ?_⟩
  intro G hG S j hj U hU η hη hΘ X Y F hF hsize hX hplaq
  -- The outer two steps put the current stencil and all plaquette corners in X.
  have hroom (y) (hy : y ∈ siteNbhd Y (S.L ^ j + 2)) (w) (hw : dinf w y ≤ 2) : w ∈ X :=
    hX (siteNbhd_siteNbhd_subset Y (S.L ^ j + 2) 2 (mem_siteNbhd.mpr ⟨y, hy, hw⟩))
  have hcube (x) (hx : x ∈ Y) (z : Fin 4 → ℤ) (hz : ∀ i, |z i| ≤ S.L ^ j) :
      ofs x z ∈ siteNbhd Y (S.L ^ j + 2) := by
    refine mem_siteNbhd.mpr ⟨x, hx, le_trans ?_ (Nat.le_add_right _ 2)⟩
    exact GridMaps.dinf_ofs_self_le _ (by simpa only [Nat.cast_pow] using hz)
  obtain ⟨hsup, hH⟩ := H hG S j hj U hU hη hΘ X (siteNbhd Y (S.L ^ j + 2)) Y F hF hsize
    (fun y hy ↦ hroom y hy y (by simp))
    (fun y hy ↦ mem_innerBondsIn_of_dinf_le (hroom y hy))
    (fun y hy _ _ _ hw ↦ hroom y hy _ (dinf_le_two_of_mem_plaqCorners hw))
    hplaq hcube
  -- Return to X before forming the five numbers, keeping every pair starting in Y.
  have hHX := hH.of_local (X := X) (fun _ _ ho ↦ mem_Icc_of_mem_plaqCell ho)
    inter_subset_right
  exact SecondEntryForms.isOfSizeOn_curv hG (mul_nonneg hC hη) hsup hHX
    (Subset.refl X) (Subset.refl Y)

/-- **Refresh the curvature triple from the old site units** after Supplement
`eq:data-error`. Assume the joined current representation on `X`, its five bounds in
the old site units and the corresponding plaquette estimate on the tested collar
(expected from Core `lem:glued-admissible` and the change of reference in `eq:cut-holder`).

Besides room for the collar, assume every site tested has old scale at least `j`.
Then both input bounds hold in unit `a_j` with the same `η`. The conclusion of
`exists_isOfSizeOn_curv_on_ambient` retains pairs from `Y` into `X` in this unit. -/
theorem exists_isOfSizeOn_curv_of_unit_collar {D : ℝ} (hD : 0 < D) (hD' : D < 1)
    (N : ℕ) [NeZero N] (Θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : GaugeGroup N} (hG : G.LieInput) (S : Scales)
      (j : ℕ), j ≤ S.k →
      ∀ (U : Config N S.size), LatticeKappa.IsGField G U → ∀ {η : ℝ}, 0 ≤ η → η ≤ Θ →
      ∀ (X Y : Finset (Site S.size)) (F : SecondEntryForms N S.size),
      F.IsFormOf G (S.spacing 0) U X
        (fun b ↦ current (S.spacing 0) hG U b.1.1 b.1.2) →
      ∀ {e R : ℕ} {he : e ≤ S.mT} (Ω : DomainSeq S e he R),
      F.IsOfUnitSizeOn Ω U X D η →
      (∀ y ∈ siteNbhd Y (S.L ^ j + 2), j ≤ Ω.toDomSeq.sc y) →
      siteNbhd Y (S.L ^ j + 4) ⊆ X →
      (∀ μ ν, ∀ y ∈ siteNbhd Y (S.L ^ j + 2), ‖(plaq U μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        η * (S.spacing 0 / S.spacing (Ω.toDomSeq.sc y)) ^ 2) →
      (⟨curv (S.spacing 0) hG U, 0, 0⟩ : SecondEntryForms N S.size).IsOfSizeOn
        U X Y j D (C * η) := by
  obtain ⟨C, hC, H⟩ := exists_isOfSizeOn_curv_on_ambient hD hD' N Θ
  refine ⟨C, hC, ?_⟩
  intro G hG S j hj U hU η hη hΘ X Y F hF e R he Ω hsize hsc hX hplaq
  have hsub : siteNbhd Y (S.L ^ j + 2) ⊆ X :=
    (siteNbhd_mono (Subset.refl Y) (Nat.add_le_add_left (by decide : 2 ≤ 4) _)).trans hX
  refine H hG S j hj U hU hη hΘ X Y F hF (hsize.isOfSizeOn hD.le hsub hsc) hX ?_
  intro μ ν y hy
  have hr := S.spacing_monotone (hsc y hy)
  refine (hplaq μ ν y hy).trans (mul_le_mul_of_nonneg_left ?_ hη)
  exact pow_le_pow_left₀ (div_nonneg (S.spacing_pos 0).le (S.spacing_pos _).le)
    (div_le_div_of_nonneg_left (S.spacing_pos 0).le (S.spacing_pos j) hr) 2

end CoreLean.WilsonLoop
