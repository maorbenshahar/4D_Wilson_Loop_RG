module

public import CoreLean.WilsonLoop.Core.StepTests

/-!
# The factors of a region in the grouping of a step — `eq:new-omega`

The proof of `thm:step-identity` in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, "The
grouping by the new region") groups the pairs `(𝖯, 𝖰)` of the decompositions of unity by their
region `Ω_{n+1} = Ω(𝖯, 𝖰)`: the factors of the cubes of `𝗌_{n+1}` and of the points of `T^{(n+1)}`
in `Ω_{n+1}` are the same for all the pairs of a region, and the others form the term of the pair in
`ζ(Ω^c_{n+1})`.  This file splits the factors of a pair in this way.

## Main statements

* `CoreLean.WilsonLoop.softTerm_eq_softTerm_inter_mul_softTerm_sdiff`: a term `χ(s \ 𝖯) χ^c(𝖯)` of
  a soft decomposition is the product of its terms for the cubes of `B ⊆ s` and for the others;
  `softTerm_eq_softProduct_mul_softTerm_sdiff`: for `B` outside `𝖯` the first is the product of the
  soft tests of `B`.
* `Label.gaugePointsOff_eq_sdiff` identifies the points of `𝖯¹` outside `Ω`.
  `Label.gaugePoints_eq_union` splits `𝖯¹` into the points of `Ω ⊆ D₂` and the remaining points.

## Implementation notes

* The splittings hold for every set `Ω` of cubes of `𝗋_{n+1}` with the stated inclusions, not only
  for the region of the pair; the gauge-fixing weight splits by
  `TransportRule.gaugeFixingWeight_union`.

## References

* Core, `thm:step-identity` (proof, "The grouping by the new region"), `def:step-regions`,
  `eq:new-omega`, `def:step-weights`(i), (ii), `def:soft-test`.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open CubeGrid

/-- **A term of the soft decomposition splits along the cubes** (`def:soft-test`): for a set `B` of
cubes of `s`, the term `𝖯` for the cubes of `s` is the term `𝖯 ∩ B` for those of `B` times the term
`𝖯 \ B` for the others. -/
theorem softTerm_eq_softTerm_inter_mul_softTerm_sdiff {ι : Type*} [DecidableEq ι] (κ : ℝ)
    (t : ℝ≥0∞) (f : ι → ℝ≥0∞) {s P B : Finset ι} (hB : B ⊆ s) :
    softTerm κ t f s P = softTerm κ t f B (P ∩ B) * softTerm κ t f (s \ B) (P \ B) := by
  have h : s \ P = B \ (P ∩ B) ∪ (s \ B) \ (P \ B) := by
    ext i
    have := @hB i
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto
  have hd : Disjoint (B \ (P ∩ B)) ((s \ B) \ (P \ B)) :=
    disjoint_sdiff.mono sdiff_subset sdiff_subset
  rw [softTerm, softTerm, softTerm, h, prod_union hd, ← prod_inter_mul_prod_sdiff P B]
  ring

/-- **A term of the soft decomposition splits off the tests of passed cubes** (Core, the proof of
`thm:step-identity`, "The grouping by the new region"): for a set `B` of cubes of `s` outside `𝖯`,
`χ(s \ 𝖯) χ^c(𝖯) = χ(B) · χ((s \ B) \ 𝖯) χ^c(𝖯)`.  The set `𝖯` on the right is written `𝖯 \ B`, as
in `HistoryTests.zetaTerm`. -/
theorem softTerm_eq_softProduct_mul_softTerm_sdiff {ι : Type*} [DecidableEq ι] (κ : ℝ) (t : ℝ≥0∞)
    (f : ι → ℝ≥0∞) {s P B : Finset ι} (hB : B ⊆ s) (hBP : Disjoint B P) :
    softTerm κ t f s P = softProduct κ t f B * softTerm κ t f (s \ B) (P \ B) := by
  rw [softTerm_eq_softTerm_inter_mul_softTerm_sdiff κ t f hB,
    disjoint_iff_inter_eq_empty.1 hBP.symm, softTerm_empty]

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord) (hk : ord < C.k)
  {P : Finset (C.s (ord + 1) hk).Idx} {Ω : Finset (C.r (ord + 1) hk).Idx}

/-- The points `𝖯¹ \ Ω` (`def:step-weights`(i)) are the points `𝖯¹` which are not points of
`T^{(n+1)}` in `Ω`. -/
theorem gaugePointsOff_eq_sdiff :
    ℓ.gaugePointsOff hk P Ω = ℓ.gaugePoints hk P \
      (C.cells (ord + 1) hk).pointsIn ((C.r (ord + 1) hk).unionSites Ω) := by
  ext y
  rw [gaugePointsOff, mem_filter, mem_sdiff, mem_pointsIn]

/-- The points `𝖯¹ \ Ω` are not points of `T^{(n+1)}` in `Ω`. -/
theorem disjoint_pointsIn_gaugePointsOff :
    Disjoint ((C.cells (ord + 1) hk).pointsIn ((C.r (ord + 1) hk).unionSites Ω))
      (ℓ.gaugePointsOff hk P Ω) := by
  rw [gaugePointsOff_eq_sdiff]
  exact disjoint_sdiff

/-- **The points `𝖯¹` of the gauge fixing are those in a region `Ω ⊆ D₂` and those of `𝖯¹ \ Ω`**
(Core, the proof of `thm:step-identity`: `Ω^{(n+1)}_{n+1} ⊂ 𝖯¹`). -/
theorem gaugePoints_eq_union (hΩ : Ω ⊆ ℓ.D₂ hk P) :
    ℓ.gaugePoints hk P = (C.cells (ord + 1) hk).pointsIn ((C.r (ord + 1) hk).unionSites Ω) ∪
      ℓ.gaugePointsOff hk P Ω := by
  rw [gaugePointsOff_eq_sdiff]
  exact (union_sdiff_of_subset (pointsIn_mono (unionSites_mono hΩ))).symm

end Label

end WilsonLoop

end CoreLean
