import CoreLean.WilsonLoop.Core.StepTests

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
* `CoreLean.WilsonLoop.Label.gaugePoints_eq_pointsIn`, `Label.gaugePointsOff_eq_sdiff`: the points
  `𝖯¹` of the gauge fixing and the points `𝖯¹ \ Ω` as sets of points of `T^{(n+1)}` in unions of
  cubes; `Label.gaugePoints_eq_union`: the points `𝖯¹` are those in a region `Ω ⊆ D₂` and those of
  `𝖯¹ \ Ω`.
* `CoreLean.WilsonLoop.HistoryTests.regionTest_succ_unionSites`,
  `HistoryTests.deviationTestProduct_unionSites`: the tests `χ_{n+1}(Ω)` and `χ'_n(Ω)` of a union
  `Ω` of cubes of `𝗋_{n+1}` as products over the cubes of `𝗌_{n+1}` in it.
* `CoreLean.WilsonLoop.HistoryTests.zetaTerm_eq`: the term of a pair in `ζ(Ω^c_{n+1})` with its
  gauge fixing as one weight (`TransportRule.gaugeFixingWeight`).

## Implementation notes

* The splittings hold for every set `Ω` of cubes of `𝗋_{n+1}` with the stated inclusions, not only
  for the region of the pair; the gauge-fixing weight splits by
  `TransportRule.gaugeFixingWeight_union`.
* The general lemmas belong next to their definitions: those on `softTerm` in
  `Proof/SoftTestFunction.lean`, those on `Label.gaugePoints` and `Label.gaugePointsOff` in
  `Core/StepRegions.lean`, `HistoryTests.regionTest_succ_unionSites` and
  `HistoryTests.deviationTestProduct_unionSites` in `Core/History.lean`, and
  `HistoryTests.zetaTerm_eq` in `Core/StepTests.lean`.  They are here to spare the many dependents
  of those files a rebuild.

## References

* Core, `thm:step-identity` (proof, "The grouping by the new region"), `def:step-regions`,
  `eq:new-omega`, `def:step-weights`(i), (ii), `def:soft-test`.
-/

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open CubeGrid

variable {N : ℕ}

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

/-- The points `𝖯¹` of the gauge fixing are the points of `T^{(n+1)}` in `D₂`
(`def:step-regions`(ii)). -/
theorem gaugePoints_eq_pointsIn :
    ℓ.gaugePoints hk P =
      (C.cells (ord + 1) hk).pointsIn ((C.r (ord + 1) hk).unionSites (ℓ.D₂ hk P)) :=
  rfl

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

namespace HistoryTests

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] (H : HistoryTests C G)
  {n : ℕ} (ℓ : Label C n) (hk : n < C.k) (g : ℝ) (Ω : Finset (C.r (n + 1) hk).Idx)

/-- **The test function `χ_{n+1}(Ω)` of a union `Ω` of cubes of `𝗋_{n+1}`** (Core,
`def:soft-test`) is the product of the soft plaquette tests of the cubes of `𝗌_{n+1}` in `Ω`. -/
theorem regionTest_succ_unionSites (W : GField G (C.cellNum (n + 1))) :
    H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) W =
      softProduct H.κs (H.ε (n + 1)) (fun c ↦ H.cubeTest.test (n + 1) hk c W)
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω) := by
  rw [H.regionTest_of_ne_zero n.succ_ne_zero, CubeTestParams.testProduct_eq_softProduct,
    inner_unionSites_of_dvd (C.s_side_dvd_r hk)]

/-- **The deviation tests `χ'_n(Ω)` of a union `Ω` of cubes of `𝗋_{n+1}`** (Core,
`def:step-weights`(ii)) are the product of the soft deviation tests of the cubes of `𝗌_{n+1}` in
`Ω`. -/
theorem deviationTestProduct_unionSites (V : GField G (C.cellNum n)) :
    H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) V =
      softProduct H.κs (2 * H.ϑ n) (fun c ↦ H.deviation n hk c V)
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω) := by
  rw [deviationTestProduct, inner_unionSites_of_dvd (C.s_side_dvd_r hk)]

/-- **The term of a pair in `ζ(Ω^c_{n+1})`** (`zetaTerm`, `def:step-weights`(i)) as the product of
the terms of the two decompositions off `Ω` and of the gauge-fixing weight of `𝖯¹ \ Ω`. -/
theorem zetaTerm_eq (P Q : Finset (C.s (n + 1) hk).Idx)
    (V : GField G (C.cellNum n)) (W : GField G (C.cellNum (n + 1))) :
    H.zetaTerm ℓ hk g Ω P Q V W =
      softTerm H.κs (H.ε (n + 1)) (fun c ↦ H.cubeTest.test (n + 1) hk c W)
          (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk) \
            refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω)
          (P \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω) *
        softTerm H.κs (2 * H.ϑ n) (fun c ↦ H.deviation n hk c V)
          (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P) \
            refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω)
          (Q \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω) *
        H.𝔱.gaugeFixingWeight n hk g (H.ε n).toReal (ℓ.gaugePointsOff hk P Ω) V := by
  simp only [zetaTerm, TransportRule.gaugeFixingWeight, mul_assoc]

end HistoryTests

end WilsonLoop

end CoreLean
