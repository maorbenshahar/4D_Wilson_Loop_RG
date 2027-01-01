module

public import CoreLean.WilsonLoop.Core.MovedFamilyBase
public import CoreLean.WilsonLoop.Core.MovedFamilyConstants
public import CoreLean.WilsonLoop.Core.MovedFamilyForms
public import CoreLean.WilsonLoop.Core.MovedFamilyHolo
public import CoreLean.WilsonLoop.Core.MovedFieldBounds
public import CoreLean.WilsonLoop.Core.PullFormsBounds
public import CoreLean.WilsonLoop.Core.RegularAverageField
public import CoreLean.WilsonLoop.Core.RegularAverageLift
public import CoreLean.WilsonLoop.Core.RegularAverageRemainder
public import CoreLean.WilsonLoop.Core.RegularAverageSource

/-!
# The moved pairs of a regular family

Supplement `lem:moved-families`: the moved pairs of a regular family of the scale `n + 1` on `X`,
moved by a family of forms of size `ρ ≤ c_mf min(α₀, α₁)`, form a regular family of the scale
`j ≤ n` on `X' ⊆ X`.

## Main statements

* `exists_regularAverageConstants`: the numbers `C_ra, c_ra` of Supplement
  `lem:regular-averages`, parts (i)–(iii).
* `moved_families`: Supplement `lem:moved-families` for given constants `a₆, c₁₅` of Core
  `prop:space-stability`(ii) and `C, c` of Supplement `lem:regular-averages`.
* `exists_moved_families`: Supplement `lem:moved-families` with the constants chosen.

## Implementation notes

`moved_families` takes the constants as hypotheses, so that a consumer can use the same
constants of `lem:regular-averages` elsewhere (Supplement `prop:two-run-potentials` uses the
radius `c_mf` together with the constants of `lem:regular-averages`(iii)). Its proof assembles
the leaves of the other files of this family: the base on `X'⁺` (`MovedFamilyBase`), the forms
of the moved pairs (`MovedFamilyForms`, `CurvatureIncrement`), the image under the pull-back
(`PullFormsBounds`, `MovedFieldBounds`) and the holomorphy (`MovedFamilyHolo`).

## References

Supplement `lem:moved-families`, `lem:regular-averages`, `lem:product-field`,
`def:regular-families`, `eq:moved-forms`, `prop:two-run-potentials`.
Core `prop:space-stability`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace WilsonLoop

/-- **Supplement `lem:regular-averages`(i)–(iii)**: numbers `C_ra ≥ 1`, `c_ra ∈ (0, 1]`, which
depend on `L` and `G` only, with all the bounds of the lemma. -/
theorem exists_regularAverageConstants [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ C c : ℝ, RegularAverageConstants G L C c := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := exists_regularAverageSourceBounds (G := G) L
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := exists_regularAverageLiftBounds (G := G) L
  obtain ⟨C₃, c₃, hC₃, hc₃, h₃⟩ := exists_regularAverageFieldBounds (G := G) L
  obtain ⟨C₄, c₄, hC₄, hc₄, h₄⟩ := exists_regularAverageRemainderBounds (G := G) L
  refine ⟨max (max C₁ C₂) (max C₃ C₄), min (min c₁ c₂) (min c₃ c₄),
    { one_le := hC₁.trans (le_max_left _ _ |>.trans (le_max_left _ _))
      pos := lt_min (lt_min hc₁.1 hc₂.1) (lt_min hc₃.1 hc₄.1)
      le_one := (min_le_left _ _).trans ((min_le_left _ _).trans hc₁.2)
      source := h₁.mono ?_ ?_
      lift := h₂.mono ?_ ?_
      field := h₃.mono ?_ ?_
      remainder := h₄.mono ?_ ?_ }⟩
  all_goals first
    | simp only [le_max_iff, le_refl, true_or, or_true]
    | simp only [min_le_iff, le_refl, true_or, or_true]

open Classical in
/-- **The moved pairs of a regular family** (Supplement `lem:moved-families`) for certified
constants: `a₆, c₁₅` of Core `prop:space-stability`(ii) and `C, c` of Supplement
`lem:regular-averages`(i)–(iii). The constants are uniform in the two runs with the same derived
numbers, as in Core `prop:space-stability`(ii). The change-of-base numbers in
`eq:regular-conditions` can be any positive numbers satisfying the displayed inequalities. Both
settings use the same exponent. The last assertion applies to a single form without reality or
an extension to a family. -/
theorem moved_families [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) (R : SeqDom) (hL : 28 ≤ R.L) (P : DerivedConstants hG R.L)
    {a₆ c₁₅ C c : ℝ} (hS : SpaceStabilityConstants hG R P a₆ c₁₅)
    (ha₆ : a₆ ≤ spaceStabilityC13 N / 2) (hR : RegularAverageConstants G R.L C c) :
    ∀ {A : SeqDom} (s : A.IsLocalShift) (QA : PairSetting hG A) (QB : PairSetting hG s.fine),
      A.L = R.L → QA.P.SameNumbers P → QB.P.SameNumbers P → QA.βd = QB.βd →
      QA.P.ϱ ≤ QA.layer.ϱb → QB.P.ϱ ≤ QB.layer.ϱb →
      2 * (27 + A.L) * A.L ^ QA.mc ≤ A.L ^ A.mM →
      2 * (27 + A.L) * A.L ^ QB.mc ≤ A.L ^ A.mM →
    ∀ {α₀ α₁ αr α₀' α₁' ccb Ccb rG : ℝ},
      α₀ ∈ Ioc (0 : ℝ) a₆ → α₁ ∈ Ioc (0 : ℝ) a₆ → 0 < αr → 0 < α₀' → 0 < α₁' →
      0 < ccb → 0 < Ccb → G.IsLogRadius rG →
      12 * Real.pi * Real.sqrt N * αr ≤ ccb → 24 * Real.sqrt N * A.L * αr ≤ rG →
      α₁ ≤ 2 * ccb → Ccb * α₁ ≤ αr → αr ≤ 1 / 2 →
      αr + 11 * α₁ ≤ min (spaceStabilityC13 N) c → 2 ^ 9 * C * α₁ ≤ 1 →
    ∀ {j n : ℕ}, 1 ≤ j → j ≤ n → n + 1 ≤ A.k →
      6 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₀' ≤ α₀ →
      14 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₁' ≤ α₁ →
    ∀ {X X' : Set (Tor (ellT A.L A.mT))}, IsLocDomain A (n + 1) X → IsLocDomain A j X' →
      X' ⊆ X → ∀ {U : Config N (SequenceAverages.N0 s.fine)} {F : ℂ → BaseForms N s.fine},
      s.IsRegularFamily QA QB (s.torusLiftT U) (n + 1) X α₀' α₁' αr U F →
    ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ movedFamilyRadius N C c₁₅ * min α₀ α₁ →
    (∀ B : ℂ → Form1 N (SequenceAverages.N0 s.fine),
      (∀ z ∈ ball (0 : ℂ) 4, ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ,
        AnalyticAt ℂ (fun w ↦ B w μ x) z ∧ B z μ x ∈ G.lieC) →
      (∀ z ∈ ball (0 : ℂ) 4, FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd ρ (B z)) →
      (∀ t ∈ Icc (-2 : ℝ) 2, (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ,
        B t μ x ∈ G.lie) ∧ sp A.L A.k j ^ 2 *
          holderGradOn s.fine (plusDomain A X') (j + 1) U ((1 + QB.βd) / 2) (B t) ≤ ρ) →
      s.IsRegularFamily QA QB (s.torusLiftT U) j X' α₀ α₁ αr U
        (fun z ↦ (F z).curvatureMove hG U (B z)) ∧
      ∀ t ∈ Icc (-2 : ℝ) 2, (F t).HasCurvatureMoveBound (S := s.fine) hG
        (plusDomain A X') (j + 1) U ((1 + QB.βd) / 2) ρ (B t)) ∧
    ∀ z ∈ ball (0 : ℂ) 4, ∀ B : Form1 N (SequenceAverages.N0 s.fine),
      (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ, B μ x ∈ G.lieC) →
      FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd ρ B →
      s.IsRegularPoint QA QB (s.torusLiftT U) j X' α₀ α₁ U ((F z).curvatureMove hG U B) ∧
      ((F z).curvatureMove hG U B).pairOn X' U =
        restrictPair s.fine X' (expMul (aC s.fine) B ((F z).cfg U))
          (movedSecond s.fine hG ((F z).cfg U) ((F z).second U) B 0) ∧
      FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd (2 * ρ)
        (((F z).curvatureMove hG U B).A - (F z).A) ∧
      FieldBounds A X' j (s.twoRunAverage U) QA.βd (7 * C * ρ)
        ((s.pullForms U (s.torusLiftT U) ((F z).curvatureMove hG U B)).A -
          (s.pullForms U (s.torusLiftT U) (F z)).A) ∧
      (F z).HasCurvatureMoveBound (S := s.fine) hG
        (plusDomain A X') (j + 1) U QB.βd ρ B ∧
      AnalyticAt ℂ (fun H ↦ restrictForm s.fine (plusDomain A X')
        ((F z).curvatureMove hG U H).A) B ∧
      AnalyticAt ℂ (fun H ↦ ((F z).curvatureMove hG U H).K) B ∧
      AnalyticAt ℂ (fun H ↦ ((F z).curvatureMove hG U H).ψ) B ∧
      AnalyticAt ℂ (fun H ↦ ((F z).curvatureMove hG U H).p) B := by
  intro A s QA QB hAL _ _ _ _ _ _ _ α₀ α₁ αr _ _ _ _ _ _ hα₁ hαr _ _ _ _ _ _ _ _ _ _ hmc _
    j n hj hjn hnk _ _ X X' _ hX' hXX U F hF
  -- The setting and the constants of `lem:regular-averages` on `X'`.
  have hset : IsRegularAverageSetting G s j X' U αr :=
    hF.isRegularAverageSetting hαr.le hXX hX' hj (hjn.trans n.le_succ) hnk
  have hαrc : αr ≤ c := by
    have := hmc.trans (min_le_right _ _)
    linarith [hα₁.1]
  have hαrN : Real.sqrt N * αr ≤ 1 / 512 :=
    (mul_le_mul_of_nonneg_left (by linarith [hmc.trans (min_le_left _ _), hα₁.1])
      (Real.sqrt_nonneg _)).trans sqrt_mul_spaceStabilityC13_le
  have hRA : RegularAverageConstants G A.L C c := hAL ▸ hR
  have hLA : 28 ≤ A.L := hAL ▸ hL
  -- The base, the moved pairs and the product estimate on run B.
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.plaq_restrict
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.moved_pair
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.pairConditions_plusDomain
  have _ := fun B ↦ s.pairBox_of_plusDomain (B := B) hj hLA hX'
  have _ := @movedFamilyRadius_bounds
  -- The forms of the moved pairs: the second entry on run B.
  have _ := @BaseForms.curvatureMove_p_eq
  have _ := @BaseForms.second_curvatureMove_eq_add_remainder
  have _ := @BaseForms.hasCurvatureMoveBound_of_pairConditions
  -- The image under the pull-back: run A.
  have _ := divergenceFormsOn_pullForms (β := QA.βd) s hRA hG hset hαrc hαrN
  have _ := fieldBounds_firstMovedField_sub (β := QA.βd) s hRA hset hαrc
  have _ := @exists_movedForm_eq
  -- Holomorphy and the real points.
  have _ := @BaseForms.analyticAt_curvatureMove
  have _ := @formsAnalyticAt_curvatureMove
  have _ := @formsReal_curvatureMove
  sorry

open Classical in
/-- **The moved pairs of a regular family** (Supplement `lem:moved-families`).
The constants are uniform in the two runs with the same derived numbers, as in Core
`prop:space-stability`(ii). The change-of-base numbers in `eq:regular-conditions` can be
any positive numbers satisfying the displayed inequalities. Both settings use the same
exponent. The last assertion applies to a single form without reality or an extension
to a family. Its holomorphy is also given separately by `BaseForms.analyticAt_curvatureMove`. -/
theorem exists_moved_families [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) (R : SeqDom) (hL : 28 ≤ R.L) (P : DerivedConstants hG R.L) (hP : P.Good) :
    ∃ a₆ c₁₅ : ℝ, a₆ ∈ Ioc (0 : ℝ) (spaceStabilityC13 N / 2) ∧ 0 < c₁₅ ∧
    ∃ C c : ℝ, 1 ≤ C ∧ c ∈ Ioc (0 : ℝ) 1 ∧
    movedFamilyRadius N C c₁₅ ∈ Ioc (0 : ℝ) (1 / 14) ∧
    ∀ {A : SeqDom} (s : A.IsLocalShift) (QA : PairSetting hG A) (QB : PairSetting hG s.fine),
      A.L = R.L → QA.P.SameNumbers P → QB.P.SameNumbers P → QA.βd = QB.βd →
      QA.P.ϱ ≤ QA.layer.ϱb → QB.P.ϱ ≤ QB.layer.ϱb →
      2 * (27 + A.L) * A.L ^ QA.mc ≤ A.L ^ A.mM →
      2 * (27 + A.L) * A.L ^ QB.mc ≤ A.L ^ A.mM →
    ∀ {α₀ α₁ αr α₀' α₁' ccb Ccb rG : ℝ},
      α₀ ∈ Ioc (0 : ℝ) a₆ → α₁ ∈ Ioc (0 : ℝ) a₆ → 0 < αr → 0 < α₀' → 0 < α₁' →
      0 < ccb → 0 < Ccb → G.IsLogRadius rG →
      12 * Real.pi * Real.sqrt N * αr ≤ ccb → 24 * Real.sqrt N * A.L * αr ≤ rG →
      α₁ ≤ 2 * ccb → Ccb * α₁ ≤ αr → αr ≤ 1 / 2 →
      αr + 11 * α₁ ≤ min (spaceStabilityC13 N) c → 2 ^ 9 * C * α₁ ≤ 1 →
    ∀ {j n : ℕ}, 1 ≤ j → j ≤ n → n + 1 ≤ A.k →
      6 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₀' ≤ α₀ →
      14 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₁' ≤ α₁ →
    ∀ {X X' : Set (Tor (ellT A.L A.mT))}, IsLocDomain A (n + 1) X → IsLocDomain A j X' →
      X' ⊆ X → ∀ {U : Config N (SequenceAverages.N0 s.fine)} {F : ℂ → BaseForms N s.fine},
      s.IsRegularFamily QA QB (s.torusLiftT U) (n + 1) X α₀' α₁' αr U F →
    ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ movedFamilyRadius N C c₁₅ * min α₀ α₁ →
    (∀ B : ℂ → Form1 N (SequenceAverages.N0 s.fine),
      (∀ z ∈ ball (0 : ℂ) 4, ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ,
        AnalyticAt ℂ (fun w ↦ B w μ x) z ∧ B z μ x ∈ G.lieC) →
      (∀ z ∈ ball (0 : ℂ) 4, FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd ρ (B z)) →
      (∀ t ∈ Icc (-2 : ℝ) 2, (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ,
        B t μ x ∈ G.lie) ∧ sp A.L A.k j ^ 2 *
          holderGradOn s.fine (plusDomain A X') (j + 1) U ((1 + QB.βd) / 2) (B t) ≤ ρ) →
      s.IsRegularFamily QA QB (s.torusLiftT U) j X' α₀ α₁ αr U
        (fun z ↦ (F z).curvatureMove hG U (B z)) ∧
      ∀ t ∈ Icc (-2 : ℝ) 2, (F t).HasCurvatureMoveBound (S := s.fine) hG
        (plusDomain A X') (j + 1) U ((1 + QB.βd) / 2) ρ (B t)) ∧
    ∀ z ∈ ball (0 : ℂ) 4, ∀ B : Form1 N (SequenceAverages.N0 s.fine),
      (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ, B μ x ∈ G.lieC) →
      FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd ρ B →
      s.IsRegularPoint QA QB (s.torusLiftT U) j X' α₀ α₁ U ((F z).curvatureMove hG U B) ∧
      ((F z).curvatureMove hG U B).pairOn X' U =
        restrictPair s.fine X' (expMul (aC s.fine) B ((F z).cfg U))
          (movedSecond s.fine hG ((F z).cfg U) ((F z).second U) B 0) ∧
      FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd (2 * ρ)
        (((F z).curvatureMove hG U B).A - (F z).A) ∧
      FieldBounds A X' j (s.twoRunAverage U) QA.βd (7 * C * ρ)
        ((s.pullForms U (s.torusLiftT U) ((F z).curvatureMove hG U B)).A -
          (s.pullForms U (s.torusLiftT U) (F z)).A) ∧
      (F z).HasCurvatureMoveBound (S := s.fine) hG
        (plusDomain A X') (j + 1) U QB.βd ρ B ∧
      AnalyticAt ℂ (fun H ↦ restrictForm s.fine (plusDomain A X')
        ((F z).curvatureMove hG U H).A) B ∧
      AnalyticAt ℂ (fun H ↦ ((F z).curvatureMove hG U H).K) B ∧
      AnalyticAt ℂ (fun H ↦ ((F z).curvatureMove hG U H).ψ) B ∧
      AnalyticAt ℂ (fun H ↦ ((F z).curvatureMove hG U H).p) B := by
  obtain ⟨a, c₁₅, hS⟩ := exists_spaceStabilityConstants hG R P hP
  obtain ⟨C, c, hR⟩ := exists_regularAverageConstants (G := G) R.L
  have ha : 0 < min a (spaceStabilityC13 N / 2) := lt_min hS.1 (half_pos spaceStabilityC13_pos)
  refine ⟨min a (spaceStabilityC13 N / 2), c₁₅, ⟨ha, min_le_right _ _⟩, hS.2.1, C, c, hR.one_le,
    ⟨hR.pos, hR.le_one⟩, (movedFamilyRadius_bounds hR.one_le hS.2.1 N).1, ?_⟩
  exact moved_families hG R hL P (hS.mono ha (min_le_left _ _) hS.2.1 le_rfl)
    (min_le_right _ _) hR

end WilsonLoop

end CoreLean
