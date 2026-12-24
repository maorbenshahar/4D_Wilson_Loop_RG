module

public import CoreLean.WilsonLoop.Core.IntegrandTestBound

/-!
# The operation `𝐑` keeps the domination by the tests — the quantitative form of `lem:box-tests`

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`) acts
on a term `τ_t` through its parts: the term `τ_{t,𝒳}` (the term with the bounded factors of the
decomposition, `CoreTerm.rDecompositionTerm`), on which each `𝐑_X` resamples the field of the box
`Λ_X` and multiplies the integrand by `χ_n(X^{∼-6})` (first class) or `1 - χ_n(X^{∼-6})` (second
class).  `lem:box-tests` says that the test function `χ_n(Ω'_n)` of the new label consists of the
factors of `χ_n(Ω_n)`, of the tests of the cubes of `𝗌_n` in `X \ W_{n-1}^{∼4}` which a term of a
fresh density carries, and of `χ_n(X^{∼-6})` for the components of the first class.  This file
proves the quantitative form: a part of `𝐑` on a term whose integrand is dominated by the tests of
a fresh density (`CoreTerm.freshTest`) is dominated by its test function, which keeps "`Φ` is
bounded" along the construction (`def:density`(iv) at the next order).

## Main statements

* `HistoryTests.le_labelTest_rLabel` (`lem:box-tests`): the new test function is at least the
  product of `χ_n(Ω_n)`, of the tests of a fresh density outside it and of `χ_n(X^{∼-6})` for the
  components of the first class, the first two at a field which agrees with the new one off the
  boxes.
* `Label.norm_integrand_rComponentsTerm_le` (`def:r-operation`(iii)): the integrand of a part of
  `Π_X 𝐑_X` is at most that of the term at the base point times `χ_n(X^{∼-6})` of the components
  of the first class, at the block field of the part.
* `CoreTerm.isBigO_integrand_rOperationCoreTerm`: a part of `𝐑` on a term dominated by the tests of
  a fresh density is dominated by its test function.
* `Density.isBigO_integrand_term_rOperationMean_mulFactor_stepOpt`: the terms of `𝐑 F T ϱ` are
  dominated by their test functions, for step data with which the step carries a bounded factor.

## References

* Core `def:r-operation`(ii), (iii), `eq:r-component`, `lem:box-tests`, `def:density`(iv).
-/

@[expose] public section

open Asymptotics Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open CubeGrid

variable {N : ℕ}

namespace HistoryTests

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]
  (H : HistoryTests C G) {n : ℕ} {ℓ : Label C n} {P : OperationParams} {ρ : ℓ.RChoice}

/-- **The test function of the new label is at least the product of the tests which a part of `𝐑`
on a term of a fresh density carries** (Core, `lem:box-tests`, quantitative form), for a choice
which treats small and old components, at a gauge field `V_n` of `T^{(n)}` and a field `V'_n` which
agrees with it off the bonds with an end in the boxes:
`χ_n(Ω_n)(V'_n) · χ_n(freshTestRegion)(V'_n) · ∏_{X ∈ 𝒳₁} χ_n(X^{∼-6})(V_n) ≤ χ_n(Ω'_n)(V_n)`.
Every cube of the new test function is a cube of `χ_n(Ω_n)`, a cube of `X \ W_{n-1}^{∼4}` for a
treated component `X` (a cube of `χ_n(Ω_n)` or of `Label.freshTestCubes`), or a cube of `X^{∼-6}`
for a component of the first class (`Label.inner_densityTestRegion_rLabel_subset`); the first two
kinds read the field off the boxes (`Label.RChoice.TreatsSmallOld.disjoint_cubeSupport_treatedBox`,
`Label.RChoice.TreatsSmallOld.disjoint_cubeSupport_treatedBox_of_mem_sdiff`), and all the tests take
their values in `[0, 1]` (`prod_regionTest_le_of_forall`).  The qualitative form is
`labelTest_rLabel_ne_zero`. -/
theorem le_labelTest_rLabel (hρ : ρ.TreatsSmallOld P) (hLR : 27 < C.L * C.R n)
    {V V' : GField G (C.cellNum n)}
    (hVV' : ∀ b ∉ C.bondsMeeting n ℓ.ord_le (ρ.treated.biUnion (ℓ.treatedBox P)),
      V b.1 b.2 = V' b.1 b.2) :
    H.labelTest ℓ V' * H.regionTest n ℓ.ord_le (ℓ.freshTestRegion P) V' *
      ∏ X ∈ ρ.first, ℓ.componentTest X H V ≤ H.labelTest (ℓ.rLabel ρ hLR) V := by
  have hV' : ∀ b ∉ C.bondsMeeting n ℓ.ord_le (ρ.treated.biUnion (ℓ.treatedBox P)),
      V' b.1 b.2 = V b.1 b.2 := fun b hb ↦ (hVV' b hb).symm
  -- The factors are indexed by `Bool ⊕ ρ.first`: `inl true` is the test region
  -- `densityTestRegion` of the old label and `inl false` the region `freshTestRegion P` of the
  -- fresh tests, both read at `V'`; `inr X` is the core of the component `X` of the first class,
  -- read at `V`.
  have key := H.prod_regionTest_le_of_forall (X := (ℓ.rLabel ρ hLR).densityTestRegion) (V := V)
    (s := (univ : Finset Bool).disjSum ρ.first)
    (X' := Sum.elim (fun b ↦ bif b then ℓ.densityTestRegion else ℓ.freshTestRegion P)
      ℓ.componentCore)
    (V' := Sum.elim (fun _ ↦ V') fun _ ↦ V) fun c hc ↦ by
      rcases mem_union.1 (Label.inner_densityTestRegion_rLabel_subset hρ hLR hc) with hc | hc
      · rcases mem_union.1 hc with hc | hc
        · exact ⟨.inl true, by simp, hc, Label.RChoice.eqOnBondsIn_cubeSupport hV'
            (hρ.disjoint_cubeSupport_treatedBox hc)⟩
        obtain ⟨X, hX, hcX⟩ := mem_biUnion.1 hc
        by_cases hcA : c ∈ (C.s n ℓ.ord_le).inner ℓ.densityTestRegion
        · exact ⟨.inl true, by simp, hcA, Label.RChoice.eqOnBondsIn_cubeSupport hV'
            (hρ.disjoint_cubeSupport_treatedBox hcA)⟩
        refine ⟨.inl false, by simp, ?_, Label.RChoice.eqOnBondsIn_cubeSupport hV'
          (hρ.disjoint_cubeSupport_treatedBox_of_mem_sdiff (hρ X hX) hcX)⟩
        simpa only [Sum.elim_inl, Bool.cond_false, Label.inner_freshTestRegion] using
          Label.mem_freshTestCubes.2
            ⟨⟨X, Label.mem_smallOldComponents.2 (hρ X hX), hcX⟩, hcA⟩
      · obtain ⟨X, hX, hcX⟩ := mem_biUnion.1 hc
        exact ⟨.inr X, by simp [hX], hcX, fun _ _ ↦ rfl⟩
  rwa [prod_disjSum, Fintype.prod_bool] at key

end HistoryTests

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier]
  {P : ROperationParams} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}

/-- **The integrand of a part of `Π_{X ∈ l} 𝐑_X` is at most that of the term at the base point
times the tests `χ_n(X^{∼-6})` of the components of the first class** (Core, `def:r-operation`(iii),
`eq:r-component`), at the block field of the part, for a list of distinct small and old components:
each `𝐑_X` resamples the field of its box and multiplies the integrand by `χ_n(X^{∼-6})` (first
class) or by `1 - χ_n(X^{∼-6}) ∈ [0, 1]`, and the later resamplings, of the boxes of the other
components, do not change the field which `χ_n(X^{∼-6})` reads (`componentTest_glue_of_disjoint`).
The quantitative form of `integrand_ne_zero_of_rComponentsTerm` and
`componentTest_ne_zero_of_rComponentsTerm`. -/
theorem norm_integrand_rComponentsTerm_le {l : List (Finset (C.pi n ℓ.ord_le).Idx)}
    (hl : ∀ X ∈ l, ℓ.IsSmallOld P.toOperationParams X) (hnd : l.Nodup)
    (𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (u : ExpansionTerm (GField G (C.cellNum n)))
    (x : (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ u).Field) :
    ‖(ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ u).integrand x‖ ≤
      ‖u.integrand (ℓ.rComponentsTermBase P 𝔫 r s l 𝒳₁ u x)‖ *
        ∏ X ∈ 𝒳₁ with X ∈ l,
          ℓ.componentTest X 𝔫.toHistoryTests ((ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ u).toBlock x) := by
  induction l with
  | nil => simp
  | cons Y l ih =>
    obtain ⟨hYl, hnd⟩ := List.nodup_cons.1 hnd
    have ih := ih (fun Z hZ ↦ hl Z (List.mem_cons_of_mem _ hZ)) hnd x.1
    set W := (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ u).toBlock x.1
    set W' := GField.glue (ℓ.treatedBoxBonds P Y) x.2 W
    change ‖(ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ u).integrand x.1 *
        (ℓ.componentWeight Y 𝔫.toHistoryTests (decide (Y ∈ 𝒳₁)) W' : ℂ)‖ ≤
      ‖u.integrand (ℓ.rComponentsTermBase P 𝔫 r s l 𝒳₁ u x.1)‖ *
        ∏ X ∈ 𝒳₁ with X ∈ Y :: l, ℓ.componentTest X 𝔫.toHistoryTests W'
    -- the later resampling of the box of `Y` does not change the tests of the other components
    have hprod : ∏ X ∈ 𝒳₁ with X ∈ l, ℓ.componentTest X 𝔫.toHistoryTests W' =
        ∏ X ∈ 𝒳₁ with X ∈ l, ℓ.componentTest X 𝔫.toHistoryTests W :=
      prod_congr rfl fun X hX ↦ by
        have hXl := (mem_filter.1 hX).2
        exact componentTest_glue_of_disjoint X _ ((hl X (List.mem_cons_of_mem _ hXl))
          |>.disjoint_treatedBoxBonds_bondsWithin (hl Y List.mem_cons_self)
            fun h ↦ hYl (h ▸ hXl)) _ _
    have hw := ℓ.componentWeight_nonneg Y 𝔫.toHistoryTests (decide (Y ∈ 𝒳₁)) W'
    have hP := prod_nonneg fun X (_ : X ∈ 𝒳₁.filter (· ∈ l)) ↦
      (ℓ.componentTest_mem_Icc X 𝔫.toHistoryTests W).1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
    by_cases hY : Y ∈ 𝒳₁
    · have hf : 𝒳₁.filter (· ∈ Y :: l) = insert Y (𝒳₁.filter (· ∈ l)) := by
        ext X
        simp only [mem_filter, List.mem_cons, mem_insert]
        constructor
        · rintro ⟨hX, rfl | hXl⟩ <;> simp_all
        · rintro (rfl | ⟨hX, hXl⟩) <;> simp_all
      rw [hf, prod_insert fun h ↦ hYl (mem_filter.1 h).2, hprod, decide_eq_true hY,
        componentWeight_true]
      have hY₀ := (ℓ.componentTest_mem_Icc Y 𝔫.toHistoryTests W').1
      calc _ ≤ ‖u.integrand (ℓ.rComponentsTermBase P 𝔫 r s l 𝒳₁ u x.1)‖ *
            (∏ X ∈ 𝒳₁ with X ∈ l, ℓ.componentTest X 𝔫.toHistoryTests W) *
              ℓ.componentTest Y 𝔫.toHistoryTests W' := by gcongr
        _ = _ := by ring
    · have hf : 𝒳₁.filter (· ∈ Y :: l) = 𝒳₁.filter (· ∈ l) := by
        ext X
        simp only [mem_filter, List.mem_cons]
        constructor
        · rintro ⟨hX, rfl | hXl⟩
          exacts [absurd hX hY, ⟨hX, hXl⟩]
        · exact fun ⟨hX, hXl⟩ ↦ ⟨hX, Or.inr hXl⟩
      have hw₁ := (abs_le.1 (ℓ.abs_componentWeight_le_one Y 𝔫.toHistoryTests
        (decide (Y ∈ 𝒳₁)) W')).2
      rw [hf, hprod]
      calc _ ≤ ‖u.integrand (ℓ.rComponentsTermBase P 𝔫 r s l 𝒳₁ u x.1)‖ *
            (∏ X ∈ 𝒳₁ with X ∈ l, ℓ.componentTest X 𝔫.toHistoryTests W) * 1 := by gcongr
        _ = _ := mul_one _

end Label

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {t : CoreTerm C G n} {c : DensityConstants C G}

/-- **A part of `𝐑` on a term dominated by the tests of a fresh density is dominated by its test
function** (Core, `def:r-operation`, `lem:box-tests`, `def:density`(iv)), for a choice which
treats small and old components, the stages reading the tests of the constants: the integrand of
the part is at most that of the term at the base point, times the bounded factor of the
decomposition (`CoreTerm.bddAbove_range_rDecompositionWeight`) and the tests `χ_n(X^{∼-6})` of the
components of the first class (`Label.norm_integrand_rComponentsTerm_le`); the integrand of the
term is dominated by `χ_n(Ω_n)` and the tests of a fresh density at the base point, which read the
field off the boxes; and the new test function `χ_n(Ω'_n)` is at least the product of all these
tests (`HistoryTests.le_labelTest_rLabel`).  The quantitative form of
`HasHistorySupport.rOperationCoreTerm`. -/
theorem isBigO_integrand_rOperationCoreTerm {P : ROperationParams} {hL : 28 ≤ C.L}
    {𝔫 : StageNumbers C G} {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {𝔱 : TransportRule G C.toScales} {ρ : t.label.RChoice}
    (h : t.integrand =O[⊤] t.freshTest c P.toOperationParams)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).integrand =O[⊤]
      (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).testFunction c := by
  obtain ⟨M, hM₀, hM⟩ := h.exists_pos
  rw [isBigOWith_top] at hM
  obtain ⟨B, hB⟩ := t.bddAbove_range_rDecompositionWeight P hL 𝔫 r s ρ.treated
  refine isBigO_top.2 ⟨B * M, fun x ↦ ?_⟩
  set y := t.rOperationBase P hL 𝔫 r s ρ x
  have hpart := Label.norm_integrand_rComponentsTerm_le (𝔫 := 𝔫) (r := r) (s := s)
    (fun X hX ↦ hρ X (mem_toList.1 hX)) (nodup_toList _) ρ.first
    (t.rDecompositionTerm P hL 𝔫 r s ρ.treated).toExpansionTerm x
  rw [filter_true_of_mem fun X hX ↦ mem_toList.2 (ρ.first_subset hX), h𝔫] at hpart
  have hw := t.rDecompositionWeight_nonneg P hL 𝔫 r s ρ.treated y
  have hdec : ‖(t.rDecompositionTerm P hL 𝔫 r s ρ.treated).integrand y‖ ≤ B * ‖t.integrand y‖ := by
    rw [integrand_rDecompositionTerm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hB ⟨y, rfl⟩) (norm_nonneg _)
  have hB₀ : 0 ≤ B := hw.trans (hB ⟨y, rfl⟩)
  have hnew := c.historyTests.le_labelTest_rLabel hρ (C.lt_L_mul_R_of_le_L hL n)
    (V := (t.rOperationTerm P hL 𝔫 r s ρ).toBlock x) (V' := t.toBlock y) fun b hb ↦
      toBlock_rOperationTerm_of_forall_notMem x fun X hX hbX ↦
        hb (Scales.bondsMeeting_mono (subset_biUnion_of_mem _ hX) hbX)
  have hfresh := t.freshTest_mem_Icc (c := c) P.toOperationParams y
  have hfirst := prod_nonneg fun X (_ : X ∈ ρ.first) ↦ (t.label.componentTest_mem_Icc X
    c.historyTests ((t.rOperationTerm P hL 𝔫 r s ρ).toBlock x)).1
  rw [testFunction, label_rOperationCoreTerm, Real.norm_of_nonneg
    (c.historyTests.labelTest_mem_Icc _ _).1]
  calc ‖(t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).integrand x‖
      ≤ B * (M * ‖t.freshTest c P.toOperationParams y‖) *
          ∏ X ∈ ρ.first, t.label.componentTest X c.historyTests
            ((t.rOperationTerm P hL 𝔫 r s ρ).toBlock x) :=
        hpart.trans (mul_le_mul_of_nonneg_right (hdec.trans (by gcongr; exact hM y)) hfirst)
    _ = B * M * (t.freshTest c P.toOperationParams y * ∏ X ∈ ρ.first,
          t.label.componentTest X c.historyTests ((t.rOperationTerm P hL 𝔫 r s ρ).toBlock x)) := by
        rw [Real.norm_of_nonneg hfresh.1]
        ring
    _ ≤ B * M * c.historyTests.labelTest (Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n))
          ((t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).toBlock x) :=
        mul_le_mul_of_nonneg_left hnew (mul_nonneg hB₀ hM₀.le)

end CoreTerm

namespace Density

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The terms of `𝐑 F T ϱ` are dominated by their test functions** (Core, `lem:box-tests`,
`def:density`(iv), at the next order) when the step carries a bounded factor: the
terms of `T ϱ` are dominated by the tests of a fresh density (`isBigO_integrand_term_stepOpt`),
the factor `F` keeps this (`CoreTerm.isBigO_integrand_mulFactor`), and the operation, with the
stages of the constants, turns it into the domination by the new test functions
(`CoreTerm.isBigO_integrand_rOperationCoreTerm`); the weight of the orientations is a constant. -/
theorem isBigO_integrand_term_rOperationMean_mulFactor_stepOpt {σ : Option (ϱ.StepData c hk)}
    (hσ : ∀ σ' ∈ σ, σ'.FactorHyp) (a : ℝ) (P : ROperationParams) (hL : 28 ≤ C.L) (g : ℕ → ℝ)
    (s : ℝ) (𝔱 : TransportRule G C.toScales)
    (p : (((ϱ.stepOpt σ).mulFactor a).rOperationMean P hL (c.stageNumbers g) s c 𝔱).Index) :
    ((((ϱ.stepOpt σ).mulFactor a).rOperationMean P hL (c.stageNumbers g) s c 𝔱).term
      p).integrand =O[⊤]
      ((((ϱ.stepOpt σ).mulFactor a).rOperationMean P hL (c.stageNumbers g) s c 𝔱).term
        p).testFunction c := by
  have h := CoreTerm.isBigO_integrand_rOperationCoreTerm (𝔱 := 𝔱) (r := p.2.1.extend) (s := s)
    (hL := hL) (𝔫 := c.stageNumbers g) (CoreTerm.isBigO_integrand_mulFactor
      (isBigO_integrand_term_stepOpt hσ P.toOperationParams p.1) a) rfl p.2.2.treatsSmallOld
  exact (h.mul_of_norm_le fun _ ↦ le_rfl).congr_left fun _ ↦ rfl

end Density

end WilsonLoop

end CoreLean
