import CoreLean.WilsonLoop.Core.BoxDensityBound
import CoreLean.WilsonLoop.Core.RIntegratedCoreTerm
import CoreLean.WilsonLoop.Core.ROperationTestBound

/-!
# The operation with the first class integrated out keeps the domination by the tests

A part of the operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:r-operation`) on a term `τ_t`, with the old fields of the first class integrated out, is the
term `rCoreTerm` of `Core/RIntegratedCoreTerm.lean`.  If the integrand of `τ_t` is dominated by the
tests of a fresh density (`CoreTerm.freshTest`), the new integrand is dominated by the new test
function `χ_n(Ω'_n)` ("`Φ` is bounded" at the next order, `def:density`(iv)).  The new integrand
contains the densities `w^r_X/𝒩^r_X` of the boxes, which are bounded only at the fields of
`prop:box-denominator` (`Label.HasBoxDensityBound`, from `exists_boxDensity_le`); where the old
integrand and the factors `Π^Θ_X` do not vanish, the new field is such a field.

## Main definitions

* `Label.HasBoxDensityBound`: a number bounds the densities of the boxes at the fields at which the
  tests of `prop:box-denominator` do not vanish.

## Main statements

* `DensityTerm.ComponentForm.ROperationData.rBoxDensity_le_of_ne_zero`: the densities of the boxes
  are bounded at the new field over an old field where the old integrand and the factors of the
  operation do not vanish.
* `DensityTerm.ComponentForm.ROperationData.isBigO_integrand_rCoreTerm`: the new term is dominated
  by its test function.
* `DensityTerm.ComponentForm.ROperationData.IsConstruction.ae_history_rCoreTerm`: for the integrals
  of the construction, almost every field at which the new test function does not vanish lies in the
  new history set.

## References

* Core, `def:r-operation`, `lem:r-term`, `eq:box-density`, `lem:box-tests`, `thm:r-operation`(v),
  `def:density`(iv).
-/

open Asymptotics Finset MeasureTheory

open scoped NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The number `k` bounds the densities `w^r_X/𝒩^r_X` of the boxes of `𝒳`** (Core,
`eq:box-density`, `prop:box-denominator`) at the fields at which the tests of
`prop:box-denominator` do not vanish.  Such numbers exist for the numbers of the construction
(`exists_boxDensity_le`). -/
def Label.HasBoxDensityBound (ℓ : Label C n) (P : ROperationParams) (𝔫 : StageNumbers C G)
    (r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (k : ℝ) : Prop :=
  ∀ X ∈ 𝒳, ∀ V, ℓ.IsBoxTested P X 𝔫 V → ℓ.boxDensity P X 𝔫 (r X) s V ≤ k

omit [NeZero N] in
/-- The weight of a part is at most the product of the tests of its first class. -/
theorem Label.componentsWeight_le_prod_componentTest (ℓ : Label C n) (H : HistoryTests C G)
    {𝒳 𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h : 𝒳₁ ⊆ 𝒳) (V : GField G (C.cellNum n)) :
    ℓ.componentsWeight 𝒳 𝒳₁ H V ≤ ∏ X ∈ 𝒳₁, ℓ.componentTest X H V := by
  rw [componentsWeight_eq, inter_eq_right.2 h]
  have hI (X : Finset (C.pi n ℓ.ord_le).Idx) := ℓ.componentTest_mem_Icc X H V
  exact mul_le_of_le_one_right (prod_nonneg fun X _ ↦ (hI X).1)
    (prod_le_one₀ (fun X _ ↦ sub_nonneg.2 (hI X).2) fun X _ ↦ sub_le_self _ (hI X).1)

namespace DensityTerm.ComponentForm.ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  {D : f.ROperationData P} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales} {ρ : t.label.RChoice} {k : ℝ}

/-- **The densities of the boxes are bounded where the operation reads them** (Core, `lem:r-term`,
`prop:box-denominator`, `lem:box-tests`): at the new field `V_n` over an old field at which the
integrand, the tests of a fresh density and the factors `Π^Θ_X` do not vanish. -/
theorem rBoxDensity_le_of_ne_zero (h𝔫 : 𝔫.toHistoryTests = c.historyTests)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (ht : t.HasStageField P 𝔫)
    (hD : ∀ X : ρ.first, (D.first X.2).IsOverSlab) (hk₀ : 0 ≤ k)
    (hk : t.label.HasBoxDensityBound P 𝔫 r s ρ.treated k)
    {y : f.RSpace P (C.lt_L_mul_R_of_le_L hL n) ρ} {β : D.RCoord ρ}
    (hβ : D.rDens (D.rBlock y) β ≠ 0) (hΦ : t.integrand (D.oldPoint y β) ≠ 0)
    (htest : t.freshTest c P.toOperationParams (D.oldPoint y β) ≠ 0)
    (hw₁ : t.rDecompositionWeight P hL 𝔫 r s ρ.treated (D.oldPoint y β) ≠ 0) :
    t.label.rBoxDensity P 𝔫 r s ρ.treated (D.rBlock y) ≤ k ^ #ρ.treated := by
  refine Label.rBoxDensity_le hk₀ fun X hX ↦ hk X hX _ ?_
  have hold (b : Fin 4 × Site (C.cellNum n))
      (hb : ∀ Y ∈ ρ.treated, b ∉ t.label.treatedBoxBonds P Y) :
      t.toBlock (D.oldPoint y β) b.1 b.2 = D.rBlock y b.1 b.2 := D.toBlock_oldPoint_eq hD y β hβ hb
  refine hρ.isBoxTested hX (fun b hbX hb ↦ (ht _ hΦ X (hρ X hX) b hbX hb).trans
      (hold b fun Y hY hbY ↦ ?_))
    (CoreTerm.boxTestFactorAt_ne_zero_of_operationGaugeFactor_ne_zero
      (t.operationGaugeFactor_ne_zero_of_rDecompositionWeight_ne_zero P hL 𝔫 hX hw₁)) hold ?_
  · rcases eq_or_ne X Y with rfl | hXY
    · exact hb hbY
    · exact disjoint_left.1 ((hρ X hX).disjoint_treatedBoxBonds_bondsWithin (hρ Y hY) hXY) hbY hbX
  · rw [h𝔫]
    exact c.historyTests.regionTest_sdiff_oldNbhd_ne_zero (hρ X hX) (left_ne_zero_of_mul htest)
      (right_ne_zero_of_mul htest)

/-- **The part of `𝐑` on a term, the first class integrated out, is dominated by its test function**
(Core, `def:r-operation`, `lem:box-tests`, `thm:r-operation`(v), `def:density`(iv)), for a term
dominated by the tests of a fresh density, a choice which treats small and old components, stages
reading the tests of the constants, a bound `k` of the densities of the boxes at the fields of
`prop:box-denominator`, and a bound `m` of the masses of the integrals over the first class. -/
theorem isBigO_integrand_rCoreTerm (h : t.integrand =O[⊤] t.freshTest c P.toOperationParams)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (ht : t.HasStageField P 𝔫) (hD : ∀ X : ρ.first, (D.first X.2).IsOverSlab)
    (hk : t.label.HasBoxDensityBound P 𝔫 r s ρ.treated k) {m : ℝ≥0}
    (hm : ∀ X : ρ.first, ∀ W, (D.first X.2).mass W ≤ m) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).integrand =O[⊤]
      (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).testFunction c := by
  obtain ⟨M, hM₀, hM⟩ := h.exists_pos
  rw [isBigOWith_top] at hM
  obtain ⟨B, hB⟩ := t.bddAbove_range_rDecompositionWeight P hL 𝔫 r s ρ.treated
  set K := max k 0 ^ #ρ.treated
  have hK : 0 ≤ K := pow_nonneg (le_max_right _ _) _
  refine isBigO_top.2 ⟨M * B * K * m ^ #ρ.first,
    fun (y : f.RSpace P (C.lt_L_mul_R_of_le_L hL n) ρ) ↦ ?_⟩
  set χ := c.historyTests.labelTest (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)) (D.rBlock y)
  have hχ : 0 ≤ χ := (c.historyTests.labelTest_mem_Icc _ _).1
  have hB₀ : 0 ≤ B := (t.rDecompositionWeight_nonneg P hL 𝔫 r s ρ.treated (D.basePoint y)).trans
    (hB ⟨_, rfl⟩)
  change ‖D.rIntegrand hL 𝔫 r s t.integrand y‖ ≤ _ * ‖χ‖
  rw [Real.norm_of_nonneg hχ, mul_right_comm]
  refine D.norm_rIntegrand_le hm (fun β hβ ↦ ?_) (by positivity)
  set x := D.oldPoint y β
  have hrhs : 0 ≤ M * B * K * χ := by positivity
  by_cases hΦ : t.integrand x = 0
  · simpa [hΦ] using hrhs
  by_cases hw₁ : t.rDecompositionWeight P hL 𝔫 r s ρ.treated x = 0
  · simpa [rFactor, x, hw₁] using hrhs
  have hfresh := t.freshTest_mem_Icc (c := c) P.toOperationParams x
  have hMx := hM x
  rw [Real.norm_of_nonneg hfresh.1] at hMx
  have htest : t.freshTest c P.toOperationParams x ≠ 0 := fun h0 ↦
    hΦ (norm_le_zero_iff.1 (by simpa [h0] using hMx))
  have hbox := D.rBoxDensity_le_of_ne_zero h𝔫 hρ ht hD (le_max_right k 0)
    (fun X hX V hV ↦ (hk X hX V hV).trans (le_max_left _ _)) hβ hΦ htest hw₁
  have hnew := c.historyTests.le_labelTest_rLabel hρ (C.lt_L_mul_R_of_le_L hL n)
    (V := D.rBlock y) (V' := t.toBlock x) fun b hb ↦ (D.toBlock_oldPoint_eq hD y β hβ
      fun X hX hbX ↦ hb (Scales.bondsMeeting_mono (subset_biUnion_of_mem _ hX) hbX)).symm
  have hw := t.label.componentsWeight_le_prod_componentTest 𝔫.toHistoryTests ρ.first_subset
    (D.rBlock y)
  rw [h𝔫] at hw
  have hw₀ := t.label.componentsWeight_nonneg ρ.treated ρ.first c.historyTests (D.rBlock y)
  calc ‖t.integrand x‖ * D.rFactor hL 𝔫 r s y β
      ≤ M * t.freshTest c P.toOperationParams x *
          ((∏ X ∈ ρ.first, t.label.componentTest X c.historyTests (D.rBlock y)) * K * B) := by
        rw [rFactor, h𝔫]
        have h₁ := t.label.rBoxDensity_nonneg P 𝔫 r s ρ.treated (D.rBlock y)
        have h₂ := t.rDecompositionWeight_nonneg P hL 𝔫 r s ρ.treated x
        have h₃ := hB ⟨x, rfl⟩
        have h₄ := hw₀.trans hw
        gcongr
        exact mul_nonneg hM₀.le hfresh.1
    _ = M * B * K * (t.freshTest c P.toOperationParams x *
          ∏ X ∈ ρ.first, t.label.componentTest X c.historyTests (D.rBlock y)) := by ring
    _ ≤ M * B * K * χ := mul_le_mul_of_nonneg_left hnew (by positivity)

/-! ### For the integrals of the construction -/

/-- The old fields which the integrals of the construction over the first class give lie over the
field `V_n` on the slabs. -/
theorem IsConstruction.isOverSlab_first (h : D.IsConstruction hL 𝔫 s)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (X : ρ.first) : (D.first X.2).IsOverSlab :=
  h.isOverSlab ⟨X, ρ.first_subset_largeComponents X.2⟩ (hρ X (ρ.first_subset X.2))

/-- One number bounds the masses of the integrals of the construction over a first class. -/
theorem IsConstruction.exists_forall_mass_le (h : D.IsConstruction hL 𝔫 s)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    ∃ m : ℝ≥0, ∀ X : ρ.first, ∀ W, (D.first X.2).mass W ≤ m := by
  choose m hm using fun X : ρ.first ↦ h.exists_mass_le
    ⟨X, ρ.first_subset_largeComponents X.2⟩ (hρ X (ρ.first_subset X.2))
  exact ⟨univ.sup m, fun X W ↦ (hm X W).trans (ENNReal.coe_le_coe.2 (le_sup (mem_univ X)))⟩

/-- **The part of `𝐑` on a term of the construction is dominated by its test function** (Core,
`thm:r-operation`(v), `lem:box-tests`, `def:density`(iv)): `isBigO_integrand_rCoreTerm` for the
integrals of the construction. -/
theorem IsConstruction.isBigO_integrand_rCoreTerm (hc : D.IsConstruction hL 𝔫 s)
    (h : t.integrand =O[⊤] t.freshTest c P.toOperationParams)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (ht : t.HasStageField P 𝔫) (hk : t.label.HasBoxDensityBound P 𝔫 r s ρ.treated k) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).integrand =O[⊤]
      (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).testFunction c :=
  let ⟨_, hm⟩ := hc.exists_forall_mass_le hρ
  D.isBigO_integrand_rCoreTerm h h𝔫 hρ ht (hc.isOverSlab_first hρ) hk hm

/-- **The part of `𝐑` on a term of the construction lives on its history set, where its test
function does not vanish**: `hasHistorySupport_rCoreTerm` for the integrals of the construction. -/
theorem IsConstruction.hasHistorySupport_rCoreTerm (hc : D.IsConstruction hL 𝔫 s)
    (h : t.HasHistorySupport c) (hb : t.HasBoxTests c P.toOperationParams)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).HasHistorySupport c :=
  D.hasHistorySupport_rCoreTerm h hb h𝔫 hρ (hc.isOverSlab_first hρ)

/-- **Almost every field of the part of `𝐑` on a term of the construction at which its test function
does not vanish lies in its history set** (Core, `def:density`(iv), the last sentence):
`ae_history_rCoreTerm` for the integrals of the construction.  The clause
`IsConstruction.mass_ne_zero` gives it for every term `τ_t` with this property. -/
theorem IsConstruction.ae_history_rCoreTerm (hc : D.IsConstruction hL 𝔫 s)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hae : ∀ᵐ x ∂t.measure, t.testFunction c x ≠ 0 → x ∈ t.history) :
    ∀ᵐ y ∂(D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).measure,
      (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).testFunction c y ≠ 0 →
        y ∈ (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).history := by
  refine D.ae_history_rCoreTerm hρ (fun X ↦ ?_) (hc.isOverSlab_first hρ) hae ?_
  · obtain ⟨S, hS, -⟩ := hc.exists_isChangeOfVariables ⟨X, ρ.first_subset_largeComponents X.2⟩
      (hρ X (ρ.first_subset X.2))
    exact ⟨S, hS⟩
  · have h (X : ρ.first) := (D.quasiMeasurePreserving_restrict_offBoxBonds
      (hLR := C.lt_L_mul_R_of_le_L hL n) (r := r) hρ X.2).ae
        (hc.mass_ne_zero ρ hρ ⟨X, ρ.first_subset_largeComponents X.2⟩ X.2)
    filter_upwards [ae_all_iff.2 h] with y hy hχ X
    exact hy X _ rfl (by rwa [h𝔫])

end DensityTerm.ComponentForm.ROperationData

end WilsonLoop

end CoreLean
