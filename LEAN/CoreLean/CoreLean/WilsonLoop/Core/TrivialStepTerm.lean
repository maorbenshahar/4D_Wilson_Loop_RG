module

public import CoreLean.WilsonLoop.Core.TrivialTerm

/-!
# The new term of the trivial term is positive at the trivial field

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:reference-gas`,
`eq:flat-value-ratio`) divides by the value at the trivial field of the trivial term `ℓ₀`, whose
"reference data, the trivial field, lie in the support of all its test functions".  The step of a
term with `Λ_n = 𝕋` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`,
`def:step-operation`) has one new term with `Λ_{n+1} = 𝕋`, that of `(Ω_{n+1}, 𝖱, Λ_{n+1}) =
(𝕋, ∅, 𝕋)` (`Label.existsUnique_stepTermIndex_newΛ_eq_univ`).  This file proves that this new term,
times the factor `F` of a history (`Density.mulFactor`), is positive at the field over the trivial
block field, when the old term is positive, its function `Φ` (the reduced integrand) bounded, and
`Φ` continuous and positive at the trivial field
(`HistoryTests.StepIdentitySetting.stepTermIntegrand_univ_one_pos_of_complex`).

## Main definitions

* `Label.univRegion`: the region `Ω_{n+1} = 𝕋` of the step of a label with `Λ_n = 𝕋`.
* `Label.univStepTermIndex`: the index `(𝕋, ∅, 𝕋)` of the new terms of such a label.

## Main statements

* `HistoryTests.MinimiserSetting.eventually_labelTest_eq_one`: the test function `χ_n(Ω_n)` is `1`
  near the trivial field (`sorry`).
* `DensityTerm.ComponentForm.reducedIntegrand_blockEquiv_symm_eventuallyEq`: where the test
  function is `1`, `Φ` is the integrand.
* `DensityTerm.ComponentForm.fibreReducedIntegrand_eq_blockEquiv_symm`: without large fields, the
  function `Φ` of a fibre is the reduced integrand in the block coordinate.
* `CoreTerm.integrand_newStepTerm_univ_pos`: the new term of `(𝕋, ∅, 𝕋)` is positive at a field
  over the trivial block field.
* `Density.label_mulFactor_step_univ`: the term of `F T ϱ` of the index `(𝕋, ∅, 𝕋)` of a term
  with the label of `ℓ₀` has the label of `ℓ₀`.
* `Density.integrand_mulFactor_step_univ_pos`: it is positive at a field over the trivial block
  field.

## References

* [WL] `sec:reference-gas`, `eq:flat-value-ratio`; Core `lem:step-term`, `def:step-operation`,
  `def:soft-test`, `thm:minimiser`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology

open scoped ENNReal ComplexOrder

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The index `(𝕋, ∅, 𝕋)` -/

namespace Label

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k}

/-- **The region `Ω_{n+1} = 𝕋` of the step** of a label with `Λ_n = 𝕋`
(`univ_mem_newRegions_iff`), the region of the new term of the trivial term. -/
def univRegion (h : ℓ.Λ n = univ) : ℓ.newRegions hk :=
  ⟨univ, univ_mem_newRegions_iff.2 h⟩

@[simp]
theorem coe_univRegion (h : ℓ.Λ n = univ) :
    ((univRegion h : ℓ.newRegions hk) : Finset (C.r (n + 1) hk).Idx) = univ :=
  rfl

/-- **The index `(Ω_{n+1}, 𝖱, Λ_{n+1}) = (𝕋, ∅, 𝕋)` of the new terms** of a label with `Λ_n = 𝕋`
(Core, `def:step-regions`, `eq:step-term`), the only one with `Λ_{n+1} = 𝕋`
(`existsUnique_stepTermIndex_newΛ_eq_univ`). -/
def univStepTermIndex (h : ℓ.Λ n = univ) : ℓ.StepTermIndex hk :=
  ⟨univRegion h, ⟨∅, empty_mem_powerset _⟩, ⟨univ,
    CubeSystem.mem_cascadeRegions.2 ⟨∅, C.cascadeRegion_univ hk ∅⟩⟩⟩

@[simp]
theorem univStepTermIndex_region (h : ℓ.Λ n = univ) :
    (univStepTermIndex h : ℓ.StepTermIndex hk).region = univRegion h :=
  rfl

@[simp]
theorem univStepTermIndex_R (h : ℓ.Λ n = univ) :
    (univStepTermIndex h : ℓ.StepTermIndex hk).R = ∅ :=
  rfl

@[simp]
theorem univStepTermIndex_newΛ (h : ℓ.Λ n = univ) :
    (univStepTermIndex h : ℓ.StepTermIndex hk).newΛ = univ :=
  rfl

/-- The label of `ℓ₀` has `Λ_n = 𝕋`. -/
theorem Λ_top (hn : n ≤ C.k) : (top C n hn).Λ n = univ := by
  simp [top]

/-- A label equal to that of `ℓ₀` has `Λ_n = 𝕋`. -/
theorem Λ_eq_univ_of_eq_top {hn : n ≤ C.k} (h : ℓ = top C n hn) : ℓ.Λ n = univ :=
  h ▸ Λ_top hn

/-- With `Λ_n = 𝕋` there are no large fields at the order `n`. -/
theorem Z_eq_empty_of_Λ_eq_univ (h : ℓ.Λ n = univ) : ℓ.Z n = ∅ := by
  simp [Z, h]

end Label

/-! ### The test function near the trivial field -/

namespace HistoryTests.MinimiserSetting

variable [NeZero N] {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}

/-- **The test function `χ_n(Ω_n)` is `1` near the trivial field** (Core, `def:soft-test`,
`def:cube-minimiser`(ii), `thm:minimiser`; [WL] `sec:reference-gas`: the trivial field lies "in
the support of all its test functions"), in the setting of `thm:minimiser`, for `κ_s > 0` and
`ε_n > 0`: `χ̄(f_□/ε_n) = 1` as soon as `f_□ ≤ ε_n` (`softChi_eq_one`), and the plaquette tests
`f_□`, which vanish at the trivial field (`test_one`), are at most `ε_n` near it.

`sorry`.  The plaquette test of a cube is a supremum over the minimal configurations of its data;
near the trivial data these are near the trivial field: the data stay regular, and the action of a
minimal configuration is at most that of the straight extension of the field, which is continuous
and trivial at the trivial field (`straightExt_one`), so that its plaquettes are small. -/
theorem eventually_labelTest_eq_one (hS : H.MinimiserSetting K hr hG eMc) (hκ : 0 < H.κs)
    {n : ℕ} (hε : 0 < H.ε n) (ℓ : Label C n) : ∀ᶠ V in 𝓝 1, H.labelTest ℓ V = 1 := by
  have _ := @softChi_eq_one
  have _ := @test_one
  sorry

/-- **The test function `χ_n(Ω_n)` is continuous at the trivial field**
(`eventually_labelTest_eq_one`). -/
theorem continuousAt_labelTest_one (hS : H.MinimiserSetting K hr hG eMc) (hκ : 0 < H.κs)
    {n : ℕ} (hε : 0 < H.ε n) (ℓ : Label C n) : ContinuousAt (H.labelTest ℓ) 1 :=
  (continuousAt_const (y := (1 : ℝ))).congr <|
    (hS.eventually_labelTest_eq_one hκ hε ℓ).mono fun _ hV ↦ hV.symm

end HistoryTests.MinimiserSetting

namespace HistoryTests.StepIdentitySetting

variable [NeZero N] {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {n : ℕ}
  {ℓ : Label C n} {hk : n < C.k}

/-- **In the setting of `thm:step-identity` the test functions of the order `n` are `1` near the
trivial field** (`MinimiserSetting.eventually_labelTest_eq_one`, with `κ_s > 0` and `ε_n > 0` of
the numbers of `lem:old-tests`). -/
theorem eventually_labelTest_eq_one (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
    (ℓ' : Label C n) : ∀ᶠ V in 𝓝 1, H.labelTest ℓ' V = 1 :=
  T.minimiserSetting.eventually_labelTest_eq_one T.hyp.numbers.κs_pos T.hyp.numbers.ε_pos ℓ'

end HistoryTests.StepIdentitySetting

/-! ### `Φ` without large fields -/

namespace DensityTerm.ComponentForm

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} (f : t.ComponentForm) (c : DensityConstants C G)

/-- **Without large fields `Φ` of a fibre is the reduced integrand in the block coordinate**: the
fields of the components are a point (`Fields` is a product over no component), and the field of
the term over `V` is the field over `V` of the block coordinate (`blockEquiv`). -/
theorem fibreReducedIntegrand_eq_blockEquiv_symm (h : t.label.Z n = ∅) (φ : f.Fields)
    (V : GField G (C.cellNum n)) :
    f.fibreReducedIntegrand c φ V = t.reducedIntegrand c ((f.blockEquiv h).symm V) := by
  have : IsEmpty t.label.largeComponents :=
    Finset.isEmpty_coe_sort.2 (Label.largeComponents_eq_empty_of_Z_eq_empty h)
  have hφ : (f.split ((f.blockEquiv h).symm V)).2 = φ := Subsingleton.elim _ _
  have := fibreReducedIntegrand_toBlock (f := f) (c := c) ((f.blockEquiv h).symm V)
  rwa [hφ, f.toBlock_blockEquiv_symm] at this

/-- **Without large fields `Φ` is the reduced integrand in the block coordinate**, as a function of
the block field. -/
theorem fibreReducedIntegrand_eq_blockEquiv_symm' (h : t.label.Z n = ∅) (φ : f.Fields) :
    f.fibreReducedIntegrand c φ = fun V ↦ t.reducedIntegrand c ((f.blockEquiv h).symm V) :=
  funext (f.fibreReducedIntegrand_eq_blockEquiv_symm c h φ)

/-- **Where the test function is `1`, `Φ` is the integrand**: near a block field `V` at which the
test function `χ_n(Ω_n)` of the label is eventually `1`, the reduced integrand and the integrand
agree in the block coordinate. -/
theorem reducedIntegrand_blockEquiv_symm_eventuallyEq (h : t.label.Z n = ∅)
    {V : GField G (C.cellNum n)} (hV : ∀ᶠ W in 𝓝 V, c.historyTests.labelTest t.label W = 1) :
    (fun W ↦ t.reducedIntegrand c ((f.blockEquiv h).symm W)) =ᶠ[𝓝 V]
      fun W ↦ t.integrand ((f.blockEquiv h).symm W) :=
  hV.mono fun W hW ↦ by simp [CoreTerm.reducedIntegrand, CoreTerm.testFunction, hW]

end DensityTerm.ComponentForm

/-! ### The new term of `(𝕋, ∅, 𝕋)` at the trivial field -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {hT : T.HasReferenceFamilies} {t' : ℝ≥0∞}

/-- **The field `W` of a field of the new term of `Ω_{n+1} = 𝕋` is its block field**: every bond of
`T^{(n+1)}` is one of `𝖼(Ω_{n+1})` (`stepNewField_one`), so a field over the trivial block field
has `W = 1`. -/
theorem stepTermW_eq_one_of_toBlock_eq_one (hΛ : t.label.Λ n = univ)
    {y : t.stepTermField c f T (Label.univRegion hΛ) ∅ univ}
    (hy : t.stepTermToBlock c f T (Label.univRegion hΛ) ∅ univ y = 1) : stepTermW y = 1 := by
  funext b
  have := congrFun (congrFun hy b.1.1) b.1.2
  unfold stepTermToBlock HistoryTests.stepNewField at this
  rwa [GField.glue_of_mem b.2] at this

/-- **The new term of `(𝕋, ∅, 𝕋)` is positive at a field over the trivial block field** (Core,
`lem:step-term`, `def:step-operation`; [WL] `sec:reference-gas`, `eq:flat-value-ratio`): for a
positive term with `Λ_n = 𝕋`, under the hypotheses with which the step carries a factor
(`StepFactorHyp`: `Φ` bounded, the integrand of the new term Borel, `ϑ_n ≤ (π/2) C₁₂ ε_n`), when
its function `Φ` (the reduced integrand) is continuous and positive at the trivial field in the
block coordinate (`StepIdentitySetting.stepTermIntegrand_univ_one_pos_of_complex`). -/
theorem integrand_newStepTerm_univ_pos (hΛ : t.label.Λ n = univ) (hF : t.StepFactorHyp c T)
    (hpos : t.IsPositive)
    (hc : ContinuousAt (fun V ↦ t.integrand
      ((f.blockEquiv (Label.Z_eq_empty_of_Λ_eq_univ hΛ)).symm V)) 1)
    (h1 : 0 < t.integrand ((f.blockEquiv (Label.Z_eq_empty_of_Λ_eq_univ hΛ)).symm 1))
    {y : (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).Field}
    (hy : (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).toBlock y = 1) :
    0 < (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).integrand y := by
  obtain ⟨M, hM⟩ := hF.bounded
  have he := f.reducedIntegrand_blockEquiv_symm_eventuallyEq c (Label.Z_eq_empty_of_Λ_eq_univ hΛ)
    (T.eventually_labelTest_eq_one t.label)
  have hΦ := f.fibreReducedIntegrand_eq_blockEquiv_symm' c (Label.Z_eq_empty_of_Λ_eq_univ hΛ) y.1
  rw [integrand_newStepTerm_of_measurable (hF.measurable hT _ _ _)]
  unfold stepTermIntegrand
  rw [stepTermW_eq_one_of_toBlock_eq_one hΛ (hk := hk) hy]
  refine (T.componentFibre hT f (stepTermFibre y)).stepTermIntegrand_univ_one_pos_of_complex rfl
    hF.ϑ_le (f.measurable_fibreReducedIntegrand_right c _) ⟨M, fun V ↦ ?_⟩ (fun V ↦ ?_) ?_ ?_ t'
    _ _
  · rw [hΦ]
    exact hM _
  · rw [hΦ]
    exact reducedIntegrand_nonneg hpos _
  · rw [hΦ]
    exact hc.congr he.symm
  · rw [hΦ]
    exact h1.trans_eq he.eq_of_nhds.symm

end CoreTerm

/-! ### The term of `F T ϱ` -/

namespace Density

variable [NeZero N] {n : ℕ} {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The term of `F T ϱ` of the index `(𝕋, ∅, 𝕋)` of a term with the label of `ℓ₀` has the label of
`ℓ₀`** (Core, `eq:step-term`; `label_term_step_eq_top_iff`). -/
theorem label_mulFactor_step_univ (σ : ϱ.StepData c hk) (a : ℝ) {i : ϱ.Index} {hn : n ≤ C.k}
    (h : (ϱ.term i).label = Label.top C n hn) :
    (((ϱ.step σ).mulFactor a).term
      ⟨i, Label.univStepTermIndex (Label.Λ_eq_univ_of_eq_top h)⟩).label = Label.top C (n + 1) hk :=
  (ϱ.label_term_step_eq_top_iff σ i _).2 ⟨h, rfl⟩

/-- **The term of `F T ϱ` of the index `(𝕋, ∅, 𝕋)` of a term with `Λ_n = 𝕋` is positive at the field
over the trivial block field** (Core, `lem:step-term`, `thm:step-density`; [WL]
`sec:reference-gas`, `eq:history-factor`): the new term is
(`CoreTerm.integrand_newStepTerm_univ_pos`), and the factor `F` of a history is a positive real
number (`CoreTerm.historyFactor_pos`). -/
theorem integrand_mulFactor_step_univ_pos (σ : ϱ.StepData c hk) (a : ℝ) {i : ϱ.Index}
    (hΛ : (ϱ.term i).label.Λ n = univ) (hF : (ϱ.term i).StepFactorHyp c (σ.setting i))
    (hpos : (ϱ.term i).IsPositive)
    (hc : ContinuousAt (fun V ↦ (ϱ.term i).integrand
      (((σ.componentForm i).blockEquiv (Label.Z_eq_empty_of_Λ_eq_univ hΛ)).symm V)) 1)
    (h1 : 0 < (ϱ.term i).integrand
      (((σ.componentForm i).blockEquiv (Label.Z_eq_empty_of_Λ_eq_univ hΛ)).symm 1))
    {y : (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).Field}
    (hy : (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).toBlock y = 1) :
    0 < (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).integrand y :=
  mul_pos (CoreTerm.integrand_newStepTerm_univ_pos hΛ hF hpos hc h1 hy)
    (CoreTerm.historyFactor_pos _ _ _)

end Density

end WilsonLoop

end CoreLean
