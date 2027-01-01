module

public import CoreLean.WilsonLoop.Proof.ChainRunSetting
import CoreLean.WilsonLoop.Proof.SmallFieldTermRun
public import CoreLean.WilsonLoop.Proof.TrivialTermValue

/-!
# One flat term positive on a set of block fields — [WL] `lem:background-averages`

The estimates for carried groups in [WL] `prop:carried-real`(i) are read on an old term
at the averages of later backgrounds. Different indices of a density can have the same
label. To use a single old term, we choose its index before varying the block field.

## Main definitions

* `Density.HasCommonPositiveTop` asks for one term with the label of the trivial term
  of [WL] `sec:reference-gas`, continuous at every point of one set and positive on another.

## Main statements

* `Density.hasCommonPositiveTop_initial` starts the induction for any set of fields.
* `RunData.hasCommonPositiveTop_next` carries the common index through the 𝐑-operation.
* `ParameterConstants.ChainRunSetting.hasCommonPositiveTop_succ` propagates the property
  from the torus references of a set to the set itself in one step of the run.

## Implementation notes

The fresh term is the full-torus extension of the old term. The operation treats no
components of that extension. Both choices are independent of the field, including when
the set of fields is empty. Continuity is carried on `ParameterConstants.TubeSetting.topReach`.

## References

* [WL] `lem:background-averages`, `prop:carried-real`(i), `sec:reference-gas`.
* Core `def:step-operation`, `thm:step-density`, `lem:step-term`, `def:r-operation`.
-/

@[expose] public section

open Finset
open scoped ComplexOrder

noncomputable section

namespace CoreLean.WilsonLoop

namespace Density

/-- One term without large fields is continuous at every point of `U` and strictly positive
at every point of `T` in its block coordinate ([WL] `lem:background-averages`,
`sec:reference-gas`). Even when `T` is empty, the index, its label and component form, and
the continuity on `U` are required. -/
def HasCommonPositiveTop {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {C : CubeSystem} (ϱ : Density C G n) (hn : n ≤ C.k)
    (U T : Set (GField G (C.cellNum n))) : Prop :=
  ∃ i, ∃ h : (ϱ.term i).label = Label.top C n hn, ∃ hf : Nonempty (ϱ.term i).ComponentForm,
    (∀ W ∈ U, ContinuousAt (fun V ↦ (ϱ.term i).integrand
      (((ϱ.term i).blockEquiv (Label.Z_eq_empty_of_eq_top h) hf).symm V)) W) ∧
    ∀ V ∈ T, 0 < (ϱ.term i).integrand
      (((ϱ.term i).blockEquiv (Label.Z_eq_empty_of_eq_top h) hf).symm V)

variable {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {ϱ : Density C G n} {hn : n ≤ C.k}
  {U U' T T' : Set (GField G (C.cellNum n))}

/-- The same index works on smaller sets, in particular on a subset of the averages in
[WL] `lem:background-averages`. -/
theorem HasCommonPositiveTop.mono (h : ϱ.HasCommonPositiveTop hn U T)
    (hU : U' ⊆ U) (hT : T' ⊆ T) : ϱ.HasCommonPositiveTop hn U' T' := by
  obtain ⟨i, hi, hf, hc, hp⟩ := h
  exact ⟨i, hi, hf, fun W hW ↦ hc W (hU hW), fun V hV ↦ hp V (hT hV)⟩

/-- On a singleton this is the pointwise condition of [WL] `sec:reference-gas`. -/
@[simp]
theorem hasCommonPositiveTop_singleton {V : GField G (C.cellNum n)} :
    ϱ.HasCommonPositiveTop hn U {V} ↔ ϱ.HasContinuousPositiveTopTerm hn U V := by
  simp [HasCommonPositiveTop, HasContinuousPositiveTopTerm]

/-- At order zero the same term works for all sets of averages in [WL]
`lem:background-averages`. The initial density has just one index, so its pointwise
positivity holds for that index at every block field. -/
theorem hasCommonPositiveTop_initial (g : ℕ → ℝ) (h0 : 0 ≤ C.k)
    (U T : Set (GField G (C.cellNum 0))) :
    (initial (C := C) (G := G) g).HasCommonPositiveTop h0 U T := by
  have h := hasContinuousPositiveTopTerm_initial_of_blockField g h0 U
  obtain ⟨i, hi, hf, hc, -⟩ := h 1
  refine ⟨i, hi, hf, hc, fun V _ ↦ ?_⟩
  obtain ⟨j, _, _, -, hp⟩ := h V
  obtain rfl := Subsingleton.elim j i
  exact hp

end Density

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The 𝐑-operation preserves a common positive term of the fresh density (Core
`def:r-operation`, [WL] `sec:reference-gas`). A term without large fields has operation
data and no marked components. With the empty choice, its integrand in block coordinates
is multiplied by the same positive orientation weight at every field. -/
theorem RunData.hasCommonPositiveTop_next {C : CubeSystem} (𝔇 : RunData C G) {n : ℕ}
    {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le} {a : ℝ} {U T : Set (GField G (C.cellNum (n + 1)))}
    (h : (𝔇.fresh f hk a).HasCommonPositiveTop hk U T) :
    (𝔇.next f hk 𝔥 a).HasCommonPositiveTop hk U T := by
  obtain ⟨i, hi, _, hc, hp⟩ := h
  have hS : 𝔇.oldComponents f hk 𝔥 a i ⊆
      ((𝔇.fresh f hk a).term i).label.smallOldComponents (𝔇.op (n + 1)).toOperationParams :=
    Density.markedOldComponents_subset i
  have hJ : (𝔇.freshForm f hk a i).HasROperationData (𝔇.op (n + 1))
      (𝔇.oldComponents f hk 𝔥 a i) 𝔇.hL (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s :=
    DensityTerm.ComponentForm.HasROperationData.of_noLargeFields _
      (Label.noLargeFields_iff_eq_top.2 hi) hS
  have hS₀ := Label.eq_empty_of_subset_smallOldComponents_of_eq_top hS hi
  let p : (𝔇.next f hk 𝔥 a).Index := ⟨⟨i, hJ⟩, fun _ ↦ 1, .empty _ _⟩
  have hf : Nonempty ((𝔇.next f hk 𝔥 a).term p).ComponentForm := ⟨𝔇.nextForm f hk 𝔥 a p⟩
  have he := Density.integrand_rCoreMeanOn_blockEquiv_symm (𝔇.nextData f hk 𝔥 a)
    (𝔇.oldComponents f hk 𝔥 a) 𝔇.hL (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱
    (i := p.1) hi hS₀ p.2.1 p.2.2 hf
  have hℓ : ((𝔇.next f hk 𝔥 a).term p).label = Label.top C (n + 1) hk := by
    apply Density.label_term_rCoreMeanOn_of_eq_top
    exact hi
  refine ⟨p, hℓ, hf, fun W hW ↦ ?_, fun V hV ↦ ?_⟩
  · exact ((hc W hW).mul continuousAt_const).congr
      (Filter.Eventually.of_forall fun V ↦ (he V).symm)
  · exact (he V).symm ▸
      mul_pos (hp V hV) (Complex.zero_lt_real.2 (Label.orientationWeight_pos _ _))

namespace ParameterConstants.ChainRunSetting

variable {L : ℕ} {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  (Z : PC.ChainRunSetting G P eMc O Hc) {n : ℕ} (hn : n + 1 ≤ Z.k)
  (T : Set (GField G (Z.setting.cubeSystem.cellNum (n + 1))))

/-- One history step followed by the 𝐑-operation carries a single flat term positive at
the torus references of `T` to a single flat term positive on `T` ([WL]
`lem:background-averages`, `prop:carried-real`(i)). Continuity at every point of `topReach`
passes to the next order. The new region test must be nonzero on `T`, and at the references
we assume membership in the old `topReach` and continuity and nonvanishing of the old label
test. For background averages these conditions are expected from `lem:background-averages`.

The full-torus step index is chosen once, before applying the positivity estimate at each
field (Core `def:step-operation`, `thm:step-density`, `lem:step-term`). -/
theorem hasCommonPositiveTop_succ
    (hT : ∀ V ∈ T, Z.runData.c.historyTests.regionTest (n + 1) hn univ V ≠ 0 ∧
      ContinuousAt (Z.runData.c.historyTests.labelTest
        (Label.top Z.setting.cubeSystem n (Nat.le_of_succ_le hn)))
        (Z.runData.c.historyTests.torusReference hn V) ∧
      Z.runData.c.historyTests.labelTest (Label.top Z.setting.cubeSystem n (Nat.le_of_succ_le hn))
        (Z.runData.c.historyTests.torusReference hn V) ≠ 0 ∧
      Z.runData.c.historyTests.torusReference hn V ∈
        Z.setting.topReach Z.runData Z.run.β Z.run.x n (Nat.le_of_succ_le hn))
    (h : (Z.density n (Nat.le_of_succ_le hn)).HasCommonPositiveTop (Nat.le_of_succ_le hn)
      (Z.setting.topReach Z.runData Z.run.β Z.run.x n (Nat.le_of_succ_le hn))
      (Z.runData.c.historyTests.torusReference hn '' T)) :
    (Z.density (n + 1) hn).HasCommonPositiveTop hn
      (Z.setting.topReach Z.runData Z.run.β Z.run.x (n + 1) hn) T := by
  rw [density, Z.setting.historyDensity_succ]
  refine Z.runData.hasCommonPositiveTop_next ?_
  obtain ⟨i, hi, _, hc, hp⟩ := h
  obtain ⟨σ, -, hσ⟩ := Z.runData.exists_stepData_eq_some
    (Z.setting.exists_isConstruction_historyDensity Z.runData Z.run.β Z.run.x Z.isRunData hn
      (Z.isStepNumbers n hn))
  have hmem : σ ∈ Z.runData.stepData
      (Z.setting.historyForm Z.runData Z.run.β Z.run.x n (Nat.le_of_succ_le hn)) hn := hσ
  have hF := Z.setting.stepData_factorHyp_historyDensity Z.runData Z.run.β Z.run.x Z.isRunData
    Z.isOperationNumbers Z.isHistory hn (fun j hj ↦ Z.isStepNumbers j (hj.trans_lt hn)) σ hmem
  have hΛ := Label.noLargeFields_iff_eq_top.2 hi
  have φ : (σ.componentForm i).Fields := fun X ↦
    (Label.isEmpty_largeComponents_of_Z_eq_empty (Label.Z_eq_empty_of_eq_top hi)).elim X
  dsimp only [RunData.fresh]
  rw [hσ]
  refine ⟨⟨i, Label.univStepTermIndex hΛ⟩, Density.label_term_mulFactor_step_univ σ _ hΛ,
    ⟨Density.stepOptComponentForm _ (some σ) _⟩, fun W hW ↦ ?_, fun V hV ↦ ?_⟩
  · exact Density.continuousAt_integrand_term_mulFactor_step_univ σ _ hΛ (hF i) hc φ
      ((Z.setting.mem_topReach_succ Z.runData Z.run.β Z.run.x hn).1 hW σ hmem i hi φ) _
  · obtain ⟨hχV, hχc, hχ, hreach⟩ := hT V hV
    exact Density.integrand_term_mulFactor_step_univ_pos_of_blockField σ _ hΛ (hF i)
      (Z.setting.isPositive_historyDensity Z.runData Z.run.β Z.run.x n _ i) hχV
      (hi ▸ hχc) (hi ▸ hχ) (hc _ hreach) (hp _ (Set.mem_image_of_mem _ hV))
      (DensityTerm.toBlock_blockEquiv_symm _ _ _)

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
