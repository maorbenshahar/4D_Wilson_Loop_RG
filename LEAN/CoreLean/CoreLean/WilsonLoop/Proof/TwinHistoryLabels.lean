module

public import CoreLean.WilsonLoop.Core.TwinTerms
public import CoreLean.WilsonLoop.Proof.MatchedHistoryLabels

/-!
# The terms of run B with the trivial extra step are matched — Supplement `S-lem:matched-terms`

Supplement `S-lem:matched-terms` (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`) says that
matching is a bijection between the terms of the density `ϱ^A_n` of run A and the terms of
`ϱ^B_{n+1}` of run B whose choices at the extra step are trivial.
`TubeSetting.IsShift.exists_areMatched` (`Proof/MatchedHistoryLabels.lean`) matches every term of
run A with a term of run B.  This file matches every term of run B whose extra step is trivial with
a term of run A (`TubeSetting.IsShift.exists_areMatched_of_succ`), by the induction over the orders
read backwards (`Core/TwinTerms.lean`).

It also states the step from the labels of run B to its terms which the second half of [WL]
`lem:matched-decomposition` needs (`TubeSetting.exists_isTrivialAtFirstStep_of_mem_labels`,
`sorry`): a label without large fields at the extra step, with no relic region of a scale at which
the operation is of an old order `≤ 1`, is the label of a term whose extra step is trivial.

## Main statements

* `ParameterConstants.TubeSetting.label_historyDensity_one_eq_top`: the terms of `ϱ^B_1` with the
  trivial extra step carry the label without large fields.
* `ParameterConstants.TubeSetting.IsShift.exists_areMatched_of_succ`: **Supplement
  `S-lem:matched-terms`, from run B to run A**: every term of `ϱ^B_{n+1}` whose extra step is
  trivial is matched with a term of `ϱ^A_n`.
* `ParameterConstants.TubeSetting.exists_isTrivialAtFirstStep_of_mem_labels`: **[WL]
  `lem:matched-decomposition`, last sentence, for the labels of one run** (`sorry`).

## Implementation notes

* **The hypotheses.**  The induction from run B to run A forms the terms of run A, so it asks of
  run A what `TubeSetting.IsShift.exists_areMatched` asks of run B: the step data of the
  construction at every step and no term dropped by the operations.  Of run B it asks the run data
  (which pin the depths) and the widths.
* **The labels and the terms.**  The Lean run is in the first indexing of the Core
  (`lem:operation-gluing`): a treatment of the first class keeps the choices of the term, and terms
  with the same label are merged in the labelled terms (`StoppingTerms`).  So the second half of
  [WL] `lem:matched-decomposition` is a statement about labels, and the step from a label to a term
  whose extra step is trivial (`exists_isTrivialAtFirstStep_of_mem_labels`) replaces a term whose
  region born at the extra step was treated by one which never had it.

## References

* Supplement `S-def:matched-terms`, `S-lem:matched-terms`.
* [WL] `lem:matched-decomposition`, `lem:shared-parameters`.
* Core `def:treated-components`, the new label after `lem:r-integrals`, `lem:operation-gluing`.
* MathePhysics/4D_Wilson_Loop_RG#81.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

namespace ParameterConstants

variable {L : ℕ} {PC : ParameterConstants L} {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]
  [NeZero N]

namespace TubeSetting

variable {S S' : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G} {𝔇' : RunData S'.cubeSystem G}

/-- **The terms of `ϱ_1` whose first step is trivial carry the label without large fields**
(Supplement `S-def:matched-terms`(i): the trivial extra step of run B): the marks of the first step
are the answers of the step, and the operation of the order `1` is not active
(`Density.label_term_rCoreMeanOn_eq_top_of_isTrivialAtFirstStep`). -/
theorem label_historyDensity_one_eq_top (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (h1 : 0 + 1 ≤ S.k)
    (t : (S.historyDensity 𝔇 β x (0 + 1) h1).Index)
    (ht : CubeSystem.IsTrivialAtFirstStep .trivial (S.historyMarks 𝔇 β x (0 + 1) h1 t)) :
    ((S.historyDensity 𝔇 β x (0 + 1) h1).term t).label = Label.top _ (0 + 1) h1 :=
  Density.label_term_rCoreMeanOn_eq_top_of_isTrivialAtFirstStep _ _ _ _ _ _ t ht

/-- **Supplement `S-lem:matched-terms` for the terms, from run B to run A, at every order**: for
the tube settings `S` of run A and `S'` of run B, run data of the two tubes whose operations have
the same widths at the shared scales where that of run A is active, under which run A has the step
data of the construction at every step and drops no term in the operations, and histories `x`,
`x'` of the two tubes, every term of the density `ϱ^B_{n+1}` of run B whose extra step is trivial
(`CubeSystem.IsTrivialAtFirstStep`) is matched with a term of `ϱ^A_n` (`Density.AreMatched`).

By induction over the orders: at the order `0` the term of run B carries the label without large
fields (`label_historyDensity_one_eq_top`); then the operation
(`Density.exists_areMatched_rCoreMeanOn_of_succ`) and the step
(`Density.exists_areMatched_stepOpt_of_succ`) read backwards, with the same data in the two runs
where the operation of run A is active (`TubeSetting.IsShift.toOperationParams_succ`), and of the
old order `1` in run B where that of run B is active and that of run A is not
(`TubeSetting.IsShift.oldOrder_succ_eq_one`). -/
theorem IsShift.exists_areMatched_of_succ [ConnectedSpace G.carrier] (h : S.IsShift S')
    (hR : S.IsRunData 𝔇) (hR' : S'.IsRunData 𝔇') (hop : S.IsOperationNumbers 𝔇)
    (hreg : S.HasRegularHistories 𝔇) (hw : 𝔇.IsShiftWidths 𝔇') (β β' : ℕ → (ℕ → ℝ) → ℝ)
    {x x' : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) :
    ∀ {n : ℕ} (hn : n ≤ S.k), (∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
      ∀ t' : (S'.historyDensity 𝔇' β' x' (n + 1)
        ((Nat.succ_le_succ hn).trans_eq h.k_eq.symm)).Index,
        CubeSystem.IsTrivialAtFirstStep .trivial (S'.historyMarks 𝔇' β' x' (n + 1) _ t') →
        ∃ t : (S.historyDensity 𝔇 β x n hn).Index,
          Density.AreMatched (S.historyMarks 𝔇 β x n hn) (S'.historyMarks 𝔇' β' x' (n + 1) _) t t'
  | 0, hn, _, t', ht' =>
    ⟨PUnit.unit, Density.areMatched_of_ord_eq_zero _ _ _
      (label_historyDensity_one_eq_top S' 𝔇' β' x' _ t' ht')⟩
  | n + 1, hn, hnum, t', ht' => by
    have ih := h.exists_areMatched_of_succ hR hR' hop hreg hw β β' (x' := x') hx
      (Nat.le_of_succ_le hn) fun j hj ↦ hnum j (by omega)
    obtain ⟨σ, -, hσ⟩ := 𝔇.exists_stepData_eq_some
      (S.exists_isConstruction_historyDensity 𝔇 β x hR hn (hnum n (by omega)))
    exact Density.exists_areMatched_rCoreMeanOn_of_succ h.cubeSystem
      (fun i' hi' ↦ Density.exists_areMatched_stepOpt_of_succ h.cubeSystem ih
        (σ := 𝔇.stepData (S.historyForm 𝔇 β x n _) hn) (by rw [hσ]; rfl) _ _ _ i' hi')
      (by omega) (fun ha ↦ h.toOperationParams_succ hR hR' hw hn ha)
      (fun ha ha' ↦ h.oldOrder_succ_eq_one hR hR' ha ha') (𝔇.nextData _ hn _ _) _
      (S.hasROperationData_historyDensity 𝔇 β x hR hop hx hreg hn
        fun j hj ↦ hnum j (by omega)) _ _ _ _ _ _ _ _ _ _ t' ht'

/-- **[WL] `lem:matched-decomposition`, last sentence, for the labels of one run** (corrected;
MathePhysics/4D_Wilson_Loop_RG#81): for a tube setting with run data under which the run has the
step data of the construction at every step and drops no term in the operations, every label of the
density `ϱ_{n+1}` without large fields at the first step (`Z_1 = ∅`) and with no relic region of a
scale at which the operation is of an old order `≤ 1` is the label without large fields or the label
of a term whose first step is trivial (`CubeSystem.IsTrivialAtFirstStep`).

[WL] proves the contrapositive for run B, whose first step is the extra step: "a term of run B whose
choices at the extra step are not trivial has a region of large fields born at the shared scale
`0`", which a step extends and an operation changes only in the components it treats.  In the Lean
run, which is in the first indexing of the Core (`lem:operation-gluing`), a treatment erases the
regions of large fields of the scales below its order inside the treated components (Core, the new
label after `lem:r-integrals`), so that a term whose region born at the first step was treated in a
component `X` at an order `m` has `Z_1 = ∅`.  Its label is that of another term, by the class of the
treatment and the old order `h_m` of the operation at `m`:

* **first class** (any `h_m`): the operation sets `Ω_j ⊇ X`, `Λ_j ⊇ X`, `S_j ∩ X = ∅` at the
  scales `j ≤ m`, so the label is that of the term formed without the region; removing `X` frees no
  component which was not free, since the freeness (v) is symmetric in the pair;
* **second class with `h_m = 1`**: the treatment leaves a relic of the old order `1`, which `hrel`
  excludes (a later operation which absorbs that relic falls under one of the other two cases at
  the later order);
* **second class with `h_m ≥ 2`**: the label keeps `X`, `S_m ∩ X` and the relic `(m, X)`, and it is
  the label of the twin term in which the region is born at the step `h_m` instead: what the label
  and the conditions (i)–(v) at `m` read is determined by `Z_{h_m} ∩ X` and the steps after `h_m`,
  and a choice `𝖯` of the step `h_m` with the same set `D₂` (`Label.D₂ = (𝖯'^∼ ∪ Z'^{∼5})ᶜ`, on
  which `D₃`, `Ω(𝖯, 𝖰)`, the inner cubes and the cascade depend) reproduces it; `h_m ≥ 2` makes
  this step other than the first.

`sorry`: the twin terms are to be constructed.  The comparison of the freeness at different orders
uses that the grids `𝗋_j` only get coarser with `j` (`CubeSystem.r_side_dvd_r_of_le`).  One point
of the argument is not verified: the locality of the steps and of the operations over several
components (Core `def:step-regions`, `def:treated-components`(v)), with, in the second class, the
step `h_m` with the same set `D₂`. -/
theorem exists_isTrivialAtFirstStep_of_mem_labels [ConnectedSpace G.carrier] (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hreg : S.HasRegularHistories 𝔇) (β : ℕ → (ℕ → ℝ) → ℝ)
    {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j < n + 1, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    {ℓ : Label S.cubeSystem (n + 1)} (hℓ : ℓ ∈ (S.historyDensity 𝔇 β x (n + 1) hn).labels)
    (hZ : ℓ.Z 1 = ∅) (hrel : ∀ r ∈ ℓ.relics, 2 ≤ (𝔇.op r.1).oldOrder r.1) :
    ℓ.NoLargeFields ∨ ∃ t, ((S.historyDensity 𝔇 β x (n + 1) hn).term t).label = ℓ ∧
      CubeSystem.IsTrivialAtFirstStep .trivial (S.historyMarks 𝔇 β x (n + 1) hn t) := by
  sorry

end TubeSetting

end ParameterConstants

end WilsonLoop

end CoreLean
