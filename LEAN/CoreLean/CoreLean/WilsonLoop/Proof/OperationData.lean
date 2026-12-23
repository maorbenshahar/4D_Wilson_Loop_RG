import CoreLean.WilsonLoop.Proof.HistoryRegularRun
import CoreLean.WilsonLoop.Proof.OperationNumbers

/-!
# The integrals over the old fields along the run of a history — `thm:r-operation`(i), (v)

The step of the run of a history (`RunData.next`) applies the operation `𝐑` with integrals over the
old fields of the small and old components of the terms of `F_{n+1} T ϱ^h_n`.  This file states that
these terms have such integrals (Core `Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:r-operation`,
`lem:stage-coordinates`), and derives the bounds of the box densities which the domination of the
new terms needs.

## Main statements

* `ParameterConstants.TubeSetting.IsOperationNumbers.hasBoxDensityBounds`: the densities of the
  boxes of the operations are bounded along every history (`prop:box-denominator`).
* `ParameterConstants.TubeSetting.exists_isConstruction_rOperationData_historyDensity`: the terms of
  `F_{n+1} T ϱ^h_n` have integrals over the old fields with the properties of the construction
  (`sorry`, with a warning: the component forms have to be pinned);
  `ParameterConstants.TubeSetting.hasROperationData_historyDensity`: so the step
  `RunData.next` drops no term of the densities of a history.

## References

* Core, `thm:r-operation`, `lem:stage-coordinates`, `def:r-operation`, `prop:box-denominator`.
-/

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

variable {S 𝔇 x} in
/-- **The densities of the boxes of the operations are bounded along every history** (Core,
`prop:box-denominator`; `IsOperationNumbers.exists_hasBoxDensityBound`). -/
theorem IsOperationNumbers.hasBoxDensityBounds (h : S.IsOperationNumbers 𝔇) (hR : S.IsRunData 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k) :
    𝔇.HasBoxDensityBounds (S.parameterSystem x).coupling n := fun ℓ R _ h𝒳 ↦
  h.exists_hasBoxDensityBound hR hx hn ℓ R h𝒳

/-- **The terms of the densities of a history have fields**: at the order `0` the field is `V_0`,
and at the order `n + 1` a term is formed from values of the old fields
(`Density.nonempty_field_term_rCoreMean`). -/
theorem nonempty_field_historyDensity :
    ∀ {n : ℕ} (hn : n ≤ S.k) (i : (S.historyDensity 𝔇 β x n hn).Index),
      Nonempty ((S.historyDensity 𝔇 β x n hn).term i).Field
  | 0, _, _ => ⟨fun _ _ ↦ (1 : G.carrier)⟩
  | _ + 1, _, i => Density.nonempty_field_term_rCoreMean (𝔇.nextData _ _ _) _ _ _ _ _ i

/-- **The terms of `F_{n+1} T ϱ^h_n` have integrals over the old fields of their small and old
components** (Core, `thm:r-operation`(i), (v), `lem:stage-coordinates`): data of the operation of
the order `n + 1` for the component form of the term, with the properties of the construction
(`ROperationData.IsConstruction`): a change of variables in the coordinates of the stages, over the
field `V_{n+1}` on the slab, of bounded mass, which does not vanish where the test function of the
new label does not.  The hypotheses are those of the theorem: the constants of the construction
(`IsRunData`, `HasRegularHistories`), its sizes and choices (`IsOperationNumbers`), and the numbers
of the steps up to the order `n`, which make `T ϱ^h_n` the fresh density of the construction.

The small tori are excluded by the theorem's own conditions, `20 M a_k < ℓ_𝕋` and
`516 M R_i a_i ≤ ℓ_𝕋`, which are fields of `IsOperationNumbers`; the tori which admit the step `k`
(`TubeSetting.Admits`) satisfy them, and the run data of the construction have `IsOperationNumbers`
on these tori (`RunFamily.IsWLRun`).

A term without small and old components has the integrals
(`HasROperationData.of_forall_not_isSmallOld`), so that the statement is about the others.

**Warning: this statement is not decided by its hypotheses** (by an argument on paper, not
formalised), for the reason given at `isStepGaugeInvariant_componentForm_historyDensity`
(`Proof/NumeratorIntegral.lean`).  The component form of `F_{n+1} T ϱ^h_n` is made from the form
which the step data choose for `ϱ^h_n`, restricted only by `StateLocal`.  Shift the outer variable
`A'^out` of an earlier step in a component by an unbounded Borel function of the fields outside it:
this is again an admissible form, as the state does not record that variable (ledger #920), but the
fields of the component at which the integrand does not vanish then have infinite measure, and no
integral of bounded mass (`IsConstruction.exists_mass_le`) is a change of variables on them.
`ComponentLocal` does not exclude it either, for the same reason.  For the forms which the
construction makes (`CoreTerm.stepTermComponentForm`, `ROperationData.rCoreForm`), whose splitting
sends each variable to the component which its bond meets, the argument of the Core applies.  These
forms have to be carried along the run before this can be proved.

`sorry`.  Tentative: the clause `mass_ne_zero` of `IsConstruction` is not stated in the Core
(`Core/ComponentIntegral.lean`, implementation notes). -/
theorem exists_isConstruction_rOperationData_historyDensity (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (𝔇.fresh (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).Index) :
    ∃ D : (𝔇.freshForm (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n) i).ROperationData (𝔇.op (n + 1)),
      D.IsConstruction 𝔇.hL (𝔇.c.stageNumbers
        (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).couplings.coupling) 𝔇.s := by
  have : Nonempty ((𝔇.fresh (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).Field := Density.nonempty_field_term_stepOpt
    (S.nonempty_field_historyDensity 𝔇 β x (Nat.le_of_succ_le hn)) _ i
  by_cases hX : ∃ X : ((𝔇.fresh (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.largeComponents,
    ((𝔇.fresh (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.IsSmallOld (𝔇.op (n + 1)).toOperationParams X
  swap
  · exact DensityTerm.ComponentForm.HasROperationData.of_forall_not_isSmallOld _
      (not_exists.1 hX)
  -- The coordinates of the stages (`lem:stage-coordinates`): the measure of the old fields is
  -- disintegrated over the block field, one stage at a time.
  have _ := @MinimiserConstants.exists_isStageReferenceConstant
  have _ := @MinimiserConstants.IsStageReferenceConstant.isReferenceFamily
  have _ := hop.exists_isStageConstant
  have _ := @Label.IsSmallOld.val_stageScaledCoordinate
  have _ := @MinimiserConstants.IsStageNumbers.integral_smul_eq.{0}
  have _ := @DensityTerm.ComponentForm.ROperationData.ofSmallOld
  -- The state of the term is local component by component, so that the data which it reads at the
  -- base values of the first class are those of the old fields.
  have _ := @Density.componentLocal_stepOptComponentForm
  have _ := @Density.componentLocal_initialTerm
  have _ := @DensityTerm.ComponentForm.ROperationData.componentLocal_rCoreForm
  sorry

/-- **No term of the densities of a history is dropped** by the operation (Core,
`thm:r-operation`(i); `RunData.next`, `RunData.HasROperationData`). -/
theorem hasROperationData_historyDensity (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇) {n : ℕ}
    (hn : n + 1 ≤ S.k) (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    𝔇.HasROperationData (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n) :=
  S.exists_isConstruction_rOperationData_historyDensity 𝔇 β x hR hop hx hreg hn hnum

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
