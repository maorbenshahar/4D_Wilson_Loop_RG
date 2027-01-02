module

public import CoreLean.WilsonLoop.Proof.SummedEndpointValue
public import CoreLean.WilsonLoop.Proof.SummedReadingShape
import CoreLean.WilsonLoop.Proof.FlatFieldBackground
import CoreLean.WilsonLoop.Proof.ReferenceValueContinuity

/-!
# Continuity and evaluation of a summed endpoint — [WL] `eq:flat-value-ratio`

On a flat term the block field `V_n` parametrises the fields of the term. At `V_n = 1` the
background is trivial and depends continuously on the block field. Thus the continuity theorem
at the reference data applies to any fully dressed form on a flat term.

## Main statements

* `continuousAt_value_flatField_of_isFullyDressed` gives continuity of the form's value at the
  trivial block field. `IsSummedEndpointFamily.continuousAt_value_flatField` specialises this
  to a summed family.
* `IsSummedEndpointFamily.exists_conditionalWord_eq_value` returns a flat index with nonzero
  integrand near the trivial field and evaluates the conditional word using its dressed form.
* `IsSummedEndpointFamily.conditionalWord_eq_summedLoop` identifies the word with the value of
  the summed loop at the trivial field on every flat term.
* `IsSummedReadingFamily.conditionalWord_eq_value` evaluates a form reading the outer
  fields on any flat term supported at the trivial field.

## Implementation notes

Continuity of the form at the trivial field uses the strong class without any support
condition. Only on the support does the family identify the value of the form with the summed
loop `W'`. This is why the choice of a supported term enters the evaluation alone.

The continuity theorem for a chain run uses positivity of the production radii through order
`n ≤ Z.k`. It also uses `RunData.outerVariables_run_eq_zero` starting from
`Density.outerVariables_initialTerm`. This vanishing holds at every field of a term without large
fields, including at order zero. On other terms the outer variable recorded in the step of Core
`def:step-operation` survives on the outer bonds.

## References

* [WL] `eq:dressed-loop`, `lem:flat-values`, `eq:flat-value-ratio`.
* Supplement `prop:ensemble-operation`(ii), `prop:flat-values`.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting

variable {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  [ConnectedSpace G.carrier] {PC : ParameterConstants L} {P : ZeroCouplingSetting G L}
  {eMc : ℕ} {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  {Z : PC.ChainRunSetting G P eMc O Hc} {n : ℕ} {hn : n ≤ Z.k}

/-- The value of any fully dressed form on a flat term of a chain run is continuous in the
block field at `V_n = 1` ([WL] `eq:dressed-loop`, `lem:flat-values`). The ensemble enters only
through the run bounds. The paths and representations of the form are arbitrary.

The proof uses `RunData.outerVariables_run_eq_zero`, which gives `A' = 0` for the terms of the run
without large fields. The label of a flat term has no outer bonds. -/
theorem continuousAt_value_flatField_of_isFullyDressed
    {κ : Type*} [DecidableEq κ] [Fintype κ] {d : κ → ℕ}
    {γ : κ → List (Bond Z.scales.size)} {π : ∀ i, UnitaryRep G (d i)}
    {Λ : ℝ} {c : DressedRunConstants Λ PC.A₁ PC.p₀} {j₀ : ℕ}
    {E : Ensemble (Z.setting.cubeSystem.cellNum j₀) G} {hG : G.LieInput}
    (i : (Z.density n hn).FlatIndex hn)
    {F : FullDressedLoopForm ((Z.density n hn).term i) γ (d := d)}
    (h : F.IsFullyDressed π c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
      (Z.scales.spacing 0) hG) (κ₀ : ℂ) :
    ContinuousAt (fun V ↦ F.value π (Z.scales.spacing 0) hG κ₀ ((Z.density n hn).flatField hn
      (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V)) 1 :=
  continuousAt_value_of_backgroundField_eq_one h (Label.noLargeFields_iff_eq_top.2 i.2)
    (continuousAt_backgroundField_flatField i) (backgroundField_flatField_one i) κ₀

variable {Λ : ℝ} {c : DressedRunConstants Λ PC.A₁ PC.p₀}
  {q : ℕ} {hq : Z.setting.K - q ≤ Z.setting.mT + Z.k}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
  {hG : G.LieInput} {κ₀ : ℂ}
  {F : ∀ i, FullDressedLoopForm ((Z.density n hn).term i) (Z.setting.loopPath hq E)
    (d := fun j ↦ (E.loops.get j).2.dim)}
  {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}

/-- Continuity at `V_n = 1` for each flat form of a summed family ([WL] `eq:dressed-loop`,
`lem:flat-values`). Only the strong class of the individual form is used. As in
`continuousAt_value_flatField_of_isFullyDressed`, the proof relies on
`RunData.outerVariables_run_eq_zero` on the flat term (`A' = 0`). -/
theorem IsSummedEndpointFamily.continuousAt_value_flatField
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W')
    (i : (Z.density n hn).FlatIndex hn) :
    ContinuousAt (fun V ↦ (F i).value (fun j ↦ E.loops[j].2.toUnitaryRep)
      (Z.scales.spacing 0) hG κ₀ ((Z.density n hn).flatField hn
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V)) 1 :=
  continuousAt_value_flatField_of_isFullyDressed i (h.isEndpointFormOf i).isFullyDressed κ₀

/-- There is a flat term whose integrand stays nonzero near `V_n = 1` and whose dressed form
at that field gives the conditional word of the ensemble ([WL] `lem:flat-values`,
`eq:flat-value-ratio`).

At order zero `isSummedEndpointFamily_zero` supplies the family for the leading forms. At later
orders the summed family is assumed here (expected from Supplement `prop:ensemble-operation`(ii)).
The condition on the operation numbers is assumed here for a chain run and is supplied by
`RunFamily.IsWLRun.isTestedOperationNumbers` for runs of the construction.

The density representative used for the evaluation (Supplement `prop:flat-values`) still
depends on the open `TubeSetting.hasContinuousRepresentativeOn_term_historyDensity_succ_of_ne_top`
for terms that become flat in the operation. -/
theorem IsSummedEndpointFamily.exists_conditionalWord_eq_value
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W')
    (ht : Z.setting.IsTestedOperationNumbers Z.runData) :
    ∃ i : (Z.density n hn).FlatIndex hn,
      (∀ᶠ V in 𝓝 (1 : GField G (Z.setting.cubeSystem.cellNum n)),
        ((Z.density n hn).term i).integrand ((Z.density n hn).flatField hn
          (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V) ≠ 0) ∧
      Z.setting.conditionalWord Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
        (Z.setting.measurable_ensembleObservable hq E) n hn =
        (F i).value (fun j ↦ E.loops[j].2.toUnitaryRep) (Z.scales.spacing 0) hG κ₀
          ((Z.density n hn).flatField hn
            (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i 1) := by
  obtain ⟨i, hs⟩ := Z.exists_eventually_integrand_ne_zero_flatField hn
  exact ⟨i, hs, h.conditionalWord_eq_value ht i hs (h.continuousAt_value_flatField i)⟩

/-- At `V_n = 1` the summed loop on any flat term equals the conditional word ([WL]
`eq:flat-value-ratio`). No support condition is needed on the specified term `j`. We evaluate
the form on a supported term and use the common value of `W'` on all flat terms.

As in `exists_conditionalWord_eq_value`, the summed family is assumed here (expected from
Supplement `prop:ensemble-operation`(ii)), as are the tested operation numbers. The evaluation
uses the same open density representative for terms that become flat in the operation. -/
theorem IsSummedEndpointFamily.conditionalWord_eq_summedLoop
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W')
    (ht : Z.setting.IsTestedOperationNumbers Z.runData)
    (j : (Z.density n hn).FlatIndex hn) :
    Z.setting.conditionalWord Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
      (Z.setting.measurable_ensembleObservable hq E) n hn =
      W' j ((Z.density n hn).flatField hn
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) j 1) := by
  obtain ⟨i, hs, hi⟩ := h.exists_conditionalWord_eq_value ht
  rw [hi, ← h.eq_on_flat i j 1]
  exact ((h.isEndpointFormOf i).value_eq _ hs.self_of_nhds).symm

section Reading

variable {F : ∀ i, FullDressedLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
  (d := fun j ↦ (E.loops.get j).2.dim)}

omit [ConnectedSpace G.carrier] in
/-- For a summed family reading the outer fields, the numerator of [WL]
`eq:flat-value-ratio` factors at almost every block field. -/
theorem IsSummedReadingFamily.ae_flatNumerator_eq
    (h : Z.IsSummedReadingFamily c hq E hG κ₀ n hn F W')
    (i : (Z.density n hn).FlatIndex hn) :
    ∀ᵐ V ∂haarField G (Z.setting.cubeSystem.cellNum n),
      (Z.density n hn).flatNumerator hn (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn)
          (Z.ensembleLoop hq E n hn) V =
        (Z.density n hn).flatSum hn (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) V *
          W' i ((Z.density n hn).flatField hn
            (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V) :=
  ae_flatNumerator_eq_of_isSummedLoop h.isSummedLoop h.eq_on_flat i

/-- Evaluate the form reading the outer fields in [WL] `eq:flat-value-ratio`,
`lem:flat-values`. Assume a summed family (expected from Supplement
`prop:ensemble-operation`(ii)) and the tested operation numbers as in
`IsSummedEndpointFamily.conditionalWord_eq_summedLoop`. That theorem uses the open
density representative on terms becoming flat. Since it already identifies the loop
on every flat term, the chosen term need only be supported at the trivial field. -/
theorem IsSummedReadingFamily.conditionalWord_eq_value
    (h : Z.IsSummedReadingFamily c hq E hG κ₀ n hn F W')
    (ht : Z.setting.IsTestedOperationNumbers Z.runData)
    (i : (Z.density n hn).FlatIndex hn)
    (hs : ((Z.density n hn).term i).integrand ((Z.density n hn).flatField hn
      (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i 1) ≠ 0) :
    Z.setting.conditionalWord Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
      (Z.setting.measurable_ensembleObservable hq E) n hn =
        (F i).value (fun j ↦ E.loops[j].2.toUnitaryRep) (Z.scales.spacing 0) hG κ₀
          ((Z.density n hn).flatField hn
            (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i 1) :=
  (h.isSummedEndpointFamily.conditionalWord_eq_summedLoop ht i).trans
    ((h.isEndpointFormOf i).value_eq _ hs)

end Reading

end CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting
