module

public import CoreLean.WilsonLoop.Proof.SummedEndpointValue
import CoreLean.WilsonLoop.Proof.FlatFieldBackground
import CoreLean.WilsonLoop.Proof.ReferenceValueContinuity
import CoreLean.WilsonLoop.Proof.RunOuterVariables

/-!
# Continuity and evaluation of a summed endpoint — [WL] `eq:flat-value-ratio`

On a flat term the block field `V_n` parametrises the fields of the term. At `V_n = 1` the
background is trivial and depends continuously on the block field. Thus the continuity theorem
for a dressed form at the reference data applies to every flat term of a summed family.

## Main statements

* `IsSummedEndpointFamily.continuousAt_value_flatField` gives continuity of the value of the
  form at the trivial block field for any flat index.
* `IsSummedEndpointFamily.exists_conditionalWord_eq_value` evaluates the conditional word there
  by choosing a flat term whose integrand stays nonzero in a neighbourhood.

## Implementation notes

Continuity of the form at the trivial field uses the strong class without any support
condition. Only on the support does the family identify the value of the form with the summed
loop `W'`. This is why the choice of a supported term enters the evaluation alone.

The continuity theorem for a chain run uses positivity of the production radii through order
`n ≤ Z.k`. It also uses `RunData.outerVariables_run_eq_zero` starting from
`Density.outerVariables_initialTerm`. This vanishing holds for the current recursion at every
field, including at order zero. The step of Core `def:step-operation` adds an outer variable.

## References

* [WL] `eq:dressed-loop`, `lem:flat-values`, `eq:flat-value-ratio`.
* Supplement `prop:ensemble-operation`(ii), `prop:flat-values`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting

variable {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  [ConnectedSpace G.carrier] {PC : ParameterConstants L} {P : ZeroCouplingSetting G L}
  {eMc : ℕ} {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  {Z : PC.ChainRunSetting G P eMc O Hc} {n : ℕ} {hn : n ≤ Z.k}
  {Λ : ℝ} {c : DressedRunConstants Λ PC.A₁ PC.p₀}
  {q : ℕ} {hq : Z.setting.K - q ≤ Z.setting.mT + Z.k}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
  {hG : G.LieInput} {κ₀ : ℂ}
  {F : ∀ i, FullDressedLoopForm ((Z.density n hn).term i) (Z.setting.loopPath hq E)
    (d := fun j ↦ (E.loops.get j).2.dim)}
  {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}

/-- The value of the dressed form of any flat term is continuous in the block field at
`V_n = 1` ([WL] `eq:dressed-loop`, `lem:flat-values`). The summed family is assumed here
(expected from Supplement `prop:ensemble-operation`(ii)). No support condition is needed for
the form itself. -/
theorem IsSummedEndpointFamily.continuousAt_value_flatField
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W')
    (i : (Z.density n hn).FlatIndex hn) :
    ContinuousAt (fun V ↦ (F i).value (fun j ↦ E.loops[j].2.toUnitaryRep)
      (Z.scales.spacing 0) hG κ₀ ((Z.density n hn).flatField hn
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V)) 1 :=
  continuousAt_value_of_backgroundField_eq_one
    (x := (Z.density n hn).flatField hn (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i)
    (h.isEndpointFormOf i).isFullyDressed (Label.noLargeFields_iff_eq_top.2 i.2)
    (continuousAt_backgroundField_flatField i) (backgroundField_flatField_one i) κ₀

/-- The conditional word of the ensemble equals the value of a flat term's dressed form at
`V_n = 1` ([WL] `lem:flat-values`, `eq:flat-value-ratio`). We choose the term with integrand
nonzero near `1` before applying `IsSummedEndpointFamily.conditionalWord_eq_value`.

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
      Z.setting.conditionalWord Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
        (Z.setting.measurable_ensembleObservable hq E) n hn =
        (F i).value (fun j ↦ E.loops[j].2.toUnitaryRep) (Z.scales.spacing 0) hG κ₀
          ((Z.density n hn).flatField hn
            (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i 1) := by
  obtain ⟨i, hs⟩ := Z.exists_eventually_integrand_ne_zero_flatField hn
  exact ⟨i, h.conditionalWord_eq_value ht i hs (h.continuousAt_value_flatField i)⟩

end CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting
