module

public import CoreLean.WilsonLoop.Core.TrivialTerm
public import CoreLean.WilsonLoop.Proof.NumeratorIntegral

/-!
# The terms of `ϱ^h_n` with the label of `ℓ₀` at the trivial field — [WL] `eq:flat-value-ratio`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, the proof of
`lem:flat-values`) divides by `N_j[1](1; ℓ₀) = exp A_j(1) > 0`, the value at `V_j = 1` of the part
of the density with the label `ℓ₀` of the trivial term (`sec:reference-gas`: "its reference data,
the trivial field, lie in the support of all its test functions").  In the Lean densities this part
is carried by several terms (`Density.labelPart`): the new term of the trivial term with
`Ω = Λ = 𝕋`, and the terms which the `𝐑`-operation forms from a term with large fields all of whose
components it treats in the first class (`Label.rLabel`).  The block field of each of them is a
measure-preserving coordinate of its fields (`DensityTerm.ComponentForm.blockEquiv`), so that the
value of the part is the sum of the values at the trivial field of representatives of their
integrands continuous there (`Density.hasLabelValue_top`).  This file states what the value needs
of these terms in the densities of a history: that their integrands have such representatives, and
that one of them, the term of the trivial term, is itself continuous and positive there.

## Main definitions

* `ParameterConstants.TubeSetting.historyBlockEquiv`: the block coordinate of a term of `ϱ^h_n` with
  the label of `ℓ₀`, from its component form (`historyForm`).

## Main statements

* `TubeSetting.exists_continuousAt_ae_eq_integrand_historyDensity_top`: the integrands of the
  terms of `ϱ^h_n` with the label of `ℓ₀` are almost everywhere equal to functions continuous at the
  trivial field (`sorry`).
* `TubeSetting.exists_continuousAt_integrand_historyDensity_top_pos`: the integrand of one of them,
  the term of the trivial term, is continuous and positive there (`sorry`).

## Implementation notes

* **Several terms with the label of `ℓ₀`.**  The `𝐑`-operation of the order `n` may treat every
  component of the region of large fields of a term in the first class (Core, `def:r-operation`);
  the new label is then that of `ℓ₀` (`Label.rLabel`: `Λ_j ∪ 𝒵 = 𝕋`).  So at the orders at which the
  operation is active (`OperationParams.IsActive`) the term of the trivial term is not the only term
  with the label of `ℓ₀`, and the value is the sum over these terms.  [WL] and the Core index the
  terms by their labels and speak of the term `ℓ₀`, the sum.
* **A representative continuous at the trivial field is asked of every term.**  The source asserts
  the value of the whole part, `exp A_j(1)` (Supplement `S-prop:flat-values`: the density of the
  part at `V_j = 1`); that each of its terms has a density continuous at the trivial field is
  stronger, and is the form in which the Lean value is computed (`Density.hasLabelValue_top`).  It
  is asked of a representative, not of the integrand itself: the integrands of the terms formed by
  the `𝐑`-operation with components in the first class read data which
  `ROperationData.IsConstruction` determines only almost everywhere, and their values at the single
  trivial field depend on the choice of these data.
* **Pointwise for the term of the trivial term.**  Its integrand reads no such data, and its
  continuity at the trivial field is that of the function `Φ` which the step at the next order
  reads (`HistoryTests.StepIdentitySetting.stepTermIntegrand_univ_one_pos_of_complex`); it agrees
  there with its representative (`ContinuousAt.eq_of_ae_eq`).

## References

* [WL] `sec:reference-gas`, `lem:flat-values`, `eq:flat-value-ratio`; Supplement
  `S-prop:flat-values`; Core `def:r-operation`, `lem:step-term`, `thm:inductive`(i).
-/

@[expose] public section

open MeasureTheory

open scoped ComplexOrder

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The block coordinate of a term of `ϱ^h_n` with the label of `ℓ₀`** ([WL], the proof of
`lem:flat-values`: "on the trivial term the operation `𝐓_j` holds no integrations"): the block
coordinate of its component form `historyForm` (`DensityTerm.ComponentForm.blockEquiv`), which is
the map to `V_n` and carries the measure of the term to the Haar measure. -/
abbrev historyBlockEquiv {n : ℕ} (hn : n ≤ S.k) (i : (S.historyDensity 𝔇 β x n hn).Index)
    (h : ((S.historyDensity 𝔇 β x n hn).term i).label = Label.top S.cubeSystem n hn) :
    ((S.historyDensity 𝔇 β x n hn).term i).Field ≃ᵐ GField G (S.cubeSystem.cellNum n) :=
  (S.historyForm 𝔇 β x n hn i).blockEquiv (Label.Z_eq_empty_of_eq_top h)

/-- **The terms of `ϱ^h_n` with the label of `ℓ₀` have densities continuous at the trivial field**
(Supplement `S-prop:flat-values`: `N_j[1](1; ℓ₀)` is "the density, with respect to the Haar measure
of `V_j`, of the part of it which carries the label `ℓ₀`, at `V_j = 1`"; [WL] `sec:reference-gas`,
the proof of `lem:flat-values`; Core `thm:inductive`(i)): the integrand of every term with the label
of `ℓ₀`, read in its block coordinate (`historyBlockEquiv`), is almost everywhere equal to a
function continuous at `V_n = 1`.

`sorry`.  This is stronger than the source, which asserts the density of the whole part at
`V_n = 1`: it asks it of each of the Lean terms which carry the part (see the module docstring).
It is stated through a representative, not as the continuity of the integrand itself, because the
integrand of a term which the `𝐑`-operation forms by treating all the components of a term in the
first class (`ROperationData.rCoreTerm`) reads the densities of the integrals of the operation
(`HasROperationData.data`), which `ROperationData.IsConstruction` determines only almost
everywhere.  The source's argument is plausible for each term: the stage coordinates of the Core
have smooth Jacobians and its tests are soft, and the indicators of the treated components are
integrated over the old fields. -/
theorem exists_continuousAt_ae_eq_integrand_historyDensity_top (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (S.historyDensity 𝔇 β x n hn).Index)
    (h : ((S.historyDensity 𝔇 β x n hn).term i).label = Label.top S.cubeSystem n hn) :
    ∃ g : GField G (S.cubeSystem.cellNum n) → ℂ,
      (fun V ↦ ((S.historyDensity 𝔇 β x n hn).term i).integrand
        ((S.historyBlockEquiv 𝔇 β x hn i h).symm V)) =ᵐ[haarField G _] g ∧ ContinuousAt g 1 := by
  sorry

/-- **The term of the trivial term is continuous and positive at the trivial field** ([WL]
`sec:reference-gas`: "its reference data, the trivial field, lie in the support of all its test
functions"; `eq:flat-value-ratio`: `N_j[1](1; ℓ₀) = exp A_j(1) > 0`): the integrand of some term of
`ϱ^h_n` with the label of `ℓ₀`, read in its block coordinate (`historyBlockEquiv`), is continuous at
`V_n = 1` and positive there.

`sorry`.  The source's value is that of the whole part with the label `ℓ₀`; here one term is
asked to be positive, the others being nonnegative, which is the form in which the positivity of
the value is computed (`Density.exists_hasLabelValue_top_pos`).  The term is that of the trivial
term (`Density.HistoryIndexing.HasSmallFieldTerm`, `Core/LabelNumbers.lean`), which passes through
no treated component, so that its integrand reads no data determined only almost everywhere and
its continuity is asked pointwise.  The proof is an induction on the order: at the order `0` it is
the term of `ϱ₀`; at each step its new term of `(Ω_{n+1}, 𝖱, Λ_{n+1}) = (𝕋, ∅, 𝕋)`
(`Label.existsUnique_stepTermIndex_newΛ_eq_univ`) is positive at the trivial field if the old one
is continuous and positive there
(`HistoryTests.StepIdentitySetting.stepTermIntegrand_univ_one_pos_of_complex`), the factor `F` is
positive, and the operation treats no component of a term with the label of `ℓ₀` (its weight
`384^0 = 1`). -/
theorem exists_continuousAt_integrand_historyDensity_top_pos (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    ∃ i, ∃ h : ((S.historyDensity 𝔇 β x n hn).term i).label = Label.top S.cubeSystem n hn,
      ContinuousAt (fun V ↦ ((S.historyDensity 𝔇 β x n hn).term i).integrand
        ((S.historyBlockEquiv 𝔇 β x hn i h).symm V)) 1 ∧
      0 < ((S.historyDensity 𝔇 β x n hn).term i).integrand
        ((S.historyBlockEquiv 𝔇 β x hn i h).symm 1) := by
  have _ := @Label.existsUnique_stepTermIndex_newΛ_eq_univ
  have _ := @Density.label_term_rCoreMeanOn_of_eq_top
  have _ := @HistoryTests.StepIdentitySetting.stepTermIntegrand_univ_one_pos_of_complex
  have _ := @HistoryTests.MinimiserSetting.stepTestsPass_one
  have _ := @HistoryTests.MinimiserSetting.labelTest_one
  have _ := @hasROperationData_historyDensity
  sorry

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
