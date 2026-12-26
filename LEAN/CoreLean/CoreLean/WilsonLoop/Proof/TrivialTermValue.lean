module

public import CoreLean.WilsonLoop.Core.RIntegratedTop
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
* `RunData.hasContinuousPositiveTopTerm_next`: the operation keeps a term with the label of `ℓ₀`
  continuous and positive at a block field.
* `TubeSetting.hasContinuousPositiveTopTerm_historyFresh`: the step does, for the densities of a
  history at the trivial field (`sorry`).
* `TubeSetting.hasContinuousPositiveTopTerm_historyDensity`: the integrand of one term with the
  label of `ℓ₀`, the term of the trivial term, is continuous and positive at the trivial field, by
  induction on the order.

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
* **The induction.**  The order `0` and the operation are proved; the step is the open part
  (`hasContinuousPositiveTopTerm_historyFresh`).  The continuity at the trivial field alone does not
  carry through a step, which integrates the old term over the fibres of the new block field: the
  next statement to prove is a continuity of the term of the trivial term on the region which the
  fluctuations of a step reach.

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

/-- **One step of the construction keeps a term without large fields continuous and positive at a
block field once the fresh density has one** (Core, `def:r-operation`; [WL] `sec:reference-gas`):
the operation `𝐑` of the order `n + 1` acts on the small and old components of the terms of
`F T ϱ` (`RunData.oldComponents`), of which a term with the label of `ℓ₀` has none, so that it has
integrals of the construction (`HasROperationData.of_eq_empty`) and is not dropped, and the new
term formed from it is the old one in the block coordinate
(`Density.HasContinuousPositiveTopTerm.rCoreMeanOn`). -/
theorem RunData.hasContinuousPositiveTopTerm_next {C : CubeSystem} (𝔇 : RunData C G) {n : ℕ}
    {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le} {a : ℝ} {V : GField G (C.cellNum (n + 1))}
    (h : (𝔇.fresh f hk a).HasContinuousPositiveTopTerm hk (𝔇.freshForm f hk a) V) :
    (𝔇.next f hk 𝔥 a).HasContinuousPositiveTopTerm hk (𝔇.nextForm f hk 𝔥 a) V := by
  have hS : ∀ i, 𝔇.oldComponents f hk 𝔥 a i ⊆
      ((𝔇.fresh f hk a).term i).label.smallOldComponents (𝔇.op (n + 1)).toOperationParams :=
    Density.markedOldComponents_subset
  refine h.rCoreMeanOn _ _ _ _ _ _ _ (fun i hi ↦ ?_) hS _
  have : Nonempty ((𝔇.fresh f hk a).term i).Field :=
    ⟨((𝔇.freshForm f hk a i).blockEquiv (Label.Z_eq_empty_of_eq_top hi)).symm V⟩
  refine DensityTerm.ComponentForm.HasROperationData.of_eq_empty _
    (Finset.subset_empty.1 fun X hX ↦ ?_)
  simpa [Label.largeComponents_eq_empty_of_Z_eq_empty (Label.Z_eq_empty_of_eq_top hi)] using
    (Label.mem_smallOldComponents.1 (hS i hX)).mem_largeComponents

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

/-- **The step keeps a term with the label of `ℓ₀` continuous and positive at the trivial field**
(Core, `lem:step-term`, `def:step-operation`, `thm:step-density`; [WL] `sec:reference-gas`): if a
term of `ϱ^h_n` with the label of `ℓ₀` is continuous and positive at `V_n = 1` in its block
coordinate, a term of the fresh density `F_{n+1} T ϱ^h_n` with the label of `ℓ₀` is continuous and
positive at `V_{n+1} = 1` in its block coordinate (`RunData.freshForm`).

`sorry`.  The term is the new term of `(Ω_{n+1}, 𝖱, Λ_{n+1}) = (𝕋, ∅, 𝕋)` of the term of the
trivial term (`Label.existsUnique_stepTermIndex_newΛ_eq_univ`,
`Density.label_term_step_eq_top_iff`).  Its positivity at the trivial field follows from that of
the old term and its continuity at `V_n = 1`
(`HistoryTests.StepIdentitySetting.stepTermIntegrand_univ_one_pos_of_complex`, with the bound of
`Φ`, `exists_norm_reducedIntegrand_historyDensity_le`, the test function `χ_n(𝕋) = 1` at the
trivial field, `HistoryTests.MinimiserSetting.labelTest_one`, and the positive factor `F`).  Its
continuity at `V_{n+1} = 1` is the open part, and it is not a consequence of the continuity of the
old term at `V_n = 1` alone: the new integrand at `W` integrates `Φ` of the old term over the
fluctuations `A` with `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`, at the fields `V_n(A; W)` of the fibre of
`W`, which leave every small neighbourhood of `V_n = 1`, and the fibres of distinct `W` are
disjoint; a bounded `Φ` equal to `1` near `V_n = 1` and raised on the fibres of a dense null set of
`W` makes the new integrand discontinuous at `W = 1`.  The induction needs a stronger property of
the term of the trivial term: continuity (or continuity off a set null on the fibres) on the region
which the fluctuations of the next step reach, as the Core's closed form `χ_n(Ω_n) e^{𝒲(U_n) − E}`
of the integrand on the region of small fields gives. -/
theorem hasContinuousPositiveTopTerm_historyFresh (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (h : (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).HasContinuousPositiveTopTerm
      (Nat.le_of_succ_le hn) (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) 1) :
    (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n)).HasContinuousPositiveTopTerm hn
      (𝔇.freshForm (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn (historyCoeff β x n)) 1 := by
  have _ := @Label.existsUnique_stepTermIndex_newΛ_eq_univ
  have _ := @Density.label_term_step_eq_top_iff
  have _ := @HistoryTests.StepIdentitySetting.stepTermIntegrand_univ_one_pos_of_complex
  have _ := @HistoryTests.MinimiserSetting.stepTestsPass_one
  have _ := @HistoryTests.MinimiserSetting.labelTest_one
  have _ := @exists_norm_reducedIntegrand_historyDensity_le
  have _ := @exists_isConstruction_historyDensity
  sorry

/-- **The term of the trivial term is continuous and positive at the trivial field** ([WL]
`sec:reference-gas`: "its reference data, the trivial field, lie in the support of all its test
functions"; `eq:flat-value-ratio`: `N_j[1](1; ℓ₀) = exp A_j(1) > 0`): some term of `ϱ^h_n` with
the label of `ℓ₀` has, read in its block coordinate (`historyBlockEquiv`), an integrand continuous
at `V_n = 1` and positive there (`Density.HasContinuousPositiveTopTerm`).

The source's value is that of the whole part with the label `ℓ₀`; here one term is asked to be
positive, the others being nonnegative, which is the form in which the positivity of the value is
computed (`Density.exists_hasLabelValue_top_pos`).  The term is that of the trivial term
(`Density.HistoryIndexing.HasSmallFieldTerm`, `Core/LabelNumbers.lean`), which passes through no
treated component, so that its integrand reads no data determined only almost everywhere and its
continuity can be asked pointwise.  The proof is an induction on the order: at the order `0` it is
the term of `ϱ₀` (`Density.hasContinuousPositiveTopTerm_initial`); the step gives a term of the
fresh density (`hasContinuousPositiveTopTerm_historyFresh`, `sorry`), and the operation, which
treats no component of a term without large fields, keeps it (its weight `384^0 = 1`,
`RunData.hasContinuousPositiveTopTerm_next`). -/
theorem hasContinuousPositiveTopTerm_historyDensity (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    (S.historyDensity 𝔇 β x n hn).HasContinuousPositiveTopTerm hn (S.historyForm 𝔇 β x n hn) 1 := by
  induction n with
  | zero => exact Density.hasContinuousPositiveTopTerm_initial _ hn _
  | succ n ih =>
    exact 𝔇.hasContinuousPositiveTopTerm_next
      (S.hasContinuousPositiveTopTerm_historyFresh 𝔇 β x hR hop hx hreg hn
        (fun j hj ↦ hnum j (Nat.lt_succ_of_le hj))
        (ih (Nat.le_of_succ_le hn) fun j hj ↦ hnum j (Nat.lt_succ_of_lt hj)))

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
