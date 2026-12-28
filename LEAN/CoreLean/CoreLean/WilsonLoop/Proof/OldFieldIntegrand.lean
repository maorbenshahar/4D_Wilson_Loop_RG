module

public import CoreLean.WilsonLoop.Core.ROperationIntegrandContinuity
public import CoreLean.WilsonLoop.Core.StageComponentIntegralContinuity
public import CoreLean.WilsonLoop.Proof.BoxContinuity
public import CoreLean.WilsonLoop.Proof.TrivialTermValue

/-!
# The integral over the old fields along the run of a history

A term of `ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n` which the operation forms by treating components of a term
with large fields is an integral over the old fields of the components (Core, `eq:r-term`).  This
file states that the integrand moves continuously with the new field, along the run of a history,
at the new fields at which the tests of the last order do not vanish
(`IntegrandMovesContinuouslyOn`).

## Main statements

* `ParameterConstants.TubeSetting.exists_integrandMovesContinuouslyOn_historyFresh` (`sorry`).

## References

* Core, `eq:r-term`, `thm:r-operation`(v), `lem:stage-coordinates`, `prop:preparatory`,
  `prop:history-regular`, `lem:step-factors-component`, `def:box-fluctuation`, `lem:box-tests`,
  `prop:box-denominator`, `eq:relic-data-room`; Supplement `S-prop:flat-values`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The integrand over the old fields moves continuously with the new field, along the run of a
history** (Core, `eq:r-term` with `prop:preparatory`, in the coordinates of
`lem:stage-coordinates`, for the terms of Supplement `S-prop:flat-values`): let a term of
`ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n` with the label of `ℓ₀` come from a term of `F_{n+1} T ϱ^h_n` with
another label.  Then there are data of the operation with the properties of the construction and
with the base values of the run, for which the integrand over the old fields moves continuously
with the new field (`IntegrandMovesContinuouslyOn`) at the fields of `topReach (n + 1)` at which no
soft test of `V_{n+1}` vanishes.

The data are asserted to exist, and are not those of the run, since the run takes some integrals
with the property `IsConstruction`, of which nothing is known at a single new field.  This is
enough: `IsConstruction.rIntegrand_ae_eq` carries a continuous representative to the data of the
run.  Where a soft test vanishes nothing is asked, as the term is bounded by its soft tests.

`sorry`.  The Core has no statement of this.  On paper it follows, for the integrals in the
coordinates of the stages (`IsStageNumbers.componentIntegral`) with a cut-off of finite measure in
the rest coordinates, from `lem:stage-coordinates`, `prop:preparatory`, `prop:history-regular`,
`lem:step-factors-component`, `def:box-fluctuation`, `lem:box-tests`, `prop:box-denominator` and
`thm:r-operation`(v):

* *The new field.*  Every cube of `𝗌_{n+1}` carries a soft test of `V_{n+1}`.  Where they do not
  vanish, all the plaquettes of `V_{n+1}` are at most `2 (1 + κ_s) ε_{n+1}`
  (`HistoryTests.plaqDev_le_of_regionTest_ne_zero`), below the levels at which a factor of the
  label can jump.
* *The box.*  The test `χ_{n+1,Λ}` of a box is continuous at `V₀`
  (`IsTestedOperationNumbers.continuousAt_boxTestFactorAt`).  Where it does not vanish at `V₀`, the
  density `w^r_X / 𝒩^r_X` is continuous at `V₀`, too
  (`IsTestedOperationNumbers.continuousAt_boxDensity`): its cut-off keeps the plaquettes in the box
  inside the domain of `U_{n+1,X}` (`eq:relic-data-room`).  Where the test vanishes at `V₀`, so does
  `Π^Θ`, which has it as a factor, while the density stays bounded where the test does not vanish
  (`prop:box-denominator`).
* *The domination near `V₀`.*  The integrand of the term is bounded by its soft tests
  (`isBigO_integrand_historyDensity`), so `F` may be taken bounded.  `Π^Θ` is bounded
  (`CoreTerm.bddAbove_range_operationGaugeFactor`), and so are the densities of the boxes where it
  does not vanish.  The density of the coordinates is bounded uniformly in the data
  (`IsStageNumbers.exists_stageChainWeight_le`), and vanishes off a set of `γ` of finite measure
  which does not depend on `V`: the balls `g_j ‖B_j‖ ≤ a_8` and the cut-off.
* *The old fields.*  On the domain of the composite of the stages the old fields and the density
  are continuous in `V` (`IsStageNumbers.continuousOn_stagePoint`,
  `IsStageNumbers.continuousOn_stageJacobian`).  The balls of the `B_j` and the cut-off are
  conditions on `γ` only.  The other condition is `χ^{(m+1)}_X 𝟏^{(m+1)}_X ≠ 0`, and both are
  factors of `Π^Θ`.  The cascade function goes to zero at the edge of its support.  The indicator,
  of the data regular with `2 a_⋆`, does not jump where the other factors do not vanish: there the
  data are regular with the smaller constant of `prop:history-regular` (the hypothesis `hreg`).
* *The sharp factors* of the label and of `Π^Θ` which read the new field equal one where the soft
  factors do not vanish (`prop:preparatory`, `lem:step-factors-component`).  Tests of the scale `h`
  may remain next to `χ_{h,1/2}`; those read the old fields off the coordinates only, so they are
  constant in `V`.
* *The frontiers which remain* are those of `‖B'(b)‖ < δ'_{n+1}` and of the level `a_⋆` of the
  data of `χ_{h,1/2}`.  For every `V` such a frontier lies in the zero set of a real analytic
  function of `γ`, `det (Mᴴ M - c²)` for the level `‖M‖ = c`, which does not vanish identically; so
  for every `V` it is a null set of the `γ`.
* *The integrands of the earlier orders.*  The integrand of `F_{n+1} T ϱ^h_n` contains that of the
  term of `ϱ^h_n` from which the step formed it, and so the integrals of the earlier operations,
  which are determined almost everywhere only.  `F` is to be chosen by induction on the order.
  That needs a form of this statement for all the terms of `ϱ^h_n`, also with large fields, which
  is not worked out here.

The points on the new field and the box are proved in the lemmas named there, and so is, in the
point on the old fields, the continuity on the domain of the stages.  Not proved are the domination,
the points on the sharp factors and the frontiers with the indicators in the point on the old
fields, and the choice of `F` in the last point. -/
theorem exists_integrandMovesContinuouslyOn_historyFresh
    [ConnectedSpace G.carrier] (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇)
    (htest : S.IsTestedOperationNumbers 𝔇) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (p : (𝔇.next (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le hn)) (historyCoeff β x n)).Index)
    (hp : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term p.1).label ≠ Label.top S.cubeSystem (n + 1) hn)
    (h : ((S.historyDensity 𝔇 β x (n + 1) hn).term p).label =
      Label.top S.cubeSystem (n + 1) hn) :
    ∃ D : (𝔇.freshForm (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n) p.1).ROperationData (𝔇.op (n + 1)),
      D.base = (𝔇.nextData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le hn)) (historyCoeff β x n) p.1).base ∧
      D.IsConstruction (S.historyOldComponents 𝔇 β x n hn p.1) 𝔇.hL (𝔇.c.stageNumbers
        (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).couplings.coupling) 𝔇.s ∧
      D.IntegrandMovesContinuouslyOn 𝔇.hL (𝔇.c.stageNumbers
        (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).couplings.coupling) p.2.1.extend 𝔇.s
        p.2.2.choice (S.topReach 𝔇 β x (n + 1) hn ∩
          {V | 𝔇.c.historyTests.labelTest (Label.top S.cubeSystem (n + 1) hn) V ≠ 0}) := by
  -- the sharp tests equal one where the soft ones do not vanish, and the background of the box is
  -- defined there (`lem:operation-tests`, `prop:box-background`)
  have _ := @IsTestedOperationNumbers.operationFactorsEqOne _ _ _ _ _ _ S 𝔇 htest hR hop x hx
  have _ := IsTestedOperationNumbers.exists_boxBackgroundProperty htest hR hop hx
  -- the test and the density of the box are continuous where the soft tests do not vanish
  have _ := @IsTestedOperationNumbers.continuousAt_boxTestFactorAt
  have _ := @IsTestedOperationNumbers.continuousAt_boxDensity
  -- the old fields and the density of the coordinates are continuous in the new field
  have _ := @MinimiserConstants.IsStageNumbers.continuousOn_stagePoint
  have _ := @MinimiserConstants.IsStageNumbers.continuousOn_stageJacobian
  sorry

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
