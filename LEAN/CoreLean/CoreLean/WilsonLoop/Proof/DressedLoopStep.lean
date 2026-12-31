module

import CoreLean.WilsonLoop.Proof.AffineTwoRuns
import CoreLean.WilsonLoop.Core.ChangeOfBase
import CoreLean.WilsonLoop.Core.CurvatureReader
import CoreLean.WilsonLoop.Proof.AffineTwoRunsSecond
import CoreLean.WilsonLoop.Core.DataOperatorKernels
import CoreLean.WilsonLoop.Proof.TwinBirthLabels
import CoreLean.WilsonLoop.Core.HolderLandauApriori
import CoreLean.WilsonLoop.Core.TwoRunLinearising
import CoreLean.WilsonLoop.Core.OperationExpansion
import CoreLean.WilsonLoop.Core.StraightLiftBounds
import CoreLean.WilsonLoop.Core.TwoLatticeProducts
import CoreLean.WilsonLoop.Core.TwoLatticeCurrentSteps
import CoreLean.WilsonLoop.Core.TwoLatticeCurrent
import CoreLean.WilsonLoop.Core.TwoLatticeCurrentLift
import CoreLean.WilsonLoop.Core.TwoRunFixedPoint
import CoreLean.WilsonLoop.Core.TwoRunRemainderAbstract
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzMixed
import CoreLean.WilsonLoop.Core.DataOperatorTranspose
import CoreLean.WilsonLoop.Core.DataShellGeometry
import CoreLean.WilsonLoop.Core.TwoRunDataOperators
import CoreLean.WilsonLoop.Core.RegularAverages
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.DataOperatorDefect
import CoreLean.WilsonLoop.Proof.SmallFieldTermRun
import CoreLean.WilsonLoop.Proof.VacuumClusterSums
import CoreLean.WilsonLoop.Proof.PolymerExponent
import CoreLean.WilsonLoop.Proof.UniformClusterWeights

public import CoreLean.WilsonLoop.Core.ArtefactBracket
public import CoreLean.WilsonLoop.Core.CellCancellation
public import CoreLean.WilsonLoop.Core.CurvatureDefectReal
public import CoreLean.WilsonLoop.Core.TensorDivergence
public import CoreLean.WilsonLoop.Core.ScalarDefectDifferences
import CoreLean.WilsonLoop.Core.ShellReduction
public import CoreLean.WilsonLoop.Core.ScalarDefect
public import CoreLean.WilsonLoop.Core.TwoRunMovedAverage
public import CoreLean.WilsonLoop.Core.StraightFaceLift
public import CoreLean.WilsonLoop.Core.ChartSourceUniform
public import CoreLean.WilsonLoop.Core.TwoRunMovedRemainder
public import CoreLean.WilsonLoop.Core.TwoRunWalkProducts
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.RootedConnectedSum
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.MergeClasses
public import CoreLean.WilsonLoop.Proof.BackgroundAveragesRun
public import CoreLean.WilsonLoop.Proof.OccurrenceVertices
public import CoreLean.WilsonLoop.Proof.OccurrenceRegrouping
public import CoreLean.WilsonLoop.Proof.OperationLetters
import CoreLean.WilsonLoop.Proof.OperationPieceDomains
public import CoreLean.WilsonLoop.Proof.DressedLoopRun
public import CoreLean.WilsonLoop.Proof.CouplingSums
public import CoreLean.WilsonLoop.Proof.AttachedCarry
public import CoreLean.WilsonLoop.Proof.HistoryRunMajorants
public import CoreLean.WilsonLoop.Proof.CarriedStepBounds
public import CoreLean.WilsonLoop.Proof.CarriedSup
public import CoreLean.WilsonLoop.Proof.CrossWrappingRun
public import CoreLean.WilsonLoop.Proof.InductiveStepData
public import CoreLean.WilsonLoop.Proof.BackgroundHistory
public import CoreLean.WilsonLoop.Proof.InductiveStepConditions
public import CoreLean.WilsonLoop.Proof.StepLoopsSetting
public import CoreLean.WilsonLoop.Proof.PreGroupingSum
public import CoreLean.WilsonLoop.Proof.StepGroup
public import CoreLean.WilsonLoop.Proof.GroupWeight
public import CoreLean.WilsonLoop.Proof.StepGroupSize
import CoreLean.WilsonLoop.Proof.StepRootedTotals
public import CoreLean.WilsonLoop.Proof.PolymerRootReduction
public import CoreLean.WilsonLoop.Proof.PolymerVertexSum
public import CoreLean.WilsonLoop.Proof.MemberlessVertices
public import CoreLean.WilsonLoop.Proof.MarkedIncidence
public import CoreLean.WilsonLoop.Proof.PolymerComponentSum
public import CoreLean.WilsonLoop.Proof.MarkedComponentContact
public import CoreLean.WilsonLoop.Proof.NewInsertions
public import CoreLean.WilsonLoop.Proof.ProductionBound
public import CoreLean.WilsonLoop.Proof.ProductionConstant
public import CoreLean.WilsonLoop.Proof.InteriorGroups
public import CoreLean.WilsonLoop.Proof.RegionAttachment
public import CoreLean.WilsonLoop.Proof.RegionsOfTerm
public import CoreLean.WilsonLoop.Proof.ConstantConditions
public import CoreLean.WilsonLoop.Proof.LocalisationRun
public import CoreLean.WilsonLoop.Proof.ArcGroupTensorMembers
public import CoreLean.WilsonLoop.Proof.TorusEmbedding
public import CoreLean.WilsonLoop.Proof.HistoryRunAgreement
public import CoreLean.WilsonLoop.Proof.HistoryStepLimit
import CoreLean.WilsonLoop.Proof.HistoryBoundaryCost
public import CoreLean.WilsonLoop.Proof.HistoryTermMajorant
public import CoreLean.WilsonLoop.Proof.FramePolarisation
public import CoreLean.WilsonLoop.Proof.MarkedSize
public import CoreLean.WilsonLoop.Proof.CollarActivity
public import CoreLean.WilsonLoop.Proof.CurvatureGauge
public import CoreLean.WilsonLoop.Proof.TorusLift
public import CoreLean.WilsonLoop.Proof.TorusTerms
public import CoreLean.WilsonLoop.Proof.HistoryRunExtension
public import CoreLean.WilsonLoop.Core.ScaledActivities

/-!
# The inductive step of the dressed loops — [WL] `thm:inductive-step`, `cor:dressed-every-step`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:inductive-class`)
carries the dressed loops of an ensemble from the step `n` to the step `n + 1` of the run
(`thm:inductive-step`), and by induction from the step `0` to every step
(`cor:dressed-every-step`).  The proof reads, at the step `n`, more than the clauses of
`def:dressed-loop` at that step (the production clauses of every earlier step, the holomorphy on
the domains of the production), and builds the dressed loop of a new term from those of the old
terms; the induction is therefore made in the strong class (`Proof/FullyDressedRun.lean`), one new
term at a time (`ChainRunSetting.InductiveStepData`), and the class of [WL] at every step follows by
forgetting.

The setting and the data of the step are in `Proof/InductiveStepData.lean`.

## Main statements

* `ParameterConstants.TubeSetting.exists_isFullyDressedLoop_newLoop`: **[WL]
  `thm:inductive-step`** in the strong class, at one new term, with the step factors of the
  construction recovered from the run (`sorry`).
* `ParameterConstants.TubeSetting.exists_isEnsembleFullyDressedAt`: the induction in the strong
  class: at every step there are fully dressed forms on the terms.
* `ParameterConstants.TubeSetting.exists_isEnsembleDressedAt`: **[WL] `cor:dressed-every-step`**,
  structural part, by forgetting.

## Implementation notes

* **The normalisation crosses the operation.**  The step factor `κ_{n+1}(C, χ)` of the
  construction has a part of the step and a part of the `𝐑`-operation of the step `n + 1`
  ([WL] `def:step-factor`, `prop:r-flat-part`; `StepCoefficients.stepMass`), while the factor which
  the operation carries is a mean of the factor of the step (`Density.rCoreMeanFactorOn`), so that
  it carries scalars through.  The dressed loops of `F_{n+1} T ϱ^h_n` before the operation have the
  normalisation of the step alone, which the step factors of a general RG construction do not
  determine; the bounds before the operation are
  `ParameterConstants.TubeSetting.runBoundsBeforeOperation`.
* **The normalisation is recovered.**  The inductive step is stated with the step factors
  recovered from the words of the run, for RG constructions whose step factors are those; see the
  docstring of `ParameterConstants.TubeSetting.exists_isFullyDressedLoop_newLoop`.

## References

* [WL] `thm:inductive-step`, `cor:dressed-every-step`, `eq:carried-step`, `def:step-factor`,
  `eq:recover-step`, `sec:normalisation`, `prop:r-flat-part`, `sec:large-field-step`,
  `sec:assembly`.
* Supplement `S-prop:ensemble-operation`, `S-prop:operation-groups`.
-/

@[expose] public section

open Finset Filter

open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ}

/-- **[WL] `thm:inductive-step`, in the strong class, at one new term** (`sorry`): for the
constants `C` of the construction chosen before `γ` whose exponents satisfy the conditions of
stage 0 of [WL] `app:constants` (`ConstructionExponents.IsStageZero`), and every `Λ_* ≥ 2` with
`L ≥ L₀(Λ_*)`, there are a positive nonincreasing bound `γ_♯(c)` on the coupling `γ_q` of the
stopping scale and constants of the class as a nondecreasing function of `c_𝒞`, such that for all
small `γ`, for every chain run `Z` of the constants `C` at `γ`, every level `q`, every ensemble `𝒞`
on `𝕋_q`, every step `n + 1 ≤ k` and all data of the inductive step at a new term
(`ChainRunSetting.InductiveStepData`: an RG construction in the setting of the inductive step whose
step factors are those recovered from the run, and forms of the step `n` in the strong class with
the carried loop as their values, whose regular groups are groups of such forms on terms without
large-field regions), the new term has a form in the strong class whose value is the loop carried
to it (`InductiveStepData.IsNewForm`; the loop is a dressed loop of the step `n + 1` in the strong
class, `IsNewForm.isFullyDressedLoop`), with the bounds of the run at every step and the
normalisation `κ^{(n)} Π_i κ_{n+1}(C_i, χ_i)`: that of the step `n`, times the step factors
`κ_{n+1}(C_i, χ_i)` recovered from the words of the run
(`ParameterConstants.ChainRun.recoveredStepFactor`); and the regular groups of this form are
groups, with the same data, of such a form of the same step at a term without large-field regions
(`InductiveStepData.HasNewFlatRegularPart`, [WL] `prop:old-regions`(ii) at the step `n + 1`).
For the construction `D.rg` this is its normalisation `κ^{(n+1)}` at the step `n + 1`
(`ChainRunSetting.IsInductiveStepSetting.ensembleStepFactor_succ`), and the induction is
`exists_isEnsembleFullyDressedAt`; the class of [WL] at every step follows by forgetting
(`exists_isEnsembleDressedAt`), whose docstring discusses the quantifiers and the hypotheses.

**The proof in [WL]** (`sec:inductive-class`), for a term of `𝐑 F_{n+1} T ϱ^h_n`:
1. the conditions on the constants for small `γ`, `γ_q` (`app:conditions`;
   `eventually_stepConditions`: `eq:expansion-condition` and
   `eq:count-conditions`, for large `κ₁` and then small `γ`; the conditions which read numbers of
   the Core not yet in Lean are listed in `Proof/InductiveStepConditions.lean`);
2. the step identity (`prop:step-identity`: the new factor is `⟨F⟩`) and its dependence on the
   outer variables through `σ_n` (`lem:outer-conditional`);
3. the expansion of the words (`lem:word-expansion`) and of the marked polymers
   (`prop:marked-polymers`), `eq:pre-grouping`;
4. the regrouping (`def:groups-of-step`, `prop:regrouping`), convergent by `thm:size-bound` on the
   term without large-field regions, by `prop:collar-size`, `prop:collar-count` at a new region,
   and by `prop:old-regions`(i) at the earlier regions;
5. the bound of the old sum `𝖤_n` (`lem:cross-wrapping`(iii)); it reads
   `‖Y_W‖_{(n)} ≤ ‖Y_W‖_{(j)} ≤ S_W`, a supremum over the whole space of the step, while the
   strong class bounds `S_W` by the supremum over `𝒟_W` only
   (`FullDressedLoopForm.IsFullyDressed.productionSup_add_le`): the space of the step has to be
   defined (restrictions of the points of the constructions of the term) and the clause joined
   before this lemma;
6. the split at the reference data and the resummation of the hard core into `Q_{n+1}`, `𝓔_{n+1}`
   and the step factor ([WL] §6: the exact factorisation, `thm:flat-part`): the new form;
7. the clauses of `def:dressed-loop` at the step `n + 1`, and those of the strong class: (i) from
   `lem:group-covering`, `lem:coarse-cubes`, `lem:root-bound`; (ii) from `prop:carried-real`,
   `prop:new-deviation`, `lem:cross-wrapping`, `prop:region-attached`, `prop:collar-groups`,
   `prop:old-regions`; (iii) from `lem:new-insertions`, `lem:space-inclusion`; (vii) from
   `lem:group-covering`, `cor:production-bound`, `prop:carried-sup`;
8. on a term with large-field regions the regular groups are groups of the term without them
   (`prop:interior-groups`, `prop:old-regions`(ii)).  [WL] proves `prop:old-regions`(ii) by
   induction on the step, reading it at the step `n`: the hypothesis gives each old form a flat
   witness, a fully dressed form on a term without large-field regions which contains its regular
   groups with the same insertions, flat values, coefficients `b_W` and sizes `S_W`
   (`InductiveStepData.hasEnsembleFlatRegularParts_oldForm`), and the conclusion asks the same of
   the new form at the step `n + 1`, the witness being a new form of the same step at a flat term
   (`InductiveStepData.withNewIndex`, which exists by `InductiveStepData.exists_noLargeFields`):
   the new form at the flat child of the old witness, by the steps 2–7 on that term;
9. at an `𝐑`-step the operation (Supplement `S-lem:letter-pieces`, `S-prop:ensemble-operation`,
   `S-lem:marked-seeds`, `S-prop:operation-groups`);
10. the normalisation: the step factor of 6 is the recovered one
   (`LoopFunctional.IsFlatFactorisation.recoveredStepFactor_eq`).

**The outer variables.**  The real configurations carry the outer variables of the term, and the
decrease of the real configurations of the new form (on the term without large-field regions) asks
the real points of the new term among those of the old forms.  The terms of the run as formed now
have no outer variables (`RunData.outerVariables_run_eq_zero`, debt #920), so that this is the
decrease of the backgrounds (`lem:background-averages`).  Once the outer variables of the Core are
formed, it needs the insertions of the regular groups to be independent of the outer fields ([WL]
`prop:old-regions`(iii): "these insertions do not depend on the outer fields"), a clause still to
be added to the strong class with the attached masses.

**The hypotheses against [WL].**  [WL] assumes the ensemble dressed at the step `n`; its proof reads
the production clauses of every step `j ≤ n` (`prop:carried-sup`, `prop:old-regions`,
`lem:cross-wrapping`(ii)), the holomorphy of the insertions on the domains `𝒟_W` of their
production and the vanishing of the deviation species at the reference data, which are the strong
class (`FullDressedLoopForm.IsFullyDressed`), and `prop:old-regions`(ii) at the step `n`, which is
the flat clause of step 8 (`TubeSetting.HasEnsembleFlatRegularParts`).

**The normalisation** ([WL] `def:step-factor`, `eq:recover-step`, `sec:normalisation`).
`def:step-factor` defines `κ_{n+1}(C, χ) = exp(Σ_v N_v(C) m_v + Σ_c z_{v_c,w_c})` with coefficients
per traversal and per corner which depend on neither the loop, the term nor the torus
(`StepCoefficients`), and the paragraph before `eq:recover-step` reads it off the words of the run
(`thm:flat-part`, `prop:r-flat-part`: the ratios of the words factorise with these coefficients,
`LoopFunctional.IsFlatFactorisation.recoveredStepFactor_eq`).  The statement names the recovered
factor, a number which the run determines, and quantifies no coefficients; it is no weaker for
that.  The recovered factor is a limit (`limUnder`, through `LoopFunctional.recoveredStepFactor`),
so a proof includes [WL]'s recovery claim: the limit converges, to the step factor of
`def:step-factor` (were the limit not to exist the statement would no longer be [WL]'s, not that it
would be false).  The step factors of `D.rg` are the recovered ones at every step
(`hasRunRecoveredStepFactorsAt`), which the step `n` reads: for a foreign normalisation `E_const`
would absorb the logarithm of a ratio which no hypothesis bounds within the budget of the step.

**The order of `C_𝐑` and `C^𝐑_cr`.** [WL] `app:constants` chooses the production constant
`C_𝐑` first, then `C^𝐑_cr ≥ 2 C_𝐑` for the cross groups in `eq:cross-bound`
(`lem:cross-wrapping`(i), `DressedRunConstants.CRcr`), then the remainder constants
`C^R_E`, `c^R_E`, `C^{𝐑×}_E`. Supplement `S-prop:operation-groups`(iv) makes `C_𝐑` depend
only on the construction, `Λ_*` and the input bounds of the class. -/
theorem exists_isFullyDressedLoop_newLoop [NeZero L] [ConnectedSpace G.carrier]
    (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ) (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (q : ℕ)
        (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (n : ℕ)
        (h : n + 1 ≤ Z.k) (D : Z.InductiveStepData Λstar γs (c E.repConst) q E n h),
        ∃ F, D.IsNewForm F ∧ D.HasNewFlatRegularPart F := by
  -- Replay of the run prefixes for [WL] `lem:matched-decomposition`.
  have _ := @exists_replaysWith_historyDensity
  -- For the formulation on Core runs, compare the families entering the step on the covers
  -- by [WL] `lem:infinite-volume`(ii) once the construction choices agree.
  have _ := @HistoryRun.agree_and_freshAgree
  -- Start at order zero, then recover each step from the preceding orders with its
  -- operation and the same two coefficients of [WL] `eq:history-factor`.
  have _ := @StepFrame.Run.isWLPrefix_zero
  have _ := @HistoryRun.IsWL.isWLPrefix
  have _ := @StepFrame.Run.IsWLPrefix.truncate
  have _ := @StepFrame.Run.IsWLPrefix.snoc
  have _ := @StepFrame.Run.snoc_truncate
  -- Inputs: the expansion of the words at the step (`lem:word-expansion`) and the factor which a
  -- step and an operation carry.
  have _ :=
    @HistoryTests.StepIdentitySetting.word_oldBackground_fibreStep_eq_sum_of_holomorphicAlong.{0, 0}
  -- The locality of the field `B'(A)` of a fluctuation (`sec:localisation-expansion`): the
  -- analytic numbers are chosen before the minimiser constants; with `O` fixed as in the choice of
  -- the run, small `γ` puts the whole fluctuation domain inside both radii.
  have _ := fun [ConnectedSpace G.carrier] (Z : ZeroCouplingSetting G L)
      (C : PreCouplingConstants L) (O : OldTestsConstants) (κ₁ : ℝ) ↦
    let h := exists_stepLocalisationField Z.isLogRadius G.lieInput_of_compactSpace
      Z.twentyEight_le_L
    LocalisationNumbers.Holds.eventually_word_oldBackground_fibreStep_eq_sum.{0, 0}
      h.choose_spec C O Z.K κ₁
  -- The locality of `B'(A)` itself: on the bonds within a union `Y` of cells of `T^{(n+1)}` it
  -- reads the fluctuation and the reference field within `Y` only, which makes the variables `B'`
  -- of the components of the expansion local.
  have _ := @HistoryTests.stepMoveField_apply_congr
  -- [WL] `lem:tensor-size`, `lem:tensor-parity`, `lem:tensor-members` for the blocks of
  -- `lem:word-expansion`. Count free places and restrict the field before estimating the marks.
  have _ := @LocalisationField.moveTransportOver_zero.{0, 0}
  have _ := @IsArcFamily.card_groupPlace.{0, 0}
  have _ := @IsArcFamily.groupArcLength_le.{0, 0}
  have _ := @IsArcFamily.groupTensor_eq_localisationGroupTensor.{0, 0}
  -- Take a smaller field radius for the closed field ball needed in the size estimate.
  have _ := @LocalisationField.isTensorRadius_of_lt.{0}
  have _ := @IsArcFamily.norm_groupTensor_le.{0, 0}
  have _ := @IsArcFamily.norm_groupTensor_parity.{0, 0, 0}
  -- On the support of the marks the component discs have the radii of eq:member-radius.
  have _ := @mem_tensorDisc_iff.{0}
  have _ := @IsArcFamily.norm_groupTensor_le_prod_members.{0, 0}
  -- [WL] `prop:marked-polymers`, `prop:marked-size` on ℓ₀. See the plan in `MarkedSize`.
  -- Identify the two inner integrals for the same word, then bound its activity at
  -- the background and at case (b) pairs using the preceding tensor estimates.
  have _ := @MarkedScales.markedExpansion.{0, 0}
  have _ := @Cubes.IsMarkedFamily.isInternallyMarked.{0}
  have _ := @MarkedWord.cover_support.{0, 0}
  have _ := @MarkedWord.norm_markedActivity_le.{0, 0, 0}
  have _ := @MarkedScales.singleAmplitude_le_amplitudeConst_mul_rho
  -- The rate `κ ≥ 2⁹ (2 + 16 log 2)` of `lem:group-weight` (`app:conditions`).
  have _ := @WLConstantConditions.two_pow_nine_mul_le_κ
  have _ := @carriedLoop_succ
  -- The marks of the run are taken in the collar of `2(⌊R_n/8⌋ + 1)` layers, which contains
  -- [WL]'s collar of `2𝗊_n` layers (`lem:regions`(iii)).
  have _ := @stepRange_le_cubeRange
  -- `lem:regions`(ii), (iii): the field which a step integrates, on the bonds of `Ω_{m+1}`, is far
  -- from the large-field regions of the earlier steps and from the collars about them.
  have _ := @Label.Separated.mem_compl_Ω_succ_of_dinf_le
  have _ := @Label.Separated.collar_subset_compl_Ω_succ
  -- Interior groups on the term with a new region (`sec:new-region`). Compare the tensors,
  -- activities and clusters (`lem:interior-constituents`), then use the same contraction on
  -- the flat group and the union of the two evaluation spaces (`prop:interior-groups`).
  have _ := @IsArcFamily.groupTensor_moveTransport_eq_of_interior.{0, 0}
  have _ := @FluctuationGeometry.activity_pairSum_comapBonds_eq_of_interior.{0, 0, 0, 0, 0}
  have _ := @FluctuationGeometry.activity_pairSum_eq_of_interior.{0, 0, 0, 0}
  have _ := @TermConstituent.termFactor_congr.{0}
  have _ := @StepGroup.constituents_toFlat.{0}
  have _ := @StepGroup.toInsertionGroup_toFlat.{0}
  have _ := @StepGroup.isAtCollar_of_sub_ne_zero.{0}
  have _ := @StepGroup.isInterior_univ.{0}
  have _ := @StepGroup.IsInterior.siteNbhd_domain_subset.{0}
  have _ := @StepGroup.IsInterior.numericalFactor_smul_eq.{0, 0, 0}
  have _ := @StepGroup.tsum_interior_le.{0}
  have _ := @StepGroup.tsum_production_interior_le.{0, 0, 0}
  -- [WL] `prop:region-attached`. Before the operation take Z = Ω_{n+1}ᶜ and spend a quarter
  -- of the extent in the old supremum sum and the interior production sum of clause (ii).
  have _ := @DressedLoopForm.IsDressed.tsum_attached_carried_le.{0}
  have _ := @StepGroup.tsum_attached_made_le.{0, 0, 0}
  -- Clause (ii), first term: `eq:per-insertion` and `eq:tail-clause` at the step `n + 1` give the
  -- weighted sum of the deviation species (`lem:tail-to-sum`).
  have _ := @DressedLoopForm.IsDressed.tsum_deviationGroups_le.{0}
  -- `prop:carried-real`(ii): a carried group at a traversal `𝔫'` of the step `n + 1` has a
  -- traversal `𝔫 ⊂ 𝔫'` of the step `n` with `t^{(n)}_𝔫(W) ≥ t^{(n+1)}_{𝔫'}(W)`, which carries the
  -- tail clause from a step to the next.
  have _ := @TermGroup.exists_stepReachIndex_le.{0}
  -- Clause (ii): a regular group with one interval is of the deviation or of the wrapping species,
  -- whose weighted sums give the first and the last term of `eq:insertion-bound`.
  have _ := @DressedLoopForm.isDeviationSpecies_or_isWrappingSpecies.{0}
  -- Clause (vii): `eq:sup-clause` bounds the insertions at the backgrounds of the term.
  have _ := @DressedLoopForm.IsDressed.enorm_insertionAt_le_stepNorm.{0}
  -- Clause (vii). The strong class records `eq:production-clause` and `eq:species-production`
  -- at every step `j ≤ n`, with the same `θ(W)` fixed at production as in `prop:carried-sup`.
  -- At step `n` the class of [WL] also bounds the sums with the size read at that step.
  have _ := @DressedLoopForm.IsDressed.tsum_stepNorm_made_le.{0}
  have _ := @DressedLoopForm.IsDressed.tsum_stepNorm_cross_made_le.{0}
  have _ := @DressedLoopForm.IsDressed.tsum_stepNorm_wrapping_made_le.{0}
  -- `lem:space-inclusion`: the supremum over a larger set of pairs bounds `‖Y_W‖_{(k)}`, which
  -- compares `‖Y_W‖_{(n+1)}` with `‖Y_W‖_{(j)}` (`lem:cross-wrapping`(ii)).
  have _ := @DressedLoopForm.stepNorm_mono.{0}
  -- `lem:cross-wrapping`(ii): `x ≥ 2` through `d_k ≥ a_k ≥ 1` in the units of the scale `k`.
  have _ := @Ensemble.one_le_loopDist
  -- `lem:cross-wrapping`(i)–(iii). Spend the reserve of `cor:production-bound` at production.
  -- Space inclusion transfers both species bounds with `e^{θ(W)}` intact to `eq:species-sums`
  -- and to the sum over the cross groups of each generation.
  have _ := @mul_loopDist_le_dinf_loopPath
  have _ := @DressedLoopForm.crossProduction_le.{0}
  have _ := @DressedLoopForm.wrapProduction_le.{0}
  have _ := @FullDressedLoopForm.IsFullyDressed.productionSize_le_madeSize.{0}
  have _ := @FullDressedLoopForm.IsFullyDressed.tsum_madeWeight_le.{0}
  have _ := @FullDressedLoopForm.IsFullyDressed.hasWeightedSpeciesProduction.{0}
  have _ := @tsum_species_runBounds_le
  have _ := @tsum_crossGroups_runBounds_le
  -- The old sum and the cross term at reduced size rates also admit the θ-free inputs.
  have _ := @FullDressedLoopForm.IsFullyDressed.hasSpeciesProduction.{0}
  have _ := @oldSum_runBounds_le
  have _ := @tsum_crossWeight_runBounds_le
  -- Clause (vii): the space of the step contains the sets `𝒮_{n+1}(U)` of `eq:space-of-step`
  -- about the real configurations of the step, on which the estimates of Schwarz of
  -- `prop:new-deviation` and `prop:one-carried` are made; `lem:space-inclusion`(i) puts
  -- `𝒮_{n+1}(U)` in `𝒮_j(U)` (`sec:carried-complex`), with the radii compared through
  -- `eq:tube-two-eight`, for the exponent `q₀ > 0` of stage 0 of `app:constants`.
  have _ := @DressedLoopForm.IsDressed.enorm_insertion_le_stepNorm_of_mem_stepNbhd.{0}
  have _ := @stepNbhd_runBounds_subset
  have _ := hC.q₀_pos
  -- For Schwarz in `prop:one-carried`, `lem:space-inclusion`(iii) gives the linear and
  -- quadratic factors at j. Use degree three for the real current with K = ψ = 0.
  have _ := @mem_stepNbhd_runBounds_mul
  have _ := @mem_stepNbhd_runBounds_mul_carriedRadiusConstant
  have _ := @runBounds_stepRadius_mul_inv_pow_le
  have _ := @carriedKappa_mul_inv_pow_le
  -- `sec:carried-complex`: the sets `𝒮_n(U)` are gauge covariant, so are the pairs of the space
  -- of the step about the real configurations (`lem:complexified-covariance` starts from it), and
  -- `(b)`: the background with its current is a point of `𝒮_{n+1}(U_{n+1})` for `γ` small, on the
  -- terms without large-field regions.  On the terms with large-field regions the background pair
  -- lies in the space of the step by its definition (Core `prop:chain-membership`(i), [WL]
  -- `sec:old-regions`), not in `𝒮_{n+1}(U_{n+1})`.
  have _ := @smul_stepNbhd
  have _ := @CoreTerm.smul_mem_stepNbhdPoints
  have _ := fun cf cF : ℝ ↦
    ChainRunSetting.exists_ofCurrent_mem_stepNbhd C hC P eMc O Hc (cf := cf) (cF := cF)
  have _ := @CoreTerm.ofCurrent_mem_stepNbhdPoints
  -- The bounds of the dressed loops of `F_{n+1} T ϱ^h_n`, before the operation of the step `n + 1`
  -- (`eq:cross-bound`, `prop:r-flat-part`).
  have _ := @runBoundsBeforeOperation
  -- Clause (vii), `eq:production-clause` for the groups made at the step (`cor:production-bound`):
  -- the count of `sec:count` sums over the groups as connected sets of vertices by the tree bound
  -- (`lem:tree-bound`).
  have _ := @SimpleGraph.tsum_prod_erase_le_exp_of_tree_condition.{0}
  have _ := @SimpleGraph.tsum_marked_le_mul_exp_of_tree_condition.{0}
  -- The rooted sums bound connected vertex sets at a cube, supplying `tsum_production_le`
  -- ([WL] `thm:size-bound`). Adding E'α gives the bracket of `eq:collar-count` for
  -- `StepGroup` only. Collar occurrences, exterior tensors and suprema over outer fields
  -- and the collar space remain open.
  have _ := @StepGroup.exists_sizeBound_of_rootedSumLE.{0, 0}
  -- `eq:rooted-totals`: the dependent total `E_o` on the flat step, from the old sum and
  -- `prop:rooted-sums`(ii)–(iii); the polymer weights and their total `E_f` are inputs ((iv), (v)).
  have _ := @DressedLoopForm.IsDressed.exists_rootedTotals.{0}
  -- Clauses (iii) and (vii) on the small-field term. Contract the factors on the
  -- restricted pair space (`lem:new-insertions`), subtract the flat transport and use
  -- the cube estimate of `thm:size-bound` at each root (`cor:production-bound`).
  have _ := @PairOn.HolomorphicOn.continuousMultilinearMap_comp.{0, 0, 0}
  have _ := @IsCovariantInsertion.continuousMultilinearMap_comp.{0, 0, 0}
  have _ := @InsertionGroup.prodSize_le.{0, 0, 0, 0, 0}
  have _ := @StepGroup.tsum_production_le.{0}
  have _ := @ClassParameterConstants.eventually_productionBound_le
  -- `def:groups-of-step`, `prop:regrouping`: the groups of the step `n + 1` on a term of
  -- `eq:pre-grouping` are the merge classes of its constituents (ties, arc sets which share a
  -- bond, absorption of a member), and a sum over the pairwise admissible sets of constituents is
  -- a sum over the families of compatible groups (`R` the admissibility of two constituents in
  -- one term, not the compatibility of their domains).  The conditions of validity which are not
  -- pairwise (`T ⊆ 𝔐`, `s(𝒞)`) are local to the groups (`TermConstituent.IsValidTerm`, below);
  -- `thm:size-bound` gives the convergence.
  have _ := @Finset.tsum_pairwise_eq_tsum_isCompatibleMergeFamily.{0, 0}
  have _ := @Finset.summable_pairwise_iff_isCompatibleMergeFamily.{0, 0}
  -- With the factor of a term multiplicative over its groups and its validity local to them, the
  -- sum over the valid pairwise admissible sets is the sum over the families of compatible groups
  -- of the products of the factors of the valid groups (the form of `eq:regrouped`).
  have _ := @Finset.tsum_pairwise_mul_eq_tsum_isCompatibleMergeFamily.{0, 0}
  have _ := @Finset.tsum_pairwise_ite_mul_eq_tsum_isCompatibleMergeFamily.{0, 0}
  -- `lem:coarse-cubes`: the domain of a group made at a step `j ≤ n`, a touch-connected union of
  -- `N` cubes of `π_j`, has a diameter of at most `N M / L` and meets at most `625 (1 + N / L)`
  -- cubes of `π_{n+1}`; this bounds the cube sets of the constituents (`lem:cube-set-sizes`(i)).
  have _ := @CubeSystem.mul_dinf_le_of_isTouchConn
  have _ := @CubeSystem.mul_card_meet_le_of_isTouchConn
  -- `lem:cube-set-sizes`(i): a group `W` of the step `n` has `d(W) ≤ (σ(W) + 1) M / L` and
  -- `s(W) = |K(W)| + n(W)/M ≤ 3000 Λ̄ + 3 · 10⁴ Λ̄ σ(W) / L` (the loops read at the step `n + 1`,
  -- `IsStepLoops`), and its cube set lies near its traversals of the step `n`.
  have _ := @TermGroup.reach_le_size.{0}
  have _ := @TermGroup.cubeSize_le.{0}
  have _ := @TermGroup.exists_traversal_near_of_mem_cubeSet.{0}
  -- `lem:stopping-index`, `eq:lengths-at-step`: the loops of the ensemble, read at the step
  -- `n + 1`, are loops at a step (`IsStepLoops`), which the counts of `sec:count` use; refined,
  -- they are the loops read at the step `n`.
  have _ := @ChainRunSetting.IsInductiveStepSetting.isStepLoops
  have _ := @IsStepLoops.refine.{0}
  -- `prop:rooted-sums`(i)–(ii): the member vertices at a cube of `π_{n+1}`, from the old sum
  -- `𝖤_n` (`eq:old-sum`) and the production clause.
  have _ := @DressedLoopForm.IsDressed.tsum_stepNorm_cubeSet_le.{0}
  have _ := @DressedLoopForm.IsDressed.tsum_productionSize_cubeSet_le.{0}
  have _ := @DressedLoopForm.IsDressed.tsum_memberWeight_cubeSet_le.{0}
  -- `prop:rooted-sums`(iii): the occurrence vertices at a cube of `π_{n+1}`, the clusters of the
  -- reference gas of the step `n` with their multiplicities, by the rooted bound of Kotecký and
  -- Preiss and the production clause.  The numbers `φ_n(Γ)` are those of the interactions of the
  -- form (`DressedLoopForm.clusterNumber`), so that (iii) bounds the old occurrences of
  -- `eq:old-occurrences`; it is the bound of the dependent vertices of the tree bound
  -- (`SimpleGraph.tsum_prod_le_of_rootedSumLE`).
  have _ := @DressedLoopForm.IsDressed.rootedSumLE_occurrenceWeight.{0}
  -- [WL] `eq:root-reduction` in `prop:rooted-sums`(iv),(v). For both rooted totals,
  -- move the root from the window to the polymer before summing its clusters,
  -- components and touched members.
  have _ := @Real.summable_pow_mul_exp_neg_mul_max_sub
  have _ := @SimpleGraph.RootedSumLE.of_summable_tsum_le.{0, 0}
  have _ := @polymerRootWeight_apply.{0}
  have _ := @DressedLoopForm.IsDressed.rootedSumLE_polymerWeight.{0}
  -- The display after `eq:root-reduction`: the exponent of the weight at a polymer cube is
  -- distributed over the polymer, its clusters and its members, giving `Cubes.polymerMajorant`.
  have _ := @DressedLoopForm.IsDressed.polymerWeight_mul_exp_le.{0}
  have _ := @DressedLoopForm.IsDressed.summable_and_tsum_polymerWeight_le.{0}
  -- [WL] `prop:rooted-sums`(iv),(v) after `eq:root-reduction`: at a fixed polymer whose fine
  -- cubes meet every connected component, one factor `L⁴ e^{-κ'} e^{-(r - 3) #P}` for each
  -- component `P`, the input of the sum over coarse components in (v).
  have _ := @Cubes.sum_polymerMajorant_le_of_sum_exp_le.{0, 0}
  have _ := @Cubes.sum_polymerMajorant_le_prod_components.{0}
  -- `eq:old-occurrences`: on every term of the class, `Q_n(𝔅)` is the absolutely
  -- convergent sum over the multiplicities `μ` of the old clusters (the clusters of the reference
  -- gas incompatible with a member of `𝔅`) of `Π_Γ (-φ_n(Γ))^{μ(Γ)} / μ(Γ)!`, and the norm of a
  -- term is the product of the activities of its occurrence vertices `(Γ, μ(Γ))`, the graph of
  -- `μ`.  Over the graphs, a term is a finite set of occurrence vertices `(Γ, n)` of pairwise
  -- distinct old clusters (`hasSum_interaction_occurrenceVertices`), a pairwise condition, the
  -- input form of `Finset.tsum_pairwise_eq_tsum_isCompatibleMergeFamily`: each old cluster carries
  -- one vertex, which goes whole to one group of the step, in place of the factor `m! / ∏ m_𝒢!`
  -- of the sequences.
  have _ := @DressedLoopForm.IsDressed.hasSum_interaction.{0}
  have _ := @DressedLoopForm.IsDressed.hasSum_interaction_occurrenceVertices.{0}
  have _ := @DressedLoopForm.summable_norm_occurrenceVertices.{0}
  have _ := @DressedLoopForm.summable_norm_oldOccurrence.{0}
  have _ := @DressedLoopForm.norm_oldOccurrence_eq_prod_graph.{0}
  -- The remark after `def:groups-of-step`: the groups of one old occurrence lie in one group of
  -- the step `n + 1` (the incompatibility graph of a cluster is connected and (v) ties its
  -- incompatible groups), and so do the copies of one cluster ((v) ties every copy to the member
  -- the cluster occurs in); this is why a cluster with its multiplicity, an occurrence vertex,
  -- goes whole to one group.
  have _ := @HardCoreGas.IsCluster.mergeSetoid.{0, 0}
  have _ := @HardCoreGas.IsCluster.mergeSetoid_of_copies.{0, 0, 0}
  -- `eq:old-occurrences` inserted into `eq:pre-grouping`: `Σ_𝔅 Q_n(𝔅) g(𝔅)`, `g(𝔅) = Σ_τ h(𝔅, τ)`,
  -- is the sum over the terms `(𝔅, V, τ)` when it converges absolutely (the hypothesis of
  -- `prop:regrouping`); the data `τ = (𝔜, 𝔐, 𝓛, 𝒪)` of the step `n + 1` are still free, as the
  -- link and vacuum expansions (`eq:link-expansion`, `eq:vacuum-occurrences`) and the marked
  -- polymers of a term are not yet formalised.  On the dressed loop itself, the expansion of its
  -- value.
  have _ := @DressedLoopForm.IsDressed.hasSum_sigma_occurrenceFactor_mul.{0, 0}
  have _ := @DressedLoopForm.value_eq_tsum_occurrenceFactor_mul.{0}
  -- `prop:regrouping` on the members and the occurrence vertices: for a merging condition which
  -- ties a vertex to the members with which its cluster is incompatible (`def:groups-of-step`(v)),
  -- the sum over the pairs `(𝔅, V)` is the sum over the families of compatible groups, each with
  -- the factor of its own vertices, valid for its own members.
  have _ := @DressedLoopForm.IsDressed.tsum_interaction_mul_eq_tsum_isCompatibleMergeFamily.{0}
  -- `def:groups-of-step`: the constituents of a term of the step `n + 1` (the members, the
  -- occurrence vertices, and the marked polymers with the links and vacuum occurrences which they
  -- carry), the ties (i)–(v), and the rule: ties, or meeting arc sets (filled within the
  -- traversals); [WL]'s absorption of a member is implied.  The rule ties the occurrence vertices
  -- to the members, so the regrouping above applies to it.  The pieces and the added arcs are
  -- [WL]'s, with the properties which `prop:regrouping` and `lem:group-covering` use: (a) the
  -- pieces of a marked polymer contain the places occupied by its groups, and its arc begins and
  -- ends at such places; (b) an added arc is the gap between arcs of the two constituents; (c) it
  -- is shorter than their distance along the loop.  Still to do: the factorisation of the word
  -- over the groups (`Finset.IsMergeFamily.disjoint_arcSet`), and `lem:group-covering`.
  have _ := @DressedLoopForm.tiesOccurrences_mergeComap_inl_merging.{0}
  have _ := @ArcMergeData.mergeSetoid_of_subset_arcSet.{0, 0}
  have _ := @ArcMergeData.mergeSetoid_of_reachableIn.{0, 0}
  have _ := @ArcMergeData.isMergeClosed_merging.{0, 0}
  have _ := @Finset.IsMergeFamily.disjoint_pieces_arcSet.{0, 0}
  have _ := @MarkedConstituent.occupied_subset_pieces.{0}
  have _ := @MarkedConstituent.start_mem_of_loopArc_eq_some.{0}
  have _ := @MarkedConstituent.pos_pred_len_mem_of_loopArc_eq_some.{0}
  have _ := @MarkedConstituent.len_le_of_loopArc_eq_some.{0}
  have _ := @TermConstituent.exists_mem_arcGap_of_mem_gap.{0}
  have _ := @CyclicArc.arcGap_eq_empty_or.{0}
  have _ := @CyclicArc.pos_len_gapAfter
  have _ := @CyclicArc.card_arcGap_lt.{0}
  -- The classes of `prop:regrouping` and their geometry for the count and the new form
  -- (`lem:group-covering`(iii)–(iv)).
  have _ := @StepGroup.ofFamily.{0}
  have _ := @StepGroup.maximal_interval.{0}
  have _ := @StepGroup.connected_pointGraph.{0}
  have _ := @StepGroup.isTouchConn_domain.{0}
  have _ := @StepGroup.card_domain_le.{0}
  have _ := @StepGroup.traversals_le.{0}
  have _ := @StepGroup.extent_le.{0}
  -- Polymer vertices for the rooted sums (`lem:cube-set-sizes`(ii)) and the reduction
  -- to connected sets with a product of vertex weights (`lem:group-weight`).
  have _ := @StepGroup.reach_le_reachHat.{0}
  have _ := @StepGroup.polymerCubeSize_le.{0}
  have _ := @StepGroup.exists_dinf_le_of_mem_vertexCubes.{0}
  have _ := @StepGroup.vertexSize_vertexOf_le.{0}
  have _ := @StepGroup.connected_vertexSet.{0}
  -- Still to supply `ClusterBounds` at `B = φ̄` from Core `lem:fluctuation-kp`(iv), the vacuum
  -- activity bound and `κ ≥ 2⁹ (2 + 16 log 2)`, and `hH` from [WL] `prop:marked-size` and
  -- Core `lem:fluctuation-kp`(ii) with `R` as in `eq:polymer-activity` without the clusters.
  have _ := @StepGroup.tsum_weight_vertexSet_le.{0, 0}
  -- `ClusterBounds` at the weights `B = |φ̄|` of one majorant of the vacuum activities at the
  -- reference point and on the evaluation set (`lem:group-weight`, Core `lem:fluctuation-kp`(iv)).
  have _ := @CubeGrid.exists_clusterWeight_majorant.{0}
  have _ := @StepGroup.clusterBounds_of_weightedClusterBound.{0}
  have _ := @StepGroup.exists_clusterBounds_clusterWeight.{0}
  -- `prop:regrouping`, the bijection `t ↦ 𝔉`: for groups whose links, vacuum occurrences and old
  -- occurrences are carried validly, [WL]'s compatibility of two groups is the condition between
  -- two members of a family of compatible merge classes (not merged, admissible across), so that
  -- the families of compatible merge classes of the constituents are [WL]'s sets of pairwise
  -- compatible groups.
  have _ := @TermConstituent.groupsCompatible_iff.{0}
  have _ := @TermConstituent.isCompatibleMergeFamily_iff_groupsCompatible.{0}
  -- `prop:regrouping`, the rearrangement: for a validity of the terms local to their groups
  -- (`IsLocalValidity`), `t ↦ 𝔉` is a bijection from the valid terms onto [WL]'s sets of
  -- pairwise compatible groups (`IsGroupFamily`), and a sum over the terms of a factor
  -- multiplicative over the groups times the word is the sum over these sets of the products of
  -- the factors of the groups times the word (`eq:regrouped`).  The validity of a term between
  -- its constituents (carriers, nonempty marked polymers, `T ⊆ 𝔐`, `s(𝒞) ≥ 2`) is local to its
  -- groups (`isLocalValidity_isValidTerm`).
  have _ := @TermConstituent.groupFamilyEquiv.{0}
  have _ := @TermConstituent.isLocalValidity_isValidTerm.{0}
  have _ := @TermConstituent.tsum_eq_tsum_isGroupFamily.{0, 0}
  have _ := @TermConstituent.summable_iff_isGroupFamily.{0, 0}
  have _ := @TermConstituent.tsum_mul_eq_tsum_isGroupFamily.{0, 0}
  -- `prop:regrouping` on the terms of `eq:pre-grouping`: the terms `(𝔅, 𝔜, 𝔐, 𝓛, 𝒪, (Γ_j))` with
  -- the expansions `eq:link-expansion`, `eq:vacuum-occurrences`, `eq:old-occurrences` inserted
  -- (`PreGroupingTerm`), valid in [WL]'s sense with the conditions of `prop:marked-polymers` and
  -- `lem:word-expansion` (`PreGroupingTerm.IsValid`; the clusters of the old occurrences, links
  -- and vacuum occurrences are clusters for the predicates `IsOld`, `IsVac`, to be instantiated
  -- with the clusters of the reference gas of the step `n` and of the vacuum polymers), are the
  -- valid sets of constituents (`constituentsEquiv`), whose validity is local to the groups
  -- through the tie (i) (`isLocalValidity_isTerm`); so `t ↦ 𝔉` is a bijection onto [WL]'s sets
  -- of pairwise compatible groups (`groupsEquiv`), and under the convergence of the sum over the
  -- terms the sum over these sets converges to it (`hasSum_regrouping_of_summable_norm`,
  -- `hasSum_regrouping_mul_of_summable_norm`).  Still to do: the word of a term as the word
  -- `w_{k+1}(𝔉)` of the insertions `Y_𝒢` of its groups (`eq:regrouped`), the word of
  -- `eq:pre-grouping` (below), and the convergence itself (`thm:size-bound`).
  have _ := @TermConstituent.isLocalValidity_isTerm.{0}
  have _ := @PreGroupingTerm.groupsEquiv.{0}
  -- The groups of a marked polymer of a valid term, computed within it, are [WL]'s groups
  -- `G ∈ 𝔊(M)` of `lem:word-expansion`: the classes of the linked graph of the expansion of the
  -- words (`ParamExp.factorGroups`) in the union of the components.
  have _ := @PreGroupingTerm.IsValid.mem_part_groups_marked_iff.{0}
  have _ := @MarkedConstituent.sup_eq_part_componentsIn.{0}
  have _ := @PreGroupingTerm.hasSum_regrouping_of_summable_norm.{0, 0}
  have _ := @PreGroupingTerm.hasSum_regrouping_mul_of_summable_norm.{0, 0}
  -- The numerical factors of a term (`u_λ / #T` of its links, `v_𝒞 / s(𝒞)` of its vacuum
  -- occurrences, `(-φ_n(Γ))ᵐ / m!` of its occurrence vertices; `eq:link-factor`,
  -- `eq:vacuum-occurrences`, `eq:old-occurrences`) are multiplicative over its groups, `s(𝒞)`
  -- being the same in the term as in the group of the carrier (tie (ii)); so the rearrangement
  -- distributes them over the groups, as the insertions `Y_𝒢` of `def:groups-of-step` do.  The
  -- tensors `e^{-Ψ_∘(M)} H̃(M)` and the insertions of the members are the word `h`.
  have _ := @linkFactor.{0, 0}
  have _ := @vacuumOccurrenceFactor.{0}
  have _ := @TermConstituent.termFactor_sup_of_isGroupFamily.{0, 0}
  have _ := @DressedLoopForm.termFactor_clusterNumber.{0}
  have _ := @PreGroupingTerm.IsValid.termFactor_toConstituents.{0, 0}
  have _ := @PreGroupingTerm.hasSum_regrouping_termFactor_mul_of_summable_norm.{0, 0}
  -- The expansions of the soft interaction of the marked polymers (`eq:link-expansion`,
  -- `eq:vacuum-occurrences`), for upstream's `Ψ`, `Q` of the vacuum polymers with
  -- vacuum-bounded activities: `Π_M e^{-Ψ(M)} Q(𝔐) = Π_M e^{-Ψ_∘(M)} Q_∘(𝔐) Σ_𝓛 Π_λ u_λ` and
  -- `Q_∘(𝔐) = Σ_𝒪 Π_𝒞 v_𝒞`, with the weights of the clusters as multisets of unions of cubes
  -- (`Cubes.clusterWeight`, `eq:vacuum-cluster-weight`); the clusters `Cubes.IsCluster P` are the
  -- predicate `IsVac`.
  have _ := @CubeGrid.IsVacuumBounded.hasSum_linkExpansion
  have _ := @CubeGrid.IsVacuumBounded.hasSum_vacuumOccurrences
  have _ := @Cubes.isCluster_map_val_iff
  have _ := @Cubes.clusterWeight_eq_zero_of_not_isCluster
  -- The choices of the carriers of the links and the vacuum occurrences (weights `1 / #T`,
  -- `1 / s(𝒞)` of sum one): the carriers of a valid term are a choice, every choice gives a valid
  -- term, and summing the factors of the terms over the choices gives `Π_λ u_λ Π_𝒞 v_𝒞`.
  have _ := @PreGroupingTerm.IsValid.links_mem_choiceGraphs.{0}
  have _ := @PreGroupingTerm.IsValid.vacuum_mem_choiceGraphs.{0}
  have _ := @PreGroupingTerm.IsValid.withCarriers.{0}
  have _ := @PreGroupingTerm.IsValid.sum_termFactor_withCarriers.{0, 0}
  -- `eq:pre-grouping` with the expansions inserted: a valid term is a valid base `(𝔅, 𝔜, 𝔐)`,
  -- data valid for it (occurrence vertices, links, vacuum occurrences) and a choice of the
  -- carriers (`isValid_iff`, `dataEquiv`); so, if the sum over the terms of the factors times a
  -- contribution `h` of the base converges absolutely, the sum over the bases of `h` times the sums
  -- of the three expansions converges to it (`hasSum_base_of_summable_norm`).  For the reference
  -- gas these sums are `Q_n(𝔅)` (`eq:old-occurrences`, `hasSum_oldData`), and for the vacuum gas
  -- `Π_M e^{-Ψ(M)} Q(𝔐) / (Π_M e^{-Ψ_∘(M)} Q_∘(𝔐))` and `Q_∘(𝔐)` (`hasSum_linkData`,
  -- `hasSum_vacuumData`); with `h = Π_M e^{-Ψ_∘(M)} w`, the sum over the bases is
  -- `Σ Q_n(𝔅) Π_M e^{-Ψ(M)} Q_{n+1}(𝔐) w(𝔅, 𝔜, 𝔐)` (`hasSum_preGrouping_of_summable_norm`, for
  -- any word `w` of the bases).  Still to do: the word `w(𝔅, 𝔜, 𝔐)` of `lem:word-expansion` and
  -- `prop:marked-polymers`, so that this sum is `⟨F⟩`.
  have _ := @PreGroupingTerm.isValid_iff.{0}
  have _ := @PreGroupingTerm.dataEquiv.{0}
  have _ := @PreGroupingTerm.hasSum_base_of_summable_norm.{0, 0}
  have _ := @CubeGrid.IsVacuumBounded.hasSum_linkData
  have _ := @CubeGrid.IsVacuumBounded.hasSum_vacuumData
  have _ := @DressedLoopForm.IsDressed.hasSum_oldData.{0}
  have _ := @DressedLoopForm.IsDressed.hasSum_preGrouping_of_summable_norm.{0}
  -- The clause `summable_clusterNumber` at the step `n + 1`: the condition of Kotecký and Preiss
  -- for the reference gas of the step `n + 1` (as `IsDressed.kp_referenceGas` gives it at the step
  -- `n` on the terms without large-field regions) makes `Σ_Γ |φ_{n+1}(Γ)|` finite, the weighted
  -- subtracted numbers being summable by the production clause.
  have _ := @DressedLoopForm.summable_norm_clusterNumber_of_kp.{0}
  have _ := @DressedLoopForm.IsDressed.summable_norm_clusterNumber_of_noLargeFields.{0}
  -- The strong class of the old forms (`D.isEnsembleFullyDressedAt_oldForm`): on the term without
  -- large-field regions the real configurations of the steps `j ≤ n` contain the reference data
  -- and the backgrounds of the support, about which the Schwarz estimates of `prop:new-deviation`
  -- and `prop:one-carried` are made; the insertions and the subtracted numbers of the groups are
  -- bounded by their sizes at the production on the domains `𝒟_W` (`prop:carried-sup`).
  have _ := @FullDressedLoopForm.IsFullyDressed.one_mem_realConf.{0}
  have _ := @FullDressedLoopForm.IsFullyDressed.mem_realConf_of_integrand_ne_zero.{0}
  have _ := @FullDressedLoopForm.IsFullyDressed.enorm_insertion_le_madeSize.{0}
  have _ := @FullDressedLoopForm.IsFullyDressed.enorm_subtracted_le_madeSize.{0}
  -- For the Schwarz estimate of `prop:new-deviation`, put the background on the cube of
  -- the new group in a gauge bounded by its local curvature (`lem:background-gauge`).
  have _ := @exists_gauge_background_norm_le
  -- [WL] `lem:background-averages`, first half: the background of the term without large-field
  -- regions is the background of every earlier order for its averages, which satisfy the
  -- hypotheses of Core `lem:old-tests` there for small `γ`.  With the descent of the tests it
  -- places the averages among the fields at which the clauses of the old forms are read
  -- (`prop:new-deviation`, `prop:carried-real`(i), `prop:one-carried`).
  have _ := @ChainRunSetting.TermField.plaqDev_backgroundField_le
  have _ := @ChainRunSetting.TermField.plaqDev_averages_le_flatAverageConst
  have _ := @ChainRunSetting.TermField.isRegularData_averages
  have _ := @ChainRunSetting.TermField.isMinimal_restrict_backgroundField
  have _ := @ChainRunSetting.TermField.backgroundField_averages_eq
  have _ := @PreCouplingConstants.eventually_flatData_le
  -- The groups made at the step `n + 1` are at the places of that step (`IsMadeAtStep` at the new
  -- order is `IsMadeAt`); a group of an ordinary step has its geometric size (`u_⋆ = 1`).
  have _ := @TermGroup.isMadeAtStep_iff_isMadeAt.{0}
  have _ := @InsertionGroup.toTaggedGroup.{0, 0}
  have _ := @InsertionGroup.geomSize_toTaggedGroup.{0, 0}
  -- Step 9, before collecting the groups (Supplement `def:letters`, `lem:letter-pieces`(i),
  -- `eq:operation-expansion`). Apply chain reality and covariance to the readings of the
  -- input letters, including the plain chain at the empty triple.
  have _ := @mem_traversalBonds.{0}
  have _ := @DressedLoopForm.Letter.eval_traversal_eq_prod
  have _ := @DressedLoopForm.Letter.eval_insertion
  have _ := @DressedLoopForm.Letter.atBackground_traversal
  have _ := @DressedLoopForm.Letter.atBackground_insertion
  have _ := @DressedLoopForm.Letter.norm_eval_traversal_le
  have _ := @DressedLoopForm.Letter.ends_subset_cubes_traversal
  have _ := @DressedLoopForm.Letter.ends_subset_cubes_insertion
  have _ := @DressedLoopForm.Letter.CoversOuter.subset_readingSet
  have _ := @DressedLoopForm.Letter.pieceRegions_pair
  have _ := @DressedLoopForm.Letter.domain_subset_enlargeIter_indexDomain
  have _ := @DressedLoopForm.Letter.piece_empty_of_meets
  have _ := @DressedLoopForm.Letter.sum_piece_eq_atBackground
  have _ := @DressedLoopForm.Letter.norm_piece_le
  have _ := @DressedLoopForm.Letter.norm_piece_empty_le_of_away
  -- Remove distant seeds before comparing the chains (Supplement `lem:piece-locality`).
  -- The inner cubes agree on the common domain, and the exceptional piece reads the argument.
  have _ {A : Type} := @DressedLoopForm.Letter.domains_eq_of_not_notSim (A := A)
  have _ := @DressedLoopForm.Letter.mem_innerCubes_iff_of_bodyDistance
  have _ := @DressedLoopForm.Letter.away_iff_of_bodyDistance
  have _ := @DressedLoopForm.Letter.piece_empty_eq_of_bodyDistance
  -- Expand the links and the quotient for each local factor (Supplement `def:letter-parts`(iii),
  -- `lem:marked-seeds`, `eq:operation-expansion`), then sum the weights of the domains in H
  -- at a cube (`eq:seed-variation`).
  have _ := @exp_sum_eq_mul_sum_powerset_link.{0, 0}
  have _ := @CubeGrid.inv_partitionFunction_smul_sum_eq_sum_powerset_markedIntegral.{0, 0, 0}
  have _ := @CubeGrid.sum_exp_card_mul_norm_exp_neg_polymerLog_sub_one_le_of_rate.{0, 0}
  -- The terms of the run have no outer variables (debt #920), so that the real points of a term
  -- are its backgrounds with the outer variables `0`.
  have _ := @RunData.outerVariables_run_eq_zero
  -- For the coupling of the underlying density step, identify the first family's real
  -- moment in the chart of the frame ([WL] `lem:infinite-volume`(iii)).
  have _ := @DensityConstants.im_familyCoeff_realPart
  have _ := @TorusStep.im_familyCoeff_E
  have _ := @StepFrame.HasStepWith.exists_isCoefficient_first
  have _ := @StepFrame.IsCoefficient.exists_isPolarisationCoeff
  have _ := @StepWorld.familyCoeff_eq_ofReal_natCast_mul_re_polBeta
  -- The limit on covers supplies the history coefficient of this density step
  -- on the original torus as well ([WL] `lem:infinite-volume`(i)).
  have _ := @ParameterConstants.TubeSetting.matchesStepMoment_ofFrame
  have _ := @ZeroCouplingSetting.exists_isCoefficient_historyStepBeta
  -- The new loop is the factor which the step and the operation carry from the old loop
  -- (`eq:carried-step`, `carriedLoop_succ`); for the ensemble at the step `n + 1` this is
  -- `isEnsembleDressedAt_succ_iff` (`IsEnsembleDressedNext`).
  have _ := @isEnsembleDressedAt_succ_iff
  -- Clause (vi) of `def:dressed-loop` at the step `n + 1` (`prop:torus-consistency`(iii)).
  -- Periodic pullback gives valid cutoffs and pulls back the coupling. It remains to show
  -- that the density's term ℓ♯ uses these cutoffs and to identify the families made by the run.
  -- Compare the regular and 𝐑-terms through any common shift (`lem:action-two-tori`).
  have _ := @RetainedVariational.injOn_criticalRegularPeriodReduction
  have _ := @Label.lift_top
  have _ := @Label.mem_lift_relic_iff
  have _ := @Label.AreCutoffs.lift
  have _ := @invCouplingSq_comp
  -- Install the cutoffs while keeping the other data of the action on the cover.
  have _ := @TermAction.liftCutoffs.{0, 0}
  have _ := @TermAction.liftCutoffs_cutoff_apply.{0, 0}
  have _ := @TermAction.liftCutoffs_R.{0, 0}
  have _ := @TermAction.liftCutoffs_collected.{0, 0}
  have _ := @TermAction.liftCutoffs_B.{0, 0}
  have _ := @TermAction.liftCutoffs_const.{0, 0}
  have _ := @TermAction.liftCutoffs_relic.{0, 0}
  have _ := @TermAction.areCutoffs_lift.{0, 0}
  have _ := @TermAction.invCouplingSq_lift.{0, 0}
  have _ := @CubeSystem.Embeds.exists_localShift_onTorus
  have _ := @StepFrame.FamiliesAgree.exists_termsAgreeOn
  -- For the comparison of ℓ₀ on both tori, follow its trivial marks through the step
  -- and the operation (Core `lem:numbers-form`).
  have _ := @historyMarks_succ
  have _ := @RunData.hasTrivialTopTerm_run
  -- Clusters of `Ψ⁰_∘(M)` that fail to embed have diameter at least `ι_{T,k}/8`.
  have _ := @TubeSetting.torusMargin_mul_pow_le_eight_mul_dinfDiam_of_not_embeds
  have _ := @TubeSetting.embeds_singleton
  -- Step 1: the conditions of the step (`eq:expansion-condition`, `eq:count-conditions`), for
  -- large `κ₁` and then small `γ`; their first two count conditions are the hypotheses of
  -- `prop:rooted-sums`(ii) (`IsDressed.tsum_memberWeight_cubeSet_le`).
  have _ := @eventually_stepConditions
  have _ := @CountConditions.ν_le
  have _ := @CountConditions.le_L
  -- The flat term ℓ₀ of [WL] `sec:reference-gas` at the successor order.
  have _ := @ChainRunSetting.exists_noLargeFields_density_succ
  -- Step 8: the step has a new term without large-field regions, and on it a new form is its
  -- own flat witness.
  have _ := @ChainRunSetting.InductiveStepData.exists_noLargeFields
  have _ := @ChainRunSetting.InductiveStepData.HasNewFlatRegularPart.of_noLargeFields
  -- Supplement `lem:two-run-calculus`(i) for `prop:two-run-families`: telescope the
  -- restricted products and average the mixed bounds without increasing (W3).
  -- Planned for leaf 14 (`exists_eventually_hasPairEstimates_of_hasDensities`),
  -- parked here until U20-1 fixes the interface.
  have _ := @chainComp_sub_eq_sum
  have _ := @chainComp_sub_le.{0}
  have _ := @HasFibreMajorant.mixedProduct.{0, 0, 0}
  -- Supplement `lem:curvature-term` for the action part of `prop:form-defect`.
  -- Split off the commutators and use the real plaquette sources on the enlarged cube.
  have _ := @hessBil_eq_realPart_add
  have _ := @MultiscaleAverages.hessBil_realPart_defect_on_eq
  have _ := @MultiscaleAverages.exists_realSourceOn_shell_bound
  -- Supplement `lem:curvature-term`, the gradient and value tests for the commutator sources.
  have _ := @MultiscaleAverages.norm_valKernel_single_le
  have _ := @MultiscaleAverages.valDiff_eq_valKernel_add_valRem
  have _ := @MultiscaleAverages.exists_norm_valRem_le
  -- Supplement `lem:moved-average` for `lem:two-run-linearising` and `prop:two-run-gradients`.
  have _ := @MultiscaleAverages.exists_movedAverageAt
  have _ := @MultiscaleAverages.MovedAverageAt.norm_le_sq
  have _ := @MultiscaleAverages.norm_fderiv_firstRemainder
  have _ := @PairConcrete.Bseq_succ_firstAverage
  have _ := @PairConcrete.levelRelativeAverage_succ_firstAverage
  have _ := @PairConcrete.levelRemainder_succ_firstAverage
  have _ := @PairConcrete.C2_eq_levelC2
  have _ := @PairConcrete.levelC2_succ_firstAverage
  -- S-lem:tensor-divergence for S-prop:two-run-gradients
  have _ := @exists_divergenceForms_of_bounded.{0}
  have _ := @TensorDivergence.exists_covariantForms_of_tensor
  have _ := @TensorDivergence.norm_pairing_le
  have _ := @exists_forms_of_tensorDivergence
  have _ := @SecondEntryForms.IsFormFrom.isFormOf
  -- P-lem:shell-reduction for S-prop:data-operators(i), S-prop:form-galerkin
  have _ := @IsShellDist.sum_mul_defect_le.{0}
  -- Compose the lifted propagator with each source operator in the block estimate.
  have _ := @HasBlockKernelBound.comp.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @HasBlockKernelBound.of_row_sum.{0, 0, 0, 0, 0, 0, 0}
  have _ := @HasBlockKernelBound.of_lift_neighbors.{0, 0, 0, 0, 0}
  have _ := @HasBlockKernelBound.of_lift_tails.{0, 0, 0, 0, 0}
  have _ := @HasBlockKernelBound.of_value_bound.{0, 0, 0, 0, 0}
  have _ := @le_weightedShellNorm.{0}
  have _ := @weightedShellNorm_le.{0}
  have _ := @shell_reduction.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  -- Core `eq:countable` supplies the boundary estimate on the whole stopping label
  -- for [WL] `eq:term-majorant`.
  have _ := @StepFrame.Run.hasPointwiseMajorant_of_regular_action
  -- Supplement `lem:moved-average`(iii), the differences, for `lem:two-run-linearising`
  -- and `lem:artefact-increment`.
  have _ := @MultiscaleAverages.exists_norm_grad_firstRemainder_le
  have _ := @MultiscaleAverages.exists_holder1_firstRemainder_le
  -- Compare estimates at a common exponential decay rate.
  have _ := @Real.exp_neg_mul_le_exp_neg_mul
  -- Integrate the component bounds for the large-field terms of the run (`eq:term-majorant`).
  have _ := @StepFrame.Run.hasPointwiseMajorant_of_estimates
  have _ := @StepFrame.Run.hasTermMajorants_of_hasPointwiseMajorant
  -- Supplement `lem:difference-near-function` (ii) uses (i) for jet cancellation.
  have _ := @RetainedNear.exists_cellJetCancellationBound.{0, 0}
  -- [WL] `eq:history-payment` for the continued histories of the post-operation terms.
  have _ := @StepFrame.Run.tsum_prod_weightedFactor_le_one
  -- [WL] `prop:large-field-weight` on the selected run, retaining the volume of
  -- second-class components in the sum over indices.
  have _ := @HistoryRun.IsWL.hasHistoryMajorants_of_isSummedSystem
  -- Supplement `prop:two-run-fluctuation-integrals` uses the activities of run B
  -- at the scaled endpoint of `def:interpolated-data`, also with a mean.
  have _ := @FluctuationData.activity_scaled_eq.{0, 0, 0, 0, 0, 0, 0, 0}
  -- S-prop:data-operators(ii), (iii)
  have _ := @LinearMap.comp_sq_sub_eq_defect.{0, 0, 0, 0}
  have _ := @LinearMap.fst_comp_inl_sub_eq.{0, 0, 0}
  have _ := @DataShell.data_defect_le.{0}
  -- Supplement `prop:data-operators`(i), (iii) on the two local sequences.
  have _ := @HasBlockKernelBound.delta.{0}
  have _ := @WalkLocal.LocalSpec.data_separation
  have _ := @Lattices.SeqDom.data_defect_sum_le
  have _ := @exists_two_run_data_bounds
  -- Supplement `lem:form-lift` for `prop:form-galerkin` and `def:two-run-families`:
  -- correct the straight transpose on crossings at the extra step.
  have _ := @MultiscaleAverages.four_mul_add_four_le_nn_of_two_le
  have _ := @MultiscaleAverages.faceN_one
  have _ := @MultiscaleAverages.exists_faceN_mem_lieC
  have _ := @MultiscaleAverages.exists_norm_faceN_sub_le
  have _ := @MultiscaleAverages.norm_faceInv_le
  have _ := @MultiscaleAverages.faceInv_mem_lieC
  have _ := @MultiscaleAverages.straightLift_mem_lieC
  have _ := @MultiscaleAverages.Qstep_crossMask_restrictOn
  have _ := @MultiscaleAverages.Qstep_straightLift_eq
  have _ := @MultiscaleAverages.Qstep_straightLift_top
  have _ := @MultiscaleAverages.straightLift_eq_top
  -- S-prop:scalar-defect, the differences
  have _ := @SequenceOperators.firstQ_D0L_on_bondsIn
  have _ := @SequenceOperators.pairForm1_D0_indicator_firstQp_sub
  have _ := @SequenceOperators.norm_scalarBoundarySource_le
  have _ := @MultiscaleAverages.scalarDefect1_gauge
  have _ := @MultiscaleAverages.scalarDefect1_apply_of_no_interior
  have _ := @MultiscaleAverages.exists_norm_scalarDefect1_le_of_interior
  have _ := @MultiscaleAverages.exists_norm_scalarDefect1_le
  have _ := @MultiscaleAverages.exists_norm_scalarDefect1_le_of_holder
  -- S-lem:chart-source for S-prop:core-minimisers
  have _ := @RetainedVariational.chart_source
  -- The groups at the collar of a new region ([WL] `prop:collar-size`): the marked activity with
  -- the mean of the inner integral, for `prop:collar-count` and the expansion at an old region.
  -- Still to do: the data and the mean at the pairs of the collar space.
  have _ := @MarkedWord.norm_markedActivityWithMean_le.{0, 0, 0}
  have _ := @MarkedWord.TensorEstimates.groupEstimates.{0, 0}
  have _ := @FluctuationData.markedActivityWithMean_eq_shift.{0, 0}
  -- Expand the change of vacuum gas by [WL] `eq:collar-occurrences`. For polymers without
  -- members use `eq:root-reduction` and add the totals of `prop:rooted-sums`(iv) and
  -- `eq:collar-total` in `prop:collar-count`.
  have _ := @CubeGrid.IsVacuumBounded.hasSum_collarOccurrences
  have _ := @norm_collarFactor_le
  have _ := @Cubes.collar_cost_le_one
  have _ := @Cubes.PolymerKPInput.of_forall
  -- The uniform KP bounds of `PolymerKPInput.of_forall` at the vacuum clusters of the step: Core
  -- `lem:fluctuation-kp`(iv) on the finite families of clusters incompatible with each union.
  have _ := @CubeGrid.IsVacuumBounded.weightedClusterBound
  have _ := @DressedLoopForm.IsDressed.rootedSumLE_polymerWeight_on.{0}
  have _ := @Cubes.rootedSumLE_collar.{0, 0}
  -- `prop:rooted-sums`(iv): the occurring vertices without touched members have a connected
  -- polymer and are encoded by it, the union of their components and their retained clusters.
  have _ := @StepGroup.exists_memberlessVertexData.{0}
  -- `prop:rooted-sums`(v): the connected components of the polymer of a vertex and its touched
  -- members form a connected graph, the vertex sets of the tree bound (`lem:tree-bound`(ii)).
  have _ := @MarkedConstituent.IsMarked.connected_induce_components_touched.{0}
  -- `prop:rooted-sums`(v): each connected component of the polymer contains a cube of the union
  -- of the components (the hit condition), and meets the dependence set of each member touched by
  -- a component with a cube in it, which gives the edges of the incidence graph of the tree bound.
  have _ := @MarkedConstituent.IsMarked.component_contact.{0}
  have _ := @MarkedConstituent.IsMarked.connected_induce_components_meeting.{0}
  -- S-lem:localised-artefact for S-lem:two-run-remainder; S-prop:two-minima
  have _ := @exists_norm_localised_artefact_le
  have _ := @exists_norm_action_average_sub_le_of_isMinimal
  -- Supplement `prop:attached` (ii), (iv) for [WL] `prop:old-regions`. Use the coupling
  -- sums for the losses, then sum the fibres from `eq:composite-mass` at a fixed family
  -- and charge each new atom its inflation once in the ordinary iteration.
  have _ := @exists_cross_carry_rate_ge
  have _ := @exists_carry_prod_le
  have _ := @fixed_family_le.{0, 0, 0}
  have _ := @attached_slot_factor_le
  have _ := @cross_carry_le.{0}
  have _ := @carry_bound
  -- [WL] `prop:carried-sup`: use production with θ at the earlier steps, the real
  -- backgrounds at this step, then add the newly made groups for `eq:sup-clause`.
  have _ := @FullDressedLoopForm.tsum_excess_le.{0}
  have _ := @DressedLoopForm.tsum_supMultiplier_le_of_perInsertion.{0}
  have _ := @FullDressedLoopForm.tsum_carried_sup_le.{0}
  have _ := @FullDressedLoopForm.tsum_sup_clause_le.{0}
  -- S-prop:scalar-defect for P-prop:local-defect
  have _ := @Lattices.SeqDom.IsLocalShift.averagingDefect_eq
  have _ := @SequenceOperators.norm_averagingSource_le
  have _ := @exists_scalarDefect_sources
  -- The averages `V*_i = M^i(U_{n+1})` of the background of the flat term are fields of the flat
  -- terms of the orders `i ≤ n`, at which the clauses of the old forms are read
  -- (`lem:background-averages`, for small `γ`): the test functions are one there, `U_{n+1}` is the
  -- background of the averages, the fine plaquettes obey the sharp bound, and a flat term has a
  -- field over them, with a history along its formation, at which its integrand does not vanish.
  have _ := @PreCouplingConstants.eventually_hasBackgroundAverages
  have _ := @Label.Formation.exists_isFlat
  have _ := @Label.NoLargeFields.backgroundField_eq
  have _ := @HistoryTests.IsFlatBackground.mono
  have _ := @HistoryTests.IsFlatBackground.labelTest_eq_one
  have _ := @HistoryTests.IsFlatBackground.plaqDev_le
  have _ := @HistoryTests.IsFlatBackground.hasHistory
  have _ := @ChainRunSetting.exists_integrand_ne_zero_of_isFlatBackground
  -- S-lem:holder-landau (i') for the Landau induction in S-prop:core-minimisers.
  have _ := @exists_holderLandauAprioriAt
  -- Supplement `lem:two-run-linearising`, abstract (instance after
  -- `lem:two-run-parameter-operators`, #46).
  have _ := @Linearising.twoRunRadius_pos.{0, 0, 0}
  have _ := @Linearising.Data.twoRun_T_eq_and_fix_eq_of_norm_le.{0, 0, 0}
  have _ := @Linearising.norm_twoRunShift_le.{0, 0, 0}
  have _ := @Linearising.norm_fderiv_twoRunShift_le.{0, 0, 0}
  -- Supplement `prop:two-run-parameter-fields`, the residual and the shifted source.
  have _ := @parameterResidual_eq.{0, 0, 0, 0, 0, 0, 0}
  have _ := @fixedPoint_sub_source.{0, 0}
  have _ := @WalkLocal.RetainedTripleFixedPointsForAtD.response_le_of_residual
  -- Supplement `prop:two-run-remainder`(iii)–(iv), continuation and parameter expansion.
  have _ := @norm_sub_le_rpow_mul_rpow_of_prod_ball.{0, 0, 0}
  have _ := @parameter_expansion_sub.{0, 0}
  have _ := @norm_coeff_sub_le_of_prod_ball.{0, 0, 0}
  -- Supplement `prop:two-run-fluctuation-integrals` and `prop:two-run-second-step`.
  have _ := @Complex.norm_sub_le_two_mul_min_inv.{0}
  have _ := @Complex.norm_sub_le_two_mul_div_of_norm_one_le.{0}
  have _ := @Complex.norm_mixedDiff_le.{0}
  have _ := @Complex.norm_sub_le_of_affine_bound.{0}
  -- Supplement `lem:cell-identity` and `lem:affine-two-runs` for the affine counterterms.
  have _ := @RegularFamily.exists_sum_norm_mixedAffineForm_le
  have _ := @affineActionHessian_eq
  have _ := @cellIdentity_infiniteVolume
  have _ := @RegularFamily.IsRegularAlong.sum_norm_mixedAffineForm_le
  have _ := @cellIdentity_infiniteVolume_of_isRegularAlong
  have _ := @exists_unit_curvature
  have _ := @abs_beta_sub_le
  -- S-lem:form-lift for S-prop:form-galerkin, S-lem:two-lattice-products
  have _ := @MultiscaleAverages.exists_norm_faceN_sub_le_of_gauge
  have _ := @MultiscaleAverages.exists_straightLift_mem_lieC
  have _ := @MultiscaleAverages.pairForm1_straightLiftT
  have _ := @MultiscaleAverages.Qstep_straightStepT_one_apply
  -- Supplement `lem:change-of-base` at the real points of `lem:regular-real-points`.
  have _ := @exists_changeOfBase
  have _ := @exists_changeOfBase_forms
  -- Supplement `lem:two-lattice-products` for the local products in
  -- `prop:two-run-gradients`, before applying `eq:tensor-form`.
  have _ := @straightLift_one_apply
  have _ := @isUnitStencil_straightLiftWeight
  have _ := @exists_isNearTranspose_straightLiftT
  have _ := @exists_localFormProduct_tensor.{0}
  -- S-lem:regular-averages (i) for S-lem:moved-families
  have _ := @MultiscaleAverages.IsRegularAverage.norm_QpStep_apply_le
  have _ := @MultiscaleAverages.IsRegularAverage.norm_Q2step_apply_le
  have _ := @MultiscaleAverages.IsRegularAverage.holderBoundOn_QpStep
  have _ := @MultiscaleAverages.IsRegularAverage.holderBoundOn_Q2step
  -- Supplement `lem:two-lattice-current` (iii), Steps 3 and 4, for `lem:difference-trivial-base`.
  have _ := @pow_three_mul_norm_currentRemainder_sub_currentRemainder_le_of_data
  have _ := @Finset.norm_sum_smul_sub_le_of_sum_eq_one.{0, 0, 0}
  -- Supplement `lem:two-lattice-current` for `lem:difference-trivial-base`.
  have _ := @exists_twoLatticeCurrent
  have _ := @exists_twoLatticeCurrent_straightLiftT
  sorry

/-- **[WL] `cor:dressed-every-step` in the strong class**: with the bound `γ_♯` and the constants
`c(c_𝒞)` of `exists_isFullyDressedLoop_newLoop`, for all small `γ`, every RG construction in the
setting of the inductive step whose step factors are those recovered from the run, and the Lie
input, there are at every step `n ≤ k` forms on the terms of `ϱ^h_n` which are fully dressed loops
of the ensemble (`IsEnsembleFullyDressedAt`), with the bounds of the run and the normalisation
`Π_i Π_{j ≤ n} κ_j(C_i, χ_i)` of the construction.

The regular groups of the forms are groups, with the same data, of fully dressed forms on terms
without large-field regions (`HasEnsembleFlatRegularParts`, [WL] `prop:old-regions`(ii)).

The proof is the induction of [WL]: at the step `0` the forms without groups
(`isEnsembleFullyDressedAt_leading`), their own flat witnesses
(`hasEnsembleFlatRegularParts_leading`); at the step `n + 1`, on every new term, a form of
`exists_isFullyDressedLoop_newLoop` for fully dressed forms of the step `n` with flat witnesses,
with the normalisation of the construction
(`ChainRunSetting.IsInductiveStepSetting.ensembleStepFactor_succ`).  The forms
are chosen at each step and on each term on its own (see the implementation notes of
`Proof/FullyDressedRun.lean`). -/
theorem exists_isEnsembleFullyDressedAt [NeZero L] [ConnectedSpace G.carrier]
    (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ) (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (rg : RGConstruction G L)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (q : ℕ)
        (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G)
        (hZ : Z.IsInductiveStepSetting Λstar γs rg q E),
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k), ∃ F, Z.setting.IsEnsembleFullyDressedAt rg
        Z.run Z.setting_eq (c E.repConst) q hZ.isLevel.le E hG n hn F ∧
        Z.setting.HasEnsembleFlatRegularParts rg Z.run Z.setting_eq (c E.repConst) q
          hZ.isLevel.le E hG n hn F := by
  obtain ⟨γs, c, hmono, hc⟩ := exists_isFullyDressedLoop_newLoop C hC P eMc O Hc Λstar hΛ hL
  refine ⟨γs, c, hmono, ?_⟩
  filter_upwards [hc] with γ hc hγ rg Z q E hZ hκ hG n
  induction n with
  | zero =>
    exact fun h ↦ ⟨_, Z.setting.isEnsembleFullyDressedAt_leading rg Z.run Z.setting_eq _ q _ E hG h,
      Z.setting.hasEnsembleFlatRegularParts_leading rg Z.run Z.setting_eq _ q _ E hG h⟩
  | succ n ih =>
    intro h
    obtain ⟨F, hF, hflat⟩ := ih (Nat.le_of_succ_le h)
    have hD p := hc hγ Z q E n h
      { rg, isInductiveStepSetting := hZ, hasRunRecoveredStepFactorsAt := hκ, lieInput := hG,
        oldForm := F, isEnsembleFullyDressedAt_oldForm := hF,
        hasEnsembleFlatRegularParts_oldForm := hflat, newIndex := p }
    refine ⟨fun p ↦ (hD p).choose, fun p ↦ ?_, fun p ↦ ?_⟩ <;> rw [hZ.ensembleStepFactor_succ hκ h]
    exacts [(hD p).choose_spec.1, (hD p).choose_spec.2.hasFlatRegularPart]

/-- **[WL] `cor:dressed-every-step`, dressed loops at every step, structural part**: for the
constants `C` of the construction chosen before `γ` (stage 0 of [WL] `app:constants`) and every
`Λ_* ≥ 2` with `L ≥ L₀(Λ_*)`, there are a positive nonincreasing bound `γ_♯(c)` and constants of the
class as a nondecreasing function of `c_𝒞`, such that for all small `γ`, every RG construction and
every chain run in the setting of the inductive step (`ChainRunSetting.IsInductiveStepSetting`)
whose step factors are those of the construction recovered from the run, the ensemble is dressed at
every step `n ≤ k`, with the normalisation `Π_i Π_{j ≤ n} κ_j(C_i, χ_i)` of the step factors of the
construction and the bounds of the run.
The constants depend on `C`, `P`, `M_c`, `O`, `Hc`, `Λ_*` and `c_𝒞` only, and not on `γ`, the RG
construction, the tube, the cutoff, the run, the torus, the level, the number of loops or the
loops.  The proof is [WL]'s induction, made in the strong class
(`exists_isEnsembleFullyDressedAt`, with the inductive step `exists_isFullyDressedLoop_newLoop`),
and forgetting (`IsEnsembleFullyDressedAt.isEnsembleDressedAt`).

**The standing hypotheses of `thm:main`.**  Of the hypotheses `Odd L`, `G.IsSimple`,
`[ConnectedSpace G.carrier]` and `HasDensities` of the main theorem, the statement takes only the
connectedness of `G` separately.  `Odd L` is a field of the setting `P` of the zero coupling
(`ZeroCouplingSetting.odd_L`, Core `def:lattices`).  The simplicity of `𝔤` enters only the
flow of the couplings (`b₀ > 0`), which the statement receives as the history of the tube
(`ChainRunSetting.isHistory`) and the bound on `γ_q`.  The content of `HasDensities` used by
the step (the densities of the run and the hypotheses of Core `prop:history-regular`,
`thm:r-operation` and `thm:minimiser` at the numbers of the run) is in the fields of the
chain-run setting `Z` (`ChainRunSetting`).
[WL] (`sec:lattice-theory`) and the Core (`sec:group`) take `G` compact and connected
throughout, and the expansion of the words at the configuration of integration attached to the
inductive step (`StepIdentitySetting.word_oldBackground_fibreStep_eq_sum_of_holomorphicAlong`,
through `movedPair_memComplexified`) uses it, so the statement assumes
`[ConnectedSpace G.carrier]`, as the statements resting on it do.

**The order of the choices** ([WL] `app:constants`, `sec:cauchy-proof`).  The constants of the class
and `γ_♯` depend on the constants of the construction and on `Λ_*` only (group (b) of the derived
constants; "`γ_♯(c)` … depends only on the constants of the construction and on `Λ_*`"), and the
coupling `γ` is chosen last, "small in terms of everything before it": the requirements of the
first kind, upper bounds on `ḡ`, are met by `ḡ ≤ γ` (`eq:tube-class`, `Tube.gbar_le_gamma`), so
that the threshold `γ₀` of [WL] `thm:main` is the eventuality in `γ`.  The constants of the
construction are here `C` (stages 0 to 6 before `γ`), the setting `P` of the zero coupling, the
block size `M_c = L^{eMc}`, the numbers `O` of `lem:old-tests` and the numbers `Hc` of
`prop:history-regular`(ii) (stage 3 and the numbers of the Core), which the run data of the
construction record (`ZeroCouplingSetting.WLConstruction.hasPreCouplingNumbers`,
`ZeroCouplingSetting.WLConstruction.hasPlaquetteHistories`).

**The chain runs are those of the construction.**  The chain run carries these numbers with the
hypotheses of the Core on them (`ParameterConstants.ChainRunSetting`:
`RunData.HasPreCouplingNumbers`, `TubeSetting.HasRegularHistories`,
`TubeSetting.IsOperationNumbers`, `TubeSetting.HasPlaquetteHistories`), as the run data of the
construction do (`RunFamily.IsWLRun`, `ZeroCouplingSetting.WLConstruction.hasPlaquetteHistories`).
The estimates of the backgrounds which the step uses (the plaquettes, `K_b ≥ B₃`, and the
criticality, `δ̄_n ≤ a^v_1`) depend on these numbers, so a
statement over chain runs with free numbers of `thm:minimiser`, `O` and `Hc` is not available.

**The torus and the stopping index.**  As in [WL], `q` is a level of the torus (`sec:results`:
`m_𝕋 + q ≥ 1`, `TubeSetting.IsLevel`), and the stopping index `j_q` of the construction is that of
[WL] `def:stopping-index` for the tube (for the construction of the target,
`RGConstruction.IsWLConstruction.stoppingIndex_eq`).  The torus of the run admits the step `k`
(`ChainRunSetting.admits`), as [WL] forms the densities on such tori only (`def:construction`);
for the torus of the run of a level `q` and `k ≤ K - j_q` this follows from these two conditions
(`TubeSetting.admits_of_add_stoppingIndex_le`, [WL] `lem:infinite-volume`: "`𝕋` admits the steps
up to `K'`").

**Wiring.**  `ZeroCouplingSetting.ExistsWLConstruction` chooses the constants `C`, the numbers
`M_c`, `O` and `Hc` of the run data and then the bound `γ_♯` of the level threshold before `γ`, as
here, so that the construction can take the bound given here for its level threshold
(`ZeroCouplingSetting.WLConstruction.γsharp`), and this statement applies to its run
(`ZeroCouplingSetting.WLConstruction.exists_isEnsembleDressedAt_levelChainRunSetting`). -/
theorem exists_isEnsembleDressedAt [NeZero L] [ConnectedSpace G.carrier]
    (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ) (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (rg : RGConstruction G L)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (q : ℕ)
        (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G)
        (hZ : Z.IsInductiveStepSetting Λstar γs rg q E),
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k),
        Z.setting.IsEnsembleDressedAt rg Z.run Z.setting_eq (c E.repConst) q hZ.isLevel.le E hG n
          hn := by
  obtain ⟨γs, c, hmono, hc⟩ := exists_isEnsembleFullyDressedAt C hC P eMc O Hc Λstar hΛ hL
  refine ⟨γs, c, hmono, ?_⟩
  filter_upwards [hc] with γ hc hγ rg Z q E hZ hκ hG n hn
  exact (hc hγ rg Z q E hZ hκ hG n hn).choose_spec.1.isEnsembleDressedAt

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
