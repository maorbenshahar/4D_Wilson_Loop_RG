module

public import CoreLean.WilsonLoop.Core.ArgumentRotation
public import CoreLean.WilsonLoop.Core.PlainChain
public import CoreLean.WilsonLoop.Core.WilsonPartComplexSmall
public import CoreLean.WilsonLoop.Core.ChainPieceLocality
public import CoreLean.WilsonLoop.Core.CubeFieldLocality
public import CoreLean.WilsonLoop.Core.FieldReachedComponents
public import CoreLean.WilsonLoop.Core.LabelTermSets
public import CoreLean.WilsonLoop.Core.LeftBehind
public import CoreLean.WilsonLoop.Core.LeftBehindAssembly
public import CoreLean.WilsonLoop.Core.ParameterFieldOnCubesAtOne
public import CoreLean.WilsonLoop.Core.PieceChain
public import CoreLean.WilsonLoop.Core.PieceConnected
public import CoreLean.WilsonLoop.Core.PieceSum
public import CoreLean.WilsonLoop.Core.RealThirdFieldOfBase
public import CoreLean.WilsonLoop.Proof.ChainAttachments
public import CoreLean.WilsonLoop.Core.ThirdExistsData
public import CoreLean.WilsonLoop.Core.ThirdExists
public import CoreLean.WilsonLoop.Core.ThirdExistsMovesCentre
public import CoreLean.WilsonLoop.Core.ThirdExistsMovesComplex
public import CoreLean.WilsonLoop.Core.ThirdExistsMovesPair
public import CoreLean.WilsonLoop.Core.ThirdInsideData
public import CoreLean.WilsonLoop.Core.ThirdInsideDataReal
public import CoreLean.WilsonLoop.Proof.ComponentAttachmentsLower
public import CoreLean.WilsonLoop.Core.PieceSumCentres
public import CoreLean.WilsonLoop.Proof.RGInductionImports
public import CoreLean.WilsonLoop.Proof.RunBackgroundConditions

/-!
# Results on the chain at a pair and on the components which wait for the step that uses them

`CoreLean.WilsonLoop.componentAttachments` is the second part of
`CoreLean.WilsonLoop.coreAttachments` (`Proof/CoreAttachments.lean`), which cites it: the proved
results on the chain of configurations at a pair (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:chain-pair`), on the component integral and its Wilson part, and on the real points and the
rotations of the pairs.

The list goes on in `CoreLean.WilsonLoop.chainAttachments` (`Proof/ChainAttachments.lean`) and, for
the terms of the lower scales, in `CoreLean.WilsonLoop.lowerScaleAttachments`
(`Proof/ComponentAttachmentsLower.lean`).

A result leaves the list when a cited result or a stated step uses it.  The theorem itself says
nothing.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

/-- **Bookkeeping**: the results on the chain at a pair and on the components which no stated step
of the RG induction uses yet.  See the module docstring. -/
theorem componentAttachments : True := by
  -- the chain at a pair (def:chain-pair): the data of the label on its bonds, and the three
  -- configurations at the centre and, for a pair on the torus, on the supports of the text
  have _ := @Label.AreSmallOld.thirdConfig_centre
  have _ := @Label.AreSmallOld.firstConfig_univ
  have _ := @Label.AreSmallOld.secondConfig_univ
  have _ := @Label.AreSmallOld.thirdConfig_univ
  -- there is one regular centre of the three links, at which the first two configurations at the
  -- new background are the members, and the third is the background of the term, with the data of
  -- lem:label-data-background (prop:chain-real); this uses lem:third-link-identity,
  -- cor:chain-gauged and thm:minimiser on the supports of the chain.  The hypotheses are asked in
  -- the gauge of the boxes, as far as they depend on it; the conclusion is on the term's fields.
  -- There are run data of the construction at whose terms they all hold (prop:chain-regular, and
  -- lem:third-link-identity for the bound `α₁` of (H3))
  have _ := @PreCouplingConstants.exists_eventually_exists_isWLRun_hasChainRealTerms
  -- the hypotheses at every field after the operation are not empty: there is one at such a term
  have _ := @Label.RChoice.exists_isOperationField
  -- the pairs of the chain are then those of the members with their currents (prop:chain-entries),
  -- and the current of a configuration in a frame (def:chain-entries(i), (iii))
  have _ := @Label.AreSmallOld.IsChainOf.eqOnInterior
  have _ := @IsFrame.current_eq
  -- the third field at the new background is that of lem:third-link-identity (the last sentence of
  -- lem:cut-source), with the source `𝔧` in the fixed point, and the fixed point exists
  have _ := @Label.RChoice.ChainHyp.thirdLinkForm_eq_solution_chainLiftSource
  -- lem:boundary-field-third will use that the sources of the third field are far from the
  -- complement of the component
  have _ := @Label.distGE_siteNbhd_componentInterior_two
  have _ := @Label.RChoice.ChainHyp.exists_isFixedPointPair_chainCutField
  -- the centres of the links of the chain (def:chain-pair(ii), prop:chain-real): data near the
  -- averages of a regular field and their minimal configuration, on a localised sequence
  have _ := @exists_isCentreFor_localisedSeq
  -- one centre for the first two links at the new background, at numbers with a large `C'_d`
  have _ := @Label.RChoice.ChainHyp.exists_isCentreFor_firstLink_secondLink
  -- the numbers of the chain, small enough for one regular centre of its three links, and those of
  -- the run at the same numbers of thm:minimiser, and the run data with both (eq:chain-constants)
  have _ := @ZeroCouplingSetting.exists_eventually_chainRunConstants
  -- the data of the label in the components are those of the recursion of def:label-data
  have _ := @Label.ChainCentre.HasLabelData.exists_arguments
  -- the members of the chain on a domain (prop:chain-domains): minimal for their averages, the data
  -- of the member on the inner bonds and the averages of the next one, moved, near the boundary
  have _ := @DomainSeq.bondsWithin_siteNbhd_of_notMem_layerBonds
  have _ := @Label.RChoice.ChainHyp.exists_averages_chainCutField_of_notMem
  have _ := @Label.RChoice.ChainHyp.exists_averages_chainBoxField_of_notMem
  -- the comparison of the members of the chain (sec:chain-estimates): the setting of the text for a
  -- localised sequence, in which the spacing and the unit change slowly in the weighted distance,
  -- the weighted sums compose, a path of bonds of the length `r(d)` joins two sites, near the
  -- support for sites of the support, and the exponential pays for the ratio of the spacing and the
  -- unit (lem:collar-geometry), for lem:chain-link
  have _ := @DomainSeq.localisedSetting
  have _ := @LocalisedSetting.spacingAt_le_mul_exp
  have _ := @LocalisedSetting.unitAt_le_mul_exp
  have _ := @DomainSeq.sum_one_add_siteDist_pow_mul_exp_le
  have _ := @DomainSeq.weightedSum_weightedSum_le
  have _ := @LocalisedSetting.exists_bondPathIn_pathBound
  have _ := @LocalisedSetting.exists_bondPathIn_plusSites
  have _ := @LocalisedSetting.exp_neg_siteDist_le
  -- the gain across the layers (lem:layer-gain), for the comparison of the members next to the
  -- surface (eq:cut-trivial) and near the boundary of a domain, with the criteria for its paths
  have _ := @IsRestrictionComparison.exists_isComparisonMove_layerGain
  have _ := @DomainSeq.PathsMeet.of_mem
  have _ := @DomainSeq.PathsMeet.of_neighbours
  -- the configuration U_{1,2} next to the surface (eq:cut-trivial), and its numbers
  have _ := @Label.AreSmallOld.exists_chainCutMember_eq_spacingMove_one
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_hasTrivialDataBound
  have _ := @ComparisonConstants.eventually_layerCondition
  -- prop:chain-regular: (H3), U_{1,2} ∈ 𝔘(C a) of the old sequence; and the hypotheses of the third
  -- link but `α₁`
  have _ := @Label.AreSmallOld.chainCutMember_mem_regularFields
  have _ := @Label.AreSmallOld.restrict_chainCutMember_mem_regularFields
  -- lem:inner-regular: the configuration U₂ of the third pair, formed with the fields of the term
  -- alone, is regular for the old sequence on the whole lattice, and the numbers exist
  have _ := @Label.AreSmallOld.isInnerRegular
  have _ := @MinimiserConstants.exists_forall_eventually_isInnerConstant
  have _ := @Label.RChoice.thirdLinkHyp_chainOldData
  -- def:component-measure: the measure of a treated component, the mass of its old region, its
  -- support, the integral over the disjoint union of the signed permutations, the integrals over
  -- the old fields which are formed with it, its outer variables in the new terms of a step, and
  -- its factors of the indicator of the region of a step
  have _ := @Label.OldRegionFields.measure_le
  have _ := @Label.OldRegionFields.ofComponentForm
  have _ := @Label.extendsIn_step
  have _ := @Label.extendsIn_rLabel
  have _ := @Label.ExtendsIn.trans
  have _ := @Label.ExtendsIn.mono
  have _ := @Label.IsSmallOld.ae_treatedMeasure
  have _ := @DensityTerm.ComponentForm.ComponentIntegral.mass_ofTreatedMeasure
  have _ := @CoreTerm.stepVarComponent_outer_eq_iff_mem_componentOuterBonds
  have _ := @Label.AreSmallOld.regionIndicator_eq_mul_prod_extendByZero
  -- def:component-measure, lem:operation-seeds: the measure depends on the label in the component
  -- only, and the fields of the old region from one ancestor are the same for two labels
  have _ := @Label.IsSmallOld.measurePreserving_treatedVariablesEquivSigma
  have _ := @Label.IsSmallOld.treatedVariablesEquiv_apply
  have _ := @Label.OldRegionFields.sameFields_ofComponentForm
  -- cor:component-integral at the new background and real points, given the bounds on
  -- the parts of prop:lumped-real and the order-h comparison of eq:large-field-factor.
  -- This uses the mass, numbers, stages and box in lem:component-cost.
  have _ := @Label.IsSmallOld.outerNormSq_eq_sum_ntr
  have _ := @Label.OldRegionFields.exists_componentProjection
  have _ := @Label.IsSmallOld.exists_eventually_componentIntegral_le
  have _ := @Label.ExtendsIn.symm
  have _ := @Label.regionsOfCubes_top
  -- lem:local-density-seeds: the admissible families of small and old components over a term of a
  -- local density are the seeds of the exponentiation of an operation (def:seed-data), and the
  -- indices of the terms of the families agree near the components and away from the bodies
  have _ := @Label.IsSmallOld.refine_cover
  have _ := @Density.HistoryIndexing.IsSeedTerm.unique
  have _ := @Density.HistoryIndexing.isSeedFamily_empty
  have _ := @Density.HistoryIndexing.isSeedFamily_union_iff
  have _ := @Density.HistoryIndexing.seedFamilies
  have _ := @Density.HistoryIndexing.IsSeedFamily.exists_map_eq
  have _ := @Density.HistoryIndexing.Seed.card_body_le
  have _ := @Density.HistoryIndexing.isSeedTerm_oldSeeds_iff
  have _ := @Label.isRemaining_operationIndex_iff_notMem_plain
  have _ := @CubeSystem.hasNoRemainingMarks_iff_plain
  have _ := @Density.HistoryIndexing.IsSeedTerm.nonempty_sameOn_component
  have _ := @Density.HistoryIndexing.IsSeedTerm.nonempty_sameOn_base
  have _ := @Density.HistoryIndexing.IsSeedTerm.mem_rDomains_and_sameTermAt
  have _ := @Density.HistoryIndexing.IsSeedTerm.mem_boundaryDomains
  have _ := @Density.HistoryIndexing.IsSeedTerm.mem_relics
  -- lem:operation-gluing: the small and old components are decided near them, and the labels which
  -- an operation forms agree where the old ones and the treated regions do
  have _ := @Label.AgreeIn.isSmallOld_iff_of_freeCollar
  have _ := @Label.AgreeIn.rLabel
  -- def:local-density, lem:operation-gluing: the index of one term after an operation determines
  -- the old index and the choice, and the treated regions are read from it
  have _ := @Label.eq_of_operationIndex_eq
  have _ := @Label.mem_region_iff_of_operationIndex_eq
  -- prop:operation-locality: the indices of the terms after an operation can be glued
  -- (lem:operation-gluing), and the sets of their labels are local; the density after a step has
  -- the hypothesis on the marks; the widths stay bounded
  have _ := @Density.HistoryIndexing.operation_locality
  have _ := @Density.HistoryIndexing.isFresh_step
  have _ := @Density.StepMarks.historyMark_mem_plain
  have _ := @AdmissibleConstants.eventually_width_le
  have _ := @CubeSystem.stepWidth_le_stepWidth_succ
  -- lem:numbers-form: the numbers of a label after a step and after an operation, their values away
  -- from the large fields, and the term of small fields
  have _ := @Label.numberAt_eq_of_disjoint_Z
  have _ := @Label.numberAt_step_castSucc
  have _ := @Label.numberAt_step_last
  have _ := @Label.numberAt_rLabel
  have _ := @Label.sum_relicShare
  have _ := @Density.HistoryIndexing.HasSmallFieldTerm.initial
  have _ := @Density.HistoryIndexing.HasSmallFieldTerm.step
  have _ := @Density.HistoryIndexing.HasSmallFieldTerm.operation
  -- The component count uses the two possible sizes and the spacing of rare steps
  -- (Core lem:component-sizes(i)). The same spacing bounds the depth in part (iv).
  have _ := @CubeSystem.R_succ_eq_or
  have _ := @CubeSystem.componentSigma_of_isRareStep
  have _ := @CubeSystem.componentSigma_of_not_isRareStep
  have _ := @CubeSystem.componentSigma_last
  have _ := @CubeSystem.rSide_eq
  have _ := @CubeSystem.rSide_succ_of_not_isRareStep
  have _ := @CubeSystem.rSide_succ_of_isRareStep
  have _ := @ParameterSystem.IsAdmissible.exp_lt_sub_of_rare
  have _ := @AdmissibleConstants.eventually_ten_le_sub_of_rare
  have _ := @AdmissibleConstants.eventually_noConsecutiveRareFrom
  -- Closed-box covers and the step on unions (Core def:component-sizes(ii)–(iii)).
  have _ := @CubeSystem.isSmallComponent_iff_of_isRareStep
  have _ := @CubeSystem.isSmallComponent_iff_of_not_isRareStep
  have _ := @CubeSystem.isSmallComponent_last
  have _ := @CubeSystem.isBigComponent_iff
  have _ := @CubeGrid.componentStep
  have _ := @Cubes.coversPoints_iff
  have _ := @Cubes.boxCount_empty
  have _ := @Cubes.boxCount_singleton
  have _ := @Cubes.card_le_mul_boxCount
  have _ := @Cubes.IsTouchConn.isSmall_of_boxCount_le_two
  have _ := @Cubes.IsSmall.boxCount_le
  -- Geometry and box counts after a step (Core lem:component-sizes(iii)).
  have _ := @CubeGrid.componentStep_empty
  have _ := @Cubes.IsTouchConn.componentStep
  have _ := @CubeGrid.exists_dist_le_of_mem_componentStep
  have _ := @CubeGrid.isSmall_componentStep
  have _ := @CubeGrid.boxCount_componentStep_le
  have _ := @CubeSystem.four_mul_boxCount_componentStep_le_of_ordinary
  have _ := @CubeSystem.boxCount_componentStep_le_of_rare
  have _ := @AdmissibleConstants.eventually_isDepthStart_depthStart
  have _ := @AdmissibleConstants.eventually_depthStart_le
  have _ := @AdmissibleConstants.depthLogCoeff_pos
  have _ := @AdmissibleConstants.eventually_depth_le_log
  -- On a construction torus a separated label formed by steps can have a single small
  -- and old component (our example for def:treated-components at an active order).
  have _ := @AdmissibleConstants.eventually_exists_isSmallOld_of_isConstructionTorus
  have _ := @Label.exists_isSmallOld_of_isConstructionTorus
  have _ := @Label.exists_isSmallOld
  -- def:treated-components(iv) as a condition on the marks of the index of a term
  have _ := @Label.isRemaining_operationIndex_iff
  have _ := @Density.HistoryIndexing.IsSeedTerm.hasNoRemainingMarks
  have _ := @CubeSystem.HasNoRemainingMarks.congr
  -- and as the condition on the remaining components of the earlier orders
  have _ := @Label.mem_touchComponents_remainingCubes_operationIndex
  have _ := @Label.remainingMarksIn_operationIndex
  have _ := @Label.StepTermIndex.remainingMarksIn_index
  have _ := @CubeSystem.remainingMarksIn_zero
  have _ := @CubeSystem.RemainingMarksIn.hasNoRemainingMarks_iff
  -- the operations of the run act on the small and old components (i)-(v) of the terms, whose
  -- condition (iv) is that of the Core, and prop:operation-locality for the operation on them
  have _ := @RunData.hasRemainingMarksIn_run
  have _ := @ParameterConstants.TubeSetting.IsRunData.mem_oldComponents_historyDensity_iff
  have _ := @RunData.IsConstructionSetting.mem_oldComponents_run_iff
  -- the common radii of the boundary and relic terms of the densities are those of
  -- thm:step-density in the setting of the construction
  have _ := @RunData.IsConstructionSetting.rotationRadius_succ
  have _ := @RunData.IsConstructionSetting.boundaryFieldRadius_succ
  have _ := @Density.HistoryIndexing.index_step_eq
  have _ := @Density.HistoryIndexing.index_operation_eq
  have _ := @Density.HistoryIndexing.operation_locality_markedOldComponents
  -- the box of a small and old component at a pair (`def:box-pair`), at a gauge field
  have _ := @CubeTestParams.isFreeDataFamily_freeDataFamily
  have _ := @CubeTestParams.IsFreeDataFamily.eq
  -- the background of the box in the Landau gauge (prop:box-general(iii)): the values in G of the
  -- gauge transformation of the move
  have _ := @CubeTestParams.IsLandauSetting.moveGauge_boxForm_mem
  have _ := @CubeTestParams.boxPairBackground_of_rows_eq
  have _ := @CubeTestParams.IsBoxPairCentre.boxPairConfig_eq
  have _ := @Label.IsSmallOld.exists_boxPairReference_eq_averages
  -- prop:last-tests, not yet stated: waits for the reference field of def:box-fluctuation with u₀
  have _ := @CubeTestParams.gauge_gauge_boxGauge
  have _ := @Label.IsSmallOld.boxFactor_gauge
  have _ := @MinimiserConstants.TwoMinimisersComparison.exists_isBoxPlaquetteConstants
  have _ := @Label.IsSmallOld.mem_boxHoleSeq_Ω_iff_mem_reducedΩ
  have _ := @Label.IsSmallOld.le_siteDist_boxHoleSeq
  have _ := @Label.IsSmallOld.le_siteDist_boxHalfSeq
  have _ := @Label.IsSmallOld.mem_layerBonds_or_isBoundaryBond_boxHoleSeq
  have _ := @Label.IsSmallOld.mem_layerBonds_or_isBoundaryBond_boxHalfSeq
  -- the box at a pair: its four objects are defined and near those of the box (prop:box-pair), with
  -- a centre which exists by lem:support-moved-minimiser
  have _ := @MinimiserConstants.eventually_exists_boxPairProperty
  -- the numbers of the box at a pair exist
  have _ := @MinimiserConstants.eventually_exists_isBoxPairConstants
  -- the four objects of the box at a pair are holomorphic
  have _ := @CubeTestParams.IsBoxPairDefined.analyticAt_boxPairReference.{0}
  -- Keep the [WL] form of lem:depth(ii) for the depth of the Core on a tube.
  have _ := @ParameterConstants.TubeSetting.pow_depth_cubeSystem_le
  -- the tests of a stage imply the earlier ones (prop:preparatory-tests, prop:preparatory)
  have _ := @MinimiserConstants.eventually_exists_isPreparatoryConstants
  have _ := @MinimiserConstants.IsPreparatoryConstants.exists_earlierTestsPass
  -- lem:two-minimisers-near, for lem:wilson-tail and prop:lumped-real
  have _ := @MinimiserConstants.TwoMinimisersComparison.abs_action_sub_le
  -- The restriction and continuation of eq:response-operator for lem:collar-response.
  have _ := @responseOperator_piF1
  have _ := @continuedResponseOperator_sub_eq_zero
  have _ := @continuedResponseOperator_eq_responseOperator
  have _ := @continuedResponseOperator_apply_eq_responseOperator
  -- The response and its boundary cuts (lem:collar-kernels(i), (ii)) for lem:collar-flow
  -- and lem:chain-link.
  have _ := @HasResponseOperators.of_chart
  have _ := @responseOperator_eq
  have _ := @responseRemainder_eq_zero
  have _ := @RsD_Gp_eq_zero
  have _ := @RsD_eq_zero
  have _ := @responseRemainder_gradient
  have _ := @responseRemainder_gradient_of_current
  have _ := @responseRemainder_curl_cut
  have _ := @RsD_divergence_cut
  have _ := @responseRemainder_hessian_cut
  have _ := @responseRemainder_two_cut
  have _ := @RsD_Gp_cut
  -- the action along the stages of the label at a real pair (step (1) of the local part of
  -- prop:lumped-real)
  have _ := @HasSupportMovedMinimiser.exists_action_realLabelConfig_le
  -- two minimal configurations near the complement of a component, for a general weight and depth
  -- (step (5) of the local part of prop:lumped-real)
  have _ := @MinimiserConstants.exists_norm_shell_sub_le
  have _ := @HasSupportMovedMinimiser.exists_norm_outerAction_sub_le
  -- the actions of the old region with the number ω' (steps (2) and (6)), and the inequality of the
  -- local part from the six steps
  have _ := @HasSupportMovedMinimiser.exists_norm_oldRegionAction_sub_le
  have _ := @Label.IsSmallOld.re_localWilsonPartInner_le
  -- the bound of the local part at a real pair, with all the numbers supplied for small couplings
  have _ := @HasSupportMovedMinimiser.exists_re_localWilsonPartInner_le
  have _ := @eventually_exists_re_localWilsonPartInner_le
  -- the bound of the Wilson part of a component at a real pair
  have _ := @HasSupportMovedMinimiser.exists_re_wilsonPart_le
  have _ := @eventually_exists_re_wilsonPart_le_of_isLayerPairOver
  -- lem:wilson-tail at a real pair, with a bound uniform in `n`, for prop:lumped-real
  have _ := @MinimiserConstants.exists_norm_wilsonPart_sub_labelConfig_le
  -- its hypotheses hold at the new background of the terms of the runs, for small couplings
  -- (lem:component-hypotheses(ii)), with the value of the Wilson part (lem:wilson-part), and all
  -- the constants can be chosen together (sec:constants)
  have _ := @ZeroCouplingSetting.eventually_exists_hasWilsonTailRuns
  -- its hypotheses hold at a real pair with small plaquettes and forms, for the centres at the
  -- field of the base, if the data of `c₁` outside the component are near those of a regular
  -- configuration (lem:component-hypotheses(ii))
  have _ := @HasSupportMovedMinimiser.exists_hasWilsonTailAt
  -- the condition on the data of `c₁` follows from the hypotheses of prop:second-configuration, and
  -- with it the conditions on the centres and the links of the body for the number ω'_T
  have _ := @MinimiserConstants.exists_hasWilsonTailAt_of_isSecondArgument
  -- so its hypotheses hold for `γ` small at the real points of the set `𝔈_n(Y; θρ)`
  -- (def:evaluation-pairs)
  have _ := @MinimiserConstants.exists_isWilsonTailConstants
  have _ := @MinimiserConstants.IsWilsonTailBound.exists_hasWilsonTailAt_of_mem
  -- its reference field, the new background, is one by lem:local-reference(i)
  -- (lem:reference-field(i)), and its averages are a regular centre on the smaller sequences
  have _ := @MinimiserConstants.eventually_exists_isLocalReferenceConstants
  have _ := @MinimiserConstants.IsLocalReferenceConstants.isReferenceField_axialMinimiser
  have _ := @LocalisedSetting.IsRefinement.siteNbhd_subset_X
  have _ := @Label.RChoice.ChainHyp.isRegularCentre_averages_of_support
  -- the conditions of the two configurations on the centre field hold at the new background, given
  -- lem:local-reference(i) and the gauge of the box (prop:first-configuration,
  -- prop:second-configuration)
  have _ := @Label.RChoice.exists_isFirstCentre_isSecondCentre
  -- the gauge of a minimal configuration on a box, and of every regular one (lem:box-gauge)
  have _ := @exists_boxGauge_of_isMinimal
  -- with it the conditions of the two configurations have no hypothesis on the box
  have _ := @Label.RChoice.exists_isFirstCentre_isSecondCentre_of_boxGauge
  -- their conditions on the numbers hold along the runs, where `a_⋆` is chosen after `M`
  -- (sec:constants)
  have _ := @ZeroCouplingSetting.eventually_hasBodyCentreNumbers
  -- so the conditions hold at the terms of the runs, at the centres of lem:wilson-part
  have _ := @ZeroCouplingSetting.exists_eventually_hasBodyCentreRuns
  -- whose condition prop:chain-regular holds at the terms at which lem:wilson-part does
  have _ := @ParameterConstants.TubeSetting.HasWilsonPartTerms.hasChainRegularTerms
  -- in the gauge of the boxes, at `ε = ĝ_n^{1/2}`, there are at these terms centres with all the
  -- conditions of lem:component-hypotheses(ii), for small couplings
  have _ := @HasSupportMovedMinimiser.exists_isWilsonTailCentreConstants
  have _ := @Label.RChoice.IsWilsonTailCentreTerm.exists_isWilsonTailCentreAt
  have _ := @ZeroCouplingSetting.exists_eventually_hasWilsonTailCentreRuns
  -- so the hypotheses of lem:wilson-tail hold there at the real pairs over the new background, on
  -- the set `𝖻_X^{∼3}` of lem:component-hypotheses
  have _ := @MinimiserConstants.BoxConstants.HasWilsonTailCentreRuns.exists_hasWilsonTailPairRuns
  have _ := @Label.RChoice.IsWilsonTailPairTerm.exists_hasWilsonTailAtRealPairs_bodyDomain
  -- there their constants are small with the bound (E1) of the plaquettes of the new background
  -- (def:evaluation-pairs), or with the bounds in the layers (prop:history-regular(ii))
  have _ := @Label.RChoice.ChainHyp.restrict_mem_regularFields_of_plaqDev_le
  have _ := @Label.RChoice.ChainHyp.restrict_mem_regularFields_of_layerPlaquettesLE
  -- they hold at the fields of the new term, which satisfy the tests which are asked of the field
  -- after the operation, and the new background has the bound (E1) of its plaquettes there
  -- (prop:history-regular(ii))
  have _ :=
    @ParameterConstants.TubeSetting.HasWilsonPartTerms.exists_hasWilsonTailAtComponents_smul
  have _ := @DensityTerm.ComponentForm.ROperationData.layerPlaquettesLE_of_chainNewMember
  -- the regularity of the data of the label at the real pairs, by lem:label-data-real(i)
  have _ := @HasSupportMovedMinimiser.exists_isRegularData_labelSeqOn
  -- the tests of the box imply the last tests (prop:last-tests), whose conditions hold at small
  -- couplings (lem:last-tests-conditions)
  have _ := @MinimiserConstants.eventually_exists_isLastTestsConstants
  have _ := @MinimiserConstants.IsLastTestsConstants.exists_cascadeFunction_eq_one
  -- the plaquettes of the background of the box (eq:wilson-base-plaquettes)
  have _ := @Label.DenominatorHyp.plaqDev_boxMinimiserAt_le
  -- the Wilson part of a component (def:wilson-part): what it reads; for its value at the new
  -- background at the terms of the runs (lem:wilson-part) see lem:wilson-tail above
  have _ := @Label.AreSmallOld.wilsonPart_congr
  -- the fields with parameters of the chain (def:chain-fields), for the dependence of the Wilson
  -- part on the pair through the forms (lem:wilson-part)
  have _ := @Label.IsChainParameters.fieldCubes₃_subset
  have _ := @Label.IsChainParameters.fieldCubes₂_subset
  have _ := @Label.IsChainParameters.fieldCubes₁_subset
  have _ := @LocalisationWalkConstants.SuppliesFamilies.exists_reblock
  -- the families exist on every wide Dirichlet domain (prop:parameter-field, lem:nested-dirichlet)
  have _ := @exists_localisationWalkConstants_suppliesWideFamiliesWith_readsCurrent
  have _ := @LocalisationWalkConstants.SuppliesWideFamiliesWith.exists_reblock
  -- the first field of the chain on the domain of `Ω₁ ∪ 𝒵` with layers (def:chain-fields)
  have _ := @Lattices.SeqDom.layerDomain_one_Ω
  have _ := @Label.AreSmallOld.toTorus_subset_firstFieldDomain
  have _ := @Label.AreSmallOld.exists_dist_le_of_mem_firstFieldDomain
  have _ := @Label.AreSmallOld.exists_families_firstFieldDomain
  -- lem:operation-tests: where the tests of the box and of the coordinates do not vanish, the other
  -- functions of the factor of a component equal one, by prop:preparatory-tests, prop:last-tests
  -- and the regularity of the data of the stages (lem:label-data-real(i)); its numbers are used
  -- for lem:wilson-tail above.  So the data of the stages are regular with `2a_⋆` at the fields of
  -- the label at which the factor `Π^Θ_X` of the operation does not vanish
  have _ := @MinimiserConstants.IsOperationTestsConstants.isRegularData_stageLocalData
  -- lem:step-factors-component: the factors of the steps in a component which read a field outside
  -- `W_h^{∼1}` are one or functions of the outer variable, but for those which prop:preparatory
  -- excepts
  have _ := @MinimiserConstants.eventually_exists_isStepFactorsConstants
  -- the representative `F^d` of the box, for the data `𝖥^Λ` of the first field (def:chain-fields)
  have _ := @CubeTestParams.IsBoxPairCentre.exists_boxPairMatchedField_eq
  -- the first two fields of the chain with parameters (def:chain-fields)
  have _ := @Label.AreSmallOld.cutRows_firstFieldRows
  have _ := @Label.RChoice.exists_matchedBoxData_eq_of_plaqLeOnBlocks
  -- the representative of the box at a pair on the entry bonds (def:chain-fields)
  have _ := @CubeTestParams.boxPairMatch_add_unit
  have _ := @CubeTestParams.eq_boxPairMatch
  have _ := @CubeTestParams.forestGauge_boxPairMatchedField_smul
  have _ := @CubeTestParams.IsBoxPairCentre.boxPairMatch_eq_one
  have _ := @CubeTestParams.boxPairMatchedField_apply_of_mem_entryLines
  have _ := @CubeTestParams.boxPairMatchedField_apply_of_notMem_bondsMeeting
  have _ := @CubeTestParams.boxPairMatch_apply_of_notMem
  -- the pair and the source of the third field of the chain (def:chain-fields)
  have _ := @Label.cutPairEntry_apply_eq_current
  have _ := @Label.AreSmallOld.cast_pairSource_chainCutField
  have _ := @Label.AreSmallOld.pairSource_apply_eq_zero_of_notMem
  -- the third field of the chain with parameters (def:chain-fields)
  have _ := @PairFrame.pairEntry_eq_cast
  have _ := @Label.AreSmallOld.thirdField_eq_of_cutPair
  -- the Wilson part depends on the pair on `𝖻_X^3` only (lem:wilson-part, first statement)
  have _ := @Label.AreSmallOld.wilsonPartOf_congr
  -- the domains of the expansions about a body are those of the chain of the body if there are no
  -- outer parameters, with `𝖻_X` as with `X^{∼3}` for the inner cubes (def:wilson-part)
  have _ := @Cubes.pieceDomain_eq_expansionDomain.{0}
  have _ := @Label.AreSmallOld.expansionDomain_bodyInner
  have _ := @Label.AreSmallOld.expansionDomain_bodyCubes_empty
  -- the chain on any four domains with its fields, that of the pieces of a term, is on the domains
  -- of a body that of the Wilson part, and the piece of a body without outer parameters is the
  -- value there at the parameters `1` (def:term-pieces(iii), def:wilson-part, lem:wilson-part)
  have _ := @Label.pieceRegions_pair
  have _ := @Label.unionSites_subset_fineEnlarge
  have _ := @Label.pieceOf.{0}
  have _ := @Label.ChainRegions.isChainParameters
  have _ := @Label.AreSmallOld.glueOldFields_apply
  have _ := @Label.AreSmallOld.regionConfig_bodyRegions
  have _ := @Label.AreSmallOld.areRegionFrames_bodyRegions
  have _ := @Label.AreSmallOld.bodyPieceOf_empty.{0}
  -- the terms of the effective action of a label, one by one: they add up to the exponent, the sets
  -- of the common terms and of the own terms of two actions, and the invariance of a term as a
  -- function of its argument (def:lower-cells, def:left-behind, def:term-pieces(iii))
  have _ := @TermAction.sum_termAt.{0}
  have _ := @TermAction.termAt_cell_ofCurrent.{0}
  have _ := @TermAction.sum_commonTerms_add_sum_ownTerms.{0}
  have _ := @TermAction.commonTerms_comm.{0}
  have _ := @TermAction.isSameTerm_regular.{0}
  have _ := @TermAction.isSameTerm_second.{0}
  have _ := @TermAction.isSameTerm_rTerm.{0}
  have _ := @TermAction.isSameTerm_cell.{0}
  have _ := @TermAction.termAt_gauge.{0}
  have _ := @TermAction.isFamilyInvariantAt_regular.{0}
  have _ := @TermAction.isFamilyInvariantAt_cell.{0}
  -- the set, the set in `π_n` and the reading set of a term (def:term-pieces,
  -- lem:lower-scale-domains)
  have _ := @TermAction.termAt_congr.{0}
  have _ := @TermAction.termDomain_subset_readingSet.{0}
  have _ := @TermAction.termSites_subset_readingSet.{0}
  have _ := @TermAction.enlarge_cubeOf_subset_readingSet.{0}
  have _ := @TermAction.isConn_termDomain.{0}
  -- a field of the chain reads its parameters, its frame and its data on the components of its
  -- cubes (prop:parameter-field(iv), lem:term-pieces(ii))
  have _ := @DomainSeq.paramCubeField_apply_eq_of_component
  have _ := @DomainSeq.paramCubeSourceField_apply_eq_of_component
  -- of the components of the parameter cubes it reads those which meet a set `J_X`, off which its
  -- data vanish (lem:term-pieces(ii))
  have _ := @DomainSeq.paramCubeField_apply_eq_of_reached
  have _ := @DomainSeq.paramCubeSourceField_apply_eq_of_reached
  -- the sum of the pieces of a term over all triples is its value at the chain with the same first
  -- domain and the pairs on the torus, at the parameters one (lem:term-pieces(i))
  have _ := @Label.AreSmallOld.sum_pieceOf.{0}
  -- its hypotheses on the configurations of two chains: they are restrictions on all bonds, and
  -- they do not depend on the centres (prop:chain-real, prop:chain-domains, def:chain-pair)
  have _ := @Label.AreSmallOld.firstConfigRestricts_of_eqOnBondsIn
  have _ := @Label.AreSmallOld.secondConfigRestricts_of_eqOnBondsIn
  have _ := @Label.AreSmallOld.secondCentresAgree_of_isRegularCentre
  have _ := @Label.AreSmallOld.thirdCentresAgree_of_isRegularCentre
  have _ := @Label.RChoice.IsNewBackgroundCentre.field₃_apply_of_notMem
  have _ := @Label.RChoice.IsNewBackgroundCentre.field₂_apply_of_notMem
  -- the fields of the chain on the torus at the parameters one are critical solutions
  -- (prop:parameter-field(i), lem:term-pieces(i))
  have _ := @DomainSeq.paramCubeField_one
  -- there, at real data on a support, they are the background fields of the supports, by the
  -- uniqueness of thm:critical(ii) on the torus (lem:nested-dirichlet, lem:term-pieces(i))
  have _ := @RetainedVariational.LandauCriticalFieldOn.of_rows_eq_zero
  have _ := @exists_uniqueCriticalBall
  have _ := @DomainSeq.paramCubeField_one_eq_complexAxialForm
  have _ := @DomainSeq.IsCriticalAtOnes.paramCubeField_eq_complexAxialForm
  -- so at the new background the first configurations on two domains are restrictions of one
  -- (def:chain-fields, prop:chain-real, lem:term-pieces(i))
  have _ := @Label.RChoice.ChainHyp.criticalField_newWalkSeq
  have _ := @Label.RChoice.ChainHyp.firstField_one_eq_complexAxialForm
  have _ := @Label.RChoice.ChainHyp.exists_firstConfigRestricts
  have _ := @Label.AreSmallOld.firstFieldRows_eq_zero_of_notMem
  have _ := @Label.AreSmallOld.secondFieldRows_eq_zero_of_notMem
  have _ := @Label.thirdFieldRows_eq_zero_of_notMem
  have _ := @Label.AreSmallOld.smoothPairSource_eq_zero_of_notMem
  -- the terms which the components leave behind, assembled from the values of the terms, add up to
  -- the difference of the exponents (def:left-behind, prop:r-local-terms(i))
  have _ := @Label.AreSmallOld.disjoint_bodyCubes
  have _ := @Label.LeftBehindValues.lumped.{0}
  have _ := @Label.LeftBehindValues.IsAtNewBackground.sum_term.{0}
  -- the index domains of the terms which do not vanish are connected after bridging small gaps and
  -- meet the enlarged components (lem:term-pieces(ii), (iv), prop:r-local-terms(i))
  have _ := @Label.LeftBehindValues.HasLocalPieces.connected_and_meetsEnlargement.{0}
  -- the pieces of the terms at the third configuration are local, if the frames and the boundary
  -- fields read the parameters through the fields of the chain (lem:term-pieces(ii), (iii))
  have _ := @Label.AreSmallOld.hasLocalPieces_leftBehindValues.{0, 0}
  have _ := @Label.LeftBehindEntries.readsFields_of_forall_eq.{0, 0}
  have _ := @Label.AreSmallOld.isRegionDefined_bodyRegions
  -- the terms at a pair and at the fields of the term, and the lumped terms (def:left-behind)
  have _ := @Label.LeftBehindPoint.starForms_componentFields.{0}
  have _ := @Label.AreSmallOld.sum_attachedNumber.{0}
  have _ := @Label.AreSmallOld.cellConfig_bodyRegions.{0}
  have _ := @Label.AreSmallOld.wilsonPartOf_eq_innerAction_add.{0, 0}
  have _ := @Label.AreSmallOld.sum_innerAction_add_sum_cubeAction.{0, 0}
  have _ := @Label.AreSmallOld.boxFactor_eq.{0, 0}
  have _ := @Label.AreSmallOld.eq_of_readingSet_subset_bodyCubes.{0}
  have _ := @Label.AreSmallOld.lumpedTerm.{0, 0}
  have _ := @Label.AreSmallOld.sum_leftBehindTerm.{0, 0}
  -- the fields with parameters vanish off the cubes on which they are formed (def:chain-fields)
  have _ := @DomainSeq.paramCubeField_apply_eq_zero
  have _ := @DomainSeq.paramCubeSourceField_apply_eq_zero
  have _ := @ParameterFamilies.framedField_one
  -- the conditions on the fields of the chain can be met (def:chain-fields)
  have _ := @Label.exists_chainFamilies
  -- the fields with parameters read the pairs, and not the frames in which they are formed
  -- (lem:second-entry(i), def:chain-entries(i)), for frames with transformations in G
  have _ := @PairFrame.samePairOn_ofPair
  have _ := @Label.AreSmallOld.firstField_eq_of_samePairOn
  have _ := @Label.AreSmallOld.bodySecondField_eq_of_areBodyFrames
  have _ := @Label.AreSmallOld.exists_areBodyFrames
  have _ := @Label.AreSmallOld.AgreeOnBody.refl
  -- the hypotheses of `wilsonPartOf_congr` hold together at the trivial pair (lem:wilson-part)
  have _ := @Label.AreSmallOld.exists_isBodyDefined_areBodyFrames
  -- the first field of the chain near the boundary of its domain (lem:boundary-field-first)
  have _ := @MinimiserConstants.IsFreeDataConstants.exists_firstField_boundary
  have _ := @Label.AreSmallOld.firstField_boundary_hypotheses_one
  -- the steps of the proof of prop:wilson-terms: the expansion of the action of a moved plaquette
  have _ := @norm_plaquetteActionOn_expMul_sub_le
  -- prop:wilson-terms at a general real field, whose consumer prop:lumped-real is not stated; its
  -- hypotheses on the numbers hold together, and those on the fields hold at the trivial fields
  have _ := @HasSupportMovedMinimiser.exists_wilsonTerms
  -- prop:wilson-terms at the fields of the term, by the case of a general real field, whose
  -- consumer prop:lumped-real is not stated; its hypotheses on the numbers hold together
  have _ := @HasSupportMovedMinimiser.exists_wilsonTerms_of_boxFactor_ne_zero
  have _ := @MinimiserConstants.eventually_exists_wilsonTermsNumbers
  -- and its bound tends to zero with the coupling
  have _ := @AdmissibleConstants.exists_wilsonTermsBound_le
  -- the bound (P2) of its proof, which the proof here does not use
  have _ := @norm_fderiv_actionTerm_expMul_le_of_small
  -- prop:component-integral-complex(i), the change of the Wilson part from the real point
  -- by prop:wilson-local-complex and lem:wilson-tail-complex
  have _ := @eventually_exists_norm_wilsonPart_sub_le
  -- and the bound on the real part at the complex pair, using prop:lumped-real
  have _ := @eventually_exists_re_wilsonPart_le_of_isWilsonPairOver
  -- lem:wilson-configurations, for the numbers of the construction
  have _ := @MinimiserConstants.eventually_exists_hasSupportMovedMinimiser_isWilsonMoveConstants
  -- the centres of its hypotheses exist
  have _ := @HasSupportMovedMinimiser.exists_isWilsonCentreAt
  have _ := @Label.AreSmallOld.IsWilsonCentreAt.exists_isWilsonPartCentreAt
  -- lem:wilson-tail-complex and its limit along the runs, for prop:component-integral-complex
  have _ := @MinimiserConstants.BoxConstants.HasWilsonTailCentreRuns.exists_hasWilsonTailComplexRuns
  have _ := @ParameterConstants.TubeSetting.abs_sub_inv_sq_coupling_le
  have _ := @Label.RChoice.IsWilsonTailComplexTerm.exists_hasWilsonTailAtComplexPairs_bodyDomain
  have _ := @Label.AreSmallOld.HasWilsonTailAtComplexPairs.norm_wilsonTail_sub_le
  -- its first pair can be the real pair over the base, for the comparison in
  -- prop:component-integral-complex
  have _ := @Label.AreSmallOld.isWilsonPairOver_ofConfig_zero
  -- the real links of lem:component-hypotheses(ii) give definedness at the run radius
  have _ := @Label.AreSmallOld.HasRealBodyLinks.areBodyLinksDefined
  -- two of its steps at a regular centre, where the proposition uses the forms at a base in the
  -- domain: (B2), and the part (B1)(iii)
  -- two steps of prop:wilson-local-complex at a regular centre, where its proof uses the forms at a
  -- base in the domain: (B2), and the part (B1)(iii)
  have _ := @HasSupportMovedMinimiser.exists_quadraticTail_action_sub_le
  have _ := @HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_box_le
  -- the second field near the boundary of its domain (lem:boundary-field-second)
  have _ := @Label.AreSmallOld.exists_secondField_boundary_firstConfig
  have _ := @Label.AreSmallOld.secondField_boundary_hypotheses_one
  -- the argument and the frame of the first configuration over the reference field
  -- (lem:first-frame-admissible(i), (ii)), whose admissibility the second field supposes
  have _ := @Label.AreSmallOld.IsFirstConfig.current_frame
  have _ := @Label.AreSmallOld.IsFirstConfig.pairEntry_eq_current
  have _ := @Label.AreSmallOld.IsFirstArgument.movedForm_isMove
  -- the third field near the boundary of its domain (lem:boundary-field-third)
  have _ := @Label.AreSmallOld.exists_unit_thirdField_le
  have _ := @Label.AreSmallOld.thirdField_boundary_hypotheses_one
  -- The three fields at a pair (prop:boundary-fields), the frame and link tests,
  -- and compatibility of the numerical and stage hypotheses.
  have _ := @MinimiserConstants.exists_boundary_fields
  have _ := @BoundaryScale.first_frame_small
  have _ := @BoundaryScale.second_link_small
  have _ := @BoundaryScale.glued_small
  have _ := @BoundaryFieldNumbers.HasScales.eventually_exists
  have _ := @stageFrameBounds_zero
  have _ := @Label.isStageComparison_averages
  -- the statements on a link of a chain (lem:collar-flow, lem:chain-link)
  have _ := @MinimiserConstants.CollarFlow
  have _ := @MinimiserConstants.ChainLink
  have _ := @LocalisedSetting.exists_isBoundaryCutoff
  -- the hypotheses of prop:first-configuration at the trivial field
  have _ := @Label.AreSmallOld.exists_isFirstCentre_isFirstArgument_one
  -- the sequence of the third link (lem:third-sequence)
  have _ := @Label.AreSmallOld.isHoleRefinement_thirdSetting
  -- the second configuration of the chain over a base (prop:second-configuration)
  have _ := @MinimiserConstants.exists_isSecondConfig
  -- the hypotheses of prop:second-configuration at the trivial field
  have _ := @Label.AreSmallOld.exists_isSecondCentre_isSecondArgument_one
  -- the transformations of the two configurations have values in `G^c`, for a connected `G`
  -- (prop:first-configuration, prop:second-configuration)
  have _ := @Label.AreSmallOld.IsFirstConfig.gauge_mem_complexified
  have _ := @Label.AreSmallOld.IsSecondConfig.gauge_mem_complexified
  -- lem:wilson-tail(5): the count in any lower layers needs no comparison of decay and growth.
  have _ := @MinimiserConstants.exists_norm_wilsonCollar_sub_le
  -- With that comparison the outer collar estimate is uniform in the scale.
  have _ := @MinimiserConstants.exists_norm_wilsonCollar_sub_le_pow
  -- the counts of the sites of a component in the units of the localised layers are not bounded in
  -- the order `n` (`lem:wilson-tail`, `cor:label-data-orders`), for which the collar is separate
  have _ := @Label.IsSmallOld.pow_three_le_wilsonCount
  have _ := @Label.IsSmallOld.exists_forall_lt_scaledSiteCount
  have _ := @Label.IsSmallOld.wilsonCount_bodyDomain_le
  -- the cubes outside the inner part of a component (def:left-behind(K4)), the number ω'_T
  have _ := @MinimiserConstants.exists_norm_wilsonBodyOuter_le_pow
  -- the same over the chain of the body, which bounds its number b_out, the data of c₁ on the outer
  -- bonds (def:chain-pair, lem:two-averages), and the case of the trivial field
  have _ := @MinimiserConstants.exists_norm_wilsonBodyOuter_le_of_isRealBodyChain
  have _ := @Label.AreSmallOld.isRealBodyChain_one
  -- the conditions on this chain, derived at a real pair (def:chain-pair)
  have _ := @MinimiserConstants.exists_norm_wilsonBodyOuter_le_of_areBodyLinksReal
  -- the same with the hypotheses of the Wilson tail on the real minimisers
  have _ := @MinimiserConstants.exists_norm_wilsonBodyOuter_le_of_hasWilsonTailAt
  have _ := @Label.AreSmallOld.firstConfig_eq_centredMinimiser
  have _ := @Label.AreSmallOld.secondConfig_eq_centredMinimiser
  have _ := @Label.AreSmallOld.exists_areBodyLinksReal_one
  have _ := @Label.areBodyFormsSmall_zero
  -- these conditions from those of prop:first-configuration and prop:second-configuration, for a
  -- pair with the explicit conditions of def:evaluation-pairs on `𝖻_X^{∼2}`
  have _ := @Label.AreSmallOld.exists_areBodyConfigsReal_of_isSecondArgument
  have _ := @Label.AreSmallOld.AreBodyConfigsReal.areBodyLinksReal
  have _ := @Label.AreSmallOld.IsWilsonPartCentreAt.areBodyCentresRegular
  have _ := @HasSupportMovedMinimiser.exists_fullCentre_and_defined
  -- the bound of the forms at the outer bonds of the links of the body, which lie off `X^{∼1}`, for
  -- the fields of the chain at a real pair (lem:kept-anchors(i)), and the case of the trivial pair
  have _ := @Label.AreSmallOld.AreRealBodyFields.areBodyFormsSmall
  have _ := @Label.AreSmallOld.areRealBodyFields_one
  -- the rest of the list
  have _ := chainAttachments
  -- these fields at the pairs of the constructions: the frames of the first two are constructed
  -- (prop:membership-operation, with lem:argument-admissible(ii) on cubes, reserved for upstream),
  -- for one choice of the numbers, and the hypothesis left is on the frame of the third, which can
  -- be met; then the regular arguments at which these frames and the trivial pair are of one kind
  have _ := @MinimiserConstants.exists_isBodyFieldsBound
  have _ := @MinimiserConstants.exists_areRealBodyFields
  have _ := @Label.AreSmallOld.isRealThirdField_one
  -- the size of `𝐇₁` off `X^{∼1}`, a condition on the pair in lem:component-hypotheses(ii), holds
  -- for the fields of the chain by their decay
  have _ := @AdmissibleConstants.eventually_spacing_mul_norm_bodyThirdField_le
  -- the third field from a regular gauge field on `𝖻_X^{∼1}`, in the frame of any real gauge
  -- transformation (lem:glued-admissible(iii) at a real pair); what is left are the constraint
  -- field and the source, and there are families of the chain with the numerical hypotheses; for
  -- the transformation `1` the frame is the pair itself
  have _ := @Label.AreSmallOld.isRealThirdField_of_mem_regularFields
  -- lem:glued-admissible(i) at a real pair: this gauge field is the second configuration, glued
  -- with the inner one, and it is regular on `𝖻_X^{∼1}`
  have _ := @MinimiserConstants.exists_forall_eventually_chainGluedField_mem_regularFields
  have _ := @DomainSeq.IsRealMinimiser.chainGluedField_eqOnBondsIn
  -- at a real pair the data of all the stages are regular, and the reference data of the box are
  -- near `1` below the scale `n` (lem:label-data-real(i), prop:box-pair(iv))
  have _ := @HasSupportMovedMinimiser.exists_isRealLabelStagesAt_of_isLayerPairRep
  -- the constraint field of the third field at a real pair (eq:third-constraint) is at most the
  -- distance of the data of the label from the averages of this gauge field
  -- (lem:landau-constraint(ii))
  have _ := @Label.exists_thirdFieldRows_le
  -- Compare the last stage with the data on either side of the cut (def:chain-members(i)).
  have _ := @Label.AreSmallOld.isLastStageNear_of_cutSide
  have _ := @Label.isNearAverages_one
  -- for this distance: in a component the last stage and the glued field have nearly the same
  -- averages on the layers of the label (lem:third-link-identity, prop:chain-regular)
  have _ := @Label.AreSmallOld.exists_bondDeviation_averages_chainGluedField_le
  -- away from the collar of `∂𝒲₂` the regularity constant enters with an exponentially small factor
  -- only (lem:two-averages, eq:boundary-smallness)
  have _ := @Label.AreSmallOld.exists_bondDeviation_averages_le_exp_of_isLastStageNear
  -- in the collar the averages of the glued field are `1`; the form for the bonds which are not of
  -- a layer, with a small regularity constant
  have _ := @Label.AreSmallOld.exists_bondDeviation_averages_chainGluedField_one_le
  -- the data of the label are near them through the stages; at a pair the data of the last stage
  -- come from a field which is near the reference data of the box (def:label-data)
  have _ := @Label.AreSmallOld.exists_bondDeviation_realLabelData_averages_chainGluedField_le
  have _ := @Label.IsSmallOld.exists_stageData_of_lastStageData
  -- so the hypotheses on the two minimal problems of the glued field hold at a real pair whose
  -- second configuration is a gauge field with small plaquettes
  have _ := @Label.AreSmallOld.exists_forall_isGluedNear_of_isRealMinimiser
  -- and the constraint field of the body at the glued field is at most a multiple of the distance,
  -- on the bonds of `𝖻_X^{∼1}`, for the data `𝖵^{(0)}[𝐔]` of the body
  have _ := @Label.AreSmallOld.exists_bodyThirdFieldRows_chainGluedField_le
  -- the sharp form: the regularity constant has an exponentially small factor (eq:third-constraint,
  -- eq:boundary-smallness)
  have _ := @Label.AreSmallOld.exists_bodyThirdFieldRows_chainGluedField_le_exp
  have _ := @Label.AreSmallOld.isGluedNear_one
  have _ := @ArgumentNumbers.exists_chainFamilies_admitsSmallArguments
  have _ := @PairFrame.ofPairGauge_one
  have _ := @ArgumentNumbers.exists_supplies
  have _ := @DomainSeq.IsRegularArgument.argumentQuadMix_one
  have _ := @PairOn.pairConfig_frame
  have _ := @DomainSeq.IsRegularArgument.ofCurrent
  have _ := @DomainSeq.IsRegularArgument.trivial
  -- the second field at a real pair, where the first configuration is a regular gauge field: it is
  -- defined in the frame of this field with its current, which is a frame of the first pair
  have _ := @Label.AreSmallOld.isCubeFieldDefined_bodySecond
  have _ := @Label.AreSmallOld.exists_isRealFirstArgument_one
  -- with it the number ω'_T at the real points of the set `𝔈_n(Y; θρ)`, for small couplings
  have _ := @MinimiserConstants.exists_hasWilsonBodyOuterBound_of_isRealThirdField
  -- the condition of the chain on the full configuration, from the Wilson part and at the new
  -- background
  have _ := @Label.AreSmallOld.IsWilsonTailAt.isRegularMinimiser_full
  have _ := @Label.RChoice.ChainHyp.isRegularMinimiser_newBackground
  -- for b_out: the decay of the three fields of the chain away from the treated components, and
  -- its form for the sources of the chain (the proof of lem:kept-anchors(i))
  have _ := @Label.AreSmallOld.unitDecaysFrom_firstField
  have _ := @Label.AreSmallOld.unitDecaysFrom_secondField
  have _ := @Label.AreSmallOld.unitDecaysFrom_thirdField
  have _ := @LocalisedSetting.UnitDecaysFrom.exp_mul_le
  -- the averages and the minimiser in the axial gauge at unitary data (def:average,
  -- thm:background-field)
  have _ := @Scales.IsAverageDefined.mem_unitaryGroup
  have _ := @DomainSeq.IsComplexAxialMinimiserDefined.complexAxialMinimiser_mem
  have _ := @_root_.CoreLean.GaugeGroup.mem_carrier_of_mem_sup_of_mem_unitaryGroup
  -- the objects of the box at a pair are real at real averages, and F^d is holomorphic
  -- (def:box-pair)
  have _ := @CubeTestParams.IsBoxPairDefined.boxPairReference_mem_unitaryGroup
  have _ := @CubeTestParams.IsBoxFieldDefined.analyticAt_boxPairTransform.{0}
  have _ := @CubeTestParams.IsBoxFieldDefined.boxPairTransform_mem
  -- the clauses h = h₀ = v of prop:second-configuration(iv)
  have _ := @Label.secondTransform_of_mem
  have _ := @Label.AreSmallOld.secondReference_of_mem
  -- the numbers of the centres can be small (thm:minimiser, thm:background-field)
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_a₀v_le
  have _ := @Label.AreSmallOld.IsFirstCentre.shrink
  have _ := @FlowNumbers.shrink_radius_pos
  -- a transformation with given values at points of a scale (lem:twist-interpolation)
  have _ := @Scales.twistInterpolation_apply_self
  have _ := @twistInterpolation_eq_zero
  have _ := @twistInterpolation_mem_lieC
  have _ := @twistInterpolation_mem_lie
  have _ := @Scales.hasTwistBoundsOn_twistInterpolation
  -- prop:chain-membership(i), for the backgroundIn clause of def:density(v). This uses
  -- eventually_hasExplicitConditions_background at half radius and prop:membership-background.
  -- The layer gauges and current and membership in the minimiser class are still inputs.
  have _ := @Label.boundarySupport_mem_domainSites
  have _ := @ParameterConstants.ChainRunSetting.eventually_isConstructionPair_background
  -- the explicit conditions for the twisted pairs (lem:membership-twist)
  have _ := @analyticAt_twistField.{0}
  have _ := @IsLayerPairRep.twistField_spec
  have _ := @IsLayerPairRep.pow_mul_norm_gaugeDefect_le
  have _ := @IsLayerPairRep.twist
  have _ := @IsLayerPairRep.twist_of_forall_mem
  -- the transformation of a rotation at the anchors (prop:lumped-rotations(i))
  have _ := @HasLayerGauges.exists_isSmallGaugeOn_pointBall
  have _ := @_root_.CoreLean.GaugeGroup.exists_isExponentRadius
  have _ := @Scales.expU_rotationTwist_apply_self
  have _ := @Scales.rotationTwist_eq_zero
  have _ := @Scales.expU_rotationTwist_mem
  have _ := @analyticAt_invExponent_of_analyticAt.{0, 0}
  have _ := @Scales.analyticAt_rotationTwist_of_analyticAt.{0}
  have _ := @Scales.analyticAt_expU_rotationTwist_of_analyticAt.{0}
  -- the transform of a pair by a rotation is a twisted pair (prop:lumped-rotations(ii))
  have _ := @IsLayerPairRep.exists_isRotationSetting
  have _ := @IsRotationSetting.gauge_mem_scaledConstructionPairs_of_baseCurrent
  -- For a parent in the small set, lem:base-current(ii) supplies the base current.
  have _ := @IsRotationSetting.gauge_mem_scaledConstructionPairs
  -- The logarithm gives the field of the move if that of the parent is small, as it is by
  -- lem:factor-field(ii) for its radii.
  have _ := @IsRotationSetting.gauge_mem_scaledConstructionPairs_of_norm_le
  have _ := @IsRotationSetting.gauge_mem_scaledConstructionPairs_of_isValidForFactorField
  -- The same real point along the rotations of prop:lumped-rotations(ii).
  have _ := @IsRotationSetting.hasRealPoint
  have _ := @IsRotationSetting.hasRealPoint_of_isValidForFactorField
  have _ := @IsRotationSetting.isReal_gauge
  -- Along a family of pairs and rotations, with the gauges at the anchors which the fixed gauge
  -- field gives, the transforms form a family (prop:lumped-rotations(iv), first clause).
  have _ := @HasLayerGauges.exists_isRotationSetting
  have _ := @IsConstructionFamily.rotate.{0}
  have _ := @IsConstructionFamily.rotate_of_isRoot.{0}
  have _ := @IsConstructionFamily.rotate_movedFormOn.{0}
  -- The bound of the field of the move of a pair, whose case `i = 0` is the hypothesis of the last
  -- two (lem:factor-field(ii), eq:factor-field).
  have _ := @StepNumbers.IsAdmissible.isFactorField_factorField.{0}
  have _ := @IsConstructionPair.exists_isFormationFields
  have _ := @IsConstructionPair.moveField_bound
  have _ := @IsConstructionPair.spacing_zero_mul_norm_moveField_le
  have _ := @StepNumbers.IsAdmissible.isValidForFactorField
  have _ := @EvaluationRadii.IsConstant.isValidForFactorField
  have _ := @IsConstructionFamily.rotate_of_isValidForFactorField.{0}
  -- lem:base-current(iii) with the logarithm supplied by lem:factor-field(ii).
  have _ := @EvaluationRadii.IsValidForFactorField.isValidForBaseCurrent
  have _ := @PairOn.IsStep.mem_constructionPairs_of_isValidForFactorField
  have _ := @PairOn.IsStep.scaled_iff_of_isValidForFactorField
  have _ := @PairOn.IsStep.mem_scaledConstructionPairs_of_isValidForFactorField
  -- The change of the background, for lem:second-pair-frame, lem:frame-admissible and
  -- prop:third-pair(iv): the forms of a second entry, their numbers, and the norms of a form.
  have _ := @SecondEntryForms.IsOfUnitSizeOn.withConfig
  have _ := @SecondEntryForms.IsOfUnitSizeOn.withConfig_symm
  have _ := @unitNorm_expMul_le
  have _ := @unitNorm_le_expMul
  have _ := @sq_mul_abs_gradIncrement_expMul_sub_le
  -- The numbers in the units of the sites and on the layers.
  have _ := @SecondEntryForms.isOfUnitSizeOn_iff_forall_layerOf
  -- The pair of the second configuration in its frame, lem:second-pair-frame: the function θ_♭, the
  -- gauge field U' and the form 𝔞''.
  have _ := @IsHoleCutoff.isSiteCutoff
  have _ := @Label.AreSmallOld.exists_isSiteCutoff_chainNbhd
  have _ := @Label.secondFrameGauge_eq_one
  have _ := @Label.AreSmallOld.secondFrameField_eq
  have _ := @Label.AreSmallOld.unitNorm_secondFrameForm_le_of_isCollarFlow
  -- The lemma, (i)–(iii) with one constant.
  have _ := @Label.AreSmallOld.exists_isSecondPairFrame
  -- The source of the third field: lem:cut-source-size under its suppositions, and at the pair 𝒫₂
  -- of def:chain-fields.  The proofs use the forms of 𝔧', their sizes and the bound of the lifts.
  have _ := @Label.exists_decaysFrom_cutSource
  have _ := @Label.exists_decaysFrom_cubeForce_smoothPairSource
  -- The source term in any frame is that at the pair of the frame, with 𝔧'.
  have _ := @PairFrame.IsBoundedOn.norm_mul_norm_inv_le
  have _ := @Label.AreSmallOld.IsSourceFrame.cubeForce_pairSource_self
  -- The terms of G̃ read a source through its current, prop:parameter-field(i), (viii).
  have _ := @Label.exists_chainFamilies_readsCurrent
  -- The five numbers of forms with a cut-off function, in the units of the sites.
  have _ := @SecondEntryForms.IsOfUnitSizeOn.cutoff
  -- The first part of 𝔧' near the surface.
  have _ := @IsSurfaceMove.isFormOf_ofSurfaceMove
  have _ := @IsSurfaceMove.isOfSizeOn
  -- The parts of 𝔧' with the function θ, and their five numbers.
  have _ := @Label.AreSmallOld.isFormOf_surfaceSource
  have _ := @Label.AreSmallOld.isOfUnitSizeOn_surfaceSource
  have _ := @Label.IsChainCut.surfaceSource_eq_zero
  -- The averages and their transpose in the last part of 𝔧'.
  have _ := @SequenceOperators.exists_retainedAverageLocalBounds
  have _ := @SequenceOperators.norm_QseqStar_apply_le
  have _ := @Label.exists_isOfUnitSizeOn_pairSource_zero
  -- The forms of 𝔧' over the configuration of the pair, and their size.
  have _ := @Label.AreSmallOld.secondEntry_cutSourceForms
  have _ := @Label.exists_isOfUnitSizeOn_cutSourceForms
  have _ := @Label.AreSmallOld.cutSourceForms_eq_zero
  -- The suppositions (b), (c) of the lemma from lem:second-pair-frame.
  have _ := @Label.AreSmallOld.isGField_surfaceField
  have _ := @Label.AreSmallOld.IsSecondPairFrame.isCutSourceData
  -- The plain chain (def:plain-chain): its three configurations at the new background are the
  -- restrictions of `U_n`, which with `1` is a frame of each; its first configuration against c₃.
  have _ := @Label.RChoice.ChainHyp.exists_isPlainChainOf_newBackground
  have _ := @Label.AreSmallOld.IsPlainChainOf.isFrame
  have _ := @Label.AreSmallOld.firstConfig_eq_plainFirst
  -- The two moved minimisers of lem:chain-far, the estimate at a link and its relative product.
  have _ := @RetainedVariational.RetainedSupportedInnerBackgroundAt.hasBackgroundDerivativeBounds
  have _ := @RetainedVariational.HasBackgroundDerivativeBounds.holderNorm_sub_le
  have _ := @DomainSeq.unitNorm_backgroundForm_sub_le
  have _ := @DomainSeq.retainedComparisonMoment_le_of_supported
  have _ := @DomainSeq.exists_norm_moveGauge_mul_inv_sub_one_le
  have _ := @DomainSeq.gaugedMove_eq_gauge_linkDifferenceForm
  have _ := @DomainSeq.unitNorm_linkDifferenceForm_add_le
  have _ := @DomainSeq.analyticAt_linkDifferenceForm.{0}
  have _ := @DomainSeq.linkDifferenceForm_mem_lie
  -- The outer rows in the recursion of lem:chain-far.
  have _ := @DomainSeq.exists_outerAverageChart
  have _ := @DomainSeq.HasOuterAverageChart.norm_bondRows_sub_le
  -- The recursion of lem:chain-far and the pointwise input from a moved minimiser.
  have _ := @ChainFar.three_links
  have _ := @ChainFar.holderNorm_sub_le_of_decay
  have _ := @DomainSeq.exists_linkError_le
  have _ := @ChainFar.isStep_zero
  have _ := @ChainFar.Source.ofSeq
  -- The two third configurations (eq:chain-far-configuration), including their dependence
  -- on the logarithmic rows at a common base.
  have _ := @Label.AreSmallOld.chainFarConfiguration
  have _ := @DomainSeq.IsSupportBackgroundBase.exists_analyticAt_linkDifferenceForm
  have _ := @DomainSeq.IsSupportBackgroundBase.linkDifferenceForm_real
  -- The frame of the plain chain (eq:chain-far, eq:chain-far-bound).
  have _ := @ChainFar.frame
  have _ := @ChainFar.frame_bound
  have _ := @ChainFar.cutoff_holder
  have _ := @ChainFar.cutoff_zero
  have _ := @ChainFar.unitHolder_le_of_decay
  -- At a common inner chart of a localised link (eq:background-derivative).
  have _ := @ChainFar.exists_linkError_of_inner
  have _ := @ChainFar.last_link
  have _ := @ChainFar.isStep_equal
  have _ := @ChainFar.outerPatch_one
  have _ := @DomainSeq.outerDataConst_pos
  -- The third configuration in the gauge of its argument (lem:argument-gauge): ĉ₁ = W₁^{r̂}, the
  -- values and holomorphy of u for (i), the axial case (iii) and covariance on charts for (iv).
  have _ := @DomainSeq.argumentConfig_gauge_right
  have _ := @DomainSeq.argumentGauge_mem
  have _ := @DomainSeq.analyticAt_argumentGauge.{0}
  have _ := @DomainSeq.axialOnBlock_gauge_argumentGauge
  have _ := @DomainSeq.argumentConfig_eq_of_axialOnBlock
  have _ := @DomainSeq.argumentConfig_gauge
  -- The estimate of r̂ in (i), (ii), its hypotheses at the data without sources, and the last step
  -- of lem:component-rotation.
  have _ := @DomainSeq.exists_anchorBound_argumentRotation
  have _ := @DomainSeq.isFrameNearArgument_of_axialOnBlock
  have _ := @adBound_list_prod_of_room
  -- The transformation k₂ next to 𝒲₂, and the suppositions of the lemma at the trivial pair.
  have _ := @Label.AreSmallOld.secondGauge_eq_secondFrameGauge
  have _ := @Label.exists_isCutSourceData_isSourceFrame_one
  -- The estimate ‖Q^{pl}𝓛⁰ - 1‖ ≤ Cr(t/R)² of the lift at one scale.
  have _ := @RelativeAverage.exists_norm_faceMean_sub_le_of_isNearConstantOn
  -- The second link at a real pair: 𝐇₂ is the function at the pair of its frame, and
  -- lem:boundary-field-second holds for it.
  have _ := @PairFrame.ofPairGauge_current
  have _ := @DomainSeq.paramCubeField_mem_lieC
  have _ := @LocalisedSetting.DecaysNearBoundary.unitNormOn_boundarySites_le
  have _ := @Label.AreSmallOld.secondField_ofPairGauge_eq
  have _ := @Label.AreSmallOld.exists_secondField_ofPair_decaysNearBoundary
  -- The hypotheses of prop:second-configuration at a real pair, with ς = 2ς₃.
  have _ := @Label.AreSmallOld.isRealSecondBase_one
  have _ := @MinimiserConstants.exists_isSecondArgument_of_isRealSecondBase
  -- prop:first-configuration as printed, and the first configuration of the body as a function.
  have _ := @MinimiserConstants.IsFreeDataConstants.exists_isFirstConfig
  have _ := @MinimiserConstants.exists_isFirstMap
  -- lem:component-hypotheses(ii): the conditions on the arguments of a real pair, from its base.
  have _ := @LocalisationWalkConstants.eventually_boundaryRoom_le
  -- The bound of ω'_T (prop:lumped-real) uses the glued frame (lem:boundary-field-third)
  -- and definedness of the third configuration from the centre estimates (lem:third-exists).
  have _ := @MinimiserConstants.exists_hasWilsonBodyOuterBound_of_realBases
  -- lem:root-base, lem:layer-base and lem:layer-representative at one choice of the constants,
  -- which is made before the scales, the labels, the domains and the data.
  have _ := @MinimiserConstants.eventually_exists_isLayerConstants
  have _ := @MinimiserConstants.eventually_exists_forall_isLayerConstants
  have _ := @MinimiserConstants.IsLayerConstants.mono
  have _ := @MinimiserConstants.IsLayerConstants.transport
  have _ := @MinimiserConstants.IsLayerConstants.layerBaseThreshold_pos
  have _ := @MinimiserConstants.IsLayerConstants.root_base
  have _ := @MinimiserConstants.IsLayerConstants.layer_base
  have _ := @MinimiserConstants.IsLayerConstants.layer_base_of_history
  have _ := @MinimiserConstants.IsLayerConstants.layer_representative
  -- lem:layer-base, last statement, with no hypothesis on the background: the background of a label
  -- is critical and in the axial gauge, by prop:history-regular(i).
  have _ := @HistoryNumbers.HistoryRegular.isCritical_backgroundField
  have _ := @HistoryNumbers.HistoryRegular.isAxialGauge_backgroundField
  have _ := @MinimiserConstants.IsLayerConstants.layer_base_of_historyRegular
  -- One choice of the numbers for the chain, for its bases and for the run.
  have _ := @MinimiserConstants.eventually_exists_isChainCentreNumbers_hasLayerConstants
  have _ := @ZeroCouplingSetting.exists_eventually_chainLayerRunConstants
  -- lem:root-base and lem:layer-base along the runs, for small γ.
  have _ := @PreCouplingConstants.eventually_hasLayerConstants
  have _ := @ParameterConstants.TubeSetting.HasLayerConstants.root_base
  have _ := @ParameterConstants.TubeSetting.HasLayerConstants.layer_base
  have _ := @ParameterConstants.TubeSetting.HasLayerConstants.layer_base_of_history
  -- lem:layer-representative at the backgrounds of data with a history, and along the runs.
  have _ := @IsRegularData.averages_extend_background
  have _ := @DomainSeq.mem_layerPolydiscC_of_layerwise
  have _ := @MinimiserConstants.IsLayerConstants.layer_representative_of_historyRegular
  have _ := @PreCouplingConstants.eventually_hasLayerRepresentativeNumbers
  have _ := @ParameterConstants.TubeSetting.HasLayerConstants.layer_representative
  have _ := @ParameterConstants.TubeSetting.HasLayerConstants.layer_representative_of_history
  have _ :=
    @ParameterConstants.TubeSetting.HasLayerConstants.layer_representative_of_history_layerwise
  -- lem:frame-base: the configurations of lem:collar-flow, for a holomorphic family of data with
  -- real points, are a link family; the open balls and star-shaped sets of rows have real points.
  have _ := @hasRealPoints_ball_lieC.{0}
  have _ := @IsOpen.hasRealPoints_self.{0}
  have _ := @LocalisedSetting.IsCollarFlowMap.exists_isLinkFamily
  -- lem:frame-base(ii), (iii) with the condition of the Core on the numbers of the data.
  have _ := @MinimiserConstants.eventually_isFrameNumbers
  have _ := @LocalisedSetting.exists_isFrameBase
  have _ := @LocalisedSetting.IsFrameBase.norm_gauge_sub_one_le_of_unitNorm_le.{0}
  -- the same for the links of the chain: the data of lem:chain-link, at the first and the second
  -- link.
  have _ := @LocalisedSetting.IsChainLinkMap.isFlowFamily
  have _ := @Label.AreSmallOld.isChainLinkFamily_firstLinkArgument
  have _ := @Label.AreSmallOld.isChainLinkFamily_secondPairArgument
  -- lem:frame-base at the links and its iteration in prop:membership-through.
  have _ := @LocalisedSetting.IsChainBaseAt.exists_isFrameBaseInput
  have _ := @MinimiserConstants.exists_isFrameBase_firstLink
  have _ := @MinimiserConstants.exists_isFrameBase_secondLink
  have _ := @Label.AreSmallOld.isFrameSetting_of_chain
  have _ := @LocalisedSetting.exists_isFrameBase_over_frame
  -- lem:kept-anchors(ii): k₁(y) = g₃(y)⁻¹g₂(y)⁻¹g₁(y)⁻¹ away from the treated components.
  have _ := @Label.AreSmallOld.thirdGauge_eq
  -- eq:chain-sources: the sum 𝔑 bounds the data of each of the three links of a chain, and with
  -- it their sources n_𝒜 + e_E (prop:chain-excess, "The sources of the links").
  have _ := @LocalisedSetting.IsChainLink.source_le
  have _ := @Label.AreSmallOld.isSourceMajorant_firstSetting
  have _ := @Label.AreSmallOld.isSourceMajorant_secondSetting
  have _ := @Label.AreSmallOld.isSourceMajorant_thirdSetting
  -- lem:kept-anchors(ii), the bound: ‖k₁(y)^{±1} − 1‖ ≤ K_a 𝔫₁(y).
  have _ := @Label.AreSmallOld.anchorBound_thirdGauge
  -- The cut-offs χ_i of def:chain-entries with their second differences, and the number C_χ of
  -- the proof of lem:kept-anchors(i).
  have _ := @exists_isLayerCutoff
  have _ := @IsLayerCutoff.isBoundaryCutoff
  have _ := @LocalisedSetting.unit_scaleForm_le
  -- The supports of 𝒜°, 𝒜°₁, and E°_i lie in 𝒵 (the proof of lem:kept-anchors(i)).
  have _ := @Label.AreSmallOld.centre_mem_treatedRegion_of_firstExponent_ne_zero
  have _ := @Label.AreSmallOld.IsSecondSource.unit_inner_eq_zero
  have _ := @Label.AreSmallOld.IsSecondSource.centre_mem_treatedRegion
  have _ := @Label.AreSmallOld.IsThirdSourceSupport.unit_inner_eq_zero
  have _ := @Label.AreSmallOld.IsThirdSourceSupport.centre_mem_treatedRegion
  -- lem:kept-anchors(i): 𝔑(x) ≤ n'_𝔄(x) + K_𝒵 e^{-½δ'd(x, 𝒵)}, with the decay of the three fields
  -- in the settings of the links.
  have _ := @Label.AreSmallOld.unitDecaysFrom_firstSetting
  have _ := @Label.AreSmallOld.unitDecaysFrom_secondSetting
  have _ := @Label.AreSmallOld.unitDecaysFrom_thirdSetting
  have _ := @Label.AreSmallOld.chainSource_le_moveSource_add
  -- lem:anchor-reaction, the first statement, from the two parts of lem:kept-anchors and the
  -- profile of the layers (lem:move-sources(i)).
  have _ := @DomainSeq.exp_mul_le_of_profile
  have _ := @Label.AreSmallOld.nearChainSource_le_of_anchorMove
  have _ := @Label.AreSmallOld.anchorBound_of_anchorMove
  -- lem:anchor-reaction, the statement about the frame of the plain chain, with its sources.
  have _ := @Label.AreSmallOld.anchorBound_plainGauge_of_anchorMove
  -- lem:anchor-reaction, the last statement, and eq:anchor-reaction-room for small couplings.
  have _ := @Label.AreSmallOld.anchorBound_of_anchorMove_of_room
  have _ := @AdmissibleConstants.eventually_anchorReactionRoom
  -- prop:chain-excess, the bounds eq:chain-excess: W₁ = e^{ia₀𝔡}𝐔 with N(𝔡; x) ≤ C₂₉ 𝔫₁(x), and
  -- the plaquettes of W₁ against those of 𝐔.
  have _ := @Label.AreSmallOld.chain_excess
  -- The field of a link as the logarithm of its product (lem:chain-link, lem:product), a condition
  -- of the next two statements.
  have _ := @LocalisedSetting.isLogMove_movedForm
  -- eq:link-field-holder for the three links, and S_i ≤ C𝔑 with the moduli of the first
  -- differences (the proof of prop:chain-excess, "The sources of the links").
  have _ := @Label.AreSmallOld.chain_linkSource_le
  -- eq:chain-entry: J(W₁) = J(W₀) + D^*_U K₁ + p₁ with the bounds eq:entry-bounds by C₂₉ 𝔫₁(x).
  have _ := @Label.AreSmallOld.chain_entry
  -- def:chain-pair, def:chain-entries: the links at a pair, with the two configurations of
  -- prop:first-configuration and prop:second-configuration, form a chain with every third link.
  have _ := @MinimiserConstants.exists_isBasedLinkChain
  -- prop:third-configuration, eq:third-smallness with no component in Y₁.
  have _ := @Label.AreSmallOld.IsSecondConfig.isBasedLinkChain_of_componentsIn_eq_empty
  have _ := @Label.AreSmallOld.thirdAverageRadius_pos
  have _ := @Label.AreSmallOld.IsSecondConfig.isFrame_thirdConfig_of_componentsIn_eq_empty
  -- def:plain-chain, eq:link: the frames of the three plain minimisers.
  have _ := @Label.AreSmallOld.IsLinkChain.isFrame_plainFirst
  have _ := @Label.AreSmallOld.IsLinkChain.isFrame_plainSecond
  have _ := @Label.AreSmallOld.IsLinkChain.isFrame_plainThird_of_componentsIn_eq_empty
  have _ := @Label.AreSmallOld.IsPlainChainOf.agreeOnInner
  -- prop:third-configuration (i)–(iii), eq:third-objects and eq:third-smallness.
  have _ := @Label.AreSmallOld.isThirdSourceSupport_thirdData
  have _ := @Label.AreSmallOld.IsStageFrameBounds.unitNorm_thirdInner_le
  have _ := @Label.AreSmallOld.unitNorm_add_unitHolder_thirdInner_stage_le
  have _ := @Label.AreSmallOld.unitNorm_add_unitHolder_thirdInner_surface_le
  have _ := @Label.AreSmallOld.norm_thirdExponent_box_le
  have _ := @Label.AreSmallOld.thirdTransform_factor
  have _ := @Label.AreSmallOld.norm_thirdError_le
  have _ := @Label.AreSmallOld.isLinkArgument_thirdData
  have _ := @Label.AreSmallOld.isStageFrameBounds_zero
  -- the data of the boxes: the rows of the third link vanish at W_h^{~1}, with the bound of b°.
  have _ := @MinimiserConstants.IsBoxPairConstants.isInsideDatum_centredRows
  -- the same for c_1^r: its averages on the layers of the box, with the bound of b°_r.
  have _ := @exists_isThirdRealConfig_thirdLink
  -- lem:third-exists: the data and the averages of c_1^r are regular.
  have _ := @Label.AreSmallOld.exists_isRegularData_bodyCentre_of_plaqDevLE
  have _ := @Label.AreSmallOld.isRegularData_averages_thirdLink
  -- lem:third-exists on the body of a component, and an example with trivial data.
  have _ := @MinimiserConstants.exists_hasThirdHypotheses
  have _ := @Label.AreSmallOld.exists_isThirdRealConfig_isInsideDatum_one
  -- lem:component-cost and cor:component-integral at real readings of def:left-behind.
  have _ := @Label.IsSmallOld.exists_eventually_realComponentIntegral_le
  -- prop:lumped-real on those readings, using the local part and lem:wilson-tail.
  have _ := @Label.ComponentEvaluation.eventually_hasRealLumpedBounds
  -- lem:third-exists: the second configuration of the centre has small plaquettes.
  have _ := @Label.AreSmallOld.exists_areBodyConfigsReal_base
  -- lem:third-exists at a pair: the moves of the averages and of the data of the label.
  have _ := @MinimiserConstants.exists_hasThirdHypotheses_at_pair
  -- lem:third-exists at a complex pair.
  have _ := @MinimiserConstants.exists_hasThirdHypotheses_at_complexPair
  -- prop:lower-scale-chain, case (a): the bases over regular fields and at the backgrounds.
  have _ := @exists_baseRead_of_move_regularField.{0}
  have _ := @IsConstructionPair.eqOnInterior_ofCurrent.{0}
  have _ := @exists_eventually_baseRead_background
  -- lem:sets-in-spaces, part (a): the gauges of the boxes of a pair space over a regular field.
  have _ := @GField.isRegularOn_of_mem_regularFields
  have _ := @exists_hasGaugeOn_box
  -- lem:sets-in-spaces: the gauges and the derived charts over the fields of 𝔘_W(α).
  have _ := @exists_hasLowerRegularGauges_of_mem_regularFields
  -- prop:lower-scale-chain, lem:sets-in-spaces: the regular part of a cell at the backgrounds.
  have _ := @exists_eventually_mem_lowerRegular_background
  -- prop:lower-scale-chain, case (a): the gauge of a cell for the base of a minimiser root.
  have _ := @exists_hasCurrentGauge_minimiserRoot
  have _ := @TermArgument.baseRead_of_move_eqOnInterior.{0}
  -- lem:base-smooth: the bounds of a move from eq:background-bounds, and in a larger unit.
  have _ := @BaseSmooth.move_of_hasFormBounds
  have _ := @BaseSmooth.Move.mul_unit
  -- prop:lower-scale-chain, case (a): the readings at the minimiser roots and at those of the runs.
  have _ := @exists_baseRead_minimiserRoot_zero.{0}
  have _ := @exists_eventually_baseRead_minimiserRoot_tubeRadii.{0}
  -- prop:lower-scale-chain, lem:sets-in-spaces: the regular part of a cell at the minimiser roots
  -- of the runs and at the backgrounds, with the radii of the tube.
  have _ := @exists_eventually_mem_lowerRegular_minimiserRoot_tubeRadii.{0}
  have _ := @exists_eventually_mem_lowerRegular_background_tubeRadii
  -- prop:lower-scale-chain, the interior terms: (E2) and the readings over the backgrounds.
  have _ := @ParameterConstants.ChainRunSetting.eventually_mem_lowerSecond_background.{0}
  -- prop:lower-scale-chain, the second family: (E2) and the readings at the minimiser roots of the
  -- runs and at the backgrounds, from the gauges of the boxes.
  have _ := @exists_eventually_mem_lowerSecond_minimiserRoot.{0}
  have _ := @exists_eventually_mem_lowerSecond_background.{0}
  -- prop:lower-scale-chain: the inputs `LowerScalePairs` at the minimiser roots of the runs, up to
  -- the holomorphic families of the second family, and the backgrounds as roots.
  have _ := @exists_eventually_lowerScalePairs_minimiserRoot.{0}
  have _ := @ParameterConstants.ChainRunSetting.eventually_isRootRead_background.{0}
  have _ := @Label.Formation.cellRootSites_subset_support
  -- cor:sets-second-family, lem:sets-in-spaces: the pairs on an interior domain in the sets of the
  -- second family.
  have _ := @exists_joined_mem_derivedOver
  -- lem:trivial-coordinates(i), prop:lower-scale-chain: the pairs of the coordinates there.
  have _ := @exists_quint_mem_derivedOver
  -- prop:lower-scale-chain, def:derived-terms(i): the families of the coordinates in the classes
  -- of a frame, and the pairs of the lower scales there.
  have _ := @exists_isTrivialCoordinateFamily
  have _ := @exists_mixedSecondFineFamilies_iff.{0}
  have _ := @exists_lowerScalePairs_identity.{0}
  -- lem:minimiser-moves, prop:lower-scale-chain: the moves of the real roots in the classes of a
  -- frame, and the lower-scale reading for arguments in these classes.
  have _ := @exists_ofCurrent_move_mem_derived
  have _ := @TermAction.LowerScalePairs.lowerScaleReading_of_mem.{0}
  -- prop:lower-scale-chain: the list goes on in `Proof/ComponentAttachmentsLower.lean`.
  have _ := lowerScaleAttachments
  trivial

end CoreLean.WilsonLoop
