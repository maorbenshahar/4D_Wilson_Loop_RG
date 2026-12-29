module

public import CoreLean.WilsonLoop.Core.ArgumentRotation
public import CoreLean.WilsonLoop.Core.BoundaryFieldsInputsFirst
public import CoreLean.WilsonLoop.Core.BoundaryFieldsInputsFrame
public import CoreLean.WilsonLoop.Core.BoundaryFieldsInputsProfile
public import CoreLean.WilsonLoop.Core.BoundaryFieldsInputsSecond
public import CoreLean.WilsonLoop.Core.ChainBaseGauge
public import CoreLean.WilsonLoop.Core.LinkProductsFar
public import CoreLean.WilsonLoop.Core.LinkRepairMoves
public import CoreLean.WilsonLoop.Core.LinkRepairNumbers
public import CoreLean.WilsonLoop.Core.LinkRepairNumbersTrivial
public import CoreLean.WilsonLoop.Core.LinkRepairTrivial
public import CoreLean.WilsonLoop.Core.PlainChain
public import CoreLean.WilsonLoop.Core.ThirdExistsDomains
public import CoreLean.WilsonLoop.Core.ThirdExistsDomainsBase
public import CoreLean.WilsonLoop.Core.WilsonPartComplexSmall
public import CoreLean.WilsonLoop.Core.ChainSharedInputsExterior
public import CoreLean.WilsonLoop.Core.ChainSharedInputsSources
public import CoreLean.WilsonLoop.Core.ChainSharedInputsFields
public import CoreLean.WilsonLoop.Core.ChainSharedInputsPlain
public import CoreLean.WilsonLoop.Core.ChainPieceLocality
public import CoreLean.WilsonLoop.Core.CubeFieldLocality
public import CoreLean.WilsonLoop.Core.FieldReachedComponents
public import CoreLean.WilsonLoop.Core.LabelTermSets
public import CoreLean.WilsonLoop.Core.LeftBehind
public import CoreLean.WilsonLoop.Core.LeftBehindAssembly
public import CoreLean.WilsonLoop.Core.LeftBehindKinds
public import CoreLean.WilsonLoop.Core.LeftBehindKindsPieces
public import CoreLean.WilsonLoop.Core.LeftBehindKindsTrivial
public import CoreLean.WilsonLoop.Core.LeftBehindPairs
public import CoreLean.WilsonLoop.Core.LeftBehindPairsPieces
public import CoreLean.WilsonLoop.Core.LeftBehindPairsRotation
public import CoreLean.WilsonLoop.Core.PieceChain
public import CoreLean.WilsonLoop.Core.PieceConnected
public import CoreLean.WilsonLoop.Core.PieceSum
public import CoreLean.WilsonLoop.Core.RealThirdFieldOfBase
public import CoreLean.WilsonLoop.Core.ThirdPairBaseBounds
public import CoreLean.WilsonLoop.Core.ThirdPairBaseCentres
public import CoreLean.WilsonLoop.Core.ThirdPairBaseChain
public import CoreLean.WilsonLoop.Core.ThirdPairBaseChainNumbers
public import CoreLean.WilsonLoop.Core.ThirdPairBaseFamily
public import CoreLean.WilsonLoop.Core.ThirdPairBaseFamilyLabel
public import CoreLean.WilsonLoop.Core.ThirdPairBaseFamilyTrivial
public import CoreLean.WilsonLoop.Core.ThirdPairBaseFiner
public import CoreLean.WilsonLoop.Core.ThirdPairBaseFinerGauges
public import CoreLean.WilsonLoop.Core.ThirdPairBaseSites
public import CoreLean.WilsonLoop.Core.ThroughConditionsSmall
public import CoreLean.WilsonLoop.Proof.RGInductionImports
public import CoreLean.WilsonLoop.Proof.RunBackgroundConditions
public import CoreLean.WilsonLoop.Proof.LeftBehindKindsRadius

/-!
# Results on the links of the chain and on the third pair which wait for a later step

`CoreLean.WilsonLoop.chainAttachments` is the third part of `CoreLean.WilsonLoop.coreAttachments`
(`Proof/CoreAttachments.lean`), after `CoreLean.WilsonLoop.componentAttachments`, which cites it.

A result leaves the list when a cited result or a stated step uses it.  The theorem itself says
nothing.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

/-- **Bookkeeping**: the results on the chain at a pair which no stated step of the RG induction
uses yet.  See the module docstring. -/
theorem chainAttachments : True := by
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
  -- The third configuration as one pair (prop:third-pair).  The function χ_♯ with three bounds.
  have _ := @exists_isSmoothCutoff
  have _ := @IsSmoothCutoff.isUnitCutoff
  have _ := @IsSmoothCutoff.isSiteCutoff
  have _ := @IsSmoothCutoff.abs_second_diff_sub_le
  -- R = c₁^t, U_R, A'' and 𝕁_R = J(R) = Ad_t 𝕁₁, and U_R is a gauge field.
  have _ := @ThirdPairData.config_gauge_inv
  have _ := @ThirdPairData.current_config
  have _ := @ThirdPairData.pair_eq_gauge
  have _ := @ThirdPairData.isGField_gaugeField
  have _ := @ThirdPairData.expU_form_mul_gaugeField
  -- The data at the treated components of a label; prop:third-pair(i), (ii), and U_R = e^{ia₀A_R}.
  have _ := @Label.exists_isThirdPairData
  have _ := @Label.IsThirdPairData.gauge_eq_nearGauge_inv
  have _ := @Label.IsThirdPairData.eq_frame_of_far
  have _ := @Label.IsThirdPairNear.config_eq_expU
  have _ := @Label.IsThirdPairNear.gaugeField_eq_expU
  have _ := @Label.IsThirdPairNear.gaugeField_eq_expU_gaugeForm
  -- Functions with bounds in a unit, and their images under analytic maps.
  have _ := @isSecondOrderOn_of_analyticOnNhd.{0, 0}
  have _ := @exists_isSecondOrderOn_scaled.{0, 0, 0}
  have _ := @IsUnitFunctionAt.comp.{0, 0}
  have _ := @IsUnitFunctionAt.prodMk.{0, 0}
  have _ := @IsUnitFunctionAt.add.{0}
  have _ := @IsUnitFunctionAt.smul.{0}
  -- The field between two gauges (eq:third-zone-field).
  have _ := @exists_isUnitFunctionAt_zoneField
  have _ := @IsUnitBoundAt.isUnitFunctionAt
  have _ := @isUnitBoundAt_one_of_isUnitFunctionAt
  have _ := @IsUnitBoundAt.add
  -- The fields T°, A_R, T'' and A'' of prop:third-pair(iii) near one site.
  have _ := @IsBoxFrame.of_le_unit
  have _ := @IsBoxFrame.isUnitBoundAt_form_one
  have _ := @IsBoxFrame.isUnitBoundAt_frameForm_one
  have _ := @ThirdPairData.isUnitBoundAt_gaugeForm
  have _ := @ThirdPairData.norm_transition_sub_one_le
  have _ := @ThirdPairData.exists_isUnitBoundAt_fieldForm
  have _ := @ThirdPairData.isUnitBoundAt_form
  have _ := @hs_plaq_sub_one_le_of_eq_expU
  -- The field of the frame and the transformation ϖ at a label, from the bounds of the links.
  have _ := @Label.IsThirdPairInput.gauge_eq_expU
  have _ := @Label.IsThirdPairInput.isUnitBoundAt_frameForm
  have _ := @Label.IsThirdPairInput.isUnitBoundAt_boxForm
  have _ := @Label.IsThirdPairInput.norm_transition_sub_one_le
  -- prop:third-pair(iii): the bounds in the unit a_h, and the values of T'' in 𝔤^c.
  have _ := @Label.IsThirdPairInput.exists_isThirdPairBounded
  have _ := @Label.IsThirdPairInput.exists_nearForm_mem_lieC
  -- The forms inside the hole (prop:third-pair(v), (vi)): two moves with a gauge transformation.
  have _ := @hs_plaq_expMul_sub_plaq_le
  have _ := @isUnitBoundAt_twiceMovedForm
  have _ := @twiceMovedForm_mem_lieC
  have _ := @pow_mul_norm_currentRemainder_le
  have _ := @pow_mul_norm_current_twice_moved_sub_le
  have _ := @ThirdPairData.config_eq_expMul_insideForm
  -- prop:third-pair(v): the suppositions hold at the trivial configuration.
  have _ := @Label.exists_isThirdPairInside_one
  -- prop:third-pair(v) and the second statement of (vi), from the conclusions of prop:third-inside.
  have _ := @Label.IsThirdPairInside.isThirdPairNear
  have _ := @Label.IsThirdPairInside.eqOnBondsIn
  have _ := @Label.IsThirdPairInside.isUnitBoundAt_form
  have _ := @Label.IsThirdPairInside.hs_plaq_config_sub_le
  have _ := @Label.IsThirdPairInside.current_config_eq
  have _ := @Label.IsThirdPairInside.norm_current_config_sub_le_of_mem
  -- The currents of U_R and of R at the sites of K₂, the first statement of prop:third-pair(vi).
  have _ := @Label.IsThirdPairInside.pow_mul_norm_current_gaugeField_le
  have _ := @Label.IsThirdPairInside.pow_mul_norm_current_config_le
  have _ := @Label.IsThirdPairInside.norm_Ad_gauge_le
  -- The bonds of which only the second end lies in K'₂, the values of t, and κ = 64.
  have _ := @Label.IsThirdPairInput.norm_transition_sub_one_le_of_add_unit
  have _ := @Label.IsThirdPairInside.gauge_mem_complexified
  have _ := @Label.IsThirdPairInside.pow_mul_norm_current_gaugeField_le_of_end
  have _ := @Label.IsThirdPairInside.exists_pow_mul_norm_current_config_le_of_end
  -- lem:third-gauge-regular: U_R is regular in finer units, with the gain of eq:unit-gain.
  have _ := @IsUnitRegularOn.anti_unit
  have _ := @Label.AreSmallOld.unitGainOn_le_mul_div
  have _ := @Label.unitGainOn_eq_zero
  have _ := @Label.unitGainOn_le_one
  have _ := @Label.isLastTestBackground_one
  have _ := @isUnitRegularOn_one
  have _ := @Label.IsThirdPairInput.exists_isUnitRegularOn_gaugeField
  -- The forms K + K₁, ψ, p + p₁ of eq:chain-entry, and the five numbers at one site.
  have _ := @SecondEntryForms.IsOfSizeOn.of_near
  have _ := @SecondEntryForms.isOfSizeOn_ofMove_of_isUnitBoundAt
  have _ := @IsChainEntry.isFormOf_add
  have _ := @IsChainEntry.isOfSizeOn
  -- eq:third-pair-outside and the forms K_R, ψ_R, p_R, prop:third-pair(iv).
  have _ := @Label.IsThirdPairData.current_config_eq_cutoff
  have _ := @Label.IsThirdPairData.isFormOf_entry
  have _ := @Label.IsThirdPairData.entry_p_eq_of_far
  -- The five numbers of K_R, ψ_R, p_R in the unit a_h, from eq:chain-entry.
  have _ := @Label.IsThirdPairData.isOfSizeOn_entry
  have _ := @Label.IsThirdPairData.isFormOf_and_isOfSizeOn_entry_of_isChainEntry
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
  -- prop:third-inside: the comparison of two minimisers in the axial gauge whose data differ on far
  -- bonds, with the bounds of eq:third-inside-bounds.
  have _ := @ComparisonConstants.ComparesAt.exists_isComparisonMove_and_restrict_eq
  have _ := @IsComparisonMove.isMoveBoundAt
  -- the third identity: the configuration of the last test next to the surface of the hole.
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_boxHalfMinimiser_eq_move_one
  -- the first two identities: the bounds of a move on the sequence of the box, on the set Y_h^-.
  have _ := @MinimiserConstants.IsLocalReferenceConstants.hasUnitGaugeOn_axialMinimiser
  have _ := @Label.IsSmallOld.oldNbhd_two_subset_boxHalfInner
  have _ := @Label.IsSmallOld.hasInsideBounds
  -- the second identity: c_1^r is a move of U_{h,1/2} on Y_h.
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_eq_move_boxHalfMinimiser
  -- the first identity: the rows of the averages of a minimiser at complex data.
  have _ := @DomainSeq.exists_averageRows_complexAxialMinimiser
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_data_of_mem_rowPolydisc
  have _ := @DomainSeq.exists_lieRows_eq_averageRows
  -- the restriction of a minimiser at complex data to a sequence with smaller domains.
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_restrictionFamily
  -- the first identity: c_1 is a move of c_1^r on Y_h, holomorphic in the data.
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_thirdFamily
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
  -- The field of a link is the logarithm of its product (lem:chain-link, lem:product), as the next
  -- two statements use.
  have _ := @LocalisedSetting.IsChainLink.isLogMove
  -- eq:link-field-holder for the three links, and S_i ≤ C𝔑 with the moduli of the first
  -- differences (the proof of prop:chain-excess, "The sources of the links").
  have _ := @Label.AreSmallOld.chain_linkSource_le
  -- eq:chain-entry: J(W₁) = J(W₀) + D^*_U K₁ + p₁ with the bounds eq:entry-bounds by C₂₉ 𝔫₁(x).
  have _ := @Label.AreSmallOld.chain_entry
  -- def:chain-pair, def:chain-entries: the links at a pair, with the two configurations of
  -- prop:first-configuration and prop:second-configuration, form a chain with every third link.
  have _ := @MinimiserConstants.exists_isBasedLinkChain
  -- lem:last-test-background(ii) supplies the tests on 𝒲₂ for prop:membership-chain(c).
  have _ := @last_test_background
  -- prop:membership-chain from the local estimates of prop:chain-excess and prop:third-pair.
  -- One triple on X gives (E4), with the first site determining the layer of each pair.
  have _ := @ChainEstimates.membership_chain
  have _ := @IsLayerPairRep.chain_explicitConditions
  -- prop:third-pair-base, "The plaquettes and the current of U_R": the constant α_R in the units of
  -- an operation of a lower order, and reference fields in its three settings.
  have _ := @Label.exists_isThirdPairOperation_one
  have _ := @Label.IsThirdPairOperation.exists_isUnitRegularOn_gaugeField
  have _ := @Label.IsThirdPairOperation.isGField_gaugeField
  have _ := @Label.AreSmallOld.isReferenceField_settings
  -- prop:third-pair-base, "The gauge field of the base": the transformation to the axial gauge with
  -- given values on the determining set, and the conditions of def:chain-base for a transform.
  have _ := @DomainSeq.axialGaugeAt_apply_bc
  have _ := @DomainSeq.isAxialGauge_gauge_axialGaugeAt
  have _ := @Label.AreSmallOld.isReferenceField_and_exists_isBoxFrame_gauge
  -- prop:third-pair-base, "The transformation at the centres": eq:third-base-centres and the bound
  -- eq:third-base-centre-bound.
  have _ := @ThirdPairData.centreGauge_mem
  have _ := @Label.IsThirdPairOperation.norm_centreGauge_mul_gauge_sub_one_le
  -- prop:third-pair-base, "The first and the third condition": eq:third-base-reset, the constant
  -- τ₁, and the relation of the configurations of the base.
  have _ := @Label.IsThirdPairOperation.exists_isTwoUnitBoundAt_gauge
  have _ := @Label.IsThirdPairOperation.exists_isTwoUnitBoundAt_gauge_max
  have _ := @Label.IsThirdPairOperation.eqOnBondsIn_config_and_form_mem
  -- prop:third-pair-base, "The transformation at the sites": eq:third-base-site-bound.
  have _ := @Label.IsThirdPairOperation.exists_anchorBound_axialGaugeAt_mul_gauge
  -- prop:third-inside at the same data, then the inputs of prop:third-pair on all boxes.
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_thirdInside
  have _ := @Label.AreSmallOld.analyticOnNhd_glueThirdInside.{0}
  have _ := @Label.IsThirdPairData.withInside
  have _ := @Label.AreSmallOld.isThirdPairInside_glue
  have _ := @Label.AreSmallOld.hasThirdPlaquettes_glue
  -- The third line of eq:third-inside-bounds at an incoming bond of K'₂.
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_surfaceMove_near
  have _ := @Label.IsThirdInside.withSurface
  have _ := @Label.two_mul_surfaceRadius_le
  have _ := @Label.AreSmallOld.surface_second_le_of_end
  -- lem:last-test-background(i) by the second comparison, and at the regular centre.
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_lastTestBackground
  have _ := @Label.AreSmallOld.isLastTestBackground_glue
  have _ := @Label.AreSmallOld.isLastTestBackground_at_centre
  -- lem:chain-conditions: eq:move-smallness, eq:move-inside and eq:last-test-room at small
  -- couplings, for the exponents of eq:chain-exponents; the number ν₁ of eq:excess-room is as it
  -- asks.
  have _ := @AdmissibleConstants.eventually_chainConditions
  have _ := @AdmissibleConstants.ChainExponents.of_eq
  have _ := @EvaluationRadii.excessRoom_pos
  have _ := @EvaluationRadii.excessRoom_le_one
  -- lem:through-conditions: the constants eq:through-constants of the bases of a formation satisfy
  -- the hypothesis of lem:chain-conditions at every level, and eq:through-relative.
  have _ := @AdmissibleConstants.eventually_throughConditions
  -- Core eq:plain-current-interpolation, with the moment from eq:background-derivative.
  have _ := @DomainSeq.dStarD_backgroundForm_sub_le
  have _ := @ChainFar.plain_current_interpolation
  -- The plain pair away from the treated region, Core lem:chain-far.
  have _ := @Label.AreSmallOld.plain_excess_le
  have _ := @Label.AreSmallOld.plain_pair
  -- The actual link data in the recursion of lem:chain-far, without a cut.
  have _ := @ChainFar.Previous.initial
  have _ := @ChainFar.Previous.of_linkError
  have _ := @Label.AreSmallOld.isStep_chain
  -- Y₁° and the new layer bonds of lem:chain-far.
  have _ := @Label.chainFarCut_of_empty
  have _ := @Label.chainFarCut_enlarge_subset
  have _ := @Label.AreSmallOld.chainFarCut_mem_domainSites
  have _ := @Label.bondsWithin_chainFarCut
  have _ := @Label.chainFarCutBonds_treated
  have _ := @Label.chainFarCutBonds_outer_layer
  have _ := @Label.chainFarCutBonds_separated
  -- prop:third-configuration (iv) and the surface estimate in (i).
  have _ := @Label.IsThirdPairInside.isThirdPairNear_surfaceFields
  have _ := @Label.IsThirdPairInside.field_gauge_le
  have _ := @Label.AreSmallOld.gauge_expMul_thirdInner_on_strip
  have _ := @Label.AreSmallOld.thirdInner_surface_le
  -- The exceptional bonds in (ii), including crossings and the mixed stage case.
  have _ := @IsThirdRowFactor.box_datum
  have _ := @IsThirdRowFactor.crossing
  have _ := @IsThirdRowComparison.of_second_trivial
  have _ := @IsThirdRowComparison.exists_surface
  have _ := @IsThirdRowComparison.exists_stage_average
  have _ := @Label.AreSmallOld.IsStageFrameBounds.stage_end
  have _ := @Label.AreSmallOld.IsStageFrameBounds.stage_field
  have _ := @IsThirdRowComparison.of_stage
  have _ := @IsThirdRowComparison.one
  -- Part (iii), eq:third-smallness and eq:third-configuration with components.
  have _ := @Label.AreSmallOld.secondGauge_source_le
  have _ := @Label.AreSmallOld.secondGauge_third
  have _ := @Label.AreSmallOld.thirdError_centres
  have _ := @Label.AreSmallOld.exists_third_threshold
  have _ := @Label.AreSmallOld.third_link_small
  have _ := @Label.AreSmallOld.thirdData_of_comparisons
  have _ := @Label.AreSmallOld.thirdData_transform
  have _ := @Label.AreSmallOld.third_configuration
  -- prop:third-pair-base, "The third configuration as a minimiser of the settings": the settings of
  -- the second operation are finer than that of the label of the first.
  have _ := @Label.AreSmallOld.isFiner_labelSetting
  -- prop:third-pair-base, "The base as a transform of the minimiser" and "The current": a
  -- holomorphic family of transforms of the minimiser of a coarser setting satisfies def:chain-base
  -- in a finer one, over any reference field, and such a field has a centre.
  have _ := @HasSupportMovedMinimiser.exists_isReferenceCentre
  have _ := @LocalisedSetting.IsFiner.exists_isChainBaseAt_of_isMinimiserFamily.{0}
  -- prop:third-pair-base, "The base as a transform of the minimiser": t and R are holomorphic
  -- functions of the parameters, and t is real at the real ones; def:chain-pair, the minimiser of a
  -- localised sequence is in the axial gauge.
  have _ := @DomainSeq.exists_axialOnBlock_minimiserAt
  have _ := @ThirdPairData.isHolomorphicFamily_const.{0}
  have _ := @ThirdPairData.IsHolomorphicFamily.analyticOnNhd_config.{0}
  have _ := @ThirdPairData.IsHolomorphicFamily.gauge_mem_carrier.{0}
  -- prop:third-pair-base, "The third configuration as a minimiser of the settings": the third pair
  -- of an operation is a family of transforms of the minimiser of the setting of its label.
  have _ := @Label.IsThirdPairOperation.exists_nearForm_mem_lieC
  have _ := @Label.IsThirdPairFamily.exists_isMinimiserFamily.{0}
  -- the hypotheses on the first operation can be met: the trivial configuration.
  have _ := @Label.exists_isThirdPairFamily_one.{0}
  -- prop:third-pair-base, the condition (c): the smallness which the proof uses.
  have _ := @MinimiserConstants.exists_isThirdBaseSmall
  -- prop:third-pair-base: the third pair is a base for the chain of an operation of a lower order.
  have _ := @Label.IsThirdPairOperation.exists_gaugeField_and_centreGauge
  have _ := @Label.IsThirdPairFamily.exists_isChainBase.{0}
  -- lem:stage-frame (a), (b). The domains are nested, but the common hole prevents
  -- the comparison of the enlarged domain with the preceding support in lem:frame-base.
  have _ := @Label.AreSmallOld.stageFrameSetting_Ω_mono
  have _ := @Label.AreSmallOld.stageFrameSetting_Ω_subset_secondSetting
  have _ := @Label.AreSmallOld.stageFrameSetting_sdiff_subset
  have _ := @Label.AreSmallOld.isFiner_stageLocalisation
  have _ := @Label.AreSmallOld.not_isFrameSetting_stageFrameSetting
  have _ := @Label.AreSmallOld.not_isFrameSetting_secondSetting
  -- lem:stage-frame (ii), product in the label unit. The source sums and the
  -- factorisation of the gauge remain to be supplied by the individual links.
  have _ := @Label.AreSmallOld.stageFrameProduct_config
  have _ := @Label.AreSmallOld.stageFrameProduct_holder_le
  have _ := @Label.AreSmallOld.HasStageProductSources.isStageFrameBounds
  have _ := @Label.AreSmallOld.hasStageProductSources_zero
  -- Core, lem:stage-frame (b)–(d). Layer data, decay at a common base and the link.
  have _ := @Label.IsSmallOld.IsLabelDataDefined.stageFrame_move
  have _ := @DomainSeq.stageMove_sub_le
  have _ := @LocalisedSetting.isLinkArgument_stageLinkArgument
  have _ := @LocalisedSetting.stageLinkData_eq
  have _ := @LocalisedSetting.AreLinkMaps.stageFrame_link
  have _ := @LocalisedSetting.AreLinkMaps.stageFrame_le
  have _ := @LocalisedSetting.AreLinkMaps.stageFrame_holder_le
  -- Core, lem:stage-frame at N. The cut data give the box exponent on the common
  -- bonds. The other rows can have different source sizes and separation distances.
  have _ := @Label.AreSmallOld.exists_lastStageFrame_exponent
  have _ := @DomainSeq.lastStageMove_sub_le.{0}
  -- prop:membership-moves(ii),(iii). The factor field and the first two links
  -- give source bounds for the uniform estimate and the excess outside 𝒲₂.
  have _ := @EvaluationRadii.IsValidForFactorField.hasMoveProfile
  have _ := @Label.AreSmallOld.moveSource_le_of_factors.{0}
  have _ := @Label.AreSmallOld.exponentSource_first_le
  have _ := @Label.AreSmallOld.IsSecondSource.hasInnerBound
  have _ := @Label.AreSmallOld.HasMoveSources.chainSource_le_moveSmallness
  have _ := @Label.AreSmallOld.HasMoveSources.excess_hypothesis
  -- cor:through-layers. The original base at every operation, (E2) for the
  -- identity, and the background of an earlier operation in the new units.
  have _ := @MinimiserConstants.IsLayerConstants.through_layers.{0}
  have _ := @HasLayerGauges.one
  have _ := @MinimiserConstants.IsMinimalOrbit.through_layers_old
  -- prop:membership-step and its remark, for kind (iii) of def:evaluation-pairs.
  have _ := @IsConstructionPair.membership_step
  have _ := @IsConstructionFamily.membership_step.{0}
  -- cor:membership-free and its application to kind (iv), including the interior sets.
  have _ := @IsConstructionPair.membership_free
  have _ := @IsConstructionFamily.membership_free.{0}
  have _ := @IsEvaluationPair.membership_free
  have _ := @IsEvaluationFamily.membership_free.{0}
  -- lem:lumped-oscillation, the change at fixed fields and the relic bound along a family.
  have _ := @HasSupportMovedMinimiser.exists_norm_localWilsonPartInner_sub_le
  have _ := @Label.LeftBehindValues.HasComponentRemainder.hasComponentChange.{0}
  have _ := @Label.IsSmallOld.HasOuterWeightChange.norm_sub_le
  have _ := @AdmissibleConstants.eventually_lumpedFamilyBound.{0}
  have _ := @IsEvaluationFamily.norm_lumped_sub_le.{0, 0}
  have _ := @IsConstructionFamily.norm_lumped_sub_le.{0, 0}
  -- lem:component-cost, (K1) and (K2) of def:left-behind at boundary indices.
  have _ := @CoreTerm.IsDensityTerm.isBodyBoundary_of_readingSet
  have _ := @CoreTerm.IsDensityTerm.boundary_reading
  -- prop:lumped-real, (K4) outside the inner parts, with the spare exponential.
  have _ := @Label.LeftBehindValues.hasCubeTailBound_of_cubeExpansion.{0}
  -- lem:component-cost, family bounds for the three lists of def:left-behind.
  have _ := @Density.IsDensity.componentFamilies
  have _ := @CoreTerm.ComponentReading.common
  have _ := @Label.ComponentEvaluation.hasRealTermBounds_iff
  -- def:component-measure, readings at the fields on the support for each orientation.
  have _ := @Label.ComponentEvaluation.ae_mem_realEvaluations_readings
  -- Core lem:stage-frame (a). The enlarged domains and supports nest separately.
  have _ := @LocalisedSetting.IsHoleRefinement.isNested
  have _ := @LocalisedSetting.IsNested.isBaseBoundAt
  have _ := @LocalisedSetting.IsNested.exists_isFlowBase.{0}
  have _ := @DomainSeq.centreGauge_eq_one_of_mem_detB.{0}
  -- Core lem:stage-frame (a), including the comparison with the second setting.
  have _ := @Label.AreSmallOld.exists_isFlowBase_stageFrame.{0}
  -- Core lem:stage-frame (ii). Keep all layers in the spatial estimate.
  -- The old interface charges the omitted layers to the remainder.
  have _ := @Label.AreSmallOld.IsStageFieldSource.unitNorm_stageFrameProduct_le
  have _ := @Label.AreSmallOld.IsStageFieldSource.product_bounds
  have _ := @Label.AreSmallOld.stageFieldBound_lt_stageFieldSum
  have _ := @Label.AreSmallOld.isStageFieldSource_zero
  -- Core lem:stage-frame (ii). Relative gauges in descending stage order.
  have _ := @LocalisedSetting.IsCollarFlow.norm_stageGaugeFactor_sub_one_le
  have _ := @IsStageGaugeSource.norm_error_le
  have _ := @IsStageGaugeSource.refl
  have _ := @Label.AreSmallOld.hasStageProductSources_of_stageSources
  have _ := @Label.AreSmallOld.HasStageProductSources.isStageFrameBounds_and_qE
  -- The excess and the matching identity at the second link, prop:third-configuration (iv).
  have _ := @Label.AreSmallOld.IsSecondOutput.gauge_thirdInner_on_strip
  -- The inside and exterior rates of prop:third-configuration (i), (iii) and (iv).
  have _ := @Label.AreSmallOld.third_inside_bounds
  have _ := @Label.AreSmallOld.IsFirstFrame.thirdInner_surface
  -- Core prop:third-configuration (ii), classification and local comparisons.
  have _ := @Label.AreSmallOld.IsThirdExponentBond.box_or_stage
  have _ := @Label.AreSmallOld.IsThirdExponentBond.comparison_of_far_end
  have _ := @Label.AreSmallOld.IsThirdExponentBond.comparison_surface
  have _ := @Label.AreSmallOld.IsStageFrameBounds.comparison
  -- Core prop:third-configuration (i) and the second field in eq:third-configuration.
  have _ := @Label.AreSmallOld.IsSecondOutput.unitNorm_plus
  have _ := @Label.AreSmallOld.IsSecondOutput.weightedUnitNorm_third
  have _ := @Label.AreSmallOld.IsSecondOutput.thirdInner_plus
  -- Core prop:third-configuration, the refinement rows and eq:third-configuration.
  have _ := @Label.AreSmallOld.exists_third_link_sizes
  have _ := @Label.AreSmallOld.IsSecondOutput.third_configuration_of_local_data
  -- Common base, outer blocks and supported rows of lem:chain-far.
  have _ := @ChainFar.Comparison.exists_bounds
  have _ := @DomainSeq.outerPatch_of_plaqDevLE
  have _ := @ChainFar.outerModels_initial
  have _ := @ChainFar.Comparison.Bounds.outerModels
  have _ := @ChainFar.Comparison.Bounds.fits
  have _ := @ChainFar.Comparison.Bounds.isStep_of_supported
  -- Core lem:chain-far, prop:chain-excess on the plain arguments.
  have _ := @Label.AreSmallOld.plain_pair_of_chain
  -- Core lem:chain-far on the cut domain.
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_chainFarCutMove
  have _ := @Label.AreSmallOld.thirdConfig_cutMove
  have _ := @Label.AreSmallOld.plainThird_cutMove
  have _ := @Label.AreSmallOld.isStep_chainFarCut
  have _ := @Label.AreSmallOld.chainFarConfiguration_cut
  have _ := @Label.chainFar_spacingAt_of_interior
  -- Core eq:chain-far, eq:chain-far-bound and the regularity of the comparison.
  have _ := @Label.AreSmallOld.chainFar_frame
  have _ := @DomainSeq.exists_chainFar_analytic
  -- prop:membership-through, eq:nested-layers and eq:through-gain on the later domains.
  have _ := @ThroughFormation.Level.mem_layerOf
  have _ := @ThroughFormation.Geometry.label_subset
  have _ := @ThroughFormation.Geometry.spacingAt_le_old
  have _ := @ThroughFormation.Geometry.unitGainOn_le
  -- The two extra lattice steps around the enlarged domain of prop:third-pair-base.
  have _ := @ThroughFormation.Geometry.siteNbhd_enlarge_subset
  have _ := @ThroughFormation.Level.not_siteNbhd_enlarge_subset
  -- prop:membership-through, condition (c) at small couplings.
  have _ := @MinimiserConstants.exists_eventually_thirdBaseSmall
  -- eq:nested-links and eq:through-product, estimates for the individual factors.
  have _ := @LocalisedSetting.IsCollarFlow.nested_links
  have _ := @IsTwoUnitBoundAt.linkFactor_of_near
  have _ := @IsLinkFactorAt.gauge
  -- The induction using cor:through-layers and prop:membership-moves. The local field and
  -- minimiser estimates still needed are specified in Frame, ProductAt and Third.
  have _ := @ThroughFormation.Geometry.exists_membership_through.{0}
  -- prop:chain-excess. The ratio of the units, the local comparisons and
  -- the refined bounds for the plaquettes, the current and the flow.
  have _ := @Label.AreSmallOld.chainSource_split
  have _ := @Label.AreSmallOld.hasRefinedLinkSources_of_plain
  have _ := @Label.AreSmallOld.chain_excess_refined
  have _ := @Label.AreSmallOld.chain_entry_refined
  have _ := @Label.AreSmallOld.chain_flowSources_refined
  -- prop:membership-moves. The sizes, box and stage contributions and
  -- the third pair on a domain disjoint from the hole.
  have _ := @Label.AreSmallOld.HasMoveSources.moveSizes
  have _ := @Label.AreSmallOld.IsSecondSource.box_support
  have _ := @Label.AreSmallOld.moveBoxBounds_of_empty
  have _ := @Label.AreSmallOld.MoveBoxBounds.hasExcessSourcesAt
  have _ := @Label.AreSmallOld.ExteriorMoveData.toChainEstimates
  have _ := @Label.AreSmallOld.ExteriorMoveData.membership_moves_outside
  have _ := @Label.AreSmallOld.ExteriorMoveData.kind_chain
  -- def:evaluation-pairs(i),(ii),(v) and lem:base-current(ii). Currents,
  -- restriction, the lower gauge, supporting blocks and the trivial examples.
  have _ := @MinimiserRoot.IsAdmissible.mem_layerPolydiscC
  have _ := @MinimiserRoot.IsAdmissible.isSupportBackgroundBase
  have _ := @ConstructionNumbers.hasRootCurrents
  have _ := @ConstructionNumbers.minimisers_restrict
  have _ := @ConstructionChain.Fields.readings_restrict
  have _ := @ConstructionChain.Fields.IsThird.transformed_mem_readings
  have _ := @IsRotationSetting.rotationTwist_mem_constructionTwists
  have _ := @ConstructionNumbers.trivial_mem_minimisers
  have _ := @ConstructionNumbers.exists_trivial_mem_chains
  have _ := @zero_mem_constructionTwists
  -- prop:chain-membership(i). The backgrounds at zero rows along the runs.
  have _ := @ParameterConstants.ChainRunSetting.eventually_isConstructionPair_background_concrete
  -- prop:component-integral-complex(i)–(iii) and the inputs to lem:lumped-oscillation(1),(2).
  have _ := @AdmissibleConstants.eventually_componentIntegralComplex
  have _ := @Label.ComponentEvaluation.HasComplexBounds.hasLumpedBounds
  -- Core lem:stage-frame (c). The two rows in one chart, on both boundary strips.
  have _ := @HasSupportMovedMinimiser.exists_isStageFramePair
  have _ := @Label.IsSmallOld.IsStageFramePair.exists_relative_move
  have _ := @stageFrame_relative_gauge
  have _ := @unitNorm_stageFrame_relative_le
  -- Core lem:stage-frame (d). Three kinds of cells and the continued base family.
  have _ := @LocalisedSetting.isStageLinkData_of_cells
  have _ := @LocalisedSetting.StageLinkInputs.isChainLinkFamily
  have _ := @LocalisedSetting.stageLinkRadius_pos
  have _ := @LocalisedSetting.AreLinkMaps.exists_stageFrameState
  have _ := @LocalisedSetting.IsStageFrameState.holder_le
  have _ := @LocalisedSetting.IsStageFrameState.continuation
  -- Core lem:stage-frame (i), induction from the box and the affine recurrence.
  have _ := @Label.AreSmallOld.exists_stageFrameRun
  have _ := @Label.AreSmallOld.IsStageFrameRun.step
  have _ := @Label.AreSmallOld.IsStageFrameRun.uniform_base
  -- Core lem:stage-frame (ii), from the individual links to the frame product.
  have _ := @Label.AreSmallOld.IsStageFrameRun.continuation
  have _ := @Label.AreSmallOld.IsStageFrameRun.product_le
  have _ := @Label.AreSmallOld.IsStageFrameRun.product_config
  have _ := @Label.AreSmallOld.IsStageFrameRun.isStageFrameBounds
  -- Core lem:stage-frame, the two kinds of new rows and the initial state at N.
  have _ := @stageFrame_boundary_average
  have _ := @stageFrame_hole_average
  have _ := @Label.AreSmallOld.exists_lastStageState
  -- def:left-behind and lem:component-cost at the actual chain and frame.
  have _ := @Label.AreSmallOld.sum_leftBehindTerm.{0, 0}
  have _ := @Label.ComponentEvaluation.hasRealTermBounds
  have _ := @exists_eventually_componentFamilies
  have _ := @Label.ComponentEvaluation.cubeExpansion
  have _ := @CoreTerm.IsDensityTerm.bodyDomains
  have _ := @Label.ComponentEvaluation.hasComponentReadings
  -- Core lem:chain-far, representatives and the two restricted minimisers.
  have _ := @LocalisedSetting.IsChainLink.recentre
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_representative_restrict
  have _ := @Label.AreSmallOld.third_representatives_cut
  have _ := @Label.AreSmallOld.common_cut_moves
  -- The three outer averages, eq:chain-far-configuration-bound and the plain frame.
  have _ := @Label.AreSmallOld.outerCells_second
  have _ := @Label.AreSmallOld.outerCells_third
  have _ := @ChainFar.Comparison.exists_patch_radius
  have _ := @ChainFar.Comparison.patch_initial
  have _ := @ChainFar.Comparison.Supported.patch_atCentre
  have _ := @ChainFar.internalUnitNorm_eq
  have _ := @Label.AreSmallOld.IsLinkChain.chainFar_supported
  -- Core prop:third-configuration, the outer datum and the two gauge conventions.
  have _ := @Label.AreSmallOld.third_boundary_average
  have _ := @Label.AreSmallOld.third_boundary_flow_iff
  -- Core prop:third-configuration, the gauge bound at all refinement centres.
  have _ := @Label.AreSmallOld.IsSecondOutput.third_error
  -- Core prop:third-configuration, the box rows with a far end and with two near ends.
  have _ := @Label.AreSmallOld.IsThirdExponentBond.comparison_box_far
  have _ := @Label.AreSmallOld.IsThirdExponentBond.comparison_box_near
  -- Core prop:third-configuration, restriction at the averages and the real centre.
  have _ := @Label.AreSmallOld.third_restriction
  have _ := @Label.AreSmallOld.third_link_centre
  -- Core prop:third-configuration, the two zero sources and frame without components.
  have _ := @Label.AreSmallOld.third_data_empty
  have _ := @Label.AreSmallOld.IsSecondConfig.third_configuration_empty
  -- lem:link-product, including the principal logarithm on the bonds read by a gradient.
  have _ := @linkProductRadius_pos
  have _ := @isLinkFactorAt_linkProductForm
  have _ := @expU_linkProductForm
  -- prop:third-pair-base, the interior collar and the extra boundary sites.
  have _ := @ThroughFormation.Geometry.mem_Y₁_of_dinf_le_unit_add_two
  have _ := @exists_unitNorm_pos_of_boundary
  -- Core prop:membership-through, the factors and the product since the last reset.
  have _ := @Label.AreSmallOld.IsLinkChain.linkFactor
  have _ := @Label.IsThirdPairOperation.exists_reset_linkFactor
  have _ := @localLinkStep_restrict
  have _ := @Label.IsThirdPairOperation.localLinkStep
  have _ := @ThroughFormation.Geometry.mem_after_reset
  have _ := @ThroughFormation.Geometry.ThroughLayers.root_linkFactor.{0}
  have _ := @ThroughFormation.Geometry.nonempty_productAt.{0}
  -- Core prop:membership-through, the three restrictions of the third frame.
  have _ := @ThroughFormation.Geometry.frame_of_productAt
  -- Core prop:third-pair-base, the error at the centres in terms of the operation source.
  have _ := @Label.AreSmallOld.IsSecondConfig.third_fluctuation_le
  have _ := @one_le_thirdGaugeConst
  have _ := @Label.AreSmallOld.exists_thirdGaugeBound
  -- prop:lumped-real and prop:component-integral-complex(ii),(iii).
  -- The upper boundary sum is absorbed separately from the order-h factor.
  have _ := @AdmissibleConstants.eventually_hasBoundarySplit
  have _ := @DensityTerm.ComponentForm.readsRelic_of_arguments.{0}
  have _ := @DensityTerm.ComponentForm.KeepsRelicTerms.attached_relic_bounds
  have _ := @Label.LeftBehindValues.hasAttachedEstimates_of_readings
  have _ := @Label.LeftBehindValues.HasAttachedEstimates.re_attachedPart_le_add
  have _ := @AdmissibleConstants.eventually_componentIntegralComplex_with_error
  -- lem:third-exists for every domain of the chain, at complex pairs.
  have _ := @MinimiserConstants.exists_hasThirdHypothesesOn_at_complexPair
  -- def:evaluation-pairs(ii) and prop:third-pair(i). The third pair on the
  -- reading set and its real transforms in the gauge of a lower chain.
  have _ := @ConstructionChain.readSites_subset
  have _ := @ConstructionChain.Fields.isThird_of_operation
  have _ := @ConstructionChain.Fields.IsThird.mem_readings_of_near
  have _ := @Label.IsThirdPairFamily.exists_lowerGauge.{0}
  -- prop:membership-moves(i). Combine the links, the numerical conclusion
  -- of prop:membership-chain and the decreasing orders of the formation.
  have _ := @ConstructionChain.Fields.AtCentres.isConstructionPair
  have _ := @ConstructionChain.Fields.IsThird.of_estimates
  have _ := @ConstructionChain.Fields.IsThird.isConstructionPair_frame
  have _ := @ConstructionChain.Fields.IsThird.of_restriction
  have _ := @ConstructionNumbers.exists_trivial_chain
  -- prop:chain-excess and prop:membership-moves(i). The transport of
  -- the units, the two source estimates and the exterior application.
  have _ := @Label.AreSmallOld.exp_mul_chainUnitRatio_le
  have _ := @Label.AreSmallOld.exp_half_mul_chainUnitRatio_le
  have _ := @LocalisedSetting.holderSize_nonneg
  have _ := @Label.AreSmallOld.ThirdSourceSplit.hasRefinedLinkSources
  have _ := @Label.AreSmallOld.HasMoveSources.moveSizes_of_secondSource
  have _ := @Label.AreSmallOld.StageSourceData.boxAllowance
  have _ := @Label.AreSmallOld.MoveBoxInputs.moveBoxBounds
  have _ := @Label.AreSmallOld.membership_moves_outside_of_source_data
  -- its hypotheses on the base of the centre and on the boundary field, from def:chain-base
  -- and eq:third-exists.
  have _ := @Label.AreSmallOld.exists_isCentreBase_of_isChainBase.{0}
  have _ := @Label.spacingAt_mul_norm_le_of_unitNorm_AdF1_le
  -- Core cor:left-behind-pairs, the terms of the label at the third pairs of the chains.
  have _ := @Label.LeftBehindEntries.HasThirdPairs.isThirdReading.{0, 0, 0}
  have _ := @Label.LeftBehindEntries.IsThirdReading.isTermDefinedAt.{0, 0, 0}
  have _ := @Label.LeftBehindEntries.IsThirdReading.analyticOnNhd_termAt.{0, 0, 0}
  have _ := @Label.LeftBehindEntries.IsThirdReading.norm_termAt_le.{0, 0, 0}
  have _ := @TermAction.isHolomorphicTermOn_regular.{0}
  have _ := @TermAction.isHolomorphicTermOn_rTerm.{0}
  have _ := @TermAction.isHolomorphicTermOn_boundary.{0}
  have _ := @TermAction.isHolomorphicTermOn_relic.{0}
  -- Core cor:left-behind-pairs, the rotation and the boundary field of a boundary or relic term.
  have _ := @isAdmissibleArgument_thirdArgument.{0, 0, 0}
  have _ := @adBound_thirdRotation
  have _ := @AnchorBound.mul_le_two_pow
  have _ := @IsRotationOff.isRotation
  have _ := @IsRotationOff.mono
  have _ := @isRotationOff_one
  have _ := @isThirdBoundaryField_self
  -- Core cor:left-behind-pairs, the pieces of (K1), (K2) and (K4).
  have _ := @Label.LeftBehindEntries.IsThirdReading.pieceOf_term.{0, 0, 0}
  have _ := @Label.LeftBehindEntries.IsThirdReading.pieceOf_term_of_dist.{0, 0, 0}
  have _ := @Label.LeftBehindEntries.IsThirdReading.atBody.{0, 0, 0}
  have _ := @TermAction.norm_termAt_relic_sub_le.{0}
  have _ := @Label.LeftBehindEntries.HasThirdPairs.pieceOf_cubeAction.{0, 0, 0}
  have _ := @Label.LeftBehindEntries.HasThirdPairs.bodyPieceOf_bodyFunction.{0, 0, 0}
  have _ := @Label.AreSmallOld.bodyFunction_leftBehindValues.{0, 0}
  -- Core lem:stage-frame (c), common chart and both strips at small coupling.
  have _ := @HasSupportMovedMinimiser.exists_isStageFramePair_of_small
  have _ := @AdmissibleConstants.eventually_depth_add_two_le_R
  have _ := @Label.AreSmallOld.stageStrip_outer
  have _ := @Label.AreSmallOld.stageStrip_hole
  have _ := @Label.IsSmallOld.IsStageFramePair.exists_relative_move_on_strips
  -- Core lem:stage-frame (b), lem:minimiser-function (ii),(iv)
  have _ := @HasSupportMovedMinimiser.exists_stageFrameRestriction
  have _ := @LocalisedSetting.exists_hasStageRestriction
  -- Core lem:stage-frame (a),(d), lem:frame-base and eq:link-smallness
  have _ := @StageFrameData.State.exists_baseRep
  have _ := @StageFrameData.State.exists_nestedBase
  have _ := @StageFrameData.Ready.exists_ready_step
  -- Core lem:stage-frame (d), product and affine form bound
  have _ := @AdmissibleConstants.eventually_stage_size_sum_le
  have _ := @StageFrameData.Ready.uniform_affine_base
  -- Core lem:stage-frame (ii), refined distances, rows and determining blocks
  have _ := @Label.AreSmallOld.stageFineDistance_nonneg
  have _ := @Label.AreSmallOld.IsStageFrameRun.observation
  -- Core prop:membership-operation, the chain history, root bounds and third reading.
  have _ := @OperationPairs.Level.exists_root_history
  have _ := @OperationPairs.Stage.Over.exp_eq
  have _ := @OperationPairs.exists_small_coupling
  have _ := @OperationPairs.Inputs.explicit_of_moves
  have _ := @OperationPairs.membership_operation_family.{0}
  -- At equality a specified formation still needs the order test of def:evaluation-pairs(ii).
  have _ := @OperationPairs.same_order_trivial
  -- prop:lower-scale-chain on the actual lists of lem:component-cost.
  have _ := @exists_lowerCubeBound_of_pairs.{0}
  have _ := @TermAction.far_or_remainder_of_notMem_lowerCubeTerms.{0}
  have _ := @Label.ComponentEvaluation.realLowerScaleBounds_of_remainders
  have _ := @PreCouplingConstants.eventually_lowerScaleNumbers
  have _ := @ZeroCouplingSetting.WLConstruction.abs_βc_le
  -- Real bases and the domains of the two families.
  have _ := @IsConstructionPair.hs_plaq_base_cell_le.{0}
  have _ := @IsConstructionPair.baseRead_of_currentGauge.{0}
  have _ := @IsConstructionPair.baseRead_on_cell.{0}
  have _ := @HasLowerRegularGauges.trivial
  have _ := @IsConstructionPair.minimiser_changeDomains
  have _ := @IsConstructionPair.mem_lowerLayer.{0}
  have _ := @IsConstructionPair.mem_lowerRegular.{0}
  have _ := @IsConstructionPair.mem_lowerSecond.{0}
  -- The local choice of forms in prop:finer-second-order and case (c).
  have _ := @AnQuint.anQuintPair.{0}
  have _ := @TrivTerm.family_norm_sub_le_of_anQuintPair.{0}
  have _ := @IsLayerPairRep.lowerSecondMove
  have _ := @SecondMove.movedSecondRead
  have _ := @EvaluationRadii.LowerScaleNumbers.isSecondFineRead
  have _ := @eventually_lowerCouplingMove
  have _ := @TermArgument.isMovedCouplingRead_of_field.{0}
  -- Core prop:third-configuration, site covariance at the boundary.
  have _ := @Label.AreSmallOld.thirdExponent_transformAt
  have _ := @Label.AreSmallOld.IsSecondOutput.third_error_at
  have _ := @Label.AreSmallOld.IsSecondOutput.third_configuration_at
  -- Core prop:third-configuration, the real centre at zero source.
  have _ := @Label.AreSmallOld.third_link_centre_of_comparisons
  -- Core prop:third-configuration, a common bound on the exceptional rows.
  have _ := @Label.AreSmallOld.IsSecondOutput.third_configuration_of_layer_data
  -- Core prop:third-configuration, holomorphy and real arguments.
  have _ := @Label.AreSmallOld.third_surface_analyticAt
  have _ := @Label.AreSmallOld.third_surface_real
  have _ := @Label.AreSmallOld.third_average_defined
  have _ := @Label.AreSmallOld.third_objects_analyticAt
  have _ := @Label.AreSmallOld.third_objects_real
  -- Core prop:membership-moves, estimating the sources.
  have _ := @Label.AreSmallOld.MoveBoxInputs.chainSource_le
  -- Core prop:parameter-field (iv), (vii), restriction for arbitrary source currents.
  have _ := @ParameterFamilies.ReadsCurrent.force_of_splitBy
  have _ := @ParameterFamilies.ReadsCurrent.isSmallSource_of_splitBy
  have _ := @ParameterFamilies.ReadsCurrent.sourceSolution_restrict
  have _ := @ParameterFamilies.ReadsCurrent.hasLocalSources
  -- Core def:chain-fields and def:term-pieces, reading the two frames and hᶜ.
  have _ := @Label.LeftBehindEntries.FieldChoices.areRegionFrames.{0}
  have _ := @Label.LeftBehindEntries.FieldChoices.frames_eq.{0}
  have _ := @Label.LeftBehindEntries.FieldChoices.readsFields.{0, 0}
  have _ := @Label.LeftBehindEntries.FieldChoices.gauge_argument_eq.{0, 0}
  -- Core lem:chain-far, constants before the order and the supported comparisons.
  have _ := @ChainFar.Comparison.exists_uniform
  have _ := @ChainFar.Comparison.Small.atCentre
  have _ := @Label.AreSmallOld.IsBasedLinkChain.third_representatives
  have _ := @Label.AreSmallOld.supported_third
  have _ := @Label.AreSmallOld.IsBasedLinkChain.exists_cut_representatives
  have _ := @Label.AreSmallOld.IsBasedLinkChain.exists_chainFarInputs
  have _ := @Label.AreSmallOld.ChainFarInputs.configuration
  have _ := @Label.AreSmallOld.ChainFarInputs.analytic
  have _ := @Label.AreSmallOld.ChainFarInputs.frame_pair
  -- Core prop:third-pair-base, continuation across a common boundary.
  have _ := @Label.IsThirdPairFamily.exists_isChainBase_baseForm.{0}
  have _ := @ThroughFormation.Geometry.exists_membership_through_baseForm.{0}
  -- Core prop:membership-through, operations and uniform numbers of the formation.
  have _ := @Label.AreSmallOld.IsBasedLinkChain.linkFactor_refined
  have _ := @ThroughFormation.Geometry.exists_reset
  have _ := @ThroughFormation.Geometry.productNumbers_of_scale
  have _ := @ThroughFormation.Geometry.Test.product
  have _ := @ThroughFormation.Geometry.exists_frameNumbers
  have _ := @ThroughFormation.Geometry.FrameInput.frame
  have _ := @ThroughFormation.Geometry.GaugeInput.family
  have _ := @ThroughFormation.Geometry.ThirdInput.step
  have _ := @ThroughFormation.Geometry.OperationData.terminal
  have _ := @ThroughFormation.Geometry.exists_membership_through_operations
  -- def:evaluation-pairs(ii) at the centres of the actual links.
  have _ := @MinimiserConstants.CollarFlow.exists_log_radius
  have _ := @ConstructionChain.Fields.presents_ofConfig
  have _ := @ConstructionChain.Fields.InitialLinks.atCentres
  have _ := @ConstructionChain.Fields.ThirdData.charts
  have _ := @ConstructionChain.Gluing.Analytic.isThird
  -- prop:membership-moves(i), including restrictions meeting the hole.
  have _ := @Label.AreSmallOld.ExteriorMoveData.Sources.explicit
  have _ := @ConstructionChain.Fields.InitialLinks.formation
  have _ := @ConstructionChain.Fields.InitialLinks.operation
  have _ := @ConstructionChain.Fields.InitialLinks.exterior_inputs
  -- prop:chain-excess, eq:box-sources-far and prop:membership-moves(i).
  -- The exterior result uses the uniform comparisons. Record also the
  -- alternatives that keep the printed `𝔇₀` or allow a depth loss.
  have _ := @Label.AreSmallOld.exists_third_hole_cutoff
  have _ := @Label.AreSmallOld.AreChainLinks.hasLocalSecondField
  have _ := @Label.AreSmallOld.StageSourceData.box_printed
  have _ := @Label.AreSmallOld.StageSourceData.box
  have _ := @Label.AreSmallOld.chainSecondSize_lower
  have _ := @AdmissibleConstants.eventually_stage_errors
  have _ := @Label.AreSmallOld.HasLocalSecondField.bound
  have _ := @Label.AreSmallOld.AreChainLinks.hasSecondFieldBound
  have _ := @Label.AreSmallOld.membership_moves_outside_of_configurations
  -- Core lem:third-exists, `‖Ad_{k₂}^{±1}‖ ≤ 16` near the complement of `Y₁`.
  have _ := @Label.AreSmallOld.IsSecondOutput.adBound_secondGauge_boundaryStrip
  -- its proof from the second configuration as a move of the reference field.
  have _ := @MinimiserConstants.exists_hasThirdHypothesesOn_of_isFramedMoveOn
  -- the statement over a base for the chain, with eq:third-exists as printed.
  have _ := @MinimiserConstants.exists_hasThirdHypothesesOn_of_isChainBase.{0}
  -- its smallness conditions from eq:move-smallness and eq:boundary-field-condition.
  have _ := @Label.AreSmallOld.thirdExists_small
  -- The three remainders of lem:component-cost and prop:r-local-terms(iii).
  have _ := @ParameterSystem.IsAdmissible.sum_remainder_depth_le
  have _ := @Label.LowerTailDomains.decay.{0}
  have _ := @Label.LowerTailNumbers.nonneg
  have _ := @Label.ComponentEvaluation.lowerScale_remainders
  -- The common threshold, the layer boundary and the third configuration
  -- in prop:lower-scale-chain and prop:finer-second-order.
  have _ := @ChainLevel.lowerPairMax_le
  have _ := @PreCouplingConstants.eventually_lowerPairBounds
  have _ := @DomainSeq.bpt_cell_subset
  have _ := @IsLayerPairRep.lowerSecondMove_cell
  have _ := @RegularFamily.IsRegularAlong.norm_sub_le_of_third
  -- Core cor:left-behind-pairs, the terms which read a pair only are defined and holomorphic.
  have _ := @Density.IsDensity.hasHolomorphicFamilies
  have _ := @TermAction.HasHolomorphicFamilies.isHolomorphicTermOn.{0}
  -- Core cor:left-behind-pairs, the hypotheses on the third pairs hold together.
  have _ := @isThirdRotation_one
  have _ := @ConstructionChain.exists_isThirdReading_torus.{0, 0, 0}
  -- Core cor:left-behind-pairs, the pieces of (K1), (K2) and (K4) from one structure each.
  have _ := @Label.LeftBehindEntries.HasPieceReadings.pieces_leftBehindValues.{0, 0, 0}
  have _ := @Label.LeftBehindEntries.HasActionReadings.pieces_wilsonTerm.{0, 0, 0}
  -- Core cor:left-behind-pairs, the radii of the boundary fields are small.
  have _ := @RunData.IsConstructionSetting.eventually_fieldRadius_le
  -- Core prop:membership-operation, the three polydiscs and the currents.
  have _ := @OperationPairs.Family.membership_operation_product.{0}
  -- The label, the order-zero test and the set of a piece in def:term-pieces.
  have _ := @OperationPairs.Reading.ofScale
  have _ := @OperationPairs.reading_at_piece.{0}
  -- prop:membership-through(c), the two third readings and the comparison cases.
  have _ := @OperationPairs.Defined.thirdBase
  have _ := @OperationPairs.History.bases
  -- prop:membership-through(d), the fresh term, label layers and exceptional plaquettes.
  have _ := @OperationPairs.Tested.decomposition
  have _ := @OperationPairs.Term.extraPlaquettes_of_one
  have _ := @OperationPairs.Terms.ofTested
  -- Core def:plain-chain, sizes and centres in lem:chain-far.
  have _ := @LinkMaps.IsFor.eval_centre_eq
  have _ := @LinkArgument.plain_isPlain
  have _ := @Label.AreSmallOld.first_box_add_error_le
  have _ := @Label.AreSmallOld.IsFirstArgument.exists_link_sizes
  have _ := @Label.AreSmallOld.AreChainLinks.prescribes_plainSecond
  have _ := @Label.AreSmallOld.AreChainLinks.prescribes_plainThird
  have _ := @Label.AreSmallOld.IsPlainChainOf.prescribes
  -- Core prop:second-configuration and prop:third-configuration.
  have _ := @Label.AreSmallOld.secondReference_of_notMem_box
  have _ := @Label.AreSmallOld.exists_prescribesSecond
  have _ := @Label.AreSmallOld.IsSecondConfig.prescribes_third
  -- Core lem:stage-frame (b),(c). Complex radii and the fields on the two strips.
  have _ := @AdmissibleConstants.eventually_opThreshold_lt_sqrt
  have _ := @Label.AreSmallOld.stageFrameExponent_inputs.{0}
  have _ := @Label.IsSmallOld.IsStageFramePair.relative_move_on_strips
  have _ := @stageInnerForm_support
  have _ := @DomainSeq.IsSupportBackgroundBase.exists_stageForms_of_rows.{0}
  have _ := @Label.AreSmallOld.stageForms_on_strips
  -- Core lem:stage-frame (b)–(d). The comparison after pulling back the real gauge.
  have _ := @StageFrameData.Ready.gauge_at_nested_centres
  have _ := @Label.AreSmallOld.StageCells.hasStageRestriction
  -- Core lem:stage-frame (a),(d). Downward induction and the base beside the hole.
  have _ := @Label.AreSmallOld.exists_lastStageReady
  have _ := @Label.AreSmallOld.holeStar_of_zero
  have _ := @Label.AreSmallOld.stageFrame_unit_le
  have _ := @Label.AreSmallOld.exists_ready_run
  have _ := @AdmissibleConstants.eventually_stage_disc_sum_le
  -- Core lem:stage-frame (ii). Start the field sum at the layer of the site.
  have _ := @AdmissibleConstants.eventually_stage_threshold_mono
  have _ := @Label.AreSmallOld.IsStageFrameRun.field_from_stage_exponents
  -- Core prop:first-configuration, prop:second-configuration, the centre on all their domains.
  have _ := @Label.RChoice.exists_isFirstCentre_isSecondCentre_of_areConfigDomains
  have _ := @Label.RChoice.exists_isFirstCentre_isSecondCentre_of_areConfigDomains_of_boxGauge
  -- Core lem:third-exists, the centre of the chain for all components of `Y₁` at once.
  have _ := @Label.RChoice.IsChainRegularTerm.exists_isRegularData_thirdLink_of_isChainDomains
  have _ := @HasSupportMovedMinimiser.exists_isChainCentreConstants
  -- Core lem:third-exists at the new background of a term, where there are centres of the chain.
  have _ := @Label.RChoice.exists_isChainCentreTerm
  have _ := @MinimiserConstants.exists_hasThirdHypothesesOn_of_isChainCentreTerm.{0}
  -- Core lem:third-exists, the centres of the chain on all its domains along the runs.
  have _ := @PreCouplingConstants.exists_eventually_hasChainCentreTerms
  -- Core prop:third-configuration, frames, real centre and restriction at a pair.
  have _ := @Label.AreSmallOld.isStageFrameValues_zero.{0}
  have _ := @Label.AreSmallOld.IsStageFrameValues.cutoff_mem.{0}
  have _ := @Label.AreSmallOld.IsStageFrameValues.cutoff_real.{0}
  have _ := @Label.AreSmallOld.IsThirdCentreAt.third_restriction_pair
  have _ := @Label.AreSmallOld.IsThirdCentreAt.third_link_centre_pair
  -- Core eq:third-smallness and prop:third-configuration, local bounds.
  have _ := @Label.AreSmallOld.third_cutoffs
  have _ := @Label.AreSmallOld.third_stage_cutoffs
  have _ := @Label.AreSmallOld.exists_third_boundary_sizes
  have _ := @Label.AreSmallOld.IsSecondOutput.thirdExponent_stage.{0}
  have _ := @Label.AreSmallOld.IsSecondOutput.third_configuration_pair.{0}
  -- Core lem:chain-link, lem:collar-flow. The identities on the bonds far from the domain.
  have _ := @LocalisedSetting.IsFarBond.exists_forall_expU_ne_specialUnitary_two
  have _ := @LocalisedSetting.isFarBond_of_lt_dinf
  have _ := @LocalisedSetting.IsCollarFlow.exists_expU_eq_mul
  -- The hypotheses of the results on chains and lower scales can be met.
  have _ := @BaseSmooth.hypotheses_one
  have _ := @LastTestMove.of_one
  have _ := @Label.AreSmallOld.exists_thirdSourceSplit_of_isPlain
  have _ := @Label.AreSmallOld.exists_moveBoxInputs_of_isPlain
  have _ := @Label.AreSmallOld.ThirdFormEstimates.of_inner_eq_zero
  have _ := @Label.AreSmallOld.ThirdRowEstimates.of_eq_empty
  have _ := @Label.AreSmallOld.hasInnerBound_of_eq_zero
  have _ := @Label.AreSmallOld.inThirdSurfaceCharts_zero
  have _ := @TermAction.LowerScalePairs.lowerScalePairs_singleton_two.{0}
  have _ := @TermAction.LowerScalePairs.isMovedCouplingRead_of_config_eq_one.{0}
  -- Core lem:third-exists, sec:constants, the constants of the runs with these centres together.
  have _ := @MinimiserConstants.BoxConstants.HasWilsonTailRuns.eventually_exists_isCentreRun
  have _ := @ZeroCouplingSetting.exists_eventually_hasChainCentreRuns
  -- Core prop:second-configuration, its functions, at a centre of the chain.
  have _ := @MinimiserConstants.exists_areSecondConfigMaps
  -- Core lem:third-exists along the runs.
  have _ := @ZeroCouplingSetting.exists_eventually_hasThirdExistsRuns
  -- Core sec:constants, def:evaluation-pairs, the radii of the pairs along the runs.
  have _ := @PreCouplingConstants.eventually_isWilsonMoveSmall
  -- Core def:chain-base, lem:layer-base, the bases at the new backgrounds along the runs.
  have _ := @ParameterConstants.TubeSetting.HasLayerConstants.isChainBase_newBackground
  -- Core lem:third-exists at the evaluation pairs along the runs.
  have _ := @ZeroCouplingSetting.exists_eventually_hasThirdPairRuns
  have _ := @Label.AreSmallOld.BoundaryProfile.unitNorm_le_of_isWilsonMoveSmall
  -- Core prop:third-configuration, case (4) on the cells of the two ends.
  have _ := @Label.AreSmallOld.IsSecondOutput.thirdExponent_stage_cells
  -- Core prop:third-configuration, the link with the gauge selected on cells.
  have _ := @Label.AreSmallOld.IsSecondOutput.third_configuration_cells.{0}
  -- Core prop:third-configuration, charges at the ends for the source.
  have _ := @Label.AreSmallOld.exists_third_box_distance
  have _ := @Label.AreSmallOld.ThirdRowEstimates.of_cells
  -- Core prop:third-configuration, restriction and real base of the third link.
  have _ := @Label.AreSmallOld.IsChainCentreAt.third_link_inputs
  have _ := @HasSupportMovedMinimiser.exists_third_label_inputs
  have _ := @Label.AreSmallOld.IsChainCentreAt.third_real_inputs
  -- Core prop:third-configuration, cut-offs on the label scales.
  have _ := @Label.AreSmallOld.IsSecondOutput.third_configuration_cutoffs.{0}
  -- Core prop:third-configuration, the common thresholds and assembly.
  have _ := @Label.AreSmallOld.exists_third_config_numbers
  have _ := @Label.AreSmallOld.IsSecondOutput.third_configuration_inputs.{0}
  -- Core prop:third-configuration, the case without a component.
  have _ := @Label.AreSmallOld.IsSecondOutput.third_configuration_empty
  -- Core prop:third-configuration, original parameters at the cell gauge.
  have _ := @Label.AreSmallOld.IsSecondConfigMap.third_analyticAt
  have _ := @Label.AreSmallOld.IsSecondConfigMap.third_real
  -- Core prop:third-configuration (ii), compare both blocks with their own centres.
  have _ := @Label.AreSmallOld.StageSourceData.thirdStageBound_le_sum
  have _ := @Label.AreSmallOld.stageSourceData_thirdStageData
  -- Core prop:third-configuration (i), the source on the full stencil.
  have _ := @Label.AreSmallOld.ThirdRowEstimates.split_of_stencil
  -- Core lem:third-exists and prop:third-configuration, the real pair and restriction.
  have _ := @Label.AreSmallOld.IsChainCentreAt.third_config_at_centre
  have _ := @Label.AreSmallOld.IsChainCentreAt.third_boundary_average
  have _ := @Label.AreSmallOld.IsChainCentreAt.third_restriction_of_rows
  -- Core prop:third-configuration, holomorphy on the stage supports.
  have _ := @Label.AreSmallOld.isAnalyticStageFrameValues_zero.{0}
  have _ := @Label.AreSmallOld.IsStageFrameValues.analytic_of_small.{0}
  have _ := @Label.AreSmallOld.IsAnalyticStageFrameValues.comp.{0, 0}
  have _ := @Label.AreSmallOld.IsSecondConfigMap.third_analyticAt_of_frames
  -- Core lem:stage-frame (b)–(d), logarithmic correction on common rows.
  have _ := @Label.AreSmallOld.StageCells.stageCutoffCells
  have _ := @Label.AreSmallOld.stageTransition_of_layer
  have _ := @Label.AreSmallOld.StageCutoffGauges.stageCutoffCells
  have _ := @Label.AreSmallOld.StageCutoffCells.hasStageRestriction
  have _ := @Label.AreSmallOld.StageCutoffCells.isLinkExponent
  have _ := @Label.AreSmallOld.StageCutoffCells.dataNorm_le
  have _ := @Label.AreSmallOld.stageTransition_le_stageFrameOmega
  -- Core lem:stage-frame (c), comparison on outgoing bonds and the deleted sites.
  have _ := @Label.AreSmallOld.stageInnerForm_eq_zero_of_boundary
  have _ := @Label.AreSmallOld.stageForms_of_parent
  have _ := @Label.AreSmallOld.exists_ready_not_stageStar_gauge
  -- Core lem:stage-frame (b),(c), full layer data and the axial gauges.
  have _ := @Label.AreSmallOld.StageCutoffGauges.linkData_of_parent
  have _ := @Label.IsSmallOld.IsStageFramePair.block_gauge
  -- Core lem:stage-frame (b),(d), straight rows and the determining points.
  have _ := @Label.AreSmallOld.stageStraight_rows
  have _ := @StageFrameData.Ready.stageGauge_near
  have _ := @StageFrameData.exists_stageCellsThreshold
  -- Core lem:stage-frame (b)–(d) and (ii), downstream of the cutoff comparison.
  have _ := @Label.AreSmallOld.exists_stageCutoffGauges_iff
  have _ := @Label.AreSmallOld.holeStar_of_stageCells
  have _ := @Label.AreSmallOld.IsStageFrameRun.field_from_cutoff_cells
  -- Core lem:stage-frame (b)–(d), one gauge at the shared ends.
  have _ := @LocalisedSetting.IsLinkExponent.eq_zero_of_spacingAt
  have _ := @Label.AreSmallOld.StageSharedCells.isLinkExponent
  have _ := @Label.AreSmallOld.StageSharedCells.dataNorm_le
  have _ := @Label.AreSmallOld.linkData_of_parent
  -- Core lem:stage-frame (c),(d), continuation across the hole.
  have _ := @Label.AreSmallOld.stageHoleFrame_one
  have _ := @Label.AreSmallOld.StageHoleFrame.tests
  have _ := @Label.AreSmallOld.exists_ready_holeFrame
  -- Core lem:stage-frame (b), the straight comparison in the box gauge.
  have _ := @Label.AreSmallOld.stageBox_rows
  -- Core lem:stage-frame (d), induction with the two continuations.
  have _ := @Label.AreSmallOld.ready_run_of_shared_data
  -- Core lem:stage-frame (d),(ii), the centre and the field of the run.
  have _ := @Label.AreSmallOld.IsAddedStageEnd.group_of_centre
  have _ := @Label.AreSmallOld.IsStageFrameRun.field_from_shared_run
  -- Core lem:chain-link. Its hypotheses, with the smallness on `Y'^∼`, hold for the trivial data.
  have _ := @LocalisedSetting.isLinkArgument_one
  -- Core prop:membership-moves. Its hypotheses make the forms of the three links small, as
  -- lem:chain-link and the three configurations need.
  have _ := @Label.AreSmallOld.isSmallForm_factorField.{0}
  have _ := @Label.AreSmallOld.HasMoveSources.isSmallForm_first.{0, 0}
  have _ := @Label.AreSmallOld.HasMoveSources.isSmallForm_second
  have _ := @Label.AreSmallOld.HasMoveSources.isSmallLinkArgument_third
  -- Core prop:membership-moves, eq:move-smallness. With `ϑ₃` small in terms of the constants of the
  -- first two configurations the three configurations apply, and the hypotheses can be met.
  have _ := @moveThreshold_pos
  have _ := @Label.AreSmallOld.IsMovePair.links_of_moveSmallness.{0, 0}
  have _ := @isFactorField_zero.{0}
  have _ := @HasMoveProfile.const
  have _ := @Label.AreSmallOld.exists_hasMoveSources_of_eq_zero
  have _ := @Label.AreSmallOld.exists_isMovePair_one.{0}
  -- Core lem:stage-frame (c), the second link and the surface at step N.
  have _ := @Label.AreSmallOld.stageHoleFrame_second
  have _ := @Label.AreSmallOld.exists_ready_last_holeFrame
  -- Core lem:stage-frame (a)–(d), recursion from the special link.
  have _ := @Label.AreSmallOld.stageFrameFamily_run
  -- Core lem:stage-frame (a), current at every stage and at the computed child.
  have _ := @Label.AreSmallOld.exists_stageFrameBase_current
  have _ := @Label.AreSmallOld.stageChildBase_current
  -- Core lem:stage-frame (d), summability of the charges and the suffix products.
  have _ := @Label.AreSmallOld.stageFrameFamily_pay
  have _ := @AdmissibleConstants.eventually_stageFamilyCharge
  -- Core lem:stage-frame (ii), first differences on the component stencil.
  have _ := @Label.AreSmallOld.holder_stageFrameProduct
  -- Core prop:third-configuration and prop:chain-excess, cut-off and enlarged stencil.
  have _ := @Label.AreSmallOld.ThirdRowEstimates.split_on_stencil
  -- Core lem:third-exists and prop:third-configuration at the evaluation pairs.
  have _ := @Label.AreSmallOld.HasThirdAtEvaluationPairs.third_link
  have _ := @Label.AreSmallOld.HasThirdAtPair.thirdPairInputs
  have _ := @ZeroCouplingSetting.exists_eventually_hasThirdConfigChainRuns
  -- Core prop:boundary-fields, the first field at the pairs of the constructions.
  have _ := @IsLayerPairRep.isBoxArgument
  have _ := @MinimiserConstants.SuppliesFirstBoundary.of_explicitConditions.{0}
  -- Core lem:first-frame-admissible (iii), at the first configuration.
  have _ := @Label.AreSmallOld.IsFirstOutput.isCubeFieldDefined_second
  -- Core prop:boundary-fields, the first configuration and the second field at a pair of the moves.
  have _ := @MinimiserConstants.SuppliesSecondBoundary.of_isMovePair.{0, 0}
  -- Core eq:boundary-field-condition for the first two fields, as prop:membership-moves uses it.
  have _ := @Label.AreSmallOld.boundaryProfile_first
  have _ := @Label.AreSmallOld.boundaryProfile_second
  -- Core lem:stage-frame (a),(c),(d), fine bonds of the enlarged domain.
  have _ := @Label.AreSmallOld.IsSecondOutput.bondBounds_lastStage_of_thirdInner
  have _ := @Label.AreSmallOld.exists_ready_last_budget
  have _ := @Label.AreSmallOld.stageFrameFamily_run_of_form_control
  -- Core prop:third-configuration, memberships on the enlarged domain of the link.
  have _ := @Label.AreSmallOld.thirdField_mem_lieC
  have _ := @Label.AreSmallOld.IsSecondOutput.extend_gauge
  -- Core prop:membership-moves, eq:third-smallness and prop:third-inside.
  have _ := @Label.AreSmallOld.exists_third_move_threshold
  have _ := @Label.AreSmallOld.AreSecondConfigMaps.firstTwoLinks
  have _ := @Label.AreSmallOld.HasMoveSources.third_smallness
  have _ := @MinimiserConstants.IsCollarFlowConstants.exists_third_radius
  have _ := @exists_third_log_bound
  have _ := @Label.AreSmallOld.HasThirdAtPair.inside
  -- Core prop:third-configuration on both bases of a run.
  have _ := @Label.AreSmallOld.HasThirdAtPair.inside_of_moveSmallness
  have _ := @MinimiserConstants.BoxConstants.HasThirdConfigChainRuns.exists_pair_terms
  -- Core lem:stage-frame (b),(c), common radius and tests at the two ends.
  have _ := @HasSupportMovedMinimiser.exists_stageFrame_tests
  have _ := @Label.IsSmallOld.IsStageFramePair.analyticAt_relative.{0}
  have _ := @Label.IsSmallOld.IsStageFramePair.real_relative.{0}
  have _ := @LocalisedSetting.isLinkCentre_of_stageRows
  have _ := @Label.AreSmallOld.IsAddedStageEnd.isThirdRowFactor
  -- Core lem:stage-frame (a), the product representative in eq:base.
  have _ := @Label.AreSmallOld.stageChildBase_current_of_charge
  -- Core lem:stage-frame, step N and the surface part of eq:third-objects.
  have _ := @Label.AreSmallOld.IsSecondArgument.stage_box_budget
  have _ := @Label.AreSmallOld.stageInitialInner_eq_of_mem
  have _ := @Label.AreSmallOld.IsSecondOutput.stageInitialInner_on_strip
  have _ := @Label.AreSmallOld.IsSecondOutput.stageInitialInner_deleted
  -- Core lem:stage-frame (ii), the component modulus for prop:third-configuration.
  have _ := @Label.AreSmallOld.ThirdFormModuli.of_stageFrameProduct
  -- Core prop:membership-moves, the pair over a base for the chain, with V₀[𝐔] in all components.
  have _ := @Label.AreSmallOld.IsChainBase.exists_isMovePair.{0}
  have _ := @Label.AreSmallOld.boxField_pairArguments
  -- Core prop:boundary-fields, the numbers at the radii of the constructions.
  have _ := @BoundaryFieldNumbers.HasScales.exists_isMoveScale
  have _ := @BoundaryFieldNumbers.HasScales.eventually_exists_isMoveScale
  -- Core lem:base-current (ii), the forms of the current of the base on the domain of a link.
  have _ := @IsConstructionPair.exists_forms
  -- Core prop:boundary-fields, the second field at any first configuration.
  have _ := @MinimiserConstants.exists_second_boundary_at
  have _ := @Label.AreSmallOld.IsFirstOutput.isCubeFieldDefined_of_scale
  -- Core prop:membership-moves, the sources of the moves from the first two boundary fields.
  have _ := @MinimiserConstants.SuppliesSecondBoundaryAt.hasMoveSources.{0, 0}
  -- Core lem:stage-frame (c), full support comparison from the inner chart and exterior rows.
  have _ := @MinimiserConstants.eventually_exists_hasSupportFieldDifferenceDecay
  have _ := @Label.AreSmallOld.stageFrameFamily_linkMomentBound
  have _ := @Label.AreSmallOld.stageFrameFamily_run_of_linkMomentBound
  -- Core prop:third-configuration, the real centre at the vanishing boundary fields.
  have _ := @Label.AreSmallOld.exists_third_centre_numbers
  have _ := @Label.AreSmallOld.IsChainCentreAt.third_link_centre_of_stages.{0}
  -- Core prop:first-configuration at both bases of prop:membership-moves.
  have _ := @StageNumbers.HasFirstBoxesAtPairs.isFirstBoxes
  have _ := @MinimiserConstants.BoxConstants.HasThirdConfigChainRuns.exists_pair_terms_with_boxes
  -- Core def:chain-fields, lem:nested-dirichlet: the Dirichlet domains of the three fields lie in
  -- the supports, and the families of the chain on them exist.
  have _ := @Label.labelFieldDomain_subset_support
  have _ := @Label.AreSmallOld.firstFieldDomain_subset
  have _ := @Label.AreSmallOld.secondFieldDomain_subset_inter
  have _ := @Label.exists_chainFamilies_fieldDomains
  -- Core, after def:chain-fields: the constraint fields of the three fields vanish off the bonds of
  -- their Dirichlet domains.
  have _ := @Label.AreSmallOld.firstFieldRows_eq_zero_of_notMem_domain
  have _ := @Label.AreSmallOld.secondFieldRows_eq_zero_of_notMem_domain
  have _ := @Label.AreSmallOld.thirdFieldRows_eq_zero_of_notMem_domain
  have _ := @Label.AreSmallOld.cutRows_support_thirdFieldRows_eq_zero
  have _ := @Label.AreSmallOld.pairLabelData_eq_oldField
  -- Core lem:nested-dirichlet(iii), (iv), for triples read on sets larger than the domains.
  have _ := @RetainedVariational.IsDirichletTriple.tripleSolCan_eq
  -- Core lem:nested-dirichlet after def:chain-fields: at the parameters one the three fields on
  -- their Dirichlet domains are those on the torus.
  have _ := @Label.AreSmallOld.firstField_one_eq_univ
  have _ := @Label.AreSmallOld.secondField_one_eq_univ
  have _ := @Label.AreSmallOld.thirdField_one_eq_univ
  -- Core prop:first-configuration, before the second field is formed.
  have _ := @Label.AreSmallOld.IsFirstOutputMap.isFirstOutput_of_scale.{0, 0}
  -- Core prop:boundary-fields, the numbers at the maps of the first two configurations.
  have _ := @MinimiserConstants.exists_boundary_fields_with_maps
  -- Core prop:membership-moves, the first two links with the third field as the only input.
  have _ := @Label.AreSmallOld.AreSecondConfigMaps.exists_forms_firstTwoLinks.{0, 0}
  have _ := @BoundaryFieldNumbers.HasScales.eventually_exists_move
  -- Core eq:move-smallness at the fixed box centre of prop:third-configuration.
  have _ := @StageNumbers.HasFirstBoxesOfSize.isFirstBoxes
  have _ := @MinimiserConstants.BoxConstants.exists_eventually_hasRunFirstBoxesOfSize
  -- Core lem:third-exists and prop:third-configuration, simultaneous tests along the runs.
  have _ := @ZeroCouplingSetting.exists_eventually_hasThirdConfigChainRunsWithBounds
  have _ := @Label.AreSmallOld.HasThirdAtPair.inside_of_box_size
  have _ := open MinimiserConstants.BoxConstants in
    @HasThirdConfigChainRunsWithBounds.exists_pair_terms_with_numbers
  -- Core prop:third-configuration on the refinement containing components.
  have _ := @Label.AreSmallOld.IsThirdEvaluation.link_centre.{0}
  have _ := @Label.AreSmallOld.IsThirdEvaluation.third_configuration.{0}
  -- Core prop:third-inside, lem:chain-link and prop:third-configuration.
  have _ := @ZeroCouplingSetting.exists_eventually_hasThirdInsideRuns
  have _ := open MinimiserConstants.BoxConstants in
    @HasThirdConfigChainRunsWithBounds.exists_pair_terms_of_link
  have _ := @Label.RChoice.IsChainRegularTerm.starForms_le_of_chainRegularTerm
  -- Core prop:third-configuration, the fixed tests and both cases at the evaluation pair.
  have _ := @Label.AreSmallOld.IsThirdEvaluation.reference_tests_of_term.{0}
  have _ := @Label.AreSmallOld.IsThirdEvaluation.third_configuration_cases.{0}
  -- Core lem:stage-frame (c),(d), including the continuation through the hole.
  have _ := @StageFrameData.Ready.exists_analytic_gauge_extension
  have _ := @Label.AreSmallOld.stageFrameFamily_analytic_inputs
  -- Core lem:stage-frame (b)–(d), source and corrected exponent on the internal rows.
  have _ := @Label.AreSmallOld.stageFrameFamily_source
  have _ := @Label.AreSmallOld.stageFrameFamily_rows
  -- Core lem:stage-frame (b), the common straight values and the restricted centre.
  have _ := @Label.AreSmallOld.isLinkCentre_of_stageFrame
  -- Core lem:stage-frame (b)–(d), one charge for the strips and the two recurrences.
  have _ := @AdmissibleConstants.eventually_stageFramePlan
  have _ := @StageFrameCharges.strips
  have _ := @StageFrameCharges.inner
  have _ := @StageFrameCharges.bonds
  -- Core lem:stage-frame (b), common rows up to the box and the added rows.
  have _ := @Label.AreSmallOld.isLinkCentre_of_stageBox
  -- Core lem:stage-frame (b)–(d), source, endpoint factors and shared cells.
  have _ := @StageFrameCharges.rows_of_parent
  -- Core lem:stage-frame (i), the family below the last link.
  have _ := @StageFrameCharges.run_of_box
  -- Core lem:stage-frame (b), the free field and the gauges on and across the box.
  have _ := @Label.IsBoxPairCentreAt.stageBox_free
  have _ := @Label.AreSmallOld.exists_stageBox_comparison
  -- Core lem:stage-frame (a),(d), current and normalised gauge at the child budget.
  have _ := @StageFrameCharges.base_of_parent
  -- Core lem:stage-frame (b)–(d), the paste against the real box centre.
  have _ := @Label.AreSmallOld.stageFrameFamily_paste
  trivial

end CoreLean.WilsonLoop
