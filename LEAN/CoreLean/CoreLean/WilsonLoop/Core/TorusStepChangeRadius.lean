module

public import CoreLean.WilsonLoop.Core.FluctuationChangeRadius
public import CoreLean.WilsonLoop.Core.GaussianNormalisationSetting
public import CoreLean.WilsonLoop.Core.TorusRegularLevel
public import CoreLean.WilsonLoop.Core.TorusStepMeasurable
public import CoreLean.WilsonLoop.Core.TorusWeightSymm

/-!
# Changing the log radius in a step on the torus

The step in Core `eq:step-torus-identity` uses the log radius in the averages,
the coordinates and the mean transports. We compare these operations for the
same background at two radii. This is one step towards strengthening [WL]
`lem:infinite-volume`(iv), where the construction has a single choice of constants.

## Main definitions and results

* `TorusStepDomain` collects the domains of the averages, operators and coordinates.
  `exists_torusStepDomain` gives a positive regularity threshold uniform in the torus
  and level for each radius.
* `torusGaussForm_congr_radius` and `gaussianNormalisation_congr_radius` compare
  the Gaussian form and normalisation of [WL] `eq:gaussian-normalisation`.
* `torusMovedField_congr_radius` and `torusExponent_congr_radius` compare the
  moved field and exponent of Core `eq:fluctuation-weight` and `eq:localised-action`.

## Implementation notes

The background comparison is separate from the radius comparison. The old actions
need only agree at the background and at the minimiser of the moved field.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup PairConcrete

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r r' : ℝ}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {n : ℕ} {hn : n + 1 ≤ S.k}

/-! ### Averages and mean transports -/

/-- The iterated averages in Core `def:average` agree on the common closed domain
`𝒪` of `lem:average-domain`. Strict loop bounds are unnecessary for values. -/
theorem fieldAverage_congr_radius (hr : G.IsLogRadius r) (hr' : G.IsLogRadius r')
    (hj : n ≤ S.k) {U : GField G S.size}
    (h : U.cast (S.fineSize_cellNum (hj.trans (Nat.le_add_left _ _))) ∈ avgDomain hr S.L n)
    (h' : U.cast (S.fineSize_cellNum (hj.trans (Nat.le_add_left _ _))) ∈ avgDomain hr' S.L n) :
    fieldAverage S hr n hj U = fieldAverage S hr' n hj U := by
  have heq := (toConfig_fieldAverage_cast_eq_Mpow_LogM hr S hj U h).trans
    (toConfig_fieldAverage_cast_eq_Mpow_LogM hr' S hj U h').symm
  simpa only [GField.cast_cast, GField.cast_rfl] using
    congrArg (GField.cast (Scales.cellNum_eq_nn hj).symm) (GField.toConfig_injective heq)

omit [CompactSpace G.carrier] in
/-- The mean transports in Core `def:group-mean`(ii) agree on the common domain. -/
theorem TransportRule.mean_transport_congr_radius (hr : G.IsLogRadius r)
    (hr' : G.IsLogRadius r') (hG : G.LieInput) {V : GField G (S.cellNum n)}
    {z : Site (S.cellNum n)} (h : S.MeanDomain hn (meanRadiusOf r) V.toConfig z)
    (h' : S.MeanDomain hn (meanRadiusOf r') V.toConfig z) :
    (mean S hr hG).transport n hn V z = (mean S hr' hG).transport n hn V z :=
  meanOfRadius_transport_eq (hr.isMeanRadius hG) (hr'.isMeanRadius hG) hn h h'

omit [CompactSpace G.carrier] in
/-- Core `eq:gauge-fixing-function` agrees for two mean rules wherever the transports
used in the sum are defined for both. -/
theorem TransportRule.gaugeFixingFunction_congr_radius (hr : G.IsLogRadius r)
    (hr' : G.IsLogRadius r') (hG : G.LieInput) {P : Finset (S.cells (n + 1) hn).Idx}
    {V : GField G (S.cellNum n)}
    (h : ∀ z ∈ S.offCentrePoints n hn P, S.MeanDomain hn (meanRadiusOf r) V.toConfig z)
    (h' : ∀ z ∈ S.offCentrePoints n hn P, S.MeanDomain hn (meanRadiusOf r') V.toConfig z) :
    (mean S hr hG).gaugeFixingFunction n hn P V =
      (mean S hr' hG).gaugeFixingFunction n hn P V := by
  refine sum_congr rfl fun z hz ↦ ?_
  rw [mean_transport_congr_radius hr hr' hG (h z hz) (h' z hz)]

variable [NeZero N] [NeZero R]

omit [NeZero R] in
/-- The plaquette condition of Core `def:regular-data` puts torus data in the domain
of `def:group-mean`(ii) at every site when the block holonomies are small enough. -/
theorem meanDomain_of_isRegularData {s ε : ℝ}
    {hs : G.IsLogRadius s} {V : GField G (S.cellNum n)}
    (hV : IsRegularData hs (DomainSeq.torus S e he R n (Nat.le_of_succ_le hn)) univ
      (Data.ofLayer n V) ε)
    (hε : 0 ≤ ε)
    (hsmall : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * ε) ≤ meanRadiusOf r) :
    ∀ z, S.MeanDomain hn (meanRadiusOf r) V.toConfig z := by
  rw [DomainSeq.torus_isRegularData_univ_iff, Data.ofLayer_same] at hV
  exact Scales.meanDomain_of_forall_plaqDev_le hn hε hV hsmall
    ((meanRadiusOf_le_inv_1024 r).trans (by norm_num))

/-! ### A common domain at the background -/

/-- The conditions at a fine field for using the holomorphic averages and the coordinates
of Core `def:unit-form`, `def:coordinate-setting`. They hold on sufficiently regular fields
by `exists_torusStepDomain`. -/
structure TorusStepDomain (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT)
    (R : ℕ) [NeZero R] (r : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k) (U : GField G S.size) : Prop where
  /-- Strict loop bounds through the last average, whose derivatives enter the form. -/
  loops : U.AvgLoopsLtInBelow S r (n + 1)
  /-- The operators on the old sequence can be read at the holomorphic averages. -/
  agrees : (torusUnitData hG S e he R r n hn U.toConfig).pair.AgreesWithHolomorphic
  /-- The reference configuration satisfies Core `lem:unit-average-bond` at every bond. -/
  coordinates : IsCoordinateSetting G r (torusStepSets S e he R n hn)
    (torusUnitData hG S e he R r n hn U.toConfig).config
    (torusUnitData hG S e he R r n hn U.toConfig).config

/-- A uniform neighbourhood of regular fields lies in the domain at each radius
(Core `lem:average-domain`, `prop:unit-linearising`(iv), `def:unit-form`). -/
theorem exists_torusStepDomain [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL : 0 < L) :
    ∃ β > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R],
      2 * S.L ≤ R * S.L ^ e → ∀ {n : ℕ} (hn : n + 1 ≤ S.k) {α : ℝ}, 0 ≤ α → α ≤ β →
      ∀ U : GField G S.size, SupportField.restrict univ U ∈
        regularFields (DomainSeq.torus S e he R (n + 1) hn) univ hG α →
        TorusStepDomain hG S e he R r n hn U := by
  obtain ⟨a, ha, hloops⟩ := exists_avgLoopsLtInBelow_of_mem_regularFields hG hr L
  obtain ⟨b, hb, hnear⟩ := DomainSeq.exists_isNearTrivialWith_stepData hr L
  refine ⟨min a (min b (regAvgSmallConst G r L)),
    lt_min ha (lt_min hb (regAvgSmallConst_pos G hr.pos hL)),
    fun {S} hS e he R _ hRM n hn α hα hβ U hU ↦ ?_⟩
  subst L
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hβ
  obtain ⟨h₃, h₄⟩ := le_min_iff.mp h₂
  let D := DomainSeq.torus S e he R (n + 1) hn
  let J := current (S.spacing 0 : ℂ) hG U.toConfig
  refine ⟨hloops rfl hn hα h₁ U hU,
    D.stepData_pair_agreesWithHolomorphic_of_mem_regularFields hr hRM hG hα h₄ hU hn J, ?_⟩
  rw [torusUnitData_eq_stepData, D.config_stepData_toConfig hr, isCoordinateSetting_self_iff]
  intro c hc
  obtain ⟨u, A, hu, -⟩ := hnear rfl D hRM hn U hα h₃
    (.of_restrict_mem_regularFields_univ hG hα hU (Nat.le_of_succ_le hn)) J c hc
  rw [D.config_stepData_toConfig hr] at hu
  exact ⟨u, A, hu⟩

/-! ### The Gaussian form and normalisation -/

variable {hG : G.LieInput} {U : GField G S.size}

omit [CompactSpace G.carrier] in
/-- Changing the radius in the projected form of Core `def:unit-form`(iii) only
requires agreement of the bilinear form and of the projection on the common configuration. -/
theorem unitRealForm_congr_radius {L m : ℕ} [NeZero (L * m)] {d : UnitFormData N L m}
    (hc : ({ d with r := r } : UnitFormData N L m).config = d.config)
    (hp : unitProj r L d.config d.sets.coarse = unitProj d.r L d.config d.sets.coarse)
    (hf : unitForm hG { d with r := r } = unitForm hG d)
    (T : Finset (Fin 4 × Site (L * m))) :
    unitRealForm hG ({ d with r := r } : UnitFormData N L m) T = unitRealForm hG d T := by
  refine QuadraticMap.ext fun B ↦ ?_
  rw [unitRealForm_apply, unitRealForm_apply, hf, UnitFormData.proj_apply,
    UnitFormData.proj_apply, hc]
  simp only [hp]

section Forms

variable (hr : G.IsLogRadius r) (hr' : G.IsLogRadius r')
  (h : TorusStepDomain hG S e he R r n hn U) (h' : TorusStepDomain hG S e he R r' n hn U)

include hr h

omit [NeZero N] in
/-- At the unit configuration `M^n U` the last loops are interior (Core `lem:average-domain`). -/
theorem TorusStepDomain.avgLoopsLtIn :
    (torusUnitData hG S e he R r n hn U.toConfig).config.AvgLoopsLtIn r S.L := by
  rw [torusUnitData_eq_stepData, DomainSeq.config_stepData_toConfig hr]
  exact (GField.avgLoopsLtInBelow_iff S hr).1 h.loops n n.lt_succ_self hn

include hr' h'

omit [NeZero N] in
/-- The reference configurations of the unit data agree (Core `eq:evaluation-field`).
The data themselves retain the chosen radius in their `r` field. -/
theorem torusUnitData_config_congr_radius :
    (torusUnitData hG S e he R r n hn U.toConfig).config =
      (torusUnitData hG S e he R r' n hn U.toConfig).config := by
  rw [torusUnitData_eq_stepData, torusUnitData_eq_stepData,
    DomainSeq.config_stepData_toConfig hr, DomainSeq.config_stepData_toConfig hr',
    fieldAverage_eq_of_avgLoopsLtInBelow hr hr' (Nat.le_of_succ_le hn)
      (h.loops.mono n.le_succ) (h'.loops.mono n.le_succ)]

/-- The two torus data give the same bilinear form in Core `eq:unit-form`.
The pair operators and the first two derivatives agree with their holomorphic versions. -/
theorem torusUnitData_congr_radius :
    unitForm hG (torusUnitData hG S e he R r n hn U.toConfig) =
      unitForm hG (torusUnitData hG S e he R r' n hn U.toConfig) := by
  have hc := torusUnitData_config_congr_radius hr hr' h h'
  have hv := h.avgLoopsLtIn hr
  rw [hc] at hv
  have hv' := h'.avgLoopsLtIn hr'
  refine unitForm_congr_radius (d := torusUnitData hG S e he R r' n hn U.toConfig)
    (r := r) hc ((blockOperator_withAverages hG h.agrees).symm.trans
      (blockOperator_withAverages hG h'.agrees))
    ((H1_withAverages hG h.agrees).symm.trans (H1_withAverages hG h'.agrees))
    (unitQ_congr_radius S.odd_L hv hv') ?_
  refine LinearMap.ext fun B ↦ LinearMap.ext fun B' ↦ funext fun μ ↦ funext fun y ↦ ?_
  exact (unitC2Bilin_apply_eq_Ct2bil S.odd_L (hv μ y) B B').trans
    (unitC2Bilin_apply_eq_Ct2bil S.odd_L (hv' μ y) B B').symm

/-- The normalisation in [WL] `eq:gaussian-normalisation` agrees on the common domain. -/
theorem gaussianNormalisation_congr_radius :
    gaussianNormalisation hG S e he R r n hn U.toConfig =
      gaussianNormalisation hG S e he R r' n hn U.toConfig := by
  have hc := torusUnitData_config_congr_radius hr hr' h h'
  exact unitGaussianNormalisation_eq_of_changeRadius hG S.odd_L
    (torusUnitData hG S e he R r' n hn U.toConfig) (r := r) h'.agrees h.agrees hc
    (h'.avgLoopsLtIn hr') (hc ▸ h.avgLoopsLtIn hr)

end Forms

/-! ### The objects of a step at the same two minimal configurations -/

variable {hr : G.IsLogRadius r} {hr' : G.IsLogRadius r'} {a₀ a₁ a₀' a₁' : ℝ}
  {W : GField G (S.cellNum (n + 1))}

omit [NeZero N] in
/-- The reference field of Core `eq:evaluation-field` lies in the coordinate setting
at the background. -/
theorem TorusStepDomain.isCoordinateSetting_torusReference
    (h : TorusStepDomain hG S e he R r n hn
      (torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W)) :
    IsCoordinateSetting G r (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀ a₁ n hn W).toConfig
      (torusReference hr hG S e he R a₀ a₁ n hn W).toConfig := by
  rw [torusReference_eq_fieldAverage]
  have hv := h.coordinates
  rw [torusUnitData_eq_stepData, DomainSeq.config_stepData_toConfig hr] at hv
  exact hv

variable (hW : torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W =
    torusBackground hr' hG S e he R a₀' a₁' (n + 1) hn W)
  (h : TorusStepDomain hG S e he R r n hn (torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W))
  (h' : TorusStepDomain hG S e he R r' n hn (torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W))

include hW h h'

omit [NeZero N] in
/-- The two reference fields of Core `eq:evaluation-field` agree. -/
theorem torusReference_congr_radius :
    torusReference hr hG S e he R a₀ a₁ n hn W =
      torusReference hr' hG S e he R a₀' a₁' n hn W := by
  rw [torusReference_eq_fieldAverage, torusReference_eq_fieldAverage, ← hW,
    fieldAverage_eq_of_avgLoopsLtInBelow hr hr' (Nat.le_of_succ_le hn)
      (h.loops.mono n.le_succ) (h'.loops.mono n.le_succ)]

/-- The form `Γ` of Core `thm:small-field-step`(iii) agrees at the two radii. -/
theorem torusGaussForm_congr_radius :
    torusGaussForm hr hG S e he R a₀ a₁ n hn W =
      torusGaussForm hr' hG S e he R a₀' a₁' n hn W := by
  rw [torusGaussForm_eq_unitRealForm, torusGaussForm_eq_unitRealForm, ← hW]
  have hc := torusUnitData_config_congr_radius hr hr' h h'
  have hv := h.coordinates
  rw [hc] at hv
  exact unitRealForm_congr_radius (r := r)
    (d := torusUnitData hG S e he R r' n hn
      (torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W).toConfig) hc
    (hv.unitProj_congr_radius hr hr' S.odd_L (S.two_le_cellNum _)
      h'.coordinates) (torusUnitData_congr_radius hr hr' h h') _

variable {g : ℝ} {A : TorusFluct hG S e he R n hn} (hg : 0 ≤ g)
  (hA : A ∈ fluctDomain hG g (min (fluctCoordRadius r S.L) (fluctCoordRadius r' S.L)))

include hg hA

omit [NeZero N] in
private theorem torusMovedField_and_ratio_congr_radius :
    torusMovedField hr hG S e he R a₀ a₁ n hn g W A =
      torusMovedField hr' hG S e he R a₀' a₁' n hn g W A ∧
    torusJacobianRatio hr hG S e he R a₀ a₁ n hn g W A =
      torusJacobianRatio hr' hG S e he R a₀' a₁' n hn g W A := by
  have hv := torusReference_congr_radius hW h h'
  have hs := h.isCoordinateSetting_torusReference
  rw [hv] at hs
  rw [hW] at h'
  have hs' := h'.isCoordinateSetting_torusReference
  have hm := S.two_le_cellNum (n + 1)
  have ht := le_min (fluctCoordRadius_pos hr.pos S.L_pos).le
    (fluctCoordRadius_pos hr'.pos S.L_pos).le
  have hB := norm_lieForm_smul_le_of_mem_fluctDomain hg ht hA
  constructor
  · rw [torusMovedField, torusMovedField, hv, fluctCoord_congr_radius hr hr' S.odd_L hm hB hs hs']
  · rw [torusJacobianRatio, torusJacobianRatio, hv,
      fluctJacobian_congr_radius hr hr' S.odd_L hm hs hs' hB,
      fluctJacobian_congr_radius hr hr' S.odd_L hm hs hs' (hG := hG) (B := 0)
        (by rw [map_zero, norm_zero]; exact ht)]

omit [NeZero N] in
/-- The moved field in Core `eq:fluctuation-weight` agrees on the common coordinate domain. -/
theorem torusMovedField_congr_radius :
    torusMovedField hr hG S e he R a₀ a₁ n hn g W A =
      torusMovedField hr' hG S e he R a₀' a₁' n hn g W A :=
  (torusMovedField_and_ratio_congr_radius hW h h' hg hA).1

omit [NeZero N] in
/-- Both Jacobians in the ratio of Core `eq:fluctuation-weight` agree. -/
theorem torusJacobianRatio_congr_radius :
    torusJacobianRatio hr hG S e he R a₀ a₁ n hn g W A =
      torusJacobianRatio hr' hG S e he R a₀' a₁' n hn g W A :=
  (torusMovedField_and_ratio_congr_radius hW h h' hg hA).2

variable {ε : ℝ} (hε : 0 ≤ ε)
  (hsmall : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * ε) ≤
    min (meanRadiusOf r) (meanRadiusOf r'))
  (hV : IsRegularData hr (DomainSeq.torus S e he R n (Nat.le_of_succ_le hn)) univ
    (Data.ofLayer n (torusMovedField hr hG S e he R a₀ a₁ n hn g W A)) ε)
  (hM : torusBackground hr hG S e he R a₀ a₁ n (Nat.le_of_succ_le hn)
      (torusMovedField hr hG S e he R a₀ a₁ n hn g W A) =
    torusBackground hr' hG S e he R a₀' a₁' n (Nat.le_of_succ_le hn)
      (torusMovedField hr hG S e he R a₀ a₁ n hn g W A))

include hε hsmall hV hM

/-- The remainder of Core `eq:fluctuation-weight` agrees when the minimisers of the
moved field agree and the moved data are regular within both mean radii. -/
theorem torusRemainder_congr_radius :
    torusRemainder hr hG S e he R a₀ a₁ n hn g W A =
      torusRemainder hr' hG S e he R a₀' a₁' n hn g W A := by
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hsmall
  have hfix := TransportRule.gaugeFixingFunction_congr_radius hr hr' hG (hn := hn)
    (P := univ)
    (fun z _ ↦ meanDomain_of_isRegularData hV hε h₁ z)
    (fun z _ ↦ meanDomain_of_isRegularData hV hε h₂ z)
  rw [torusRemainder_eq, torusRemainder_eq, torusGaugeFixing, torusGaugeFixing,
    ← torusMovedField_congr_radius hW h h' hg hA, hM, hW, hfix,
    torusJacobianRatio_congr_radius hW h h' hg hA, torusGaussForm_congr_radius hW h h']

/-- The exponents in Core `eq:localised-action` agree for two radii and two old actions
agreeing at the two minimal configurations. The regularity test on the moved data and
both comparisons of old actions are at the fields of the first setting. -/
theorem torusExponent_congr_radius {E E' : GField G S.size → ℝ}
    (hEW : E (torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W) =
      E' (torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W))
    (hEM : E (torusBackground hr hG S e he R a₀ a₁ n (Nat.le_of_succ_le hn)
        (torusMovedField hr hG S e he R a₀ a₁ n hn g W A)) =
      E' (torusBackground hr hG S e he R a₀ a₁ n (Nat.le_of_succ_le hn)
        (torusMovedField hr hG S e he R a₀ a₁ n hn g W A))) :
    torusExponent hr hG S e he R a₀ a₁ n hn g E W A =
      torusExponent hr' hG S e he R a₀' a₁' n hn g E' W A := by
  rw [torusExponent_eq, torusExponent_eq,
    torusRemainder_congr_radius hW h h' hg hA hε hsmall hV hM,
    ← torusMovedField_congr_radius hW h h' hg hA, ← hM, ← hW, hEW, hEM]

end CoreLean.WilsonLoop
