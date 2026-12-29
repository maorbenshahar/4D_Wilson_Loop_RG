module

public import CoreLean.WilsonLoop.Core.GluedFieldRegular
public import CoreLean.WilsonLoop.Core.GluedNearAtPair
public import CoreLean.WilsonLoop.Core.LabelFamilies
public import CoreLean.WilsonLoop.Core.ThirdConstraintAtPair
public import CoreLean.WilsonLoop.Core.WilsonBodyOuterAtRealFields
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Mul

/-!
# The third field of the body at a real pair — `lem:boundary-field-third`

The third field `𝐇₁` of the chain of the body of a component `X` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:chain-fields`, `prop:membership-operation`) is
formed in a frame of the glued pair, which consists of the second configuration `c₂` on `𝒴` and of
the inner part `U₂` of the minimiser of the cut sequence.  At a real pair the configuration of this
frame is a gauge field, `Label.AreSmallOld.chainGluedField`.  This file proves that the frame has
then the property `Label.AreSmallOld.IsRealThirdField`, which the bound of `ω'_T` asks
(`MinimiserConstants.exists_hasWilsonBodyOuterBound_of_isRealThirdField`), if the source of `𝐇₁`
satisfies `eq:cut-source-supposition` with a small number `Σ`.

## Main statements

* `Label.AreSmallOld.bodySecondConfig_eq_centredMinimiser` and
  `Label.AreSmallOld.chainGluedField_eqOnBondsIn_bodySecondConfig` identify the configuration
  of the pair in the frames of the body.
* `MinimiserConstants.isRealThirdField_of_isRealLabelStagesAt`: at a pair at which the label is
  real, with small numbers.
* `MinimiserConstants.isRealThirdField_of_hasScaledConditions`: at the real pairs of the
  constructions, for couplings `ĝ_k ≤ γ₀`.

## Implementation notes

* **The three parts.**  The glued field is regular (`lem:inner-regular`,
  `MinimiserConstants.exists_forall_eventually_chainGluedField_mem_regularFields`), so the
  quadruple of the frame is admissible.  It is near the last stage of the label
  (`Label.AreSmallOld.exists_forall_isGluedNear_of_isRealMinimiser`), so the constraint field is
  small (`Label.AreSmallOld.exists_bodyThirdFieldRows_chainGluedField_le`).  The source is a
  hypothesis; it is `lem:cut-source-size`.
* **The bound of the constraint field** is a multiple of `a_⋆` and not of the size `ρ_{0,n}` of the
  pair, as `eq:third-constraint` has it.  This is enough here, since the Core asks the smallness of
  `a_⋆` against `c₁₂e^{-112κ₁}` for the source too.  The bound of `𝐇₁` by `ρ_{0,n}`,
  `eq:boundary-field-third`, does not follow.
* **The order of the constants.**  The threshold of `B₃a^v_1` and of the numbers of the centres
  depends on `G`, `r_G` and `L` only, and comes before the numbers `K` of `thm:minimiser`.  The
  threshold of `a_⋆` comes after the bound `κ₀` of `κ₁`, that of the second configuration after
  `a_⋆`, and that of the couplings after `M`.
* **The transformation of the frame** is any function with values in `G`.  In the Core it is `𝗄₂` of
  `lem:second-pair-frame`, in which the source is estimated.

## References

* Core `lem:boundary-field-third`, `eq:third-constraint`, `eq:cut-source-supposition`,
  `lem:cut-source-size`, `lem:inner-regular`, `lem:glued-admissible`, `lem:component-hypotheses`,
  `def:chain-fields`, `def:box-fluctuation`(v).
-/

@[expose] public section

open Filter Finset

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label SequenceIndex SupportField

variable {N : ℕ} {G : GaugeGroup N}

variable [NeZero N] [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {s : ℝ} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {κ : ℝ} {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ} {𝔓 : PairFrame N C.size}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {τ : ℓ.ChainParameters} {𝔣 : ChainFrames N C.size}

/-- For the fields of the body, `c₂` is the minimiser of the second link at its data
(Core, `def:chain-pair`(iv), `def:chain-fields`). Only the first frame enters the data. -/
theorem bodySecondConfig_eq_centredMinimiser :
    h𝒳.bodySecondConfig hL 𝔫 R s X 𝒵 E 𝔓 f τ 𝔣 =
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).centredMinimiser 𝔫.cubeTest.hG
        (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
        (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
        (h𝒳.bodySecondData hL 𝔫 R s X 𝒵 f 𝔓.pairConfig 0
          (h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E 𝔓 f τ 𝔣)
          (h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E 𝔓 τ)) :=
  h𝒳.secondConfig_eq_centredMinimiser hL 𝔫 R s X 𝒵 f 𝔓.pairConfig 0 _ _

/-- **The glued field in the frames of the body** (Core, `def:chain-fields`,
`lem:boundary-field-third`). With inner configuration `𝖢₂` from the term, the configuration of
the cut pair agrees on `𝖻_X^∼` with the glued gauge field of the real second minimiser. -/
theorem chainGluedField_eqOnBondsIn_bodySecondConfig (hX : X ∈ 𝒳)
    {F₀ : Data G C.toScales} {F₂ : GField G C.size} {α : ℝ}
    (hinner : 𝔣.inner = (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F₀).toConfig)
    (hF₂ : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRealMinimiser 𝔫.cubeTest.hG
      (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
      𝔫.cubeTest.a₀v (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
      (h𝒳.bodySecondData hL 𝔫 R s X 𝒵 f 𝔓.pairConfig 0
        (h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E 𝔓 f τ 𝔣)
        (h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E 𝔓 τ)) F₂ α) :
    EqOnBondsIn (ℓ.bodyDomain X 1) (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F₀ F₂).toConfig
      (ℓ.cutPairConfig P.toOperationParams 𝒳
        (h𝒳.bodySecondConfig hL 𝔫 R s X 𝒵 E 𝔓 f τ 𝔣) 𝔣.inner) := by
  rw [hinner, bodySecondConfig_eq_centredMinimiser]
  exact hF₂.chainGluedField_eqOnBondsIn h𝒳 hX

end Label.AreSmallOld

/-- **The third field of the body is real, with small data, at a pair at which the label is real**
(Core `lem:boundary-field-third`, `prop:membership-operation`, with `lem:inner-regular` and
`lem:glued-admissible`(iii)).

There is `c_K > 0`, which depends on `G`, `r_G` and `L` only, such that for the numbers `K` of
`thm:minimiser` with `B₃a^v_1 ≤ c_K`, for a large block size `M_c`, the numbers of
`thm:background-field`, those of `lem:argument-admissible`, and for `e, c_E > 0` there is `c > 0`
with the following property.  Let `e·e^{112κ₁} ≤ c₁₂`, and let the families of the label admit the
arguments up to `c_E`.

* The label in `X` is real at the pair with all its stages, with the numbers `a` and `ϑ`, its field
  on `𝐁_0` is at most `δ` and its coordinates are at most `δ_m`.
* The data `D_h` of the field `F₀` of the term are regular with `a` in every component, and `F₀` is
  the field of `X` next to `W_h(X)`.
* The second configuration of the chain is a gauge field `F₂`, with `α`, about a regular centre.
* The glued field passes the remaining tests of `IsRegularOffSupportPlus` with `B₃ a`.
  The operator tests outside `W⁺` remain open (MathePhysics#87).
* The numbers `a`, `α`, `δ + ϑ` and `∑ δ_m` are at most `c`, and `2L²α ≤ a`.

Then the frame of the glued field with its current and with any transformation in `G` satisfies
`Label.AreSmallOld.IsRealThirdField`, if its source decays from the cut with a number
`Σ ≤ c₁₂e^{-112κ₁}/2` (`eq:cut-source-supposition`; here `Σ` is `ρ`). -/
theorem MinimiserConstants.isRealThirdField_of_isRealLabelStagesAt [ConnectedSpace G.carrier]
    {r : ℝ} {L : ℕ} (hr : G.IsLogRadius r) (hG : G.LieInput) (hL₂ : 2 ≤ L) :
    ∃ cK > (0 : ℝ), ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      K.B₃ * K.a₁v ≤ cK → ∀ {Q : ComparisonConstants}, Q.ComparesAt hG hr L K.eM₁ K.R₂ →
      ∀ᶠ eMc in atTop, ∀ {Kd : BackgroundFieldNumbers}, HasSupportMovedMinimiser K hr hG Kd →
      ∀ {A₀ : ArgumentNumbers}, A₀.Supplies hG L → ∀ {e cE : ℝ}, 0 < e → 0 < cE → ∃ c > (0 : ℝ),
      ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
        𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
        {κ : ℝ} {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ},
      e * Real.exp (112 * κ) ≤ E.label.c₁₂ → E.AdmitsSmallLabelArguments A₀ cE →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {𝔓 : PairFrame N C.size}
        {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
        {a ϑ δ : ℝ} {δB : ℕ → ℝ} {V' : GField G (C.cellNum n)} {W : Data G C.toScales},
      -- the label at the pair and its fields
      0 ≤ a → a ≤ c → 0 ≤ ϑ → 0 ≤ δ → δ + ϑ ≤ c → ∑ m ∈ range P.depth, δB m ≤ c →
      h𝒳.IsRealLabelStagesAt hL 𝔫 R s hX 𝒵 f 𝔓.pairConfig a ϑ V' W →
      (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X),
          C.complexAverages 𝔓.pairConfig n b.1 b.2 = V' b.1 b.2) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
        (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ δ) →
      (∀ m hm, ‖(𝒵.label X).coord.toForms m hm‖ ≤ δB m) →
      -- the field `F₀` of the term
      ∀ {F₀ : Data G C.toScales}, (∀ X' ∈ 𝒳, IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X' 𝔫)
        (ℓ.boxHalfSites P X') (ℓ.boxHalfData P X' F₀) a) →
      (∀ i (hi : i ≤ C.k), i ≤ P.oldOrder n →
        ∀ b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1),
          F₀ i b.1 b.2 = (f X).old i b.1 b.2) →
      -- the second configuration
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRegularCentre 𝔫.cubeTest.hr
        𝔫.cubeTest.hG (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩
          ℓ.supportPlus)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
            (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X))) →
      0 ≤ 𝒵.chain.bound → (𝒵.chainAt (f X)).HasSmallPolydisc 𝔫.cubeTest.a₀v cK →
      ∀ {τ : ℓ.ChainParameters} {𝔣₁ : PairFrame N C.size} {F₂ : GField G C.size} {α : ℝ},
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRealMinimiser 𝔫.cubeTest.hG
        (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
          𝔫.cubeTest.a₀v (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
            (h𝒳.bodySecondData hL 𝔫 R s X 𝒵 f 𝔓.pairConfig 0
              (h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E 𝔓 f τ ⟨𝔣₁, 𝔣₁, 1⟩)
                (h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E 𝔓 τ)) F₂ α →
      0 ≤ α → α ≤ c → 2 * ((L : ℝ) ^ 2 * α) ≤ a →
      ℓ.IsRegularOffSupportPlus 𝔫.toBoundaryParams X
        (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F₀ F₂) (K.B₃ * a) →
      -- the parameters, the frame and the source of the third field
      CubeSystem.IsCubeParameters κ (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1))
        (Cubes.shrink 1 (ℓ.bodyCubes X 1)) τ.s₁ →
      ∀ {k : Site C.size → G.carrier} {𝔣₂ : PairFrame N C.size} {ρ : ℝ},
      𝔣₂ = .ofPairGauge (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F₀ F₂).toConfig
        (current (C.spacing 0 : ℂ) 𝔫.toBoundaryParams.hG
          (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F₀ F₂).toConfig) (fun x ↦ k x) →
      0 ≤ ρ → Real.exp (112 * κ) * ρ ≤ E.label.c₁₂ / 2 →
      (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).DecaysFrom (ℓ.cutSourceNbhd P.toOperationParams 𝒳)
        (𝔣₂.config.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0) E.label.β
          (E.label.θ / 2) ρ
        ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).cubeForce E.label
          (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1)) τ.s₁ 𝔣₂
          (h𝒳.smoothPairSource 𝔫.toBoundaryParams hL 𝔣₂.pairConfig
            (𝔣₂.pairEntry (C.spacing 0 : ℂ)))) →
      h𝒳.IsRealThirdField hL 𝔫 R s X 𝒵 E 𝔓 f τ
        ⟨𝔣₁, 𝔣₂, (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F₀).toConfig⟩ := by
  obtain ⟨c₁, A, hc₁, hA, Hrows⟩ :=
    AreSmallOld.exists_bodyThirdFieldRows_chainGluedField_le (N := N) hr hG L
  obtain ⟨c₂, hc₂, Hnear⟩ :=
    AreSmallOld.exists_forall_isGluedNear_of_isRealMinimiser N G hr hG L
  obtain ⟨c₃, hc₃, Hreg⟩ :=
    exists_forall_eventually_chainGluedField_mem_regularFields (N := N) hr hG L
  refine ⟨min c₁ (min c₂ c₃), by positivity, ?_⟩
  intro K hK hBa Q hQ
  simp only [le_min_iff] at hBa
  obtain ⟨Cs, -, a₂, ha₂, -, Hreg⟩ := Hreg hK hQ
  filter_upwards [Hreg, (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < L)).eventually_ge_atTop
    (L * K.R₂ * K.M₁)] with eMc Hreg hMc Kd hKd A₀ hA₀ e cE he hcE
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hB₆ := Kd.B₆_nonneg
  have hB₃ := K.B₃_nonneg
  have hCd : 0 ≤ Kd.Cd' := by nlinarith [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]
  set T := K.cutFactor Q Cs
  have hT : 0 ≤ T := hB₃.trans (by simpa using K.B₃_mul_le_cutFactor_mul Q Cs zero_le_one)
  -- the constants of the distance `α₁` for arguments of the size `c`
  set B := A * (1 + Kd.B₆) * (K.B₃ + T + 2) with hBdef
  have hAB : 0 ≤ A * (1 + Kd.B₆) := by positivity
  have hB : 0 ≤ B := by positivity
  obtain ⟨c, hc, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ :=
    (eventually_mem_nhdsWithin.and <|
      (eventually_const_mul_le_nhdsGT_zero 1 (lt_min hc₁ ha₂)).and <|
      (eventually_const_mul_le_nhdsGT_zero 1 K.a₁v_pos).and <|
      (eventually_const_mul_le_nhdsGT_zero T hc₁).and <|
      (eventually_const_mul_le_nhdsGT_zero T hcE).and <|
      (eventually_const_mul_le_nhdsGT_zero ((L : ℝ) ^ 3 * T) hcE).and <|
      (eventually_const_mul_le_nhdsGT_zero (Kd.Cd' * B) K.a₁v_pos).and <|
      (eventually_const_mul_le_nhdsGT_zero B hc₁).and <|
      (eventually_const_mul_le_nhdsGT_zero (16 * (480 * L * B)) (half_pos he)).and <|
      (eventually_const_mul_le_nhdsGT_zero ((L : ℝ) ^ 2) (lt_min hc₂ hc₃))).exists
  refine ⟨c, hc, ?_⟩
  intro C 𝔫 hS h𝔱 n ℓ P 𝒳 h𝒳 hL X hX κ E hec hE R s 𝒵 𝔓 f a ϑ δ δB V' W ha hac hϑ hδ hδϑ hsum h hV'
    hbox hcoord F₀ hF₀ hF₀X hZ hbd hpoly τ 𝔣₁ F₂ α hF₂ hα hαc hαa hoff hτ k 𝔣₂ ρ h𝔣₂ hρ hρc hdec
  have h𝔫 := hS.toUsesMinimiserConstants
  have hCL := h𝔫.L_eq
  have hr𝔫 := h𝔫.r_eq
  subst hCL hr𝔫
  simp only [one_mul, le_min_iff] at h₁ h₂ h₉
  have hαL : (C.L : ℝ) ^ 2 * α ≤ (C.L : ℝ) ^ 2 * c := by gcongr
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel (h𝒳 X hX).isActive.depth_lt.le
  have hδB (m) (hm : m < P.depth) : 0 ≤ δB m := (norm_nonneg _).trans (hcoord m (by omega))
  have hsum₀ : 0 ≤ ∑ m ∈ range P.depth, δB m := sum_nonneg fun m hm ↦ hδB m (mem_range.1 hm)
  have hTa : T * a ≤ T * c := by gcongr
  have hTa₀ : 0 ≤ T * a := by positivity
  have hBa' : K.B₃ * a ≤ K.B₃ * c := by gcongr
  -- the glued field is near the last stage and regular
  obtain ⟨V, hW, hnear⟩ := Hnear hK hS hMc ha (hac.trans h₂) hϑ hδ h hV' hbox hF₀ hF₀X hZ hbd
    (hpoly.mono ((min_le_right _ _).trans (min_le_left _ _))) hF₂ hα (hαL.trans h₉.1) hαa
  obtain ⟨hold, hlab⟩ := Hreg h𝔫 h𝒳 hL hX ha (hac.trans h₁.2) hF₀ hZ hbd
    (hpoly.mono ((min_le_right _ _).trans (min_le_right _ _))) hF₂ hα (hαL.trans h₉.2) hαa
  -- the distance
  set α₁ := A * ((1 + Kd.B₆) * (K.B₃ * a + T * a + (δ + ϑ) + ∑ m ∈ range P.depth, δB m))
    with hα₁def
  have hα₁₀ : 0 ≤ α₁ := by positivity
  have hα₁ : α₁ ≤ B * c := by
    have : K.B₃ * a + T * a + (δ + ϑ) + ∑ m ∈ range P.depth, δB m ≤ (K.B₃ + T + 2) * c := by
      linarith
    calc α₁ = A * (1 + Kd.B₆) * (K.B₃ * a + T * a + (δ + ϑ) + ∑ m ∈ range P.depth, δB m) := by
          rw [hα₁def]; ring
      _ ≤ A * (1 + Kd.B₆) * ((K.B₃ + T + 2) * c) := by gcongr
      _ = B * c := by rw [hBdef]; ring
  have hstage {x : ℝ} (hx : x ≤ (K.B₃ + T + 2) * c) :
      Kd.Cd' * (A * ((1 + Kd.B₆) * x)) ≤ K.a₁v := by
    refine le_trans ?_ h₆
    calc Kd.Cd' * (A * ((1 + Kd.B₆) * x)) = Kd.Cd' * (A * (1 + Kd.B₆)) * x := by ring
      _ ≤ Kd.Cd' * (A * (1 + Kd.B₆)) * ((K.B₃ + T + 2) * c) := by gcongr
      _ = Kd.Cd' * B * c := by rw [hBdef]; ring
  have hTc : 0 ≤ T * c := mul_nonneg hT hc.le
  have hrows := Hrows hS h𝔱 hKd hMc hBa.1 ha (hac.trans h₂) (hac.trans h₁.1) hTa₀ (hTa.trans h₃)
    (add_nonneg hδ hϑ) (hstage (by linarith)) (fun m hm ↦ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (show _ ≤ (1 + Kd.B₆) * (K.B₃ * a + δB m) by
        nlinarith [mul_nonneg hB₆ (mul_nonneg hB₃ ha)]) (by linarith)) hCd).trans (hstage (by
          have := (single_le_sum (fun m hm ↦ hδB m (mem_range.1 hm)) (mem_range.2 hm)).trans hsum
          linarith))) h hcoord hW hnear hold (hα₁.trans h₇) (hw := E.eW_le_eM)
  have hgauge : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes
      (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1)) τ.s₁), 𝔣₂.gauge x ∈ G.carrier := fun x _ ↦ by
    rw [h𝔣₂]
    exact (k x).2
  have hcubes : (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes
      (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1)) τ.s₁) ⊆ ℓ.bodyDomain X 1 :=
    CubeGrid.unionSites_mono (hτ.fieldCubes_subset.trans
      (union_subset inter_subset_left (Cubes.shrink_subset 1 _)))
  have hexp := Real.exp_pos (112 * κ)
  refine AreSmallOld.isRealThirdField_of_mem_regularFields hX hA₀
    (hE (βd := 1 / 2) le_rfl (by norm_num) hTa₀ (hTa.trans h₄) hcE.le (by positivity)
      ((by rw [← mul_assoc]; gcongr : _ ≤ (C.L : ℝ) ^ 3 * T * c).trans h₅)) hτ
    (AreSmallOld.mem_regularFields_thirdFieldSites hL
      (K.B₃_mul_le_cutFactor_mul Q Cs ha) hlab hoff)
    (AreSmallOld.chainGluedField_eqOnBondsIn_bodySecondConfig hX rfl hF₂) h𝔣₂ ?_ hρ
      (hρc.trans ?_) hdec
  · refine .of_isBoundedOn (r₀ := 480 * C.L * α₁) (.of_gauge_mem hgauge) (fun c' hc' ↦ ?_) hdec
      zero_le_one (by positivity) ?_
    · rw [h𝔣₂, PairFrame.pairConfig_ofPairGauge]
      by_cases hP : (c'.1.2.2, (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).lbondSite c') ∈
          C.bondsWithin c'.scale c'.2.1 ℓ.supportPlus
      · exact (hrows c' (hcubes hc') hP).imp_left fun h ↦ G.lie_subset_lieC h
      rw [h𝒳.thirdFieldRows_chainGluedField_eq_zero_of_notMem_supportPlus hX hF₀X c'
        (hcubes hc') hP]
      exact ⟨G.lie_subset_lieC G.zero_mem_lie, by rw [norm_zero, mul_zero]; positivity⟩
    · have : 16 * (480 * C.L * α₁) ≤ e / 2 := le_trans (by
        calc _ ≤ 16 * (480 * C.L * (B * c)) := by gcongr
          _ = _ := by ring) h₈
      calc 1 * Real.exp (112 * κ) * (16 * (480 * C.L * α₁) + ρ) =
            16 * (480 * C.L * α₁) * Real.exp (112 * κ) + Real.exp (112 * κ) * ρ := by ring
        _ ≤ e / 2 * Real.exp (112 * κ) + E.label.c₁₂ / 2 := by gcongr
        _ ≤ E.label.c₁₂ := by linarith
  · have : 0 ≤ E.label.c₁₂ := (by positivity : (0 : ℝ) ≤ e * Real.exp (112 * κ)).trans hec
    linarith

/-- **The third field of the body is real, with small data, at the real pairs of the constructions**
(Core `lem:boundary-field-third`, `prop:membership-operation`, with `lem:component-hypotheses`(ii)).

The numbers are those of `MinimiserConstants.exists_isWilsonTailConstants`, with `B₃a^v_1` and the
numbers `aᵥ` of the centres below a threshold which depends on `G`, `r_G` and `L` only, the numbers
of `lem:argument-admissible` and of the walks, a bound `κ₀` of `κ₁`, and the size `c_E` of the
arguments of the families.  Then for `a_⋆` small, a threshold `c₀` after it, and `ĝ_k ≤ γ₀`, the
following holds at a pair on `Y ⊇ 𝖻_X^{∼3}` over the restriction of a gauge field `U₀`, with the
explicit conditions of `𝔈_n(Y; θρ)`, whose restriction to `𝖻_X^{∼3}` has the gauge field `F`.

* **The centres** are formed at `U₀` (`Label.AreSmallOld.IsWilsonTailCentreAt`).
* **The field `F₀` of the term.**  In every component the data `D_h`, formed with `F₀`, are regular
  with `a_⋆`.  This is the hypothesis of `lem:inner-regular`.  In the other components it comes from
  the test `χ_{h,1/2}` of `def:box-fluctuation`(v), which does not vanish there
  (`Label.IsSmallOld.isRegularData_boxHalfData_boxGaugedData`).  Next to `W_h(X)` the field `F₀` is
  the field of `X`.
* **The first two configurations** `c₃`, `c₂` are gauge fields `F₃`, `F₂`, with a number `ς ≤ c₀`
  (`prop:first-configuration`, `prop:second-configuration`;
  `Label.AreSmallOld.exists_areBodyConfigsReal_of_isSecondArgument`, under
  `lem:argument-admissible`).
* The glued field satisfies `IsRegularOffSupportPlus` with `2 B₃ a_⋆`.
  The operator tests outside `W⁺` remain open (MathePhysics#87).
* **The source** of the third field decays from the cut, with a number `Σ ≤ c₁₂e^{-112κ₁}/2`
  (`eq:cut-source-supposition`, by `lem:cut-source-size`; here `Σ` is `ρ`).

Then the frame of the glued field with its current, with any transformation in `G`, satisfies
`Label.AreSmallOld.IsRealThirdField`, for every frame of the first configuration. -/
theorem MinimiserConstants.isRealThirdField_of_hasScaledConditions [ConnectedSpace G.carrier]
    {r : ℝ} {L : ℕ} (hr : G.IsLogRadius r) (hG : G.LieInput) (hL28 : 28 ≤ L) :
    ∃ cd > (0 : ℝ), ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      K.B₃ * K.a₁v ≤ cd → ∀ {Q : ComparisonConstants}, Q.ComparesAt hG hr L K.eM₁ K.R₂ →
    ∀ᶠ eMc in atTop, ∀ {Kd Kd' : BackgroundFieldNumbers} {Qb : LocalisedBackgroundConstants}
      {ν : FlowNumbers} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, HasSupportMovedMinimiser K hr hG Kd →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ →
      0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ → K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      K.TwoMinimisersComparison hr hG eMc Kd' Qb →
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 ≤ ν.bound →
    ∀ {A₀ : ArgumentNumbers}, A₀.Supplies hG L →
    ∀ (W : LocalisationWalkConstants L) (κ₀ : ℝ) {cE : ℝ}, 0 < cE →
    ∃ a₁ > (0 : ℝ), ∀ {aStar : ℝ}, 0 < aStar → aStar ≤ a₁ →
    ∃ c₀ > (0 : ℝ), ∀ (aₛ : AdmissibleConstants) (M : ℕ), ∃ γ₀ > (0 : ℝ),
    ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible aₛ ĝ → S.M = M → ĝ S.k ≤ γ₀ →
    ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = aStar →
      P.depth = S.depth aₛ ĝ n → (∀ i ≤ n, P.δ' i = aₛ.opThreshold ĝ i) →
    ∀ {κ γ : ℝ} {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ}, κ ≤ κ₀ → E.IsSupplied W γ →
      E.AdmitsSmallLabelArguments A₀ cE →
    ∀ {Y : Finset (Site S.size)} (hY : ℓ.bodyDomain X 3 ⊆ Y) {U₀ : GField G S.size}
      {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
    ∀ {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (S.pi n ℓ.ord_le).Idx →
        ComponentFields S.toCubeSystem n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {ϑ₁ aᵥ εs t tΛ : ℝ}
      {Zr Zr₂ : MinimiserCentre G S.toScales}, aᵥ ≤ cd →
      h𝒳.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ √(ĝ n) εs t tΛ Zr Zr₂ U₀ →
    -- the field `F₀` of the term, whose data `D_h` are regular in every component
    ∀ {F₀ : Data G S.toScales}, (∀ X' ∈ 𝒳, IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X' 𝔫)
        (ℓ.boxHalfSites P X') (ℓ.boxHalfData P X' F₀) P.aStar) →
      (∀ i (hi : i ≤ S.k), i ≤ P.oldOrder n →
        ∀ b ∈ S.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1),
          F₀ i b.1 b.2 = (f X).old i b.1 b.2) →
    ∀ {Ps : PairSpaceParams N S.toCubeSystem G} {Rρ : EvaluationRadii} {κ' : ConstructionKind}
      {q : PairOn N Y} {𝔄₀ : Form1 N S.size},
      HasScaledConditions Ps (h𝒳.chainNewSeq hL).Ω Rρ κ' n q U 𝔄₀ →
      (∀ i ≤ n, Rρ.ρ₀ i ≤ S.α₀ i) → (∀ i ≤ n, Rρ.ρ₁ i ≤ S.α₁ i) →
    ∀ {F : GField G S.size}, (q.restrict hY).toConfig = F.toConfig →
    ∀ {𝔓 : PairFrame N S.size}, 𝔓.pairConfig = F.toConfig →
    ∀ {τ : ℓ.ChainParameters}, CubeSystem.IsCubeParameters κ
        (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1)) (Cubes.shrink 1 (ℓ.bodyCubes X 1)) τ.s₁ →
    -- the first two configurations, by `prop:first-configuration`, `prop:second-configuration`
    ∀ {𝔣₁ : PairFrame N S.size} {H₂ H₃ : Form1 N S.size} {F₃ F₂ : GField G S.size} {ς : ℝ},
      H₃ = h𝒳.bodyFirstField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 τ →
      H₂ = h𝒳.bodySecondField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ ⟨𝔣₁, 𝔣₁, 1⟩ →
      h𝒳.AreBodyConfigsReal hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f F.toConfig 0 H₂ H₃ F₃ F₂ ς →
      0 ≤ ς → ς ≤ c₀ →
      ℓ.IsRegularOffSupportPlus 𝔫.toBoundaryParams X
        (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F₀ F₂) (K.B₃ * (2 * aStar)) →
    -- the third frame, and `lem:cut-source-size` for it
    ∀ {k : Site S.size → G.carrier} {𝔣₂ : PairFrame N S.size} {ρ : ℝ},
      𝔣₂ = .ofPairGauge (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F₀ F₂).toConfig
        (current (S.spacing 0 : ℂ) 𝔫.toBoundaryParams.hG
          (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F₀ F₂).toConfig) (fun x ↦ k x) →
      0 ≤ ρ → Real.exp (112 * κ) * ρ ≤ E.label.c₁₂ / 2 →
      (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).DecaysFrom (ℓ.cutSourceNbhd P.toOperationParams 𝒳)
        (𝔣₂.config.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0) E.label.β
          (E.label.θ / 2) ρ
        ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).cubeForce E.label
          (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1)) τ.s₁ 𝔣₂
          (h𝒳.smoothPairSource 𝔫.toBoundaryParams hL 𝔣₂.pairConfig
            (𝔣₂.pairEntry (S.spacing 0 : ℂ)))) →
      h𝒳.IsRealThirdField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ
        ⟨𝔣₁, 𝔣₂, (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F₀).toConfig⟩ := by
  obtain ⟨cd, hcd, H⟩ := isRealThirdField_of_isRealLabelStagesAt (N := N) hr hG
    (by omega : 2 ≤ L)
  refine ⟨cd, hcd, ?_⟩
  intro K hK hBa Q hQ
  filter_upwards [H hK hBa hQ, (tendsto_pow_atTop_atTop_of_one_lt
    (by omega : 1 < L)).eventually_ge_atTop (L * K.R₂ * K.M₁)] with eMc H hMc Kd Kd' Qb ν c₉ B₈ c₁₀
      C₁₄ c₁₀' c₁₄ C₂₄ hKd hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQb hν₀ hν₁ hbound A₀ hA₀ W κ₀ cE hcE
  obtain ⟨c, hc', H⟩ := H hKd hA₀ (mul_pos W.c₁₂_pos (Real.exp_pos (-(112 * κ₀)))) hcE
  obtain ⟨Kc, Cτ, c₂, δ, hKc, -, hc₂, hδ, Hst⟩ := hKd.exists_isRealLabelStagesAt_of_isLayerPairRep
    hK hL28 hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQb
  refine ⟨min (c₂ / 2) (c / 2), by positivity, fun {aStar} ha ha₁ ↦ ?_⟩
  rw [le_min_iff] at ha₁
  obtain ⟨c₁₀'', c₃, h₁₀, -, -, hc₃, Hst⟩ := Hst aStar ha (by linarith)
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast K.L_pos
  refine ⟨min c (aStar / (L : ℝ) ^ 2), by positivity, fun aₛ M ↦ ?_⟩
  -- the smallness of the couplings
  obtain ⟨γ₁, hγ₁, hsm⟩ := aₛ.exists_isWilsonPartMoveSmall hL1 M h₁₀ hc₃ hKc
    (zero_le_one.trans hC₂₄) hδ le_rfl 0 Cτ aₛ.Cα₀ aₛ.q₀ aₛ.Cα₁ aₛ.q₁
  obtain ⟨γ₂, hγ₂, hsize⟩ := aₛ.exists_labelDataSize_sqrt_le hL1 M hδ hc₃ aStar
  have hsqrt : ∀ᶠ g in 𝓝[>] (0 : ℝ), C₂₄ * (M : ℝ) ^ 7 * √g ≤ c / 2 := by
    have h := (Real.continuous_sqrt.tendsto 0).const_mul (C₂₄ * (M : ℝ) ^ 7)
    rw [Real.sqrt_zero, mul_zero] at h
    exact (h.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds (half_pos hc'))
  obtain ⟨γ₃, hγ₃, hα, hϑ, hδ', hsum⟩ := (eventually_mem_nhdsWithin.and
    (aₛ.eventually_α₀_le_and_α₁_le.and <| (aₛ.eventually_forall_ref hsqrt).and <|
      (aₛ.eventually_forall_ref ((tendsto_couplingThreshold aₛ.A₁ aₛ.p₁).eventually
        (ge_mem_nhds (half_pos hc')))).and (aₛ.eventually_sum_opThreshold_le hL1 hc'))).exists
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), ?_⟩
  intro S ĝ hS hSM hg hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa hdep hδP κ γ E hκ hE hEA Y hY U₀ U hU R f 𝒵 ϑ₁
    aᵥ εs t tΛ Zr Zr₂ haᵥ hZ F₀ hF₀ hF₀X Ps Rρ κ' q 𝔄₀ hq hρ₀ hρ₁ F hF 𝔓 h𝔓 τ hτ 𝔣₁ H₂ H₃ F₃ F₂ ς
    hH₃ hH₂ hF₂ hς hςc hoff k 𝔣₂ ρ h𝔣₂ hρ hρc hdec
  simp only [le_min_iff] at hg hςc
  have hn := ℓ.ord_le
  have hSL := h𝔫.L_eq
  have hY₂ : ℓ.bodyDomain X 2 ⊆ ℓ.bodyDomain X 3 := bodyDomain_mono (by norm_num)
  have hX₃ : SupportField.restrict (ℓ.bodyDomain X 3) U₀ =
      SupportField.restrict (ℓ.bodyDomain X 3) (U.extend 1) := by
    rw [← hU, SupportField.restrict_extend_restrict hY]
  -- the label at the pair
  obtain ⟨A', Φ, hrep⟩ := (hq.restrict_moved hY hn).1
  have hle (i : ℕ) : Rρ.θ * layerFactor Ps.β n i ≤ 1 :=
    (mul_le_of_le_one_left (layerFactor_nonneg Ps.β_lt_one.le n i) Rρ.θ_lt_one.le).trans
      (layerFactor_le_one Ps.β_pos.le n i)
  replace hα := hα hS hg.2.2 n hn
  obtain ⟨-, havg, V', Wd, hV', hst⟩ := Hst h𝔫 h𝔱 (hX := hX) hPa (hsm hS hSL hSM hg.1
    P.toOperationParams n hn hdep le_rfl le_rfl (S.α₀_pos n hn).le (hS.α₀_eq n hn).le
      (S.α₁_pos n hn).le (hS.α₁_eq n hn).le).toIsWilsonMoveSmall
    (hsize hS hSL hSM hg.2.1 P hPa n hn (h𝒳 X hX).oldOrder_lt hdep hδP) hY₂ hX₃
    hZ.isWilsonPartCentreAt.label hZ.isRealFields hrep
    (fun i hi ↦ (mul_le_of_le_one_left (Rρ.ρ₀_pos i).le (hle i)).trans
      ((hρ₀ i hi).trans (hα i hi).1))
    (fun i hi ↦ (mul_le_of_le_one_left (Rρ.ρ₁_pos i).le (hle i)).trans
      ((hρ₁ i hi).trans (hα i hi).2)) hF
  rw [← h𝔓] at hst havg
  -- the numbers
  have hcentre := hZ.isSecondCentre.isRegularCentre
  rw [hν₀, hν₁, ← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq] at hcentre
  have hpoly := hZ.hasSmallNumbers.toHasSmallPolydisc.mono haᵥ
  rw [hν₀, ← h𝔫.a₀v_eq] at hpoly
  have hexp : W.c₁₂ * Real.exp (-(112 * κ₀)) * Real.exp (112 * κ) ≤ E.label.c₁₂ := by
    rw [hE.label.c₁₂_eq, mul_assoc, ← Real.exp_add]
    exact mul_le_of_le_one_right W.c₁₂_pos.le (Real.exp_le_one_iff.2 (by linarith))
  have hsum' : ∑ m ∈ range P.depth, P.δ' (P.oldOrder n + m) ≤ c := by
    have hd := Nat.sub_add_cancel (h𝒳 X hX).isActive.depth_lt.le
    have h := hsum hS hg.2.2 hSL n hn
    rw [← hdep, Finset.sum_Ico_eq_sum_range, Nat.sub_sub_self (h𝒳 X hX).isActive.depth_lt.le] at h
    exact (sum_congr rfl fun m hm ↦ hδP _ (by
      have := mem_range.1 hm; change n - P.depth + m ≤ n; omega)).trans_le h
  refine H h𝔫 h𝔱 hexp hEA (a := 2 * aStar) (δ := P.δ' n) (V' := V') (by positivity)
    (by linarith) (by positivity) (P.δ'_pos n).le ?_ hsum' hst (fun b hb ↦ ?_)
    hZ.isRealFields.box hZ.isRealFields.norm_coord_le
    (fun X' hX' ↦ (hF₀ X' hX').mono (by linarith)) hF₀X
    (AreSmallOld.inter_chainOuterRegion_inter_eq (P := P) (𝒳 := 𝒳)
      (h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (k := 1) (by norm_num)) ▸ hcentre)
    (hZ.isFirstCentre.bound_eq ▸ hbound) hpoly (hH₃ ▸ hH₂ ▸ h𝔓 ▸ hF₂.second) hς hςc.1 ?_ hoff hτ
    h𝔣₂ hρ hρc hdec
  · have h₁ := hδ' hS hg.2.2 n hn
    have h₂ := hϑ hS hg.2.2 n hn
    rw [hδP n le_rfl, AdmissibleConstants.opThreshold, hSM]
    linarith
  · rw [hV' b hb, havg b (Scales.mem_outerBonds.1 hb).1]
  · have := (le_div_iff₀' (by positivity)).1 hςc.2
    linarith

end CoreLean.WilsonLoop
