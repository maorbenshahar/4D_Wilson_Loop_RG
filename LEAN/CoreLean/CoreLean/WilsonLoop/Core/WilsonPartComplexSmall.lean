module

public import CoreLean.WilsonLoop.Core.WilsonLocalComplexBound
public import CoreLean.WilsonLoop.Core.WilsonPartSmall
public import CoreLean.WilsonLoop.Core.WilsonTailComplex

/-!
# The change of the Wilson part at a complex pair — `prop:component-integral-complex`(i)

## Main statements

* `Label.AreSmallOld.IsLabelCentreAt.localWilsonPartInner_eq_localWilsonFamily` identifies the
  local function of `prop:wilson-local-complex` in the split of `lem:wilson-tail-complex`.
* `eventually_exists_norm_wilsonPart_sub_le` bounds the change between any two pairs over the
  same gauge field, in particular between a pair and its real point (`lem:real-point`).
* `eventually_exists_re_wilsonPart_le_of_isWilsonPairOver` bounds the real part at a complex
  pair by the estimate of `prop:lumped-real` at the real point with one additional `η`.

## Implementation notes

The label in the chain is centred at the fields of the term. The local estimate uses a centre
at vanishing box and stage fields. On the real slice the two recursions give the same minimal
configuration. The identity theorem gives equality on the outer polydisc. We compare both local
values to the one at the averages of the common base, using the layer bounds for each move.
Only the radius of the polydisc is `√ĝ_n`.

## References

Core, `prop:component-integral-complex`(i), `lem:wilson-configurations`, `lem:label-data-complex`,
`prop:wilson-local-complex`, `lem:wilson-tail-complex`, `prop:lumped-real`.
-/

@[expose] public section

open Filter Finset Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Label AverageHolo GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r L}
  {Kd Kd' : BackgroundFieldNumbers} {eMc : ℕ} {Q : LocalisedBackgroundConstants}
  {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}

omit [NeZero N] in
/-- **Real fields as coordinates of the polydisc** (Core, `lem:label-data-real`,
`lem:label-data-complex`). Only the values of the box field on `𝐁₀` matter. -/
theorem Label.IsSmallOld.IsRealFields.exists_orderCoordinates {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {ε : ℝ} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
    {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ}
    {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG}
    (h : hX.IsRealFields hL 𝔫 ε V F B' B) (hG : G.LieInput) :
    ∃ x : hX.OrderCoordinates hL hG, hX.IsRealFields hL 𝔫 ε V F x.1.toField B ∧
      x.2.toForms = B.toForms ∧
      ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b = x.1.toField i b := by
  let u : hX.BoxCoordinates hL hG := fun i b ↦
    ⟨B' i b, G.lie_subset_lieC (h.box i _ b b.2).1⟩
  have hu (i) (hi : i ≤ C.k) (b) (hb : b ∈ hX.boxBonds hL i hi) : B' i b = u.toField i b := by
    rw [BoxCoordinates.toField, dite_eq_left hi, extendLieC_apply_of_mem _ hb]
  have H (j : ℕ) (hj : P.oldOrder n ≤ j) (hj' : j < n) :
      ∃ v : (ℓ.stageCoordinateSets P.toOperationParams X j hj').starBonds → G.lieCSubmodule hG,
        ∀ m (hm : P.oldOrder n + m < n) (e : j = P.oldOrder n + m),
          HEq (fun μ y ↦ extendLieC hG _ v (μ, y)) (B.toForms m hm) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    refine ⟨fun b ↦ ⟨LieSpace.val (B m hj' b), G.lie_subset_lieC (LieSpace.val_mem _)⟩, ?_⟩
    intro k hk e
    obtain rfl := Nat.add_left_cancel e
    apply heq_of_eq
    funext μ y
    rw [StageCoordinates.toForms]
    by_cases hb : (μ, y) ∈ (ℓ.stageCoordinateSets P.toOperationParams X _ hj').starBonds
    · rw [extendLieC_apply_of_mem _ hb, lieForm_apply_of_mem _ hb]
    · rw [extendLieC_apply_of_notMem _ hb, lieForm_apply_of_notMem _ hb]
  choose v hv using H
  refine ⟨(u, fun j ↦ v j (mem_Ico.mp j.2).1 (mem_Ico.mp j.2).2),
    { h with box := fun i hi b hb ↦ hu i hi b hb ▸ h.box i hi b hb }, ?_, hu⟩
  exact funext₂ fun m hm ↦ eq_of_heq (hv _ (Nat.le_add_right _ m) hm m hm rfl)

/-- **Changing the centre of the label** (Core, `prop:wilson-local-complex`,
`lem:label-data-complex`). The configuration at a move of the outer averages is the same in
`X` for the centre at the given fields and for the centre at vanishing fields. More generally,
both centres can be any real fields within the stated sizes of the fields being evaluated. -/
theorem HasSupportMovedMinimiser.exists_pairLabelConfig_eq_of_isRealFields
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL28 : 28 ≤ L)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (he : 0 < c₁₀') (hf : 0 < c₁₄)
    (hC : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ Kc δ a₀ : ℝ, 1 ≤ Kc ∧ 0 < δ ∧ 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
    ∃ c₀ > (0 : ℝ), ∀ {c : ℝ}, c ≤ c₀ → ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {hX : ℓ.IsSmallOld P.toOperationParams X} {β g εh rd : ℝ}, P.aStar = a → 0 < rd →
      IsWilsonComplexSmall C P n δ C₂₄ Kc c β g εh rd →
    ∀ {V : GField G (C.cellNum n)} {F : Data G C.toScales}
      {B : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ}
      {A : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsRealFields hL 𝔫 rd V F B A →
    ∀ {R : SignedPerm (Fin 4)} {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ < rd →
    ∀ {Z Z' : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      (∀ z ∈ ({Z, Z'} : Set _), hX.IsRegularCentre hL 𝔫 Kd (2 * a) z ∧
        ∃ Br, hX.IsRealFields hL 𝔫 rd V F Br z.coord ∧
          z.data.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ rd R V V.toConfig Br F.toComplex) →
    ∀ m ≤ P.depth, EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X)
      (hX.pairLabelConfig hL 𝔫 Z
        (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ rd R V (𝔠.move V) B F.toComplex) A.toForms m)
      (hX.pairLabelConfig hL 𝔫 Z'
        (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ rd R V (𝔠.move V) B F.toComplex) A.toForms m) := by
  obtain ⟨Kc, Cgm, c₁, hKc, -, hc₁, HA⟩ :=
    hS.exists_labelData_complex_analytic.{0} hK hMc hf hC hbox
  obtain ⟨c₂, D, hc₂, -, HR⟩ := hS.exists_pairLabelData_eq_of_isMoveOn hMc
  obtain ⟨a₃, δ, ha₃, hδ, HD⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb hQ
  obtain ⟨e₄, x₄, he₄, -, he₄c, hx₄, HB⟩ :=
    hS.exists_pairBoxConfig_move_eq hL28 hK hMc hc hb he hf hC hbox
  refine ⟨Kc, δ, min a₃ (min c₁ c₂ / 2), hKc, hδ, by positivity, fun a ha haa ↦ ?_⟩
  obtain ⟨ha₃', ha₁₂⟩ := le_min_iff.1 haa
  have ha₁ : 2 * a ≤ c₁ := by linarith [min_le_left c₁ c₂]
  have ha₂ : 2 * a ≤ c₂ := by linarith [min_le_right c₁ c₂]
  obtain ⟨x₁, hx₁, HA⟩ := HA a ha ha₁
  obtain ⟨e₃, x₃, he₃, -, hx₃, HD⟩ := HD a ha ha₃'
  refine ⟨min (min c₁ x₄) (min (min a x₁) (min (x₃ / 5) (min (e₃ / 5) (e₄ / 5)))),
    by positivity, ?_⟩
  intro c hc' C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX β g εh rd hPa hd hs V F B A hF R 𝔠 h𝔠 Z Z' hZ m hm
  have hsize := hs.size_le.trans hc'
  have hmove := hs.move_le.trans hc'
  have h16 := hs.boxGeneral_fst
  have h5 := hs.boxGeneral_snd
  simp only [le_min_iff] at hc' hsize hmove
  obtain ⟨-, -, -, he₃', he₄'⟩ := hc'
  obtain ⟨-, -, hx₃', -⟩ := hsize
  obtain ⟨⟨h₁, h₄⟩, ⟨ha', hx₁'⟩, -⟩ := hmove
  have hC' := zero_le_one.trans hC
  have hM : C₂₄ * (C.M : ℝ) ^ 7 * rd ≤ labelMoveSize C P.toOperationParams Kc C₂₄ rd :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hd.le).trans
      (le_labelMoveSize hKc hC' hd.le)
  have hδ' (j) (hj : P.oldOrder n ≤ j) (hjn : j ≤ n) :=
    (hs.δ'_le j hj hjn).trans hs.δ'_le_half
  have hrd : rd ≤ a := (le_mul_of_one_le_left hd.le
    (le_add_of_nonneg_right (by positivity))).trans ((le_labelMoveSize hKc hC' hd.le).trans ha')
  obtain ⟨t, ht⟩ := h𝔫.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
  let W := fun u : ℓ.OuterCoordinates P.toOperationParams X hG ↦
    hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ rd R V (u.move V) B F.toComplex
  intro b hb'
  let f := fun z u ↦ (hX.pairLabelConfig hL 𝔫 z (W u) A.toForms m b.1 b.2 :
    Matrix (Fin N) (Fin N) ℂ)
  have H (z) (hz : z ∈ ({Z, Z'} : Set _)) (u) (hu : ‖u‖ < rd) :
      DifferentiableAt ℂ (f z) u ∧
      ∀ V' : Data G C.toScales, W u = V'.toComplex →
        hX.pairLabelConfig hL 𝔫 z (W u) A.toForms m b.1 b.2 =
          ((hX.realLabelConfig hL 𝔫 V' A m).extend F.background).toConfig b.1 b.2 := by
    obtain ⟨hreg, Br, hFr, hz⟩ := hZ z hz
    have hnear : hX.IsNearRealFields hL V Br z.coord rd (u.move V) B A.toForms := by
      refine ⟨fun d _ ↦ ⟨_, extendLieC_mem_lieC u d, (norm_le_pi_norm _ d).trans
        ((norm_extendLieC_le u).trans hu.le), rfl⟩, fun i hi d hd ↦
        ⟨G.lie_subset_lieC (hF.box i hi d hd).1, ?_⟩,
        fun _ _ _ _ ↦ G.lie_subset_lieC (lieForm_apply_mem _ _ _), fun k hk ↦ ?_⟩
      · exact (norm_sub_le _ _).trans ((add_le_add (hF.box i hi d hd).2
          (hFr.box i hi d hd).2).trans (by linarith [hs.δ'_le_half]))
      · exact (norm_sub_le _ _).trans ((add_le_add (hF.norm_coord_le k hk)
          (hFr.norm_coord_le k hk)).trans (by linarith [hδ' _ (Nat.le_add_right _ k) hk.le]))
    obtain ⟨hdef, h⟩ := HA C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ t ht.symm n ℓ P X hX
      rd rd hd le_rfl (by linarith) (by linarith) (hM.trans h₁) V hF.plaqSmallOn R F.toComplex Br
      (fun i hi d hd ↦ (hFr.box i hi d hd).imp_right fun h ↦ h.trans (by linarith [hs.δ'_le_half]))
      z hz hreg (fun k hk ↦ (hFr.norm_coord_le k hk).trans
        (by linarith [hδ' _ (Nat.le_add_right _ k) hk.le])) hx₁'
      (fun u : ℓ.OuterCoordinates P.toOperationParams X hG ↦ u.move V)
      (fun _ ↦ B) (fun _ ↦ A.toForms) u hnear
      (fun d _ ↦ OuterCoordinates.analyticAt_move analyticAt_id V d)
      (fun _ _ _ _ ↦ analyticAt_const) (fun _ _ ↦ analyticAt_const)
    refine ⟨((h m hm).2.2 b hb').differentiableAt, fun V' hV' ↦ ?_⟩
    have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
    by_cases hbS : b ∈ bondsIn (ℓ.componentSupport X)
    swap
    · have hbP : b ∉ bondsIn ℓ.supportPlus := fun h ↦ hbS (mem_bondsIn.2
        ⟨mem_componentSupport.2 ⟨(mem_bondsIn.1 hb').1, (mem_bondsIn.1 h).1⟩,
          mem_componentSupport.2 ⟨(mem_bondsIn.1 hb').2, (mem_bondsIn.1 h).2⟩⟩)
      have hstage := hdef.config m (by omega)
      refine (hstage.isSupportBackgroundBase.complexAxialMinimiser_apply_of_notMem_bondsIn
        (h𝔫.minimiserHyp_stageLocalSeq hX hL m).hasCollar hstage.layerRows_mem hbS).trans
        (congrArg Subtype.val ?_)
      rw [hreg.field_eq m (by omega)]
      exact (IsSmallOld.realLabelField_apply_eq_background (F := F) hz _ m hb' hbP).trans
        (SupportField.extend_of_notMem _ _ hbS).symm
    refine Eq.trans ?_ (congrArg Subtype.val (SupportField.extend_of_mem _ _ hbS).symm)
    have hmov (k) (hk : P.oldOrder n + k ≤ n) :=
      (h k (by omega)).1.isMoveOn
    rw [hV']
    refine ((HR h𝔫 h𝔱 (by positivity) ha₂ hreg
      (V := V') (B := A) (fun k hk ↦ (hF.norm_coord_le k hk).trans
        (by linarith [hδ' _ (Nat.le_add_right _ k) hk.le]))
      (η := labelMoveSize C P.toOperationParams Kc C₂₄ rd) (by unfold labelMoveSize; positivity)
      (by linarith only [ha']) ?_ m).2 (by omega)).2 b hbS
    intro k hk i hi
    have hh := hmov k hk i hi
    change G.IsMoveOn _ _ _ (hX.pairLabelData hL 𝔫 z (W u) A.toForms k i) at hh
    rw [hV'] at hh
    exact hh.mono subset_rfl (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hKc (Nat.sub_le _ _)) (by positivity))
  have H₀ := H Z (by simp)
  have H₁ := H Z' (by simp)
  refine Units.ext (sub_eq_zero.1 (eq_zero_of_forall_mem_lie G.isClosed_mats
    (F := fun u ↦ f Z u - f Z' u) (r := rd) (fun u hu ↦ ?_) (fun u hu hur ↦ ?_) h𝔠))
  · have hu' := mem_ball_zero_iff.1 hu
    exact ((H₀ u hu').1.sub (H₁ u hu').1).differentiableWithinAt
  obtain ⟨V', hu', hp, -, href⟩ := HB hL h𝔫 h𝔱 hX hd (by linarith) (by linarith)
    (hM.trans h₄) hF.plaqSmallOn R hu.le hur
  obtain ⟨W', hW', -⟩ := HD C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa (5 * rd) (by positivity)
    (by linarith) (by linarith) ((labelDataSize_mul_le (by norm_num)).trans (by linarith))
    R V' F B A { hF with plaqSmallOn := hp }
  have heq : W u = W'.toComplex := by
    rw [hW']
    change hX.lastStageData hL 𝔫 _ (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V
      (OuterCoordinates.move u V)) B F.toComplex = _
    rw [href, ← hu']
    rfl
  exact sub_eq_zero.2 (congrArg Units.val (((H₀ u hu).2 W' heq).trans
    ((H₁ u hu).2 W' heq).symm))

section Component

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {V : GField G (C.cellNum n)} {rd : ℝ}

/-- **The local part in the split of the tail** (Core, `lem:wilson-tail-complex`,
`prop:wilson-local-complex`). Given agreement of the two recursions on the bonds of `X`,
the averages need agree with the move on the outer bonds only. -/
theorem Label.AreSmallOld.IsLabelCentreAt.localWilsonPartInner_eq_localWilsonFamily
    (hz : h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ rd V)
    {x : (h𝒳 X hX).OrderCoordinates hL hG} (hx : x.2.toForms = (𝒵.label X).coord.toForms)
    (hx' : ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi, (f X).box i b = x.1.toField i b)
    {U : Config N C.size} {u : ℓ.OuterCoordinates P.toOperationParams X hG}
    (hu : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), C.complexAverages U n b.1 b.2 = u.move V b.1 b.2)
    {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
    (heq : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X)
      ((h𝒳 X hX).pairLabelConfig hL 𝔫 (𝒵.label X)
        ((h𝒳 X hX).lastStageDataAt hL 𝔫 K Kd c₉ B₈ rd (R X) V (u.move V)
          (f X).box (f X).old.toComplex) (𝒵.label X).coord.toForms 0)
      ((h𝒳 X hX).pairLabelConfig hL 𝔫 Z
        ((h𝒳 X hX).lastStageDataAt hL 𝔫 K Kd c₉ B₈ rd (R X) V (u.move V)
          (f X).box (f X).old.toComplex) (𝒵.label X).coord.toForms 0))
    (φ : ℕ → Site C.size → ℝ) :
    ℓ.localWilsonPartInner X 𝔫.g φ
      (h𝒳.labelConfig hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) hX 𝒵 U f)
      (𝒵.boxConfig 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X U) =
    (h𝒳 X hX).localWilsonFamily hL 𝔫 K Kd (R X) c₉ B₈ rd φ Z V (f X).old (u, x) := by
  have hW := (h𝒳 X hX).lastStageData_congr hL 𝔫 (B := (f X).box) (B' := (f X).box)
    (F := (f X).old.toComplex) (F' := (f X).old.toComplex) hu
    (fun i hi b hb ↦ (h𝒳 X hX).boxPairReferenceAt_apply_congr hL (𝔫 := 𝔫) (z := 𝒵.box X)
      (R := R X) (s := c₉ * (C.M : ℝ)⁻¹ ^ 10) hu (hi := hi) (.inr hb))
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
  rw [BodyCentre.boxConfig, CubeTestParams.boxPairConfig_congr (isUnion_cells_unionSites ℓ X) hu,
    AreSmallOld.labelConfig, hW, hz.box_eq, ← hz.coord_eq, IsSmallOld.localWilsonFamily]
  refine localWilsonPartInner_congr ?_ (EqOnBondsIn.refl _ _)
  simp only [IsSmallOld.labelConfigFamily, IsSmallOld.labelDataFamily, hx]
  have hxB := (h𝒳 X hX).lastStageData_congr hL 𝔫 (Vn := u.move V) (Vn' := u.move V)
    (V₀ := ℓ.pairReference P X 𝔫 K Kd (R X) c₉ B₈ rd V (u.move V))
    (V₀' := ℓ.pairReference P X 𝔫 K Kd (R X) c₉ B₈ rd V (u.move V))
    (F := (f X).old.toComplex) (F' := (f X).old.toComplex)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hx' (fun _ _ _ _ _ ↦ rfl)
  rw [← hxB]
  exact heq

open CubeTestParams in
/-- Shrinking the outer polydisc in the real estimate leaves the box unchanged on the
smaller disc, by uniqueness in `prop:free-data`(iii). -/
private theorem box_eq_of_radius (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    {ε : ℝ} (he : 0 < ε) (hed : ε ≤ rd)
    (h16 : (C.M : ℝ) ^ 16 * rd ≤ 5 * (min c₉ 1 / (50 * B₈)))
    (h5 : (C.M : ℝ) ^ 5 * C.R n * rd ≤ 5 * (min c₉ 1 / (50 * B₈)))
    (hV : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V)
    {W : Config N (C.cellNum n)} (hm : G.IsMoveOn (C.outerBonds n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) V.toConfig ε W)
    (R : SignedPerm (Fin 4)) (ρ B : ℝ) :
    ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
        (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B ε V) W =
      ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
        (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B rd V) W ∧
    𝔫.cubeTest.boxPairConfig 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R)
        (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B ε V) W =
      𝔫.cubeTest.boxPairConfig 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R)
        (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B rd V) W ∧
    ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
        (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B ε V) W =
      ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
        (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B rd V) W := by
  let s := c₉ * (C.M : ℝ)⁻¹ ^ 10
  let z := fun e ↦ ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B e V
  let F := fun e ↦ 𝔫.cubeTest.boxPairConfig 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) (z e) W
  have hB := hc.one_le
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hd := he.trans_le hed
  have h16' := (le_div_iff₀ (by linarith : 0 < 50 * B₈)).1
    (show (C.M : ℝ) ^ 16 * rd / 5 ≤ min c₉ 1 / (50 * B₈) by linarith)
  have h5' := (le_div_iff₀ (by linarith : 0 < 50 * B₈)).1
    (show (C.M : ℝ) ^ 5 * C.R n * rd / 5 ≤ min c₉ 1 / (50 * B₈) by linarith)
  have hlog : B₈ * (C.M : ℝ) ^ 6 * (2 * rd) < Real.log 2 := by
    have h : B₈ * (C.M : ℝ) ^ 6 * rd ≤ B₈ * (C.M : ℝ) ^ 16 * rd := by gcongr; norm_num
    linarith only [h, h16'.trans (min_le_right _ _), Real.log_two_gt_d9]
  have hprop (U) (e : ℝ) (hle : e ≤ 9 * rd)
      (hu : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) e U) := by
    have h := hc.property C h𝔫.L_eq h𝔫.eMc_le_mT h𝔫.eMc_le_eM₂ 𝔫.𝔱 n ℓ.ord_le hX.one_le
      _ _ hX.isFreeDataRegion U U e (GField.self_mem_extensions _ U) hu
      ((mul_le_mul_of_nonneg_left hle (by positivity)).trans (by
        linarith only [h16'.trans (min_le_left _ _), hc.pos]))
      ((mul_le_mul_of_nonneg_left hle (by positivity)).trans (by
        have h := le_mul_of_one_le_right (show 0 ≤ (C.M : ℝ) ^ 5 * C.R n * rd by positivity) hB
        linarith only [h, h5'.trans (min_le_left _ _), hc.pos]))
    rw [← h𝔫.cubeTest_eq] at h
    exact h
  have H (e : ℝ) (h : ε ≤ e) (h' : e ≤ rd) := isFreeDataFamily_freeDataFamily
    (hprop V (2 * e) (by linarith) (hV.mono (by linarith))).holomorphic
  obtain ⟨u, hu, hw⟩ := hm.exists_form 𝔫.cubeTest.hG he.le
  have heq := ((H ε le_rfl hed).mono le_rfl (by gcongr :
      B₈ * (C.M : ℝ) ^ 6 * (2 * ε) ≤ B₈ * (C.M : ℝ) ^ 6 * (2 * rd))).eq
    ((H rd hed le_rfl).mono (by linarith) le_rfl) hlog hX.isFreeDataRegion (by
      intro B' hB'
      let v : ℓ.OuterCoordinates P.toOperationParams X 𝔫.cubeTest.hG :=
        fun b ↦ ⟨B' b, G.lie_subset_lieC (B' b).2⟩
      have hr (b) : (v b : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie := (B' b).2
      have hv : ‖v‖ ≤ 2 * ε := (pi_norm_le_iff_of_nonneg (by positivity)).2 hB'
      exact (hprop _ (9 * rd) le_rfl ((hV.of_expU (B := extendLieC 𝔫.cubeTest.hG _ v)
        ⟨fun b ↦ extendLieC_mem_lie hr b, (norm_extendLieC_le v).trans hv⟩
        (fun b ↦ congrFun₂ (v.toConfig_vary hr V) b.1 b.2)).mono (by linarith))).orbit)
    (hu.trans (by linarith))
  have hu' (b) : ‖(u b : Matrix (Fin N) (Fin N) ℂ)‖ < Real.log 2 := by
    have h := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hM (n := 6))
    have hle := le_mul_of_one_le_left (by positivity : 0 ≤ 2 * rd) h
    exact ((norm_le_pi_norm u b).trans (hu.trans (by linarith only [hed, hd, hle]))).trans_lt hlog
  have hbg : ℓ.boxPairBackgroundAt P X 𝔫 R s (z ε) W =
      ℓ.boxPairBackgroundAt P X 𝔫 R s (z rd) W := by
    unfold boxPairBackgroundAt boxPairBackground
    suffices H : 𝔫.cubeTest.boxPairField 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) s (z ε) W =
      𝔫.cubeTest.boxPairField 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) s (z rd) W by rw [H]
    funext μ y
    unfold boxPairField
    rw [boxPairRows_of_eq_expU (z := z ε) hu' hw, boxPairRows_of_eq_expU (z := z rd) hu' hw]
    simp only [z, boxPairCentreAt, boxPairCentre, s, heq]
  have hconf : F ε = F rd := by
    unfold boxPairBackgroundAt at hbg
    unfold F boxPairConfig
    rw [hbg]
    rfl
  exact ⟨hbg, hconf, boxPairReference_congr hX.isFreeDataRegion rfl rfl hbg
    (fun b _ ↦ congrFun₂ hconf b.1 b.2)⟩

/-- Use the box radius of `prop:lumped-real` at the real point. Only the two parameters
of the free data family in the box of `X` change. -/
private theorem exists_wilsonPart_eq_of_radius
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    {ε : ℝ} (he : 0 < ε) (hed : ε ≤ rd)
    (h16 : (C.M : ℝ) ^ 16 * rd ≤ 5 * (min c₉ 1 / (50 * B₈)))
    (h5 : (C.M : ℝ) ^ 5 * C.R n * rd ≤ 5 * (min c₉ 1 / (50 * B₈)))
    (hz : h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ rd V)
    (hV : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V)
    {U : GField G C.size} (hm : G.IsMoveOn (C.outerBonds n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) V.toConfig ε
      (C.complexAverages U.toConfig n))
    {H₁ H₂ H₃ : Form1 N C.size} {b t : ℝ} (φ : ℕ → Site C.size → ℝ)
    (ht : h𝒳.HasWilsonTailAt hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 U f H₁ H₂ H₃ b t) :
    ∃ 𝒵', h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵' f K Kd c₉ B₈ ε V ∧
      (𝒵'.label X).coord = (𝒵.label X).coord ∧
      h𝒳.HasWilsonTailAt hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵' U f H₁ H₂ H₃ b t ∧
      h𝒳.wilsonPart hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X φ 𝒵' U.toConfig f H₁ H₂ H₃ =
        h𝒳.wilsonPart hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X φ 𝒵 U.toConfig f H₁ H₂ H₃ := by
  set s := c₉ * (C.M : ℝ)⁻¹ ^ 10
  let W := C.complexAverages U.toConfig n
  let z := ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V
  let 𝒵' := { 𝒵 with box := Function.update 𝒵.box X z }
  have hbox : 𝒵'.box X = z := Function.update_self ..
  have H {W} := box_eq_of_radius (W := W) (h𝒳 X hX) hc h𝔫 he hed h16 h5 hV
  have h := H hm (R X) (Kd.trivialRadius K.a₁v) Kd.B₆
  have heq (Y) : ℓ.boxPairBackgroundAt P Y 𝔫 (R Y) s (𝒵'.box Y) W =
      ℓ.boxPairBackgroundAt P Y 𝔫 (R Y) s (𝒵.box Y) W ∧
      ℓ.boxPairReferenceAt P Y 𝔫 (R Y) s (𝒵'.box Y) W =
      ℓ.boxPairReferenceAt P Y 𝔫 (R Y) s (𝒵.box Y) W := by
    by_cases hy : Y = X
    · subst Y
      rw [hbox, hz.box_eq]
      exact ⟨h.1, h.2.2⟩
    · simp only [𝒵', Function.update_of_ne hy, and_self]
  have hargs : h𝒳.pairArguments hL 𝔫 R s 𝒵' U.toConfig f H₁ H₂ H₃ =
      h𝒳.pairArguments hL 𝔫 R s 𝒵 U.toConfig f H₁ H₂ H₃ := by
    simp only [AreSmallOld.pairArguments, ← show W = C.complexAverages U.toConfig n from rfl,
      fun Y ↦ (heq Y).1, fun Y ↦ (heq Y).2]
    rfl
  have hbody : h𝒳.bodyConfig hL 𝔫 R s X 𝒵' U.toConfig f H₁ H₂ H₃ =
      h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U.toConfig f H₁ H₂ H₃ := by
    unfold AreSmallOld.bodyConfig
    rw [hargs]
    rfl
  have hconf : 𝒵'.boxConfig 𝔫 R s X U.toConfig = 𝒵.boxConfig 𝔫 R s X U.toConfig := by
    unfold BodyCentre.boxConfig
    rw [hbox, hz.box_eq]
    exact h.2.1
  refine ⟨𝒵', ⟨hbox, ?_, hz.coord_eq, hz.isRegularCentre⟩, rfl, ?_, ?_⟩
  · change (𝒵.label X).data.toComplex = _
    rw [hz.data_eq]
    unfold IsSmallOld.lastStageDataAt
    rw [(H (.self hG he.le) (R X) (Kd.trivialRadius K.a₁v) Kd.B₆).2.2]
  · unfold AreSmallOld.HasWilsonTailAt AreSmallOld.labelConfig
    rw [hbody, hconf]
    simp only [← show W = C.complexAverages U.toConfig n from rfl, (heq X).2]
    exact ht
  · unfold AreSmallOld.wilsonPart
    rw [hbody, hconf]
    rfl

end Component

private theorem norm_sub_le_of_tail {w v u t z : ℂ} {η : ℝ}
    (h : ‖w - u - (v - t)‖ ≤ η / 3) (hu : ‖u - z‖ ≤ η / 3) (ht : ‖t - z‖ ≤ η / 3) :
    ‖w - v‖ ≤ η := by
  rw [show w - v = (w - u - (v - t)) + (u - z) - (t - z) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h hu)) ht).trans (by linarith))

/-- A common choice of constants for the change in `prop:component-integral-complex`(i)
and the bound from `prop:lumped-real` at the real point. -/
private theorem eventually_exists_wilsonPart_bounds [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL28 : 28 ≤ L) (Λ : ℝ) (hΛ : 2 ≤ Λ) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, K.IsMinimalOrbit hr hG ∧
    ∃ Kd : BackgroundFieldNumbers, HasSupportMovedMinimiser K hr hG Kd ∧
    ∀ᶠ eMc in atTop, L * K.R₂ * K.M₁ ≤ L ^ eMc ∧
    ∃ c₉ B₈ : ℝ, K.IsFreeDataConstants hr hG eMc c₉ B₈ ∧
    ∃ a₀ b₀ : ℝ, 0 < a₀ ∧ 0 < b₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
    ∀ a : AdmissibleConstants, 0 ≤ a.p₀ → 0 ≤ a.q₀ → a.q₀ ≤ a.q₁ →
    ∀ (M : ℕ) (B₀ Bβ η : ℝ), 0 < B₀ → 0 < η →
    ∃ γ₀ > (0 : ℝ), ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳},
      𝔫.HasSystemNumbers n → ℓ.Separated → P.aStar = aStar → P.depth = S.depth a ĝ n →
      (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
    ∀ {β : ℝ} {φ : ℕ → Site S.size → ℝ}, ℓ.AreCutoffs φ → β ≤ Bβ →
      (∀ i, P.oldOrder n ≤ i → i ≤ n →
        |(S.coupling (i - 1) ^ 2)⁻¹ - (S.coupling i ^ 2)⁻¹| ≤ β) →
    ∀ {Y : Finset (Site S.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G S.size}
      {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (S.pi n ℓ.ord_le).Idx → ComponentFields S.toCubeSystem n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
      {εs : ℝ}, 0 ≤ εs → εs ≤ Λ * aStar →
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ √(ĝ n) εs U₀ →
      (h𝒳 X hX).IsRealFields hL 𝔫 √(ĝ n) (Data.averages 𝔫.cubeTest.hr U₀ n)
        (f X).old (f X).box (𝒵.label X).coord →
      softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 (f X).old / 𝔫.ε (P.oldOrder n)) ≠ 0 →
    ∀ {q₀ q : PairOn N Y} {H₁ H₂ H₃ H₁' H₂' H₃' : Form1 N S.size},
      h𝒳.IsWilsonPairOver hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f
        (SupportField.restrict Y U₀) S.α₀ S.α₁ q₀ H₁ H₂ H₃ →
      h𝒳.IsWilsonPairOver hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f
        (SupportField.restrict Y U₀) S.α₀ S.α₁ q H₁' H₂' H₃' →
      ‖h𝒳.wilsonPart hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X φ 𝒵 q.toConfig f H₁' H₂' H₃' -
        h𝒳.wilsonPart hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X φ 𝒵 q₀.toConfig f H₁ H₂ H₃‖ ≤ η ∧
    (∀ {U : GField G S.size} {V₁ : GField G (S.cellNum n)} {b t : ℝ},
      q₀.toConfig = U.toConfig → 𝔫.g = S.coupling →
      S.PlaqSmallOn n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) (B₀ * S.ε n)
        (Data.averages 𝔫.cubeTest.hr U₀ n) →
      (∀ d ∈ S.outerBonds n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X), S.complexAverages U.toConfig n d.1 d.2 = V₁ d.1 d.2) →
      G.IsMoveOn (S.outerBonds n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) (Data.averages 𝔫.cubeTest.hr U₀ n).toConfig
        (B₀ * S.ε n) V₁.toConfig → b ≤ b₀ →
      h𝒳.HasWilsonTailAt hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 U f H₁ H₂ H₃ b t →
      (h𝒳.wilsonPart hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X φ 𝒵 q.toConfig f H₁' H₂' H₃').re ≤
        -(weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site S.size)).indicator
            (invCouplingSq S.coupling φ n))
            ((ℓ.boxHalfMinimiser P X 𝔫 (f X).old).extend
              (f X).old.background).toConfig).re + η +
          3 * (P.depth + 1) * β * ℓ.wilsonCount P.toOperationParams X
            (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc *
            ((2 * (L : ℝ) ^ 2 * K.B₃ * P.aStar) ^ 2 + t ^ 2) + η) := by
  have hL₁ : 1 < L := by omega
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hL₁ : (1 : ℝ) < L)
  obtain ⟨d, D, hd, hD, HA⟩ := AreSmallOld.exists_averages_of_isLayerPairRep (N := N) hr hG L
  filter_upwards [eventually_exists_re_wilsonPart_le hr hG hL28,
    MinimiserConstants.eventually_exists_twoMinimisersComparison hr hG]
    with K ⟨hK, Kd, hS, HR⟩ ⟨Kd', δ₂, HQ⟩
  obtain ⟨ϱ₁, HL⟩ := hS.exists_norm_localWilsonFamily_sub_le hL28 hK
  obtain ⟨ϱ₂, HT⟩ := hS.exists_norm_wilsonTail_sub_le hL28 hK
  have hδ₂ : 0 < δ₂ := by
    obtain ⟨_, Q, rfl, -⟩ := HQ.exists
    exact Q.δ₂_pos
  refine ⟨hK, Kd, hS, ?_⟩
  filter_upwards [HR, HQ, hp.eventually_ge_atTop ϱ₁, hp.eventually_ge_atTop ϱ₂,
    (hp.const_mul_atTop (by positivity : 0 < 27 * δ₂)).eventually_ge_atTop (128 * Real.log L)]
    with eMc ⟨hMc, c₉, B₈, _, _, _, hc, hb, _, a₁, b₀, ha₁, hb₀, HR⟩
      ⟨Q, heq, _, _, hQ⟩ hϱ₁ hϱ₂ hlog
  obtain ⟨_, _, C, he, -, hf, hC, hbox⟩ := hS.exists_boxPairProperty hL28 hK hMc hc hb
  obtain ⟨KL, CL, δL, a₂, hKL, hCL, hδL, ha₂, HL⟩ := HL hMc hϱ₁ hc hb he hf hC hbox hQ
  obtain ⟨KT, CT, a₃, hKT, hCT, ha₃, HT⟩ :=
    HT hMc hϱ₂ hc hb he hf hC hbox hQ (by rw [heq]; exact hlog) Λ hΛ
  obtain ⟨Kc, δ, a₄, hKc, hδ, ha₄, HE⟩ :=
    hS.exists_pairLabelConfig_eq_of_isRealFields hK hL28 hMc hc hb he hf hC hbox hQ
  refine ⟨hMc, c₉, B₈, hc, min (min a₁ a₂) (min a₃ a₄), b₀, by positivity, hb₀, ?_⟩
  intro aStar ha haa a hp₀ hq₀ hq M B₀ Bβ η hB₀ hη
  simp only [le_min_iff] at haa
  obtain ⟨γ₁, hg₁, HR⟩ := HR aStar ha haa.1.1 a (hq₀.trans hq) M B₀ Bβ η hB₀ hη
  obtain ⟨γ₂, hg₂, HL⟩ := HL aStar ha haa.1.2 a M Bβ
  obtain ⟨cf, hcf, HT⟩ := HT aStar ha haa.2.1
  obtain ⟨γ₃, hg₃, HT⟩ := HT a M Bβ
  obtain ⟨c, hc', HE⟩ := HE aStar ha haa.2.2
  have hC' := zero_le_one.trans hC
  obtain ⟨γ₄, hg₄, HS⟩ := a.exists_isWilsonComplexSmall hL₁ M hδ hC' hKc (lt_min hc' hcf) aStar Bβ
  have hη' : 0 < η / 3 := by positivity
  obtain ⟨γ₅, hg₅, Hη⟩ := a.exists_wilsonComplexBound_le hp₀ hq₀ hq hL₁ M hCL hδL hC' hKL aStar
    (A := 3 * (D + 1)) (b := Bβ) hη'
  obtain ⟨γ₆, hg₆, Hη'⟩ :=
    a.exists_wilsonTailComplexBound_le hL₁ M hCT Q.δ₂_pos hC' hKT aStar Bβ hη'
  have h₁₀ : 0 < min c₉ 1 / (50 * B₈) := by
    have := hc.pos
    have := hc.one_le
    positivity
  obtain ⟨γ₇, hg₇, HM⟩ := a.exists_isWilsonPartMoveSmall hL₁ M h₁₀ hd le_rfl le_rfl
    one_pos le_rfl 0 (4 * (3 * (D + 1))) a.Cα₀ a.q₀ a.Cα₁ a.q₁
  obtain ⟨γ₈, hg₈, HB⟩ := a.exists_isWilsonPartMoveSmall hL₁ M h₁₀ hd le_rfl le_rfl
    one_pos le_rfl 0 B₀ 0 0 a.A₀ a.p₀
  obtain ⟨γ₉, hg₉, Hα⟩ := (eventually_mem_nhdsWithin.and a.eventually_α₀_le_and_α₁_le).exists
  change 0 < γ₉ at hg₉
  refine ⟨min (min (min γ₁ γ₂) (min γ₃ γ₄)) (min (min γ₅ γ₆) (min γ₇ (min γ₈ γ₉))),
    by positivity, ?_⟩
  intro S ĝ hSa hSM hg hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hsys hsep hPa hdep hδ' β φ hφ hβB hβ
    Y hY U₀ R f 𝒵 εs hεs hs h𝒵 hF hχ q₀ q H₁ H₂ H₃ H₁' H₂' H₃'
  set s := c₉ * (S.M : ℝ)⁻¹ ^ 10
  set V := Data.averages 𝔫.cubeTest.hr U₀ n
  set T := S.outerBonds n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X)
  set W := h𝒳.wilsonPart hL 𝔫 R s X φ 𝒵 q.toConfig f H₁' H₂' H₃'
  set W₀ := h𝒳.wilsonPart hL 𝔫 R s X φ 𝒵 q₀.toConfig f H₁ H₂ H₃
  intro h₀ h
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  simp only [le_min_iff] at hg
  obtain ⟨⟨⟨g₁, g₂⟩, g₃, g₄⟩, ⟨g₅, g₆⟩, g₇, g₈, g₉⟩ := hg
  have hn := ℓ.ord_le
  have hXs := h𝒳 X hX
  have hop (i) (_ : P.oldOrder n ≤ i) (hi : i ≤ n) := hδ' i hi
  have hβ₀ := (abs_nonneg _).trans (hβ n hXs.oldOrder_lt.le le_rfl)
  have hsm := HS hSa rfl hSM g₄ P hPa n hn hXs.oldOrder_lt hdep hop β hβB
  have ha₀ := S.α₀_pos n hn
  have ha₁' := S.α₁_pos n hn
  have hm := HM hSa rfl hSM g₇ P.toOperationParams n hn hdep le_rfl le_rfl ha₀.le
    (hSa.α₀_eq n hn).le ha₁'.le (hSa.α₁_eq n hn).le
  have hrd := hm.rc_pos
  -- Only the actual layer sizes enter the local error.
  have hrd' : √(ĝ n) ≤ d := by simpa [labelMoveSize] using hm.labelMoveSize_le
  have hε : 2 * S.α₀ n ≤ √(ĝ n) := by
    refine le_trans ?_ hm.plaq_le
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ha₀.le
      (one_le_pow₀ (by exact_mod_cast S.L_pos))) (by norm_num)
  let ρ := 3 * (D + 1) * S.α₁ n
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ ≤ √(ĝ n) / 4 := by unfold ρ; linarith only [hm.form_le]
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hα := Hα hSa g₉ n hn
  have H {q : PairOn N Y} {A B E} (hq : h𝒳.IsWilsonPairOver hL 𝔫 R s X 𝒵 f
      (SupportField.restrict Y U₀) S.α₀ S.α₁ q A B E) :
      S.PlaqSmallOn n hn ((S.pi n hn).unionSites X) (2 * S.α₀ n) V ∧
      G.IsMoveOn T V.toConfig ρ (S.complexAverages q.toConfig n) := by
    obtain ⟨_, _, _, _, _, hrep, hp, hf⟩ := hq.isLayerPairOver
    obtain ⟨hv, -, hm, -⟩ := HA rfl h𝔟 hK h𝒳 hL hX hY rfl hrep ha₀.le
      (by linarith only [hε, hrd', ha₀]) ha₁'.le
      (by unfold ρ at hρ'; nlinarith only [hρ', hrd', ha₁', hD])
      (fun i hi ↦ (hp i hi).trans (hα i hi).1) (fun i hi ↦ (hf i hi).trans (hα i hi).2)
    exact ⟨hv, hm.mono sdiff_subset (mul_le_mul_of_nonneg_right (by linarith only [hD]) ha₁'.le)⟩
  obtain ⟨x, hxF, hx, hx'⟩ := hF.exists_orderCoordinates hG
  obtain ⟨⟨Z, W', hz⟩, HL⟩ := HL hSa hSM g₂ hL h𝔫 h𝔱 hXs hsys hPa hdep hop hsep hφ hβB hβ
    (by positivity) hε { hxF with plaqSmallOn := (H h₀).1 } hx hχ (R X)
  have hηL := Hη hSa rfl hSM g₅ P hPa n hn hXs.oldOrder_lt hdep hop hβ₀ hβB
    (by positivity : 0 ≤ 2 * S.α₀ n) (mul_le_mul_of_nonneg_right (by linarith only [hD]) ha₀.le)
    hρ.le le_rfl
  have Hloc {q : PairOn N Y} (hm : G.IsMoveOn T V.toConfig ρ (S.complexAverages q.toConfig n)) :
      ‖ℓ.localWilsonPartInner X 𝔫.g φ (h𝒳.labelConfig hL 𝔫 R s hX 𝒵 q.toConfig f)
          (𝒵.boxConfig 𝔫 R s X q.toConfig) -
        hXs.localWilsonFamily hL 𝔫 K Kd (R X) c₉ B₈ √(ĝ n) φ Z V (f X).old (0, x)‖ ≤ η / 3 := by
    obtain ⟨u, hu, hw⟩ := hm.exists_form hG hρ.le
    have he := HE (min_le_left _ cf) h𝔫 h𝔱 hPa hrd hsm hF (R := R X) (𝔠 := u)
      (by linarith only [hu, hρ', hrd]) (Z := 𝒵.label X) (Z' := Z) (by
        intro z hz'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
        rcases hz' with rfl | rfl
        · exact ⟨hPa ▸ h𝒵.label.isRegularCentre, _, hF, h𝒵.label.data_eq⟩
        · exact ⟨hz.isRegularCentre, 0, by rw [hz.centre_coord]; exact hF.zero, hz.centre_data⟩)
      0 (Nat.zero_le _)
    have hu' (b) (hb : b ∈ T) : S.complexAverages q.toConfig n b.1 b.2 =
        OuterCoordinates.move u V b.1 b.2 := by
      rw [OuterCoordinates.move, moveC, extendLieC_apply_of_mem _ hb]
      exact hw ⟨b, hb⟩
    rw [h𝒵.label.localWilsonPartInner_eq_localWilsonFamily hx hx' hu' he]
    exact (HL hz hρ hρ' hu).trans hηL
  -- The field bounds of the tail follow from the size of the label data.
  obtain ⟨-, hbox', hcoord⟩ := le_of_labelDataSize_le hrd.le
    (hsm.size_le.trans (min_le_right _ _))
  have htail := HT hSa hSM g₃ h𝔫 h𝔱 hsys hPa hdep hsep hφ hβB hβ hY rfl hεs hs h𝒵
    (fun i hi u hu ↦ (hF.box i hi u hu).imp_right fun h ↦ h.trans hbox')
    (fun m hm ↦ (congrArg Norm.norm (congrFun₂ h𝒵.label.coord_eq m hm)).symm.trans_le
      ((hF.norm_coord_le m hm).trans (hcoord _ (Nat.le_add_right _ _) hm))) h₀ h
  have hηT := Hη' hSa rfl hSM g₆ P hPa n hn hXs.oldOrder_lt hdep hβ₀ hβB
    (by unfold Label.wilsonCount; positivity) (hXs.wilsonCount_bodyDomain_le hL 𝔫.toBoundaryParams)
  have hnorm : ‖W - W₀‖ ≤ η :=
    norm_sub_le_of_tail (htail.trans hηT) (Hloc (H h).2) (Hloc (H h₀).2)
  refine ⟨hnorm, ?_⟩
  intro U V₁ b t hU h𝔤 hV hV₁ hm₁ hb' ht
  have he := mul_pos hB₀ (S.ε_pos n hn)
  have he' := (HB hSa rfl hSM g₈ P.toOperationParams n hn hdep le_rfl le_rfl le_rfl
    (by simp [couplingThreshold]) (S.ε_pos n hn).le (hSa.ε_eq n hn).le).form_le
  obtain ⟨𝒵', hz', hcoord', ht', hw⟩ := exists_wilsonPart_eq_of_radius hc h𝔫 he he'
    hm.pow_mul_le hm.pow_mul_R_le h𝒵.label hV (U := U) (by
      intro b hb
      rw [hV₁ b hb]
      exact hm₁ b hb) φ ht
  have hreal := HR hSa hSM g₁ h𝔫 h𝔱 h𝔤 hsep hPa hdep hδ' hz'
    (by rw [hcoord']; exact { hF with plaqSmallOn := hV }) hV₁ hm₁ hb' ht' hφ hβB hβ
  rw [hw, ← hU] at hreal
  exact (sub_le_iff_le_add'.1 ((Complex.re_le_norm (W - W₀)).trans hnorm)).trans
    (add_le_add_left hreal η)

/-- **Change of the Wilson part from the real point** (Core, `prop:component-integral-complex`(i)).
For any two pairs over the same gauge field, in particular for a pair and its real point, the
change is at most `η` for sufficiently small last coupling. The pairs satisfy the layer bounds
and the chain is defined at both. The real fields satisfy `lem:label-data-real` and the cutoff
at `Label.boxHalfTest` does not vanish. -/
theorem eventually_exists_norm_wilsonPart_sub_le [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL28 : 28 ≤ L) (Λ : ℝ) (hΛ : 2 ≤ Λ) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, K.IsMinimalOrbit hr hG ∧
    ∃ Kd : BackgroundFieldNumbers, HasSupportMovedMinimiser K hr hG Kd ∧
    ∀ᶠ eMc in atTop, L * K.R₂ * K.M₁ ≤ L ^ eMc ∧
    ∃ c₉ B₈ : ℝ, K.IsFreeDataConstants hr hG eMc c₉ B₈ ∧
    ∃ a₀ > (0 : ℝ), ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
    ∀ a : AdmissibleConstants, 0 ≤ a.p₀ → 0 ≤ a.q₀ → a.q₀ ≤ a.q₁ →
    ∀ (M : ℕ) (Bβ η : ℝ), 0 < η →
    ∃ γ₀ > (0 : ℝ), ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳},
      𝔫.HasSystemNumbers n → ℓ.Separated → P.aStar = aStar → P.depth = S.depth a ĝ n →
      (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
    ∀ {β : ℝ} {φ : ℕ → Site S.size → ℝ}, ℓ.AreCutoffs φ → β ≤ Bβ →
      (∀ i, P.oldOrder n ≤ i → i ≤ n →
        |(S.coupling (i - 1) ^ 2)⁻¹ - (S.coupling i ^ 2)⁻¹| ≤ β) →
    ∀ {Y : Finset (Site S.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G S.size}
      {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (S.pi n ℓ.ord_le).Idx → ComponentFields S.toCubeSystem n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
      {εs : ℝ}, 0 ≤ εs → εs ≤ Λ * aStar →
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ √(ĝ n) εs U₀ →
      (h𝒳 X hX).IsRealFields hL 𝔫 √(ĝ n) (Data.averages 𝔫.cubeTest.hr U₀ n)
        (f X).old (f X).box (𝒵.label X).coord →
      softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 (f X).old / 𝔫.ε (P.oldOrder n)) ≠ 0 →
    ∀ {q₀ q : PairOn N Y} {H₁ H₂ H₃ H₁' H₂' H₃' : Form1 N S.size},
      h𝒳.IsWilsonPairOver hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f
        (SupportField.restrict Y U₀) S.α₀ S.α₁ q₀ H₁ H₂ H₃ →
      h𝒳.IsWilsonPairOver hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f
        (SupportField.restrict Y U₀) S.α₀ S.α₁ q H₁' H₂' H₃' →
      ‖h𝒳.wilsonPart hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X φ 𝒵 q.toConfig f H₁' H₂' H₃' -
        h𝒳.wilsonPart hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X φ 𝒵 q₀.toConfig f H₁ H₂ H₃‖ ≤ η := by
  filter_upwards [eventually_exists_wilsonPart_bounds hr hG hL28 Λ hΛ] with K ⟨hK, Kd, hS, H⟩
  refine ⟨hK, Kd, hS, ?_⟩
  filter_upwards [H] with eMc ⟨hMc, c₉, B₈, hc, a₀, b₀, ha₀, hb₀, H⟩
  refine ⟨hMc, c₉, B₈, hc, a₀, ha₀, ?_⟩
  intro aStar ha haa a hp₀ hq₀ hq M Bβ η hη
  obtain ⟨γ, hγ, H⟩ := H aStar ha haa a hp₀ hq₀ hq M 1 Bβ η one_pos hη
  refine ⟨γ, hγ, ?_⟩
  intro S ĝ hSa hSM hg hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hsys hsep hPa hdep hδ' β φ hφ hβB hβ
    Y hY U₀ R f 𝒵 εs hεs hs h𝒵 hF hχ q₀ q H₁ H₂ H₃ H₁' H₂' H₃' h₀ h
  exact (H hSa hSM hg h𝔫 h𝔱 hsys hsep hPa hdep hδ' hφ hβB hβ hY hεs hs h𝒵 hF hχ h₀ h).1

/-- **Real part of the Wilson part at a complex pair** (Core, `prop:component-integral-complex`(i),
`prop:lumped-real`). Suppose the first pair is real and satisfies the real tail hypotheses and
the bounds on the base plaquettes and outer move with radius `B₀ ε_n`. At the second pair over
the same gauge field, the real part is at most the negative old action plus the two coupling
terms and `2η`, one `η` for the real estimate and one for the change of the Wilson part. -/
theorem eventually_exists_re_wilsonPart_le_of_isWilsonPairOver [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL28 : 28 ≤ L) (Λ : ℝ) (hΛ : 2 ≤ Λ) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, K.IsMinimalOrbit hr hG ∧
    ∃ Kd : BackgroundFieldNumbers, HasSupportMovedMinimiser K hr hG Kd ∧
    ∀ᶠ eMc in atTop, L * K.R₂ * K.M₁ ≤ L ^ eMc ∧
    ∃ c₉ B₈ : ℝ, K.IsFreeDataConstants hr hG eMc c₉ B₈ ∧
    ∃ a₀ b₀ : ℝ, 0 < a₀ ∧ 0 < b₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
    ∀ a : AdmissibleConstants, 0 ≤ a.p₀ → 0 ≤ a.q₀ → a.q₀ ≤ a.q₁ →
    ∀ (M : ℕ) (B₀ Bβ η : ℝ), 0 < B₀ → 0 < η →
    ∃ γ₀ > (0 : ℝ), ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳},
      𝔫.HasSystemNumbers n → ℓ.Separated → P.aStar = aStar → P.depth = S.depth a ĝ n →
      (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
    ∀ {β : ℝ} {φ : ℕ → Site S.size → ℝ}, ℓ.AreCutoffs φ → β ≤ Bβ →
      (∀ i, P.oldOrder n ≤ i → i ≤ n →
        |(S.coupling (i - 1) ^ 2)⁻¹ - (S.coupling i ^ 2)⁻¹| ≤ β) →
    ∀ {Y : Finset (Site S.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G S.size}
      {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (S.pi n ℓ.ord_le).Idx → ComponentFields S.toCubeSystem n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
      {εs : ℝ}, 0 ≤ εs → εs ≤ Λ * aStar →
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ √(ĝ n) εs U₀ →
      (h𝒳 X hX).IsRealFields hL 𝔫 √(ĝ n) (Data.averages 𝔫.cubeTest.hr U₀ n)
        (f X).old (f X).box (𝒵.label X).coord →
      softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 (f X).old / 𝔫.ε (P.oldOrder n)) ≠ 0 →
    ∀ {q₀ q : PairOn N Y} {H₁ H₂ H₃ H₁' H₂' H₃' : Form1 N S.size},
      h𝒳.IsWilsonPairOver hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f
        (SupportField.restrict Y U₀) S.α₀ S.α₁ q₀ H₁ H₂ H₃ →
      h𝒳.IsWilsonPairOver hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f
        (SupportField.restrict Y U₀) S.α₀ S.α₁ q H₁' H₂' H₃' →
    ∀ {U : GField G S.size} {V₁ : GField G (S.cellNum n)} {b t : ℝ},
      q₀.toConfig = U.toConfig → 𝔫.g = S.coupling →
      S.PlaqSmallOn n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) (B₀ * S.ε n)
        (Data.averages 𝔫.cubeTest.hr U₀ n) →
      (∀ d ∈ S.outerBonds n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X), S.complexAverages U.toConfig n d.1 d.2 = V₁ d.1 d.2) →
      G.IsMoveOn (S.outerBonds n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) (Data.averages 𝔫.cubeTest.hr U₀ n).toConfig
        (B₀ * S.ε n) V₁.toConfig → b ≤ b₀ →
      h𝒳.HasWilsonTailAt hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 U f H₁ H₂ H₃ b t →
      (h𝒳.wilsonPart hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X φ 𝒵 q.toConfig f H₁' H₂' H₃').re ≤
        -(weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site S.size)).indicator
            (invCouplingSq S.coupling φ n))
            ((ℓ.boxHalfMinimiser P X 𝔫 (f X).old).extend
              (f X).old.background).toConfig).re + 2 * η +
          3 * (P.depth + 1) * β * ℓ.wilsonCount P.toOperationParams X
            (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc *
            ((2 * (L : ℝ) ^ 2 * K.B₃ * P.aStar) ^ 2 + t ^ 2) := by
  filter_upwards [eventually_exists_wilsonPart_bounds hr hG hL28 Λ hΛ] with K ⟨hK, Kd, hS, H⟩
  refine ⟨hK, Kd, hS, ?_⟩
  filter_upwards [H] with eMc ⟨hMc, c₉, B₈, hc, a₀, b₀, ha₀, hb₀, H⟩
  refine ⟨hMc, c₉, B₈, hc, a₀, b₀, ha₀, hb₀, ?_⟩
  intro aStar ha haa a hp₀ hq₀ hq M B₀ Bβ η hB₀ hη
  obtain ⟨γ, hγ, H⟩ := H aStar ha haa a hp₀ hq₀ hq M B₀ Bβ η hB₀ hη
  refine ⟨γ, hγ, ?_⟩
  intro S ĝ hSa hSM hg hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hsys hsep hPa hdep hδ' β φ hφ hβB hβ
    Y hY U₀ R f 𝒵 εs hεs hs h𝒵 hF hχ q₀ q H₁ H₂ H₃ H₁' H₂' H₃' h₀ h
    U V₁ b t hU h𝔤 hV hV₁ hm₁ hb ht
  rw [two_mul, ← add_assoc, add_right_comm]
  exact (H hSa hSM hg h𝔫 h𝔱 hsys hsep hPa hdep hδ' hφ hβB hβ hY hεs hs h𝒵 hF hχ h₀ h).2
    hU h𝔤 hV hV₁ hm₁ hb ht

end CoreLean.WilsonLoop
