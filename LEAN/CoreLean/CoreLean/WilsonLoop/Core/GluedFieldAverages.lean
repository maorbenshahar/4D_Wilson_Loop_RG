module

public import CoreLean.WilsonLoop.Core.GluedFieldRegular
public import CoreLean.WilsonLoop.Core.GluedSidesNear

/-!
# The averages of the glued field in a component

Core, `lem:third-link-identity`, `prop:chain-regular`, `eq:third-constraint`. The gauge field of the
third pair at a real pair is the glued field: the minimal configuration `U₂` of the inner problem on
`𝒲₂`, the one of the outer problem outside `𝒲₂`, and `1` on the bonds across the surface
(`Label.AreSmallOld.chainGluedField`). In a component `X` of small old region its averages on the
layers of the label are nearly those of the last stage `U^{(d)}_{n,X}`, from which the data of the
label are made. The constraint field of the third field measures the distance between the two.

## Main results

* `Label.AreSmallOld.IsGluedNear`: the two sides of the glued field are near the last stage; the
  trivial fields are an example, `Label.AreSmallOld.isGluedNear_one`.
* `Label.AreSmallOld.IsGluedNear.averages_eq_one`: the averages of the glued field are `1` on the
  layers of the cut sequence in the collar.
* `Label.AreSmallOld.IsGluedNear.averages_eq_one_of_notMem_chainOldΩ`: they are `1` on every bond of
  a scale `i ≤ h` in the collar with no end in `Ω''_{i+1}`.
* `Label.AreSmallOld.IsGluedNear.bondDeviation_averages_le_of_sides`: a bound for the averages of
  the last stage and of the glued field follows from the same bound for minimisers near the last
  stage, on the bonds outside the collar.
* `Label.AreSmallOld.exists_bondDeviation_averages_chainGluedField_le`: the averages of the last
  stage and of the glued field are within `A(1 + B₆)(B₃ a + δ)`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open SupportField

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
  [CompactSpace G.carrier] [NeZero N] {𝔫 : StageNumbers C G}
  {D : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27} {Y : Finset (Site C.size)}
  {W V F V₂ : Data G C.toScales} {a δ α₀ B₃ : ℝ} {E F₂ : GField G C.size}

/-- **The averages of a minimal configuration near the last stage are `1` on the layers of the cut
sequence in the collar** (Core, `def:chain-members`(i)): there its data are `1`. -/
theorem IsLastStageNear.averages_eq_one (h : h𝒳.IsLastStageNear hX hL 𝔫 D Y W V a δ)
    (H : D.MinimiserUniquenessHyp 𝔫.cubeTest.hr Y 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (ha : a ≤ 𝔫.cubeTest.a₁v) {𝔱 : TransportRule G C.toScales}
    (hE : restrict Y E = axialMinimiser 𝔫.cubeTest.hr D Y 𝔫.cubeTest.hG 𝔱 𝔫.cubeTest.a₀v
      𝔫.cubeTest.a₁v V) {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ cutSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds j hj) (hbY : b ∈ C.bondsWithin j hj Y)
    (hbc : b ∈ C.bondsWithin j hj (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X)) :
    Data.averages 𝔫.cubeTest.hr E j b.1 b.2 = 1 := by
  obtain ⟨hY₁, hY₂⟩ := Scales.mem_bondsWithin.1 hbY
  obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 hbc
  obtain ⟨hb₀, hb₁, hb₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
  have hbD : b ∈ D.layerBonds j hj := (DomainSeq.mem_layerBonds _).2
    ⟨hb₀.imp (h.mem_Ω j _ (mem_inter.1 hc₁).2 hY₁) (h.mem_Ω j _ (mem_inter.1 hc₂).2 hY₂),
      fun hx ↦ hb₁ (h.subset_Ω _ hx), fun hx ↦ hb₂ (h.subset_Ω _ hx)⟩
  have hreg := h.isRegularData.mono ha
  rw [Data.averages_apply_congr_of_restrict_eq (hE.trans (restrict_extend V.background _).symm) hj
    (H.containsLayerBlocks j hj b hbD hY₁ hY₂), Data.averages_apply_of_le _ _ hj]
  exact ((H.isMinimal_axialMinimiser 𝔱 hreg).1.2 j hj b hbD hY₁ hY₂).trans
    (h.eq_one j hj b hbD hbY hbc)

variable (hX hL 𝔫) in
/-- **The two sides of the glued field near the last stage** of the component `X` (Core,
`eq:chain-link-data`, `eq:outer-problem`): the inner problem with the data `F`, and the outer
problem on `𝖻_X^{∼k} ∩ 𝒴 ∩ W⁺` with the data `V₂`, are near the data `W` of the last stage, regular
with `a` and within `δ`, and `F₂` is the minimal configuration of the outer problem. -/
structure IsGluedNear (k : ℕ) (W F V₂ : Data G C.toScales) (F₂ : GField G C.size) (a δ : ℝ) :
    Prop where
  /-- The inner problem is near the last stage. -/
  inner : h𝒳.IsLastStageNear hX hL 𝔫 (h𝒳.chainInnerSeq hL 𝔫.cubeTest.M₁
    𝔫.toBoundaryParams.eMc_le_eM) (ℓ.chainInnerSites P 𝒳) W (ℓ.chainInnerData P 𝒳 F) a δ
  /-- The outer problem is near the last stage. -/
  outer : h𝒳.IsLastStageNear hX hL 𝔫 (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X k))
    (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) W V₂ a δ
  /-- `F₂` is the minimal configuration of the outer problem. -/
  restrict_eq : restrict (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) F₂ =
    axialMinimiser 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X k))
      (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) 𝔫.cubeTest.hG
        (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v
          𝔫.cubeTest.a₁v V₂

/-- **The trivial fields** satisfy the hypotheses on the two sides of the glued field, with the
constants `0`. -/
theorem isGluedNear_one {k : ℕ} (hk : k ≤ 3)
    (H : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X k)).MinimiserUniquenessHyp
      𝔫.cubeTest.hr (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) 𝔫.cubeTest.hG
        𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃) : h𝒳.IsGluedNear hX hL 𝔫 k 1 1 1 1 0 0 := by
  have hstage : (h𝒳 X hX).stageLocalData hL 𝔫 P.depth 1 = 1 := by
    have h : cubeData C 𝔫.cubeTest.hr n ℓ.ord_le ((1 : Data G C.toScales) n) = 1 :=
      cubeData_one C 𝔫.cubeTest.hr n ℓ.ord_le
    rw [IsSmallOld.stageLocalData, h, Data.piecewise_self]
  have hcut : ℓ.chainCutData P 𝒳 (1 : Data G C.toScales) 1 = 1 := by
    simp [chainCutData]
  have hinner : ℓ.chainInnerData P 𝒳 (1 : Data G C.toScales) = 1 := by
    simp [chainInnerData]
  have hbox : ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
      bondDeviation ((1 : Data G C.toScales) i) (ℓ.chainCutData P 𝒳 1 1 i) b ≤
        ENNReal.ofReal 0 := fun i hi b _ ↦ by
    rw [hcut]
    simp
  have hs : IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth 1) 0 := by
    rw [hstage]
    exact isRegularData_one _ _ _
  refine ⟨h𝒳.isLastStageNear_chainInnerSeq hX hL 𝔫 hs ?_ hbox fun _ _ _ _ _ ↦ rfl,
    h𝒳.isLastStageNear_outerSeqOn hX hL 𝔫 hk hs (isRegularData_one _ _ _) hbox
      fun i _ b _ _ ↦ by rw [hcut], ?_⟩
  · rw [hinner]
    exact isRegularData_one _ _ _
  · exact (axialMinimiser_one H.two_mul_L_le H.containsLayerBlocks H.containsΩOneBonds
      H.minimalOrbit H.a₀v_nonneg H.a₁v_nonneg (TransportRule.mean_transportsOne _ _)).symm

omit [NeZero N] in
/-- On `𝒲₂` the glued field is the inner field `𝖢₂`. -/
theorem restrict_chainNbhd_chainGluedField :
    restrict (ℓ.chainNbhd P 𝒳 2) (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) =
      restrict (ℓ.chainNbhd P 𝒳 2) (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F) :=
  funext fun b ↦ h𝒳.chainGluedField_of_notMem hL fun h ↦ mem_compl.1 (mem_bondsIn.1 h).1
    (mem_bondsIn.1 b.2).1

omit [NeZero N] in
/-- On `𝒲₂ ∩ W⁺` the glued field is the minimal configuration of the inner problem. -/
theorem restrict_chainInnerSites_chainGluedField :
    restrict (ℓ.chainInnerSites P 𝒳) (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) =
      h𝒳.chainInnerMinimiser 𝔫.toBoundaryParams hL F := by
  funext b
  exact (h𝒳.chainGluedField_of_notMem hL fun h ↦ mem_compl.1 (mem_bondsIn.1 h).1
    (mem_inter.1 (mem_bondsIn.1 b.2).1).1).trans (SupportField.extend_of_mem _ _ b.2)

omit [NeZero N] in
/-- On a bond with its blocks in `𝒲₂` the averages of the glued field are those of the inner
field. -/
theorem averages_chainGluedField_of_subset_chainNbhd {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hb : C.bondCells hi b ⊆ ℓ.chainNbhd P 𝒳 2) :
    Data.averages 𝔫.cubeTest.hr (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) i b.1 b.2 =
      Data.averages 𝔫.cubeTest.hr (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F) i b.1 b.2 :=
  Data.averages_apply_congr_of_restrict_eq h𝒳.restrict_chainNbhd_chainGluedField hi hb

omit [NeZero N] in
/-- On a bond with its blocks outside `𝒲₂` the averages of the glued field are those of the outer
field `F₂`. -/
theorem averages_chainGluedField_of_subset_chainOuterRegion {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hb : C.bondCells hi b ⊆ ℓ.chainOuterRegion P 𝒳) :
    Data.averages 𝔫.cubeTest.hr (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) i b.1 b.2 =
      Data.averages 𝔫.cubeTest.hr F₂ i b.1 b.2 :=
  Data.averages_apply_congr_of_restrict_eq
    (funext fun b ↦ h𝒳.chainGluedField_of_mem hL b.2) hi hb

/-- **The averages of the glued field are `1` on the layers of the cut sequence in the collar**
(Core, `def:chain-members`(i)): on either side of `∂𝒲₂` the data are `1`
(`IsLastStageNear.averages_eq_one`), and the bonds across the surface are bonds of `T^{(0)}`, where
the glued field is `1` by `lem:chain-sequences`(iii). -/
theorem IsGluedNear.averages_eq_one {k : ℕ} (hk : k ≤ 3)
    (h : h𝒳.IsGluedNear hX hL 𝔫 k W F V₂ F₂ a δ)
    (H₁ : (h𝒳.chainInnerSeq hL 𝔫.cubeTest.M₁ 𝔫.toBoundaryParams.eMc_le_eM).MinimiserUniquenessHyp
      𝔫.cubeTest.hr (ℓ.chainInnerSites P 𝒳) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (H₂ : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X k)).MinimiserUniquenessHyp
      𝔫.cubeTest.hr (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) 𝔫.cubeTest.hG
        𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃) (hM₁ : 0 < 𝔫.cubeTest.M₁) (heMc : 1 ≤ 𝔫.cubeTest.eMc)
    (ha : a ≤ 𝔫.cubeTest.a₁v) {j : ℕ} {hj : j ≤ C.k} (hjh : j ≤ P.oldOrder n)
    {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ cutSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds j hj)
    (hbc : b ∈ C.bondsWithin j hj (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X)) :
    Data.averages 𝔫.cubeTest.hr (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) j b.1 b.2 = 1 := by
  obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 hbc
  have hX₁ := (mem_inter.1 hc₁).2
  have hX₂ := (mem_inter.1 hc₂).2
  have hplus := (h𝒳.chainCollar_inter_unionSites_subset_componentSupport hX).trans
    (ℓ.componentSupport_subset_supportPlus X)
  have hU : (C.cells j hj).IsUnion (ℓ.chainNbhd P 𝒳 2) :=
    h𝒳.isUnion_chainNbhd_of_le (e := j) (by omega) _ 2
  by_cases hiff : (C.cells j hj).centre b.2 ∈ ℓ.chainNbhd P 𝒳 2 ↔
      (C.cells j hj).centre (b.2 + unit _ b.1) ∈ ℓ.chainNbhd P 𝒳 2
  · by_cases h₁ : (C.cells j hj).centre b.2 ∈ ℓ.chainNbhd P 𝒳 2
    · rw [h𝒳.averages_chainGluedField_of_subset_chainNbhd hj
        (C.bondCells_subset hj hU h₁ (hiff.1 h₁))]
      refine h.inner.averages_eq_one h𝒳 H₁ ha (𝔱 := 𝔫.𝔱) ?_ hb
        (Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨h₁, hplus hc₁⟩, mem_inter.2 ⟨hiff.1 h₁, hplus hc₂⟩⟩)
          hbc
      exact (restrict_extend _ _).trans (congrFun (H₁.measurableAxialMinimiser_eq 𝔫.𝔱) _)
    · have h₂ := mt hiff.2 h₁
      rw [h𝒳.averages_chainGluedField_of_subset_chainOuterRegion hj
        (C.bondCells_subset hj hU.compl (mem_compl.2 h₁) (mem_compl.2 h₂))]
      exact h.outer.averages_eq_one h𝒳 H₂ ha h.restrict_eq hb
        (Scales.mem_bondsWithin.2
          ⟨h𝒳.unionSites_sdiff_chainNbhd_subset hX hk (mem_sdiff.2 ⟨hX₁, h₁⟩),
            h𝒳.unionSites_sdiff_chainNbhd_subset hX hk (mem_sdiff.2 ⟨hX₂, h₂⟩)⟩) hbc
  -- a bond across the surface is one of `T^{(0)}`
  obtain rfl : j = 0 := by
    by_contra hj₀
    have hbd := (C.cells j hj).dinf_centre_add_unit_le b.2 b.1
    rcases ((DomainSeq.mem_layerBonds _).1 hb).1 with hx | hx
    · exact hiff (h𝒳.mem_chainNbhd_two_iff_of_dinf_le hL hM₁ heMc 𝔫.eMc_add_two_le
        (Nat.pos_of_ne_zero hj₀) hx (by rw [Blocks.dinf_comm]; exact hbd))
    · exact hiff (h𝒳.mem_chainNbhd_two_iff_of_dinf_le hL hM₁ heMc 𝔫.eMc_add_two_le
        (Nat.pos_of_ne_zero hj₀) hx hbd).symm
  rw [Data.averages_apply_of_le _ _ hj, C.fieldAverage_zero_apply _ hj C.cellNum_zero]
  obtain ⟨μ, z⟩ := b
  have hz : (z.cast C.cellNum_zero).cast C.cellNum_zero.symm = z := Site.cast_cast_symm ..
  have e₁ : (C.cells 0 hj).centre z = z.cast C.cellNum_zero :=
    (congrArg (C.cells 0 hj).centre hz).symm.trans (C.centre_cells_zero_cast _)
  have e₂ : (C.cells 0 hj).centre (z + unit _ μ) = z.cast C.cellNum_zero + unit _ μ :=
    (congrArg (fun y ↦ (C.cells 0 hj).centre (y + unit _ μ)) hz).symm.trans
      (C.centre_cells_zero_cast_add_unit _ μ)
  rw [e₁, e₂] at hiff
  rw [h𝒳.chainGluedField_of_notMem hL (b := (μ, z.cast C.cellNum_zero)) fun h ↦ ?_]
  · exact h𝒳.chainInnerField_of_notMem hL fun h ↦ hiff (iff_of_true (mem_bondsIn.1 h).1
      (mem_bondsIn.1 h).2)
  · exact hiff (iff_of_false (mem_compl.1 (mem_bondsIn.1 h).1) (mem_compl.1 (mem_bondsIn.1 h).2))

/-- **The averages of the glued field in the collar are `1`** (Core, the proofs of
`prop:chain-identities`(iii) and of `lem:boundary-field-third`, "by induction on `j`"): on a bond in
the collar of a scale `i ≤ h` with no end in `Ω''_{i+1}`, also if it is not one of a layer of the
cut sequence. -/
theorem IsGluedNear.averages_eq_one_of_notMem_chainOldΩ {hG : G.LieInput} {L : ℕ} {r : ℝ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {eMc : ℕ}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {k : ℕ} (hk : k ≤ 3)
    (hN : h𝒳.IsGluedNear hX hL 𝔫 k W F V₂ F₂ a δ) (ha : a ≤ K.a₁v) {i : ℕ} {hi : i ≤ C.k}
    (hih : i ≤ P.oldOrder n) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X))
    (hbΩ : b ∉ C.bondsMeeting i hi (ℓ.chainOldΩ P 𝒳 (i + 1))) :
    Data.averages 𝔫.cubeTest.hr (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) i b.1 b.2 = 1 := by
  have hh : P.oldOrder n ≤ C.k := (P.oldOrder_le n).trans ℓ.ord_le
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨hS.cubeTest_eq, hMc⟩
  have H₁ := (h𝔟.minimiserHyp_chainInnerSeq h𝒳 hL hS.isMinimalOrbit).toMinimiserUniquenessHyp
  have H₂ := (h𝔟.minimiserHyp_outerSeqOn hS.isMinimalOrbit h𝒳 hL
    (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := k))).toMinimiserUniquenessHyp
  have he : 1 ≤ 𝔫.cubeTest.eMc := by
    by_contra! h
    have h₁ : 0 < K.R₂ * K.M₁ := Nat.mul_pos K.R₂_pos K.M₁_pos
    rw [Nat.lt_one_iff.1 h, pow_zero, mul_assoc] at hMc
    have := Nat.le_mul_of_pos_right C.L h₁
    omega
  have hY : (C.cells (P.oldOrder n) hh).IsUnion
      (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) :=
    (h𝒳.isUnion_chainCollar (e := P.oldOrder n) (by omega) _).inter
      ((CubeGrid.isUnion_unionSites X).of_dvd
        ((Scales.cells_side_dvd_cells hh ℓ.ord_le (h𝒳 X hX).oldOrder_lt.le).trans
          (C.cells_side_dvd_pi ℓ.ord_le)))
  exact averages_eq_one_of_layerBonds 𝔫.cubeTest.hr cutSeq[h𝒳, hL, 𝔫.toBoundaryParams] hh hY
    (fun j hj hjh c hc hcY ↦ hN.averages_eq_one h𝒳 hk H₁ H₂ hS.cubeTest_M₁_pos he
      (hS.a₁v_eq ▸ ha) hjh hc hcY) i hi hih b hb
    fun h ↦ hbΩ (Scales.bondsMeeting_mono (chainCutΩ_subset_chainOldΩ _) h)

/-- **The averages of the glued field next to `∂𝒲₂` are near `1`** (Core, `prop:chain-regular`):
if the glued field is regular with `α₀` on `𝖻_X^{∼k} ∩ W⁺`, then on a bond of the collar in `X` of a
scale `i ≤ h` with no end in `Ω''_{i+1}`, also if it is not one of a layer, its average is within
`A α₀` of `1`. By `IsGluedNear.averages_eq_one_of_notMem_chainOldΩ` it is `1`. -/
theorem exists_bondDeviation_averages_chainGluedField_one_le {r : ℝ} (hr : G.IsLogRadius r) :
    ∃ A c : ℝ, 1 ≤ A ∧ 0 < c ∧ ∀ {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
      {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {k : ℕ}, k ≤ 3 →
      ∀ {W F V₂ : Data G C.toScales} {F₂ : GField G C.size} {a α₀ δ : ℝ}, a ≤ K.a₁v → 0 ≤ α₀ →
      α₀ ≤ c → h𝒳.IsGluedNear hX hL 𝔫 k W F V₂ F₂ a δ →
      restrict (ℓ.bodyDomain X k ∩ ℓ.supportPlus) (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) ∈
        regularFields ((h𝒳.chainOldSeq hL).localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
          (ℓ.bodyDomain X k) 𝔫.cubeTest.heMc 𝔫.toBoundaryParams.eMc_le_eM le_rfl n ℓ.ord_le)
            (ℓ.bodyDomain X k ∩ ℓ.supportPlus) 𝔫.cubeTest.hG α₀ →
      ∀ {i : ℕ} {hi : i ≤ C.k}, i ≤ P.oldOrder n →
      ∀ b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X),
        b ∉ C.bondsMeeting i hi (ℓ.chainOldΩ P 𝒳 (i + 1)) →
        bondDeviation (Data.averages 𝔫.cubeTest.hr
          (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) i) 1 b ≤ ENNReal.ofReal (A * α₀) := by
  refine ⟨1, 1, le_rfl, one_pos, ?_⟩
  intro hG L K eMc C 𝔫 hS hMc n ℓ P 𝒳 h𝒳 X hX hL k hk W F V₂ F₂ a α₀ δ ha _ _ hN _ i hi hih b hb hbΩ
  rw [bondDeviation_congr (V' := 1)
    (hN.averages_eq_one_of_notMem_chainOldΩ h𝒳 hS hMc hk ha hih hb hbΩ) rfl, bondDeviation_self]
  exact zero_le

omit [CompactSpace G.carrier] [NeZero N] in
include h𝒳 in
/-- **The bonds of the layers of the label in the collar are of the scale `h`** (Core, the proof of
`lem:boundary-field-third`, "Otherwise `i = h`"): the collar `𝒲₃ \ 𝒲₁` lies in the layer `h` of the
old sequence.  So they have no end in `Ω''_{i+1}`. -/
theorem eq_oldOrder_of_mem_bondsWithin_chainCollar (hL : 28 ≤ C.L) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbc : b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳)) :
    i = P.oldOrder n ∧ b ∉ C.bondsMeeting i hi (ℓ.chainOldΩ P 𝒳 (i + 1)) := by
  obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 hbc
  obtain ⟨hbΩ, hn₁, -⟩ := (DomainSeq.mem_layerBonds _).1 hb
  have hge : P.oldOrder n ≤ i := by
    by_contra! h
    refine hn₁ ?_
    change _ ∈ ℓ.Ω (i + 1)
    rw [← chainOldΩ_of_le_oldOrder (P := P) (𝒳 := 𝒳) h]
    exact (h𝒳.chainOldSeq hL).Ω_anti h (h𝒳.chainCollar_subset_chainOldΩ hc₁)
  have hdisj {x : Site C.size} (hx : x ∈ ℓ.chainCollar P 𝒳) {j : ℕ} (hj : P.oldOrder n < j) :
      x ∉ ℓ.chainOldΩ P 𝒳 j := fun h ↦ disjoint_left.1 h𝒳.disjoint_chainCollar_chainOldΩ hx
    ((h𝒳.chainOldSeq hL).Ω_anti hj h)
  have hle : i ≤ P.oldOrder n := by
    by_contra! h
    exact hbΩ.elim (fun h' ↦ hdisj hc₁ h (h𝒳.Ω_subset_chainOldΩ i h'))
      fun h' ↦ hdisj hc₂ h (h𝒳.Ω_subset_chainOldΩ i h')
  exact ⟨hle.antisymm hge, fun h ↦ (Scales.mem_bondsMeeting.1 h).elim
    (hdisj hc₁ (by omega)) (hdisj hc₂ (by omega))⟩

/-- **The last stage and the glued field in the collar** (Core, the proof of
`lem:boundary-field-third`, "The averages of the pair"): on the bonds of the layers of the label
there the average of the last stage is its datum, which is within `δ` of `1`, and that of the glued
field is `1`. -/
theorem IsGluedNear.bondDeviation_averages_le_of_mem_chainCollar {hG : G.LieInput} {L : ℕ} {r : ℝ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {eMc : ℕ}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {k : ℕ} (hk : k ≤ 3)
    (hN : h𝒳.IsGluedNear hX hL 𝔫 k W F V₂ F₂ a δ) (ha : 0 ≤ a) (haK : a ≤ K.a₁v)
    {U : GField G C.size}
    (hU : restrict (ℓ.componentSupport X) U = (h𝒳 X hX).stageMinimiser hL 𝔫 P.depth W)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbc : b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X)) :
    bondDeviation (Data.averages 𝔫.cubeTest.hr U i) (Data.averages 𝔫.cubeTest.hr
      (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) i) b ≤ ENNReal.ofReal δ := by
  obtain ⟨rfl, hbΩ⟩ := h𝒳.eq_oldOrder_of_mem_bondsWithin_chainCollar hL hb
    (Scales.bondsWithin_mono inter_subset_left hbc)
  have hl := h𝒳.mem_layerBonds_stageSeq_oldOrder hX hL hi hbc
  obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 hbc
  have hsub := h𝒳.chainCollar_inter_subset_stageLocalSeq hX hL 𝔫
  have hbs : b ∈ ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).layerBonds (P.oldOrder n) hi :=
    (DomainSeq.mem_layerBonds _).2 ⟨.inl (mem_sdiff.1 (hsub hc₁)).1, (mem_sdiff.1 (hsub hc₁)).2,
      (mem_sdiff.1 (hsub hc₂)).2⟩
  rw [bondDeviation_congr (h𝒳.averages_eq_of_mem_layerBonds_stageLocalSeq hX hL 𝔫 hS ha
      (hS.a₁v_eq ▸ haK) hN.inner.isRegularData_stage hU hbs (Scales.bondsWithin_mono
        (h𝒳.chainCollar_inter_unionSites_subset_componentSupport hX) hbc) |>.trans
          ((h𝒳 X hX).stageLocalData_of_mem hL 𝔫 hi hl))
    (W' := 1) (hN.averages_eq_one_of_notMem_chainOldΩ h𝒳 hS hMc hk haK le_rfl hbc hbΩ)]
  exact hN.inner.bondDeviation_one_le hi b hbc

/-- **The averages of the glued field from the two sides of the surface** (Core, the proof of
`lem:boundary-field-third`, "The averages of the pair").  On a bond of a layer of the label with
both ends in `X^{∼-1} ∩ W⁺` the averages of the last stage and of the glued field are within `ε ≥ δ`
of each other, if this holds for the last stage and every minimiser near it, in the sense of
`IsLastStageNear`, on the bonds with an end in the domain of their scale which do not have both ends
in the collar of `∂𝒲₂`.  For the glued field is such a minimiser inside `𝒲₂` and outside it, and its
averages in the collar are `1`. -/
theorem IsGluedNear.bondDeviation_averages_le_of_sides {hG : G.LieInput} {L : ℕ} {r : ℝ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {eMc : ℕ}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {k : ℕ} (hk : k ≤ 3)
    (hN : h𝒳.IsGluedNear hX hL 𝔫 k W F V₂ F₂ a δ) (ha : 0 ≤ a) (haK : a ≤ K.a₁v)
    {U : GField G C.size}
    (hU : restrict (ℓ.componentSupport X) U = (h𝒳 X hX).stageMinimiser hL 𝔫 P.depth W)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi) (hbI : b ∈ C.bondsWithin i hi (ℓ.componentInterior X))
    (hbP : b ∈ C.bondsWithin i hi ℓ.supportPlus) {ε : ENNReal} (hδε : ENNReal.ofReal δ ≤ ε)
    (hside : ∀ {D : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27}
      {heM₁ : K.eM₁ ≤ C.mT + C.k} {V : Data G C.toScales} {E : GField G C.size}
      (Y : D.Support K.eM₁ heM₁ K.R₂), h𝒳.IsLastStageNear hX hL 𝔫 D Y.sites W V a δ →
      restrict Y.sites E = axialMinimiser 𝔫.cubeTest.hr D Y.sites 𝔫.cubeTest.hG
        (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v
          𝔫.cubeTest.a₁v V →
      C.bondCells hi b ⊆ Y.sites → b ∉ C.bondsWithin i hi (ℓ.chainCollar P 𝒳) →
      b ∈ C.bondsMeeting i hi ((D.localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
        ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.heMc le_rfl le_rfl n ℓ.ord_le).Ω i) →
      bondDeviation (Data.averages 𝔫.cubeTest.hr U i) (Data.averages 𝔫.cubeTest.hr E i) b ≤ ε) :
    bondDeviation (Data.averages 𝔫.cubeTest.hr U i) (Data.averages 𝔫.cubeTest.hr
      (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) i) b ≤ ε := by
  have hbX := Scales.bondsWithin_mono (componentInterior_subset X) hbI
  have hcellsX := bondCells_subset_unionSites_of_mem_layerBonds hb hbX
  have hcellsP := ℓ.containsLayerBlocks_supportPlus i hi b hb (Scales.mem_bondsWithin.1 hbP).1
    (Scales.mem_bondsWithin.1 hbP).2
  obtain ⟨hX₁, hX₂⟩ := Scales.mem_bondsWithin.1 hbX
  by_cases hbc : b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳)
  · obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 hbc
    exact (hN.bondDeviation_averages_le_of_mem_chainCollar h𝒳 hS hMc hk ha haK hU hb
      (Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hc₁, hX₁⟩, mem_inter.2 ⟨hc₂, hX₂⟩⟩)).trans hδε
  have hbc' : b ∉ C.bondsWithin i hi (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) :=
    fun h ↦ hbc (Scales.bondsWithin_mono inter_subset_left h)
  have hcut := (h𝒳.mem_bondsMeeting_cutSeqOn_or_mem_chainCollar hL 𝔫 hb hbI).resolve_right
    fun h ↦ hbc' h.2.1
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨hS.cubeTest_eq, hMc⟩
  -- an end in the domain of the cut sequence is one in that of the side on which the bond lies
  have hdom {D : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27}
      {Y : Finset (Site C.size)} {V : Data G C.toScales}
      (hD : h𝒳.IsLastStageNear hX hL 𝔫 D Y W V a δ) (hY : C.bondCells hi b ⊆ Y) :
      b ∈ C.bondsMeeting i hi ((D.localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
        ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.heMc le_rfl le_rfl n ℓ.ord_le).Ω i) := by
    refine Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 hcut).imp (fun h ↦ ?_) fun h ↦ ?_)
    · exact mem_inter.2 ⟨hD.mem_Ω i _ hX₁ (hY (C.centre_mem_bondCells_left hi b))
        (mem_inter.1 h).1, (mem_inter.1 h).2⟩
    · exact mem_inter.2 ⟨hD.mem_Ω i _ hX₂ (hY (C.centre_mem_bondCells_right hi b))
        (mem_inter.1 h).1, (mem_inter.1 h).2⟩
  obtain hbW | hbY | h := h𝒳.bondCells_subset_or_mem_chainCollar hL hX 𝔫.eMc_add_two_le hb hbX
  · -- inside `𝒲₂`
    have hbW' : C.bondCells hi b ⊆ ℓ.chainInnerSites P 𝒳 := subset_inter hbW hcellsP
    rw [bondDeviation_congr rfl (h𝒳.averages_chainGluedField_of_subset_chainNbhd hi hbW)]
    obtain ⟨S, hS₂⟩ := h𝒳.exists_support_chainInnerSeq hL h𝔟
    have HU := (h𝔟.minimiserHyp_chainInnerSeq h𝒳 hL hS.isMinimalOrbit).toMinimiserUniquenessHyp
    refine hside S (E := h𝒳.chainInnerField 𝔫.toBoundaryParams hL F) (hS₂.symm ▸ hN.inner) ?_
      (hS₂.symm ▸ hbW') hbc (hdom hN.inner hbW')
    rw [hS₂, ← h𝔱.transport_eq]
    exact (restrict_extend _ _).trans (congrFun (HU.measurableAxialMinimiser_eq 𝔫.𝔱) _)
  · -- outside `𝒲₂`
    rw [bondDeviation_congr rfl (h𝒳.averages_chainGluedField_of_subset_chainOuterRegion hi hbY)]
    obtain ⟨S, hS₂⟩ := h𝔟.exists_support_outerSeqOn h𝒳 hL
      (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := k))
    have hbS : C.bondCells hi b ⊆
        ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) := fun x hx ↦
      h𝒳.unionSites_sdiff_chainNbhd_subset hX hk (mem_sdiff.2 ⟨hcellsX hx, mem_compl.1 (hbY hx)⟩)
    exact hside S (hS₂.symm ▸ hN.outer) (hS₂.symm ▸ hN.restrict_eq) (hS₂.symm ▸ hbS) hbc
      (hdom hN.outer hbS)
  · exact absurd h.2.1 hbc'

/-- **The last stage of a component and the glued field have nearly the same averages** on the
layers of the label in `X^{∼-1} ∩ W⁺` (Core, `lem:third-link-identity`, `prop:chain-regular`, used
in the proof of `eq:third-constraint`): within `A(1 + B₆)(B₃ a + δ)`, for the glued field of two
problems near the last stage (`IsGluedNear`), `k ≤ 3`. Inside `𝒲₂` and outside it this is the
comparison of two minimal configurations (`exists_bondDeviation_averages_le_of_isLastStageNear`), by
`IsGluedNear.bondDeviation_averages_le_of_sides`.  `A` and `c` depend on `G`, `r_G` and `L` only. -/
theorem exists_bondDeviation_averages_chainGluedField_le {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ A c : ℝ, 1 ≤ A ∧ 0 < c ∧ ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
      {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.B₃ * K.a₁v ≤ c → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {k : ℕ}, k ≤ 3 →
      ∀ {W F V₂ : Data G C.toScales} {F₂ : GField G C.size} {a δ : ℝ}, 0 ≤ a → 0 ≤ δ →
      Kd.Cd' * (A * ((1 + Kd.B₆) * (K.B₃ * a + δ))) ≤ K.a₁v →
      h𝒳.IsGluedNear hX hL 𝔫 k W F V₂ F₂ a δ → ∀ {U : GField G C.size},
      restrict (ℓ.componentSupport X) U = (h𝒳 X hX).stageMinimiser hL 𝔫 P.depth W →
      ∀ {i : ℕ} (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → b ∈ C.bondsWithin i hi ℓ.supportPlus →
        bondDeviation (Data.averages 𝔫.cubeTest.hr U i) (Data.averages 𝔫.cubeTest.hr
          (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) i) b ≤
            ENNReal.ofReal (A * ((1 + Kd.B₆) * (K.B₃ * a + δ))) := by
  obtain ⟨c, A, hc, hA, H⟩ := exists_bondDeviation_averages_le_of_isLastStageNear hr hG L
  refine ⟨A, c, hA, hc, ?_⟩
  intro K Kd eMc C 𝔫 hS h𝔱 hKd hMc hBa n ℓ P 𝒳 h𝒳 X hX hL k hk W F V₂ F₂ a δ ha hδ hε hN U hU i hi b
    hb hbI hbP
  have hB₆ := Kd.B₆_nonneg
  have hα : 0 ≤ K.B₃ * a := mul_nonneg K.B₃_nonneg ha
  have hT : K.B₃ * a + δ ≤ A * ((1 + Kd.B₆) * (K.B₃ * a + δ)) :=
    (le_mul_of_one_le_left (by positivity) (by linarith)).trans
      (le_mul_of_one_le_left (by positivity) hA)
  have haK : a ≤ K.a₁v := by
    have h₁ := Kd.le_of_Cd'_mul_le (by positivity) hε
    have h₂ := le_mul_of_one_le_left ha K.one_le_B₃
    linarith
  have hcellsX := bondCells_subset_unionSites_of_mem_layerBonds hb
    (Scales.bondsWithin_mono (componentInterior_subset X) hbI)
  have hcellsS : C.bondCells hi b ⊆ ℓ.componentSupport X := subset_inter hcellsX
    (ℓ.containsLayerBlocks_supportPlus i hi b hb (Scales.mem_bondsWithin.1 hbP).1
      (Scales.mem_bondsWithin.1 hbP).2)
  exact hN.bondDeviation_averages_le_of_sides h𝒳 hS h𝔱 hMc hk ha haK hU hi hb hbI hbP
    (ENNReal.ofReal_le_ofReal (by linarith)) fun Y hD hE hbY _ hbΩ ↦
      H hS h𝔱 hKd hMc hBa Y ha hδ hε hD hU hE (subset_inter hcellsS hbY) hbΩ

end CoreLean.WilsonLoop.Label.AreSmallOld
