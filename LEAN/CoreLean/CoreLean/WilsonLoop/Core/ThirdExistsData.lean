module

public import CoreLean.WilsonLoop.Core.BodyConfigRows
public import CoreLean.WilsonLoop.Core.ChainSecondSetting
public import CoreLean.WilsonLoop.Core.ThirdInsideComplex
public import CoreLean.WilsonLoop.Core.WilsonTailBaseRegular

/-!
# The data and the averages of the third configuration are regular

Two parts of the proof that the third configuration of the chain at a pair exists (Core,
`lem:third-exists`).

* "The regular data": the data `𝖣_1^r` at the centre are regular with `2a_⋆`.  Near the component
  `X` they are those of the label, and elsewhere the averages of the second configuration `c_2^r`,
  whose plaquettes are small.
* "The averages of `c_1^r`", its first sentences: they are regular on the layers of the sequence of
  the box and on those of the refinement `eq:third-sequence` on `Y_1 ∖ 𝒲₂`.

## Main statements

* `DomainSeq.centredRows_mem_rowPolydiscC`: data which are a move of those of a centre are
  `e^{iB̂}𝖣^r` for their rows `B̂`, which lie in the polydisc.
* `Label.AreSmallOld.thirdSetting_Ω_subset_inter`: the domains of the refinement
  `eq:third-sequence`.
* `Label.AreSmallOld.isRegularData_averages_thirdLink`: the averages of `c_1^r` are regular.
* `Label.AreSmallOld.exists_isRegularData_thirdLink_of_plaqDevLE`: "The regular data", on a domain
  of the chain; `exists_isRegularData_bodyCentre_of_plaqDevLE` for the body of a component.

## References

* Core, `lem:third-exists`, `prop:third-inside`, `eq:third-sequence`, `lem:two-minimisers`(i),
  `lem:label-data-real`(i), `prop:regular-averages`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex SupportField

variable {N : ℕ} {G : GaugeGroup N}

/-- **Data near those of a centre are `e^{iB̂}𝖣^r`** (Core, `prop:third-inside`(a)): if on the bonds
of the layers with both ends in `W` the data `V` are a move of those of the centre by at most
`η < log 2`, their rows `B̂` about the centre lie in the complex polydisc of the radius `η`, and
`e^{iB̂}𝖣^r` are the data which the minimiser about the centre reads. -/
theorem DomainSeq.centredRows_mem_rowPolydiscC (hG : G.LieInput) {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)}
    {Z : MinimiserCentre G S} {V : ComplexData N S} {η : ℝ} (hη : 0 ≤ η) (hη₂ : η < Real.log 2)
    (h : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W)
      (Z.data.toComplex i) η (V i)) :
    D.centredRows W Z V ∈ rowPolydiscC G (LBond D.toSeqDom) η ∧
      retainedBackgroundMovedData (Z.data.toLayer D) (D.centredRows W Z V) =
        (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V Z.data.toComplex).toLayer D := by
  have hpw := fun i (hi : i ≤ S.k) ↦
    GaugeGroup.IsMoveOn.piecewise (s := fun i hi ↦ S.bondsWithin i hi W) (h i hi) hG hη
  have he : Real.exp η - 1 < 1 := by
    have := Real.exp_lt_exp.2 hη₂
    rw [Real.exp_log two_pos] at this
    linarith
  rw [centredRows, ← ComplexData.toLayer_toComplex]
  exact ⟨ComplexData.layerRows_toLayer_mem_rowPolydiscC hη hη₂ hpw, funext fun c ↦
    expU_I_smul_layerRows_mul ((ComplexData.norm_toLayer_mul_inv_sub_one_le hpw c).trans_lt he)⟩

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **`Y_h = W_h^{∼3}` lies in `X` and in the support `W⁺ ∪ 𝒵` of the third configuration** (Core,
`prop:third-inside`, the first fact). -/
theorem oldNbhd_three_subset {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) :
    ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ (C.pi n ℓ.ord_le).unionSites X ∩ ℓ.chainNewSupport 𝒳 := by
  have h := (h𝒳 X hX).oldNbhd_oldOrder_three_subset_componentInterior.trans
    (componentInterior_subset X)
  exact subset_inter h (h.trans (unionSites_subset_bodyDomain.trans
    (h𝒳.bodyDomain_subset_chainNewSupport hX (Nat.zero_le 3))))

/-! ### The averages of the third configuration -/

section Averages

/-- **The refinement on `Y₁ ∖ 𝒲₂` lies in the sequence of the label and in the outer part of the cut
sequence** (Core, `eq:third-sequence`, `eq:second-sequence`), both localised to `Y₁`. -/
theorem thirdSetting_Ω_subset_inter {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G)
    (hL : 28 ≤ C.L) (Y₁ : Finset (Site C.size)) (i : ℕ) :
    (h𝒳.thirdSetting 𝔟 hL Y₁).D'.Ω i ⊆
      (ℓ.labelSeqOn 𝔟 Y₁).Ω i ∩ (h𝒳.outerSeqOn 𝔟 hL Y₁).Ω i := by
  refine subset_inter (DomainSeq.localisedSeq_Ω_mono (hle := le_rfl) (hR := le_rfl)
    (fun j ↦ cutΩ_subset j) subset_rfl i) (DomainSeq.localisedSeq_Ω_mono (hle := le_rfl)
    (hR := le_rfl) (fun j ↦ ?_) subset_rfl i)
  change cutΩ _ _ _ _ _ _ _ j ⊆ cutΩ _ _ _ _ _ _ _ j
  unfold cutΩ
  split_ifs
  exacts [inter_subset_inter (h𝒳.Ω_subset_chainOldΩ j) subset_rfl, h𝒳.Ω_subset_chainOldΩ j]

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {𝔫 : StageNumbers C G} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The averages of `c_1^r` are regular** (Core, `lem:third-exists`, "The averages of `c_1^r`";
`lem:two-minimisers`(i)).  Let `F` be the minimal configuration, in the axial gauge, of data
regular with `a` for the sequence of the label on a union `Y₁` of cubes of the side `L M_c`, and
let `2L²B₃a ≤ a^v_1`.  Then the averages of `F` are regular with `2L²B₃a`

* on the layers of the sequence of the box of a component `X ⊆ Y₁`, on `Y_h = W_h^{∼3}`;
* on the layers of the refinement `eq:third-sequence`, on `(Y₁ ∖ 𝒲₂) ∩ W⁺`. -/
theorem isRegularData_averages_thirdLink (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)
    {Y₁ : Finset (Site C.size)} {hg : 𝔫.toBoundaryParams.eMc + 1 ≤ C.mT + C.k}
    (hY : (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) {V : Data G C.toScales}
    {F : GField G C.size} {a : ℝ} (ha : 0 ≤ a) (haa : 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * a)) ≤ K.a₁v)
    (hV : IsRegularData hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.chainNewSupport 𝒳) V a)
    {𝔱 : TransportRule G C.toScales}
    (hF : restrict (Y₁ ∩ ℓ.chainNewSupport 𝒳) F = axialMinimiser hr
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.chainNewSupport 𝒳) hG 𝔱 K.a₀v K.a₁v V) :
    (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, IsRegularData hr (ℓ.boxHalfSeq P X 𝔫)
        (ℓ.oldNbhd X (P.oldOrder n) 3) (Data.averages hr F)
          (2 * ((C.L : ℝ) ^ 2 * (K.B₃ * a)))) ∧
      IsRegularData hr (h𝒳.thirdSetting 𝔫.toBoundaryParams hL Y₁).D'
        (Y₁ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) (Data.averages hr F)
        (2 * ((C.L : ℝ) ^ 2 * (K.B₃ * a))) := by
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hK := h𝔫.isMinimalOrbit
  have H := h𝔟.minimiserHyp_labelSeqOn_chainNewSupport hK h𝒳 hL hY
  have Ho := h𝔟.minimiserHyp_outerSeqOn_of_isUnion_grid hK h𝒳 hL hY
  have hsub := thirdSetting_Ω_subset_inter h𝒳 𝔫.toBoundaryParams hL Y₁
  have hle : a ≤ K.a₁v := by
    have hL₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
    have h₁ := le_mul_of_one_le_left ha K.one_le_B₃
    nlinarith
  rw [← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq] at hF
  rw [← h𝔫.a₁v_eq] at haa hle
  refine ⟨fun X hX ↦ ?_, ?_⟩
  · obtain ⟨hX, hXY⟩ := mem_componentsIn.1 hX
    have Hh := hK.minimiserHyp (h𝔫.fits le_rfl (by norm_num) _) (h𝔫.boxHalfSupport (h𝒳 X hX))
    have hYh := (h𝒳.oldNbhd_three_subset hX).trans (inter_subset_inter_right hXY)
    exact (averages_of_restrict_eq_axialMinimiser h𝔟 H Hh.two_mul_L_le Hh.hasCollar
      (boxHalfSeq_Ω_subset_labelSeqOn (hYh.trans inter_subset_left)) hYh ha hle haa hV 𝔱 hF).2
  · exact (averages_of_restrict_eq_axialMinimiser h𝔟 H Ho.two_mul_L_le
      (Ho.hasCollar.of_Ω_one_subset ((hsub 1).trans inter_subset_right))
      (fun i ↦ (hsub i).trans inter_subset_left)
      (inter_subset_inter subset_rfl (inter_subset_right.trans subset_union_left)) ha hle haa hV 𝔱
      hF).2

end Averages

/-! ### The regular data -/

/-- **The regular data of `c_1`** (Core, `lem:third-exists`, "The regular data"), on a domain `Y₁`
of the chain: there are `c > 0` and `C ≥ 1`, depending on `G`, `r_G` and `L` only, such that at a
centre of the third link on `Y₁` whose second link, on a domain `Y₂` with complement at the distance
`(7M_c + 3)a_n` from `Y₁`, is regular, the data `𝖣_1^r` are regular with `2a_⋆`, if the plaquettes
of `c_2^r` are at most `α₂(a₀/a_i)²` on the domains of its sequence, with `α₂ ≤ c` and `Cα₂ ≤ a_⋆`.
The domain `Y₁` contains the treated components which it meets.

In the components the data are those of the label, regular with `2a_⋆` by `lem:label-data-real`(i);
elsewhere they are averages of `c_2^r`, and `prop:regular-averages`(ii) gives their plaquettes. -/
theorem exists_isRegularData_thirdLink_of_plaqDevLE [NeZero N] [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL₀ : 0 < L) :
    ∃ c Cr : ℝ, 0 < c ∧ 1 ≤ Cr ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {𝔫 : StageNumbers C G},
      𝔫.cubeTest.r = r → ∀ {K : MinimiserConstants G 𝔫.cubeTest.r C.L},
      𝔫.toBoundaryParams.IsOfMinimiser K → K.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {hL : 28 ≤ C.L} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {Y₁ Y₂ : Finset (Site C.size)} {hg : 𝔫.toBoundaryParams.eMc + 1 ≤ C.mT + C.k},
      (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁ →
      (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₂ →
      DistGE ((7 * C.L ^ 𝔫.toBoundaryParams.eMc + 3) * C.L ^ n) Y₁ Y₂ᶜ →
      (∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
        (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) →
      ∀ {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
        {Kd : BackgroundFieldNumbers} {c₉ B₈ ε εs : ℝ} {U : GField G C.size}
        {Z : ℓ.ChainCentre G},
      h𝒳.IsThirdCentreAt hL 𝔫 R Y₁ 𝒵 f K Kd c₉ B₈ ε εs U Z →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) 𝔫.cubeTest.a₀v
          𝔫.cubeTest.a₁v (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) →
      ∀ {α₂ : ℝ}, 0 ≤ α₂ → α₂ ≤ c → Cr * α₂ ≤ P.aStar →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).PlaqDevLE
        (Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) α₂ Z.field₂ →
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.chainNewSupport 𝒳)
        (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data (2 * P.aStar) := by
  obtain ⟨c, Cr, hc, hCr, H⟩ := exists_isRegularData_thirdLink hr hG L
  have hL₁ : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL₀)
  have hreg := regAvgSmallConst_pos (G := G) hr.pos hL₀
  refine ⟨min (c / (2 * (L : ℝ) ^ 2)) (regAvgSmallConst G r L / (L : ℝ) ^ 2), Cr * (L : ℝ) ^ 2,
    by positivity, one_le_mul_of_one_le_of_one_le hCr hL₁, ?_⟩
  intro C hCL 𝔫 hrr K h𝔟 hK n ℓ P 𝒳 h𝒳 hL R Y₁ Y₂ hg hY₁ hY₂ hY₁₂ hY 𝒵 f Kd c₉ B₈ ε εs U Z h hz α₂
    hα hαc hαa hp
  obtain ⟨h₁, h₂⟩ := le_min_iff.1 hαc
  rw [le_div_iff₀ (by positivity)] at h₁ h₂
  subst hCL hrr
  have H₂ := h𝔟.minimiserHyp_outerSeqOn_of_isUnion_grid hK h𝒳 hL hY₂
  have H₁ := h𝔟.minimiserHyp_outerSeqOn_of_isUnion_grid hK h𝒳 hL hY₁
  have hsub := subset_of_distGE_compl hY₁₂
  refine H rfl rfl h𝔟 hK hY₁ hY h (d := 2 * ((C.L : ℝ) ^ 2 * α₂)) (by positivity) (by linarith)
    (by linarith) le_rfl ?_ fun i hi b hb hbY hbI ↦ ?_
  · exact DomainSeq.isRegularData_averages_of_mem_Ω 𝔫.cubeTest.hr H₁.two_mul_L_le
      (DomainSeq.localisedSeq_Ω_mono (fun _ ↦ subset_rfl) hsub)
      (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) (inter_subset_inter hsub subset_rfl)
      H₁.hasCollar hα (by linarith) fun i hi ↦ hp i (hi.trans ℓ.ord_le)
  · have hF : (Data.averages 𝔫.cubeTest.hr Z.field₂).EqOnLayers
        (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂)
        (Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
        (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data := by
      refine H₂.containsLayerBlocks.averages_eqOnLayers_of_restrict_mem ?_
      have e : SupportField.restrict _ Z.field₂ = _ := hz.restrict_field
      rw [e]
      exact (H₂.isMinimal_axialMinimiser _ hz.isRegularData).1.2
    exact (h𝒳.averages_field₂_apply_of_forall_notMem hL hY₁₂ hF hb hbY hbI).trans
      (congrArg (fun F ↦ Data.averages 𝔫.cubeTest.hr F i b.1 b.2) h.base_eq)

/-- **The regular data of `c_1`** (Core, `lem:third-exists`, "The regular data"), on the body of a
component: there are `c > 0`
and `C ≥ 1`, depending on `G`, `r_G` and `L` only, such that at a centre of the Wilson part whose
second link is regular the data `𝖣_1^r` are regular with `2a_⋆`, if the plaquettes of `c_2^r` are at
most `α₂(a₀/a_i)²` on the domains of its sequence, with `α₂ ≤ c` and `Cα₂ ≤ a_⋆`.

Near `X` the data are those of the label, regular with `2a_⋆` by `lem:label-data-real`(i); elsewhere
they are averages of `c_2^r`, and `prop:regular-averages`(ii) gives their plaquettes. -/
theorem exists_isRegularData_bodyCentre_of_plaqDevLE [NeZero N] [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL₀ : 0 < L) :
    ∃ c Cr : ℝ, 0 < c ∧ 1 ≤ Cr ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {𝔫 : StageNumbers C G},
      𝔫.cubeTest.r = r → ∀ {K : MinimiserConstants G 𝔫.cubeTest.r C.L},
      𝔫.toBoundaryParams.IsOfMinimiser K → K.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {hL : 28 ≤ C.L} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
        {Kd : BackgroundFieldNumbers} {c₉ B₈ ε εs : ℝ} {U : GField G C.size},
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRegularCentre 𝔫.cubeTest.hr
        𝔫.cubeTest.hG (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩
          ℓ.supportPlus)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
            (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X))) →
      ∀ {α₂ : ℝ}, 0 ≤ α₂ → α₂ ≤ c → Cr * α₂ ≤ P.aStar →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).PlaqDevLE
        (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) α₂
          𝒵.chain.field₂ →
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) (bodyCentre 𝒳 𝔫 X 𝒵 f).data (2 * P.aStar) := by
  obtain ⟨c, Cr, hc, hCr, H⟩ := exists_isRegularData_thirdLink_of_plaqDevLE hr hG hL₀
  refine ⟨c, Cr, hc, hCr, ?_⟩
  intro C hCL 𝔫 hrr K h𝔟 hK n ℓ P 𝒳 h𝒳 hL R X hX 𝒵 f Kd c₉ B₈ ε εs U h hz α₂ hα hαc hαa hp
  have hY (k) := 𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi
    (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := k))
  exact H hCL hrr h𝔟 hK (hY 0) (hY 1)
    ((h𝒳.isChainDomains_bodyDomain hX 𝔫.toBoundaryParams).distGE (by omega))
    (h𝒳.isChainDomains_bodyDomain hX 𝔫.toBoundaryParams).unionSites_subset h.isThirdCentreAt hz hα
    hαc hαa hp

end Label.AreSmallOld

end CoreLean.WilsonLoop
