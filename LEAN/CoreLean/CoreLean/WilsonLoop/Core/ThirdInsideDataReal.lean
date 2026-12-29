module

public import CoreLean.WilsonLoop.Core.ThirdInsideData
public import CoreLean.WilsonLoop.Core.ThirdInsideHalf
public import CoreLean.WilsonLoop.Core.ThirdInsideMove
public import CoreLean.WilsonLoop.Core.WilsonTailAtCentre

/-!
# The averages of the third configuration at the centre in a treated component

The configuration `c_1^r` is the minimiser of the third link at the centre, on a domain `Y_1` which
contains the component `X`.  On the layers of the sequence of the box its averages are `e^{iB_r}D_h`
(Core, `prop:third-inside`(b)).  This file finds `B_r` (Core, the proof of `prop:third-inside`, "The
second identity" and "The data of the boxes"; the proof of `lem:third-exists`, "The averages of
`c_1^r`").

* At a bond with an end in `W_h^{∼1}` the average is the field `F` of the term, the datum of `D_h`,
  and `B_r = 0`.
* At the other bonds of the layer `h` the average is `e^{iB'}V_0[U]`, and `D_h = 1`.  By
  `prop:box-pair`(iv) and `‖B'‖ ≤ δ'_n`, `‖B_r‖ ≤ 2ϑ a_h/a_n + 2δ'_n`.
* At a bond of a lower layer near the complement of `W_h^{∼3}` the average is within a multiple of
  the plaquettes of `c_1^r` of a straight extension, by `cor:axial-straight`.

## Main statements

* `Label.IsSmallOld.labelSeqOn_agreeIn_depth`: on `W_h^{∼3}` the sequence of the label localised to
  `Y₁ ⊇ X` is the one of the last stage.
* `Label.exists_isThirdRealConfig_of_agreeIn`: a critical field in the axial gauge, with the data of
  the label near the old region, has the properties of `c_1^r`.
* `exists_isThirdRealConfig_thirdLink`: the same for the centre of the third link, with
  `b°_r ≤ 2(ϑ a_h/a_n + δ'_n)`.

## References

* Core, `prop:third-inside`(b), `lem:third-exists`, `prop:box-pair`(iv), `cor:axial-straight`,
  `def:chain-pair`(v), `def:box-fluctuation`(v), `thm:minimiser`(i).
-/

@[expose] public section

open Finset _root_.CoreLean.GaugeGroup

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The logarithm of an exponential -/

/-- **`‖X‖ ≤ (π/2)‖e^{iX} - 1‖`** for `X` in the Lie algebra with `‖X‖ < π`, if `e^{iX}` is within
`r_G` of `1` (Core, `lem:logarithm`(ii)): then `X` is the logarithm of `e^{iX}`. -/
theorem LieSpace.norm_val_le_of_norm_expChart_sub_one_le {hG : G.LieInput} {r : ℝ}
    (hr : G.IsLogRadius r) {X : LieSpace hG} (hX : ‖LieSpace.val X‖ < Real.pi)
    (h : ‖((LieSpace.expChart X : GLN) : Mat) - 1‖ ≤ r) :
    ‖LieSpace.val X‖ ≤ Real.pi / 2 * ‖((LieSpace.expChart X : GLN) : Mat) - 1‖ := by
  simpa only [LieSpace.logChart_expChart hX] using LieSpace.norm_val_logChart_le hG hr h

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G} {Y₁ : Finset (Site C.size)}

/-! ### The sequences on `W_h^{∼3}` -/

/-- **The localisations of the sequence of the label to two sets which contain `X` agree on
`X^{∼-1}`** (Core, `def:localised-sequence`): there both are the sequence of the label. -/
theorem labelSeqOn_agreeIn (hL : 28 ≤ C.L) {𝔟 : BoundaryParams C G} {Y Y' : Finset (Site C.size)}
    (hY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y) (hY' : (C.pi n ℓ.ord_le).unionSites X ⊆ Y') :
    (ℓ.labelSeqOn 𝔟 Y).AgreeIn (ℓ.labelSeqOn 𝔟 Y') (ℓ.componentInterior X) := fun i ↦ by
  rcases le_or_gt i n with hi | hi
  · have h {Z : Finset (Site C.size)} (hZ : (C.pi n ℓ.ord_le).unionSites X ⊆ Z) :=
      (componentInterior_subset_minimalDomain (ℓ := ℓ) (X := X) hL 𝔟.M₁_le 𝔟.eMc_add_two_le
        hi).trans (minimalDomain_mono hZ i)
    have key {Z : Finset (Site C.size)} (hZ : (C.pi n ℓ.ord_le).unionSites X ⊆ Z) :
        (ℓ.labelSeqOn 𝔟 Z).Ω i ∩ ℓ.componentInterior X = ℓ.Ω i ∩ ℓ.componentInterior X := by
      rw [labelSeqOn, DomainSeq.localisedSeq_Ω_of_le hi, inter_assoc,
        inter_eq_right.2 (h hZ)]
      rfl
    rw [key hY, key hY']
  · rw [labelSeqOn, labelSeqOn, DomainSeq.localisedSeq_Ω_of_lt hi,
      DomainSeq.localisedSeq_Ω_of_lt hi]

/-- **On `W_h^{∼3}` the sequence of the label localised to `Y₁ ⊇ X` is that of the last stage**
(Core, `def:successive-sequences`, `prop:third-inside`, the first fact). -/
theorem IsSmallOld.labelSeqOn_agreeIn_depth (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (hY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) :
    (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).AgreeIn (hX.stageLocalSeq hL 𝔫 P.depth)
      (ℓ.oldNbhd X (P.oldOrder n) 3) := by
  have h := hX.stageLocalSeq_agreeIn_depth hL 𝔫 0
  rw [hX.stageLocalSeq_zero hL 𝔫] at h
  exact ((labelSeqOn_agreeIn hL hY Subset.rfl).mono
    hX.oldNbhd_oldOrder_three_subset_componentInterior).trans h

/-! ### The averages near the old region -/

variable [NeZero N] [CompactSpace G.carrier]

/-- **A configuration with the data of the label near the old region has the properties of `c_1^r`**
(Core, the proof of `lem:third-exists`, "The averages of `c_1^r`"; `prop:third-inside`(b)).  There
are numbers `C_s ≥ 1` and `c_s > 0`, which depend on `G` and `r_G`, with the following property.
Let `U` be critical for a sequence `D` which agrees on `Y_h = W_h^{∼3}` with that of the last stage
and contains the sequence of the box, in the axial gauge for its data `V₁`, with plaquettes in
`𝔘(α)`, `α ≤ c_s`.  Let `V₁` be the field `V` at the bonds with an end in `W_h^{∼1}`, and within `ϖ`
of `1` at the bonds of the layer `h` between `W_h^{∼1}` and `W_h^{∼3}`, `C_s α + ϖ ≤ r_G`.  Then the
averages of `U` on the layers of the sequence of the box are `e^{iB}D_h`, `D_h` formed with `V`,
with `‖B‖ ≤ 2(C_s α + ϖ)`, `B = 0` at the bonds with an end in `W_h^{∼1}`, and `‖B‖ ≤ 2ϖ` at the
other bonds of the layer `h` of the label in `Y_h`. -/
theorem exists_isThirdRealConfig_of_agreeIn {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs > (0 : ℝ),
      ∀ ⦃C : CubeSystem⦄ (hL : 28 ≤ C.L) ⦃𝔫 : StageNumbers C G⦄, 𝔫.cubeTest.r = r →
        𝔫.UsesMeanTransports →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄ ⦃X : Finset (C.pi n ℓ.ord_le).Idx⦄
        (hX : ℓ.IsSmallOld P.toOperationParams X)
        ⦃e : ℕ⦄ ⦃he : e ≤ C.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq C.toScales e he R⦄
        ⦃W₁ : Finset (Site C.size)⦄ ⦃V V₁ : Data G C.toScales⦄ ⦃a₀ α ϖ : ℝ⦄
        ⦃U : SupportField G W₁⦄,
      2 * C.L ≤ R * C.L ^ e → D.HasCollar W₁ → ℓ.boxHalfSites P X ⊆ W₁ → W₁ ⊆ ℓ.supportPlus →
      D.AgreeIn (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.oldNbhd X (P.oldOrder n) 3) →
      IsCritical 𝔫.cubeTest.hr D W₁ 𝔫.cubeTest.hG a₀ V₁ U →
      U ∈ regularFields D W₁ 𝔫.cubeTest.hG α → 0 ≤ α → α ≤ cs →
      D.IsAxialGaugeOn W₁ 𝔫.𝔱 𝔫.cubeTest.hr V₁ U →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ D.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3) →
        b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → V₁ i b.1 b.2 = V i b.1 b.2) →
      0 ≤ ϖ →
      (∀ hh : P.oldOrder n ≤ C.k, ∀ b ∈ C.bondsWithin (P.oldOrder n) hh
          (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1),
        ‖((V₁ (P.oldOrder n) b.1 b.2 : GLN) : Mat) - 1‖ ≤ ϖ) →
      Cs * α + ϖ ≤ r →
      ∃ B, ℓ.IsThirdRealConfig P X 𝔫 V D V₁ a₀ U B (2 * (Cs * α + ϖ)) (2 * ϖ) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_isOldRegionConfig_of_agreeIn hr hG
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro C hL 𝔫 hr𝔫 h𝔱 n ℓ P X hX e he R _ D W₁ V V₁ a₀ α ϖ U hRM hcol hW₁ hWP hD hcrit hU hα hαs hax
    hV hϖ hV₁ hsm
  obtain ⟨B, hB, hB₀⟩ := H hL hr𝔫 h𝔱 hX hRM hcol hW₁ hWP hD hcrit hU hα hαs hax hV hϖ
    (fun hh b hb ↦ hV₁ hh b (Scales.mem_bondsWithin.2 ⟨hb (C.centre_mem_bondCells_left hh b),
      hb (C.centre_mem_bondCells_right hh b)⟩)) hsm
  subst hr𝔫
  have hCα : 0 ≤ Cs * α := mul_nonneg (zero_le_one.trans hCs) hα
  -- `B` is read on the bonds of the layers of the box only
  let B' : (j : ℕ) → Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG := fun j b ↦
    if ∃ hj : j ≤ C.k, b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj then B j b else 0
  have hpos {j} (hj : j ≤ C.k) {b} (hb : b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj) :
      B' j b = B j b := ite_eq_left ⟨hj, hb⟩
  refine ⟨B', { hB with
    norm_le := fun j b ↦ ?_
    eq_zero := fun j hj b hb hb₁ ↦ (hpos hj hb).trans (hB.eq_zero j hj b hb hb₁)
    averages_eqOnLayers := hB.averages_eqOnLayers.trans ⟨fun j hj b hb _ _ ↦ by
      rw [Data.expMul_apply, Data.expMul_apply, hpos hj hb]⟩
    isAxialGauge := hax.isAxialGauge_extend hB.Ω_subset hcol.Ω_one_subset 1
    eq_zero_snd := fun j hj b hb hb₁ ↦ (hpos hj hb).trans
      (hB₀ j hj b hb (Scales.mem_bondsMeeting.2 (.inr hb₁)))
    norm_le_oldOrder := fun b _ hbY hb₁ ↦ ?_ }⟩
  · by_cases h : ∃ hj : j ≤ C.k, b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj
    · rw [hpos h.1 h.2]
      exact hB.norm_le j b
    · rw [show B' j b = 0 from ite_eq_right h, map_zero, norm_zero]
      positivity
  -- a bond of the layer `h` between `W_h^{∼1}` and `W_h^{∼3}`
  have hh : P.oldOrder n ≤ C.k := (P.oldOrder_le n).trans ℓ.ord_le
  by_cases hb : b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds _ hh
  swap
  · rw [show B' _ b = 0 from ite_eq_right fun h ↦ hb h.2, map_zero, norm_zero]
    positivity
  rw [hpos hh hb]
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbY
  have hb₁' := not_or.1 (mt Scales.mem_bondsMeeting.2 hb₁)
  have hbA : b ∈ C.bondsWithin _ hh
      (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1) :=
    Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨h₁, hb₁'.1⟩, mem_sdiff.2 ⟨h₂, hb₁'.2⟩⟩
  have hbD := (hD.mem_layerBonds_iff hbY).2
    (hX.mem_layerBonds_and_mem_boxBonds_of_mem_bondsWithin_sdiff hL 𝔫 hbA).1
  have hlay := ℓ.containsLayerBlocks_boxHalfSites P X 𝔫
  have hs {x} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3)
      (hx' : x ∉ ℓ.oldNbhd X (P.oldOrder n) 1) : x ∈ ℓ.boxHalfSites P X :=
    mem_inter.2 ⟨hx, ℓ.componentSupport_subset_supportPlus X
      (hX.mem_componentSupport_of_notMem_oldNbhd
        (hX.oldNbhd_oldOrder_three_subset_unionSites hx) hx')⟩
  have h₁ := hs h₁ hb₁'.1
  have h₂ := hs h₂ hb₁'.2
  have e : (LieSpace.expChart (B _ b) : G.carrier) = V₁ _ b.1 b.2 := by
    have e₁ := hB.averages_eqOnLayers.layer _ hh b hb h₁ h₂
    rw [Data.expMul_apply, Label.boxHalfData_of_notMem hh hb₁, Data.averages_apply_of_le _ _ hh,
      hlay.fieldAverage_extend_eq _ hW₁ U 1 V₁.background hb h₁ h₂,
      hcrit.mem_constraintSet.2 _ hh b hbD (hW₁ h₁) (hW₁ h₂)] at e₁
    simpa using e₁.symm
  have hr₁ := 𝔫.cubeTest.hr.lt_one
  have hπ := Real.pi_gt_three
  have h₃ := LieSpace.norm_val_le_of_norm_expChart_sub_one_le 𝔫.cubeTest.hr
    ((hB.norm_le _ b).trans_lt (by linarith)) (by rw [e]; exact (hV₁ hh b hbA).trans (by linarith))
  rw [e] at h₃
  nlinarith [Real.pi_le_four, hV₁ hh b hbA]

end Label

/-! ### The centre of the third link -/

section Link

/-- **The configuration `c_1^r` in a treated component** (Core, `prop:third-inside`(b) and the
sentence on `b°_r` in "The data of the boxes"; the proof of `lem:third-exists`, "The averages of
`c_1^r`").  There are numbers `C_s ≥ 1` and `c_s > 0`, which depend on `G` and `r_G`, with the
following property.  In the setting of `prop:box-pair` at `ε`, let the plaquettes of `V` in `X` be
at most `ε`, let the centres of the box and of the data of the label in `X` be those at `V`, let `Z`
be a centre of the chain with these data in `X` and with the field `F` of `f X` at the bonds with an
end in `W_h^{∼1}`, and let the field `B'` of the box have values in `𝔤` with `‖B'‖ ≤ δ`.  Let the
third link on a domain `Y₁ ⊇ X` with the support `W_h^{∼3} ∩ W⁺ ⊆ W₁ ⊆ W⁺` be regular,
its data regular with the constant `ε₁`, and let
`B₃ ε₁ ≤ c_s` and `C_s B₃ ε₁ + (ϑ a_h/a_n + δ) ≤ r_G`, `ϑ = C₂₄M⁷ε`.
Then the configuration of the link has the properties `Label.IsThirdRealConfig` with

* `‖B_r‖ ≤ 2(C_s B₃ ε₁ + ϑ a_h/a_n + δ)`;
* `‖B_r‖ ≤ 2(ϑ a_h/a_n + δ)` on `𝐁₀`, the bound of `b°_r`, for `δ = δ'_n`. -/
theorem exists_isThirdRealConfig_thirdLink [NeZero N] [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs > (0 : ℝ),
      ∀ {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ}
        {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}, K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
        𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {ε : ℝ}, 0 < ε →
        (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀ →
        C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ → 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε →
      ∀ {V : GField G (C.cellNum n)},
        C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {δ : ℝ}, 0 ≤ δ →
        (∀ hh, ∀ b ∈ (h𝒳 X hX).boxBonds hL (P.oldOrder n) hh,
          (f X).box (P.oldOrder n) b ∈ G.lie ∧ ‖(f X).box (P.oldOrder n) b‖ ≤ δ) →
        h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε V →
      ∀ {Z : ℓ.ChainCentre G}, Z.labelData X =
          (h𝒳 X hX).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0 →
        (∀ i hi, i ≤ P.oldOrder n + 1 → ∀ b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1),
          Z.oldField i b.1 b.2 = (f X).old i b.1 b.2) →
      ∀ {Y₁ W₁ : Finset (Site C.size)}, (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁ →
        ℓ.boxHalfSites P X ⊆ W₁ → W₁ ⊆ ℓ.supportPlus →
        (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).MinimiserHyp hr W₁ hG K.a₀v K.a₁v K.B₃ →
        (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsRegularCentre hr hG W₁ K.a₀v K.a₁v
          (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z) →
      ∀ {ε₁ : ℝ}, 0 ≤ ε₁ → ε₁ ≤ K.a₁v →
        IsRegularData hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) W₁
          (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε₁ →
        K.B₃ * ε₁ ≤ cs →
        Cs * (K.B₃ * ε₁) +
          (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ) ≤ r →
      ∀ {a₀ : ℝ}, K.B₃ * ε₁ ≤ a₀ →
      ∃ B, ℓ.IsThirdRealConfig P X 𝔫 (f X).old (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁)
        (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data a₀
        (SupportField.restrict W₁
          (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).field) B
        (2 * (Cs * (K.B₃ * ε₁) +
          (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ)))
        (2 * (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ)) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := Label.exists_isThirdRealConfig_of_agreeIn hr hG
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro L K Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ hbox C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX ε hε h16 h5 h₁₄ hϑ₀ V hV
    R f 𝒵 δ hδ hB h𝒵 Z hc hF Y₁ W₁ hY hW₁ hWP HY hZ ε₁ hε₁ hε₁a hreg hcs₁ hsm a₀ ha₀
  obtain ⟨t, ht⟩ := h𝔫.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
  have hrr := h𝔫.r_eq
  subst hrr
  have hhn := (h𝒳 X hX).oldOrder_lt
  have hρ₀ : 0 ≤ C.spacing (P.oldOrder n) / C.spacing n :=
    (div_pos (C.spacing_pos _) (C.spacing_pos n)).le
  have hα : 0 ≤ K.B₃ * ε₁ := mul_nonneg K.B₃_nonneg hε₁
  have hbase := hbox C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ t ht.symm n ℓ P X (h𝒳 X hX) ε
    hε h16 h5 h₁₄ V hV (R X) _ (.self hG hε.le)
  -- `c_1^r` is the minimiser of its data in the axial gauge
  have hmem := HY.axialMinimiser_mem_regularFields (TransportRule.mean C.toScales hr hG) hε₁ hε₁a
    hreg
  have hreg₁ := hreg.mono hε₁a
  have hcrit := HY.minimalOrbit.isCritical_of_isMinimal HY.a₁v_nonneg le_rfl hreg₁
    (HY.isMinimal_axialMinimiser (TransportRule.mean C.toScales hr hG) hreg₁)
  have hax := HY.isAxialGaugeOn_axialMinimiser (TransportRule.mean C.toScales hr hG) hreg₁
  rw [← hZ.restrict_field] at hmem hcrit hax
  have h𝔱' : TransportRule.mean C.toScales hr hG = 𝔫.𝔱 := h𝔱.symm
  rw [h𝔱'] at hax
  have hin := fun {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} ↦
    h𝒳.thirdLink_data_apply (𝔫 := 𝔫) hX hL hY Z (hi := hi) (b := b)
  have h3 := (h𝒳 X hX).oldNbhd_oldOrder_three_subset_componentInterior
  refine H hL rfl h𝔱 (h𝒳 X hX) HY.two_mul_L_le HY.hasCollar hW₁ hWP
    ((h𝒳 X hX).labelSeqOn_agreeIn_depth hL 𝔫 hY)
    ((hcrit.of_mem_regularFields hmem).mono ha₀) hmem hα hcs₁ hax
    (fun i hi b hb hbY hbW ↦ ((hin hb (Scales.bondsWithin_mono h3 hbY)).1 hbW).trans
      (hF i hi ((h𝒳 X hX).le_oldOrder_add_one_of_mem_bondsMeeting hL 𝔫
        ((h𝒳 X hX).mem_layerBonds_stageLocalSeq_zero hL 𝔫 (Label.mem_layerBonds_of_labelSeqOn hL hY
          hb (Scales.bondsWithin_mono h3 hbY)) (Scales.bondsWithin_mono h3 hbY)) hbW) b hbW))
    (by positivity) (fun hh b hb ↦ ?_) hsm
  -- the datum `e^{iB'}V_0[U]` between `W_h^{∼1}` and `W_h^{∼3}`
  have hbY := Scales.bondsWithin_mono sdiff_subset hb
  obtain ⟨hbl, hb₀⟩ :=
    (h𝒳 X hX).mem_layerBonds_and_mem_boxBonds_of_mem_bondsWithin_sdiff hL 𝔫 hb
  have hbD := (((h𝒳 X hX).labelSeqOn_agreeIn_depth hL 𝔫 hY).mem_layerBonds_iff hbY).2 hbl
  have hb₁ : b ∉ C.bondsMeeting _ hh (ℓ.oldNbhd X (P.oldOrder n) 1) := fun h ↦ by
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
    exact (Scales.mem_bondsMeeting.1 h).elim (mem_sdiff.1 h₁).2 (mem_sdiff.1 h₂).2
  obtain ⟨hBg, hBδ⟩ := hB hh b hb₀
  have hu := G.unitary _ (G.expU_I_smul_mem hBg)
  rw [(hin hbD (Scales.bondsWithin_mono h3 hbY)).2 hb₁,
    h𝒵.labelData_apply hc hb, h𝒵.box_eq, Units.val_mul, add_comm _ δ]
  exact (LatticePaths.norm_mul_sub_one_le hu).trans (add_le_add
    ((norm_expU_I_smul_sub_one_le hBg.1).trans hBδ)
    (hbase.norm_reference_sub_one_le_of_lt _ hh hhn b hb₀))

end Link

end CoreLean.WilsonLoop
