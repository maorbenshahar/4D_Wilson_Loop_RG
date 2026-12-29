module

public import CoreLean.WilsonLoop.Core.StageFrameCommon
public import CoreLean.WilsonLoop.Core.StageFrameSharedStraight
public import CoreLean.WilsonLoop.Core.StageFrameReadyStage
public import CoreLean.WilsonLoop.Core.FreeMinimiserRegular

/-!
# The box comparison in the stage frame

## Main statements

* `stageFrame_depth_free` compares the last stage with the free axial field on
  every common row, including rows which cease to be layer rows at depth.

* `stageFrame_free_straight` propagates the top comparison through both
  axial fields. The box gauge is compared with its values at the centres.
* `isLinkCentre_of_stageBox` gives the real centre at the restricted
  minimiser, using the common and added rows of the refinement.

## References

Core `lem:stage-frame` (b), `lem:minimiser-function` (ii), `lem:label-data-real`,
`cor:axial-straight`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks IsSmallOld LocalisedSetting SupportField SmallFieldBlocks AverageHolo
  SequenceIndex RetainedVariational DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {𝔫 : StageNumbers C G}
  {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {hX : X ∈ 𝒳}
  {m i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
  {a r α δ ϑ η : ℝ} {l eMc : ℕ} {K : MinimiserConstants G r l} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {Kd : BackgroundFieldNumbers}
  {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {U B : GField G C.size}
  {u v : Site C.size → G.carrier} {V : Data G C.toScales}

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "Λ" => Label.treatedBox ℓ (ROperationParams.toOperationParams P) X
local notation "Y" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X m
local notation "R" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX m
local notation "D" => IsSmallOld.stageLocalSeq (h𝒳 X hX) hL 𝔫
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "free" => CubeTestParams.freeSeq 𝔫.cubeTest n ℓ.ord_le W
local notation "avg" => fieldAverage C.toScales 𝔫.cubeTest.hr
local notation "𝔱" => TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG
local notation "F" => RealCentre.field Z P.depth
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {Cs cs : ℝ}

local notation "nested" => exists_bondDeviation_averages_minimisers_le hr hG l
local notation "Cn" => Exists.choose (Exists.choose_spec nested)
local notation "Δ" => Cs * (K.B₃ * a) + δ + 2 * ϑ + (η + η)

omit [NeZero N] in
private theorem stageFrame_gauge (B : GField G C.size) {S : Finset (Site C.size)}
    (hu : ∀ x ∈ S, ‖((u x : GLN) : Mat) - 1‖ ≤ η) (hy : b ∈ C.bondsWithin i hi S) :
    bondDeviation (avg i hi (B.gauge u)) (avg i hi B) b ≤ ENNReal.ofReal (η + η) := by
  rw [fieldAverage_gauge]
  obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hy
  exact (bondDeviation_gauge_self_le _ _ _).trans
    (ENNReal.ofReal_le_ofReal (add_le_add (hu _ hx) (hu _ hy)))

/-- On common rows compare through the punctured support of `lem:label-data-real`.
Only one end must belong to the domain at the row's scale. Both blocks lie
outside the first old neighbourhood by the collar of the refinement. -/
theorem stageFrame_depth_free (hm : m < P.depth)
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) (htp : 𝔫.UsesMeanTransports)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : l * K.R₂ * K.M₁ ≤ l ^ eMc)
    (hBa : K.B₃ * K.a₁v ≤ (nested).choose)
    (hs : IsAxialStraightConstants hr hG Cs cs) (ha : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hacs : K.B₃ * a ≤ cs)
    (hZ : (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd a Z)
    (hN : (h𝒳 X hX).LastStageFields hL 𝔫 α δ ϑ B' Z.data (B.gauge u))
    (hV : IsRegularData 𝔫.cubeTest.hr free W V a)
    (hB : restrict W B = axialMinimiser 𝔫.cubeTest.hr free W 𝔫.cubeTest.hG 𝔱 K.a₀v K.a₁v V)
    (hη : 0 ≤ η) (hu : ∀ x ∈ W, ‖((u x : GLN) : Mat) - 1‖ ≤ η)
    (hε : Kd.Cd' * (Cn * (K.B₃ * a + (1 + Kd.B₆) * (Δ))) ≤ K.a₁v)
    (hcol : (R).D'.HasCollar (R).Y)
    (hb : b ∈ (R).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (R).Y)
    (hd : b ∈ (R).D.layerBonds i hi) :
    bondDeviation (avg i hi F) (avg i hi B) b ≤ ENNReal.ofReal (Cn * ((1 + Kd.B₆) * (Δ))) := by
  have h := h𝒳 X hX
  have hTop : ord + P.depth = n := Nat.sub_add_cancel h.isActive.depth_lt.le
  have hreg := hZ.isRegularData P.depth hTop.le
  have hf := hZ.restrict_field P.depth hTop.le
  rw [realLabelConfig] at hf
  rw [realLabelData_of_not_lt _ _ _ (not_lt.2 hTop.ge)] at hf hreg
  have href : h.LastStageReference hL 𝔫 α a δ ϑ B' Z.data (B.gauge u) := ⟨hN, ha, hreg⟩
  have hl := href.deviationOnLayersLe_averages h𝔫 htp hs haK hacs hf
  have hδ := hN.δ_nonneg
  have hϑ := hN.ϑ_nonneg
  have hCs := hs.one_le
  have hB₃ := K.B₃_nonneg
  have hdev : (Data.averages 𝔫.cubeTest.hr F).DeviationOnLayersLe (h.boxHoleSeq hL 𝔫)
      (W ∩ (ℓ.oldNbhd X ord 1)ᶜ) (Data.averages 𝔫.cubeTest.hr B) (Δ) := by
    intro j hj c hc hx hy
    have hw := stageFrame_gauge (𝔫 := 𝔫) B hu (b := c) (hi := hj)
      (Scales.mem_bondsWithin.2 ⟨(mem_inter.1 hx).1, (mem_inter.1 hy).1⟩)
    have he := hl j hj c hc hx hy
    rw [Data.averages_apply_of_le _ _ hj, Data.averages_apply_of_le _ _ hj] at he ⊢
    refine (bondDeviation_le_add _ _ _ _).trans ((add_le_add he hw).trans_eq ?_)
    exact (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  have hloc := h𝒳.mem_stageDataBonds_of_stageFrame hX hL 𝔫 (by omega) hd hb hy
  have hmeet := h.bondsMeeting_stageLocalSeq_mono hL 𝔫 hm.le
    (Scales.mem_bondsMeeting.2 ((D m).mem_layerBonds.1 (mem_inter.1 hloc).1).1)
  have hy₂ : (R).Y ⊆ (ℓ.oldNbhd X ord 2)ᶜ := fun _ hx ↦ mem_compl.2 fun he ↦
    (mem_sdiff.1 hx).2 (mem_chainNbhd.2 ⟨X, hX, he⟩)
  obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hy
  have hc := hcol.containsLayerBlocks 𝔫.two_mul_L_le_mul_pow_eMc i hi b hb hx hy
  have hw : (R).Y ⊆ W ∩ (ℓ.oldNbhd X ord 1)ᶜ :=
    subset_inter (sdiff_subset.trans stageFrameDomain_subset)
      (hy₂.trans (compl_subset_compl.mpr (oldNbhd_mono (by norm_num))))
  have hbc : b ∈ C.bondsMeeting i hi ((h.boxHoleSeq hL 𝔫).Ω i) := by
    rw [Scales.mem_bondsMeeting, h.mem_boxHoleSeq_Ω_iff hL 𝔫 (subset_siteNbhd _ _ (hy₂ hx)),
      h.mem_boxHoleSeq_Ω_iff hL 𝔫 (subset_siteNbhd _ _ (hy₂ hy))]
    exact Scales.mem_bondsMeeting.1 hmeet
  have he : l * K.R₂ * K.M₁ ≤ C.L ^ 𝔫.cubeTest.eMc := by rwa [h𝔫.eMc_eq, h𝔫.L_eq]
  have hR₂ : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ 𝔫.cubeTest.eMc := by
    simpa only [MinimiserConstants.M₁_def, h𝔫.L_eq, h𝔫.eMc_eq] using h𝔫.R₂_mul_M₁_le
  let W₂ := 𝔫.cubeTest.freeSeqSupport (heM₁ := h𝔫.eM₁_le) K.R₂_pos h𝔫.cubeTest_M₁_pos hR₂
    (h𝔫.eMc_eq.le.trans h𝔫.eMc_le_eM₂) (CubeGrid.isUnion_unionSites X)
  rw [localMinimiser, (h𝔫.minimiserHyp_stageLocalSeq h hL
    P.depth).toMinimiserUniquenessHyp.measurableAxialMinimiser_eq, htp.transport_eq,
    h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hf
  obtain ⟨_, _, H⟩ := (nested).choose_spec.choose_spec
  have hΔ : 0 ≤ Δ := by positivity
  obtain rfl := h𝔫.r_eq
  have key := H h𝔫.isMinimalOrbit hS hBa C.two_le_mT (h𝔫.fits h𝔫.eMc_eq.ge (by norm_num) _)
    (h𝔫.fits h𝔫.eMc_eq.ge (by norm_num) _) (h𝔫.fits h𝔫.eMc_eq.ge (by norm_num) _) he le_rfl
    (h.boxHoleSeq_Ω_subset hL 𝔫) (h.boxHoleSeq_Ω_subset_freeSeq_Ω hL 𝔫)
    (h𝔫.stageSupport h hL P.depth) W₂ (h𝔫.boxHoleSupport h hL) inter_subset_left inter_subset_left
    ha hΔ hε hreg hV hf hB hdev (hc.trans hw) hbc
  rwa [Data.averages_apply_of_le _ _ hi, Data.averages_apply_of_le _ _ hi] at key

variable {t ζ ξ : ℝ}

local notation "axial" => exists_bondDeviation_fieldAverage_straightExt_le_of_eq
  𝔫.cubeTest.hr 𝔫.cubeTest.hG
local notation "Ks" => Exists.choose axial
local notation "ks" => Exists.choose (And.right (Exists.choose_spec axial))
local notation "grid" => Scales.cells C.toScales n ℓ.ord_le
local notation "q" => CubeGrid.blockConst grid (v ∘ CubeGrid.centre grid)
local notation "top" => avg n ℓ.ord_le U
local notation "topB" => avg n ℓ.ord_le B

omit [NeZero N] in
private theorem stageFrame_free_top (hm : m ≤ P.depth + 1)
    (hN : (h𝒳 X hX).LastStageFields hL 𝔫 α δ ϑ B' Z.data (B.gauge u))
    (htop : ∀ c ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 P.depth n ℓ.ord_le,
      c ∈ C.bondsWithin n ℓ.ord_le (W \ Λ) → Z.data n c.1 c.2 = top c.1 c.2)
    (hu : ∀ x ∈ W, x ∉ Λ → u x = 1) (hv : ∀ x ∈ W, x ∉ Λ → v x = 1)
    (hmatch : ∀ c ∈ C.bondsMeeting n ℓ.ord_le Λ, c ∈ C.bondsWithin n ℓ.ord_le Y →
      bondDeviation topB (avg n ℓ.ord_le (U.gauge v)) c ≤ ENNReal.ofReal ξ) :
    ∀ c ∈ bondsIn (n := C.cellNum n) ((grid).pointsIn Y),
      bondDeviation topB ((top).gauge (fun y ↦ v ((grid).centre y))) c ≤ ENNReal.ofReal ξ := by
  intro c hc
  have hx := CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hc).1
  have hy := CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hc).2
  by_cases he : c ∈ C.bondsMeeting n ℓ.ord_le Λ
  · have ht := hmatch c he (Scales.mem_bondsWithin.2 ⟨hx, hy⟩)
    rw [fieldAverage_gauge] at ht
    exact ht
  obtain ⟨hx', hy'⟩ := not_or.1 (mt Scales.mem_bondsMeeting.2 he)
  have hxW := stageFrameDomain_subset hx
  have hyW := stageFrameDomain_subset hy
  have hΩ := stageFrame_offBox_subset (h𝒳 := h𝒳) (hX := hX) (hL := hL) (𝔫 := 𝔫) hm
  have h' (x) : x ∉ (D P.depth).Ω (n + 1) := by
    intro h
    exact notMem_empty _ ((chainOldΩ_of_gt n.lt_succ_self) ▸
      h𝒳.stageΩ_subset_chainOldΩ hX P.depth _ (DomainSeq.localisedSeq_Ω_subset _ h))
  have hl : c ∈ (D P.depth).layerBonds n ℓ.ord_le := (D P.depth).mem_layerBonds.2
    ⟨.inl (mem_inter.1 (hΩ (mem_sdiff.2 ⟨hx, hx'⟩))).1, h' _, h' _⟩
  have hd : c ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 P.depth n ℓ.ord_le :=
    mem_inter.2 ⟨hl, Scales.mem_bondsWithin.2 ⟨hxW, hyW⟩⟩
  have ht := htop c hd (Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨hxW, hx'⟩, mem_sdiff.2 ⟨hyW, hy'⟩⟩)
  have hU := hN.eq_averages n ℓ.ord_le c hd
    (fun h ↦ he (Scales.bondsMeeting_mono sdiff_subset (((h𝒳 X hX).mem_boxBonds hL).1 h).2.1))
    (fun h ↦ he (Scales.bondsMeeting_mono ((oldNbhd_mono (by norm_num)).trans
      (h𝒳 X hX).oldNbhd_oldOrder_three_subset_treatedBox) h))
  rw [Data.averages_apply_of_le _ _ ℓ.ord_le, fieldAverage_gauge] at hU
  have eq : topB c.1 c.2 = (top).gauge (fun y ↦ v ((grid).centre y)) c.1 c.2 := by
    simpa only [GField.gauge, Function.comp_apply, hu _ hxW hx', hu _ hyW hy',
      hv _ hxW hx', hv _ hyW hy', one_mul, inv_one, mul_one] using hU.symm.trans ht
  rw [bondDeviation_congr eq rfl, bondDeviation_self]
  exact bot_le

/-- The two axial fields at order `n` control all the lower rows of the frame.
The matching test at the box includes bonds with just one end there. Extending
the transformation from the centres costs its oscillation at the two ends. -/
theorem stageFrame_free_straight (hm : m ≤ P.depth + 1)
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (hN : (h𝒳 X hX).LastStageFields hL 𝔫 α δ ϑ B' Z.data (B.gauge u))
    (htop : ∀ c ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 P.depth n ℓ.ord_le,
      c ∈ C.bondsWithin n ℓ.ord_le (W \ Λ) → Z.data n c.1 c.2 = top c.1 c.2)
    (hu : ∀ x ∈ W, x ∉ Λ → u x = 1) (hv : ∀ x ∈ W, x ∉ Λ → v x = 1)
    (hmatch : ∀ c ∈ C.bondsMeeting n ℓ.ord_le Λ, c ∈ C.bondsWithin n ℓ.ord_le Y →
      bondDeviation topB (avg n ℓ.ord_le (U.gauge v)) c ≤ ENNReal.ofReal ξ)
    (hξ : 0 ≤ ξ) (hζ : 0 ≤ ζ) (hvary : ∀ x ∈ Y, ‖(((v * (q)⁻¹) x : GLN) : Mat) - 1‖ ≤ ζ)
    (ha : 0 ≤ a) (haK : a ≤ K.a₁v) (hb' : K.B₃ * a ≤ ks)
    (hV : IsRegularData 𝔫.cubeTest.hr free W V a)
    (hB : restrict W B = axialMinimiser 𝔫.cubeTest.hr free W 𝔫.cubeTest.hG 𝔱 K.a₀v K.a₁v V)
    (hreg : restrict W U ∈ regularFields (h𝒳.chainNewSeq hL) W 𝔫.cubeTest.hG t)
    (hax : (h𝒳.chainNewSeq hL).IsAxialGauge 𝔱 𝔫.cubeTest.hr U)
    (ht : 0 ≤ t) (ht' : t ≤ ks) (hin : i ≤ n) (hb : b ∈ C.bondsWithin i hi Y) :
    bondDeviation (avg i hi B) (avg i hi (U.gauge v)) b ≤
      ENNReal.ofReal (Ks * (K.B₃ * a) + ξ + Ks * t + (ζ + ζ)) := by
  have hY : (grid).IsUnion Y := (CubeGrid.isUnion_unionSites _).of_dvd
    (C.cells_side_dvd_pi ℓ.ord_le)
  have hw : Y ⊆ W := stageFrameDomain_subset
  have hΩ : Y ⊆ (free).Ω n := by
    rw [CubeTestParams.freeSeq, minimalSeq_Ω, minimalΩ_of_le le_rfl]
    intro x hx
    refine CubeSystem.mem_minimalDomain_of_le_dinf (by omega : 11 ≤ C.L)
      𝔫.M₁_le 𝔫.eMc_add_two_le ℓ.ord_le (y := x) (fun z hz ↦ ?_) (by simp) le_rfl
    have hside : (C.pi n ℓ.ord_le).side ≤ dinf z x := by
      by_contra! h
      exact hz (stageFrameDomain_subset (enlargeSites_stageFrameDomain_subset hm
        ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2
          ⟨x, hx, by rw [mul_one]; exact h.le⟩))))
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_)
      (𝔫.toBoundaryParams.six_mul_add_one_mul_lt_of_pi_side_le hL hside)
    change 4 * C.L ^ 𝔫.toBoundaryParams.eMc + 2 ≤ 6 * C.L ^ 𝔫.toBoundaryParams.eMc + 1
    have := pow_pos C.L_pos 𝔫.toBoundaryParams.eMc
    omega
  have hΩ' : Y ⊆ (h𝒳.chainNewSeq hL).Ω n := by
    rw [chainNewSeq_Ω, chainNewΩ, ite_eq_left le_rfl]
    exact hw.trans ((unionSites_subset_treatedRegion hX).trans subset_union_right)
  have H := (axial).choose_spec.2.choose_spec.2
  obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hb
  have hbt := stageFrame_free_top hm hN htop hu hv hmatch
  have hmid := bondDeviation_fieldAverage_straightExt_le 𝔫.cubeTest.hr hin ℓ.ord_le hY hbt
    (c := b) hx hy
  have hM := (h𝔫.minimiserHyp_freeSeq ℓ.ord_le (CubeGrid.isUnion_unionSites X))
  rw [← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq] at hB
  have hrB := hM.axialMinimiser_mem_regularFields 𝔱 ha (haK.trans h𝔫.a₁v_eq.ge) hV
  rw [← hB] at hrB
  have haB : (free).IsAxialGauge 𝔱 𝔫.cubeTest.hr B := by
    refine (isAxialGauge_congr hM.hasCollar.Ω_one_subset (show EqOnBondsIn _
      ((SupportField.restrict W B).extend V.background) B from
        fun b hb ↦ extend_of_mem _ _ hb)).1 ?_
    rw [hB]
    exact hM.isAxialGaugeOn_axialMinimiser _ (hV.mono (haK.trans h𝔫.a₁v_eq.ge))
  have hα := mul_nonneg K.B₃_nonneg ha
  have hk := zero_le_one.trans (axial).choose_spec.1
  have hf := H .mean ℓ.ord_le hY B topB hα hb' (fun x μ ν hp ↦ by
    have h := plaqDev_extend_le_of_mem_regularFields free 𝔫.cubeTest.hG hα hrB B ℓ.ord_le
      (hp.trans (subset_inter hw hΩ))
    rwa [extend_restrict] at h) (fun x hx l hl ↦ haB x l
      (hl.trans_le (((free).toDomSeq.mem_iff x n).1 (hΩ hx)))) (.refl _ _) hin b hx hy
  have hg := H .mean ℓ.ord_le hY U top ht ht' (fun x μ ν hp ↦ by
    have h := plaqDev_extend_le_of_mem_regularFields (h𝒳.chainNewSeq hL) 𝔫.cubeTest.hG ht hreg U
      ℓ.ord_le (hp.trans (subset_inter hw hΩ'))
    rwa [extend_restrict] at h) (fun x hx l hl ↦ hax x l
      (hl.trans_le (((h𝒳.chainNewSeq hL).toDomSeq.mem_iff x n).1 (hΩ' hx)))) (.refl _ _) hin b hx hy
  rw [straightExt_gauge, fieldAverage_gauge] at hmid
  have he := stageFrame_gauge (𝔫 := 𝔫) (U.gauge q) hvary hb
  rw [GField.gauge_gauge, inv_mul_cancel_right, bondDeviation_comm] at he
  refine (bondDeviation_le_add _ _ _ _).trans ((add_le_add ?_ he).trans_eq
    (ENNReal.ofReal_add (by positivity) (by positivity)).symm)
  rw [fieldAverage_gauge]
  erw [← bondDeviation_gauge (G := G) _ _ (fun y ↦ (q) ((C.cells i hi).centre y)) b] at hg
  refine (bondDeviation_le_add_add _ _ _ _ _).trans
    ((add_le_add (add_le_add hf hmid) hg).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) hξ, ← ENNReal.ofReal_add (by positivity) (by positivity)]

variable {ν : FlowNumbers} {σ ε ϱ ϑf β tN tΛ : ℝ} {δj : ℕ → ℝ}

local notation "steps" => exists_bondDeviation_averages_realLabelConfig_le hr hG l
local notation "A₁" => Exists.choose (Exists.choose_spec steps)
local notation "cost" => A₁ * ((1 + Kd.B₆) * ∑ j ∈ Ico m P.depth, δj j)
local notation "eBox" => Cn * ((1 + Kd.B₆) * (Δ)) +
  (Ks * (K.B₃ * a) + ξ + Ks * t + (ζ + ζ))
local notation "boxAvg" => exists_stageBoxAverage 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L
local notation "K₀" => Exists.choose (And.right (Exists.choose_spec boxAvg))
local notation "rows" => exists_stageRealData_le 𝔫.cubeTest.hr 𝔫.cubeTest.hG
local notation "rad" => Exists.choose (And.right (Exists.choose_spec rows))
local notation "centre" => MinimiserCentre.restrictedCentre
  (stageCentre (h𝒳 X hX) hL 𝔫 Z m) 𝔫.cubeTest.hr W Kd ε
local notation "res" => HasSupportMovedMinimiser.exists_stageFrameRestriction

/-- The centre in `lem:stage-frame` (b) from one pair in the chart. The
free field is the axial field before applying the box gauge. Its order-`n`
averages are compared with the transformed reference on bonds meeting the
box. No such matching input is needed at any lower scale. -/
theorem isLinkCentre_of_stageBox (hm : m < P.depth)
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) (htp : 𝔫.UsesMeanTransports)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : l * K.R₂ * K.M₁ ≤ l ^ eMc)
    (hBa : K.B₃ * K.a₁v ≤ min (nested).choose (steps).choose)
    (hs : IsAxialStraightConstants hr hG Cs cs) (ha : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hacs : K.B₃ * a ≤ min cs ks)
    (hac : a ≤ (res hS h𝔫.isMinimalOrbit hMc).choose)
    (hσ : 0 ≤ σ) (hσc : σ ≤ (res hS h𝔫.isMinimalOrbit hMc).choose) (hσr : σ ≤ Z.radius)
    (haε : (res hS h𝔫.isMinimalOrbit hMc).choose_spec.choose * a ≤ ε)
    (hσε : (res hS h𝔫.isMinimalOrbit hMc).choose_spec.choose * σ ≤ Kd.Cd * ε)
    (hε : Kd.Cd' * ε ≤ K.a₁v) (hZ : (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd a Z)
    {J : ComplexData N C.toScales} {A : StageForms N C n P.toOperationParams}
    (hpair : (h𝒳 X hX).IsStageFramePair hL 𝔫 Z J A m σ)
    (hN : (h𝒳 X hX).LastStageFields hL 𝔫 α δ ϑ B' Z.data (B.gauge u))
    (hV : IsRegularData 𝔫.cubeTest.hr free W V a)
    (hB : restrict W B = axialMinimiser 𝔫.cubeTest.hr free W 𝔫.cubeTest.hG 𝔱 K.a₀v K.a₁v V)
    (hη : 0 ≤ η) (hub : ∀ x ∈ W, ‖((u x : GLN) : Mat) - 1‖ ≤ η)
    (hnest : Kd.Cd' * (Cn * (K.B₃ * a + (1 + Kd.B₆) * (Δ))) ≤ K.a₁v)
    (htop : ∀ c ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 P.depth n ℓ.ord_le,
      c ∈ C.bondsWithin n ℓ.ord_le (W \ Λ) → Z.data n c.1 c.2 = top c.1 c.2)
    (hu : ∀ x ∈ W, x ∉ Λ → u x = 1) (hv : ∀ x ∈ W, x ∉ Λ → v x = 1)
    (hmatch : ∀ c ∈ C.bondsMeeting n ℓ.ord_le Λ, c ∈ C.bondsWithin n ℓ.ord_le Y →
      bondDeviation topB (avg n ℓ.ord_le (U.gauge v)) c ≤ ENNReal.ofReal ξ)
    (hξ : 0 ≤ ξ) (hζ : 0 ≤ ζ) (hvary : ∀ x ∈ Y, ‖(((v * (q)⁻¹) x : GLN) : Mat) - 1‖ ≤ ζ)
    (hpl : ∀ p ∈ plaquettesIn (Y \ Λ),
      (plaqDev F p : ℝ) ≤ tN * (C.spacing 0 / C.spacing n) ^ 2)
    (hreg : restrict W U ∈ regularFields (h𝒳.chainNewSeq hL) W 𝔫.cubeTest.hG t)
    (hax : (h𝒳.chainNewSeq hL).IsAxialGauge 𝔱 𝔫.cubeTest.hr U)
    (ht : 0 ≤ t) (ht' : t ≤ ks) (hn : 0 ≤ tN) (hn' : tN ≤ ks)
    (hδ : ∀ j hj, m ≤ j → j < P.depth → ‖Z.coord.toForms j hj‖ ≤ δj j)
    (hsmall : ∀ j, m ≤ j → j < P.depth →
      Kd.Cd' * (A₁ * (K.B₃ * a + (1 + Kd.B₆) * δj j)) ≤ K.a₁v)
    (hcol : (R).D'.HasCollar (R).Y)
    (h₀ : ν.a₀v = K.a₀v) (h₁ : ν.a₁v = K.a₁v)
    (hradius : ν.radius ≤ Kd.Cd * ε) (hbound : Kd.B₆ = ν.bound)
    (hR : P.depth + 2 ≤ C.R n)
    (hα : K.B₃ * a ≤ rad) (hβ : 0 ≤ β) (hβ' : β ≤ min rad (boxAvg).choose)
    (href : IsReferenceField R 𝔫.cubeTest.hG β (restrict (R).X U))
    {S : Finset (Site C.size)} (hW : W ⊆ S)
    (hchains : ∀ x ∈ S, ∀ j < (h𝒳.chainNewSeq hL).toDomSeq.sc x,
      (𝔱).chainStep 𝔫.cubeTest.hr ((SupportField.restrict S U).extend 1) j x = 1)
    {AΛ : Form1 N C.size} (hmem : ∀ μ x, AΛ μ x ∈ G.lieC) (htΛ : 0 ≤ tΛ)
    (htΛ' : tΛ ≤ (boxAvg).choose)
    (hnorm : ∀ μ, ∀ x ∈ ℓ.oldNbhd X ord 3, C.spacing n * ‖AΛ μ x‖ ≤ tΛ)
    (heq : EqOnBondsIn Λ (U.gauge v).toConfig (moveC 1 ((C.spacing 0 : ℂ) • AΛ)))
    (hcharge : cost + max (eBox) (Ks * (tN + t)) ≤ ϱ)
    (hboundary : (rows).choose * (K.B₃ * a + β) +
      (δ + ϑ + K₀ * tΛ * (C.spacing ord / C.spacing n)) ≤ ϱ)
    (hϱ : ϱ ≤ G.exists_isMoveOn_of_mem_sup.choose) (hf : 2 * ϱ ≤ ϑf) :
    (R).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf (restrict (R).X U)
      (fun x ↦ (v ∘ bc (D m).toDomSeq) x) centre := by
  have hj : ord + m < n := by
    have hTop : ord + P.depth = n := Nat.sub_add_cancel (h𝒳 X hX).isActive.depth_lt.le
    omega
  obtain ⟨_, hA, H⟩ := (res hS h𝔫.isMinimalOrbit hMc).choose_spec.choose_spec
  obtain ⟨_, rfl, hc, _⟩ := H h𝔫 htp h𝒳 hX hj ha hac hσ hσc hσr haε hσε hε hZ hpair
  rw [← h₀, ← h₁] at hc
  have hca := (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left ha hA).trans haε)
    (by linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd])).trans hε
  have hcen := hS.isRegularCentre_stageCentre hMc h𝔫 htp ha hca hZ hj.le
  have hα₀ := mul_nonneg K.B₃_nonneg ha
  have hCs := hs.one_le
  have hKs := (axial).choose_spec.1
  have hCn := (nested).choose_spec.choose_spec.2.1
  have hδ₀ := hN.δ_nonneg
  have hϑ := hN.ϑ_nonneg
  have hB₆ := Kd.B₆_nonneg
  have hp : 0 ≤ Cn * ((1 + Kd.B₆) * (Δ)) := by positivity
  have hp' : 0 ≤ Ks * (K.B₃ * a) + ξ + Ks * t + (ζ + ζ) := by positivity
  refine isLinkCentre_of_stageFrame hm h𝔫 htp ha haK hZ htop hpl hreg hax ht ht' hn hn' hS hMc
    (le_min_iff.mp hBa).2 hδ hsmall hcol hc hradius hbound hv (add_nonneg hp hp') ?_
    hα₀ hα hβ (le_min_iff.mp hβ').1 ?_ hcharge hboundary hϱ hf
  · intro i hi b hb hy hd _
    have hl := stageFrame_depth_free hm h𝔫 htp hS hMc (le_min_iff.mp hBa).1 hs ha haK
      (le_min_iff.mp hacs).1 hZ hN hV hB hη hub hnest hcol hb hy hd
    have hr := stageFrame_free_straight (show m ≤ P.depth + 1 by omega) h𝔫 hN htop hu hv
      hmatch hξ hζ hvary ha haK (le_min_iff.mp hacs).2 hV hB hreg hax ht ht'
      (le_of_mem_layerBonds (stageFrameSetting_Ω_succ m) hb)
      (Scales.bondsWithin_mono sdiff_subset hy)
    exact (bondDeviation_le_add _ _ _ _).trans ((add_le_add hl hr).trans_eq
      (ENNReal.ofReal_add hp hp').symm)
  intro i hi b hb hy hd
  exact stageBox_rows hj h𝔫 hcen ha (haK.trans h𝔫.a₁v_eq.ge) (hZ.isRegularData m hj.le)
    hN htop hv hR hb hy hd hα₀ hβ (le_min_iff.mp hβ').2 href hW hchains hmem htΛ htΛ' hnorm heq

end CoreLean.WilsonLoop.Label.AreSmallOld
