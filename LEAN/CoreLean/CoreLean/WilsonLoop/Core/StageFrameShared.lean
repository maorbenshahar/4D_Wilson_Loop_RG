module

public import CoreLean.WilsonLoop.Core.StageFrameCellsEnds
public import CoreLean.WilsonLoop.Core.StageFrameCellsPair
public import CoreLean.WilsonLoop.Core.ArgumentRotation

/-!
# One transformation on the added and common stage rows

## Main statements

* `IsAddedStageEnd.strip` locates **both** ends in the strips of the relative move.
* `StageSharedCells` keeps the cost of a common row separate from the fine source.
* `linkData_of_parent` uses the added prescription at every shared endpoint.

## Implementation notes

The quotient in the common row compares the base average in the new gauge
with the cutoff average. Its single logarithm pays for both changes. The
ordinary source has disjoint support, so addition does not require a product
formula for logarithms.

## References

Core `lem:stage-frame` (b)–(d), `eq:link-data`, `lem:chain-link`,
`lem:collar-flow`, `prop:third-configuration` (ii), case (4).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo LocalisedSetting SupportField

variable {N : ℕ} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The spacing test in the proof of `lem:chain-link`. At either end of a
common row the unit is at most `aᵢ` and the spacing at least `aᵢ₋₁`. -/
theorem LocalisedSetting.IsLinkExponent.eq_zero_of_spacingAt
    {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {F : LayerValues Mat S} {s : ℝ}
    (h : 𝔖.IsLinkExponent G F s) (hR : 2 * S.L ≤ R' * S.L ^ e')
    {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ 𝔖.D'.layerBonds i hi) (hy : b ∈ S.bondsWithin i hi 𝔖.Y)
    (hs : ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧ 𝔖.D'.spacingAt ((S.cells i hi).centre y) <
      (S.L : ℝ)⁻¹ * 𝔖.D.spacingAt ((S.cells i hi).centre y)) :
    F i b.1 b.2 = 0 := by
  apply h.eq_zero i hi b hb hy
  intro hd
  obtain ⟨y, heq, hlt⟩ := hs
  have hcell : (S.cells i hi).centre y ∈ S.bondCells hi b := by
    rcases heq with rfl | rfl
    exacts [S.centre_mem_bondCells_left hi b, S.centre_mem_bondCells_right hi b]
  have hno : (S.cells i hi).centre y ∉ 𝔖.D.Ω (i + 1) := by
    rcases heq with rfl | rfl
    exacts [(𝔖.D.mem_layerBonds.1 hd).2.1, (𝔖.D.mem_layerBonds.1 hd).2.2]
  have hp := (𝔖.D'.toDomSeq.mem_iff _ (i - 1)).1 (𝔖.D'.bondCells_subset_Ω_pred hR hi hb hcell)
  exact hlt.not_ge ((inv_mul_le_iff₀ (by exact_mod_cast S.L_pos : (0 : ℝ) < S.L)).2
    ((S.spacing_monotone (DomainSeq.sc_le_of_notMem hno)).trans
      ((S.spacing_le_mul_spacing_sub_one i).trans
        (mul_le_mul_of_nonneg_left (S.spacing_monotone hp) (Nat.cast_nonneg _)))))

open DomainSeq Lattices RetainedGauge RetainedVariational SmallFieldBlocks

/-- `lem:gauged-bound` for the outer form of `lem:stage-frame` (c). Only the
determining block of the endpoint is needed, even if the base is given
by its exponential representative just on the larger domain. -/
theorem IsBaseRep.anchorBound_moveGauge
    [NeZero N] [CompactSpace G.carrier] {S : Scales} {e e' R R' : ℕ}
    {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] {𝔖 : LocalisedSetting he R he' R'}
    {hG : G.LieInput} {U : GField G S.size} {A H : Form1 N S.size}
    {W : Config N S.size} {α β τ t : ℝ} {x : Site S.size}
    (hB : IsBaseRep 𝔖 hG β τ U.toConfig A W)
    (hU : SupportField.restrict 𝔖.X U ∈ regularFields 𝔖.D 𝔖.X hG α)
    (hα : α ≤ (exists_anchorBound_relativeGauge G S.L).choose)
    (hτ : τ ≤ (exists_anchorBound_relativeGauge G S.L).choose)
    (ht : 0 ≤ t) (ht' : t ≤ (exists_anchorBound_relativeGauge G S.L).choose)
    (hx : 𝔖.D.blockSites (𝔖.D.blockPoint x) ⊆ 𝔖.Y)
    (hH : ∀ b ∈ bondsIn (𝔖.D.blockSites (𝔖.D.blockPoint x)),
      𝔖.D.spacingAt b.2 * ‖H b.1 b.2‖ ≤ t) :
    AnchorBound (𝔖.D.moveGauge H W x)
      ((exists_anchorBound_relativeGauge G S.L).choose_spec.choose * t) := by
  let p := 𝔖.D.blockPoint x
  have hx' := hx.trans 𝔖.Y_subset_X
  have hs : 𝔖.D.blockSites p ⊆ 𝔖.D.Ω p.val.1 := by
    intro y hy
    exact 𝔖.D.mem_toDomSeq_Ω.1 ((𝔖.D.toDomSeq.mem_iff y _).2
      (sc_eq_of_mem_blockSites hy).ge)
  have hb := hB.eq.mono hx'
  have he : EqOnBondsIn (𝔖.D.blockSites p) (expMul (S.spacing 0 : ℂ) H W)
      (expMul (S.spacing 0 : ℂ) H (expMul (S.spacing 0 : ℂ) A U.toConfig)) :=
    fun b h ↦ by simp only [expMul, hb b h]
  have hx₀ := 𝔖.D.mem_blockSites_blockPoint x
  rw [moveGauge_eq_relativeGauge, ← RetainedSmallField.SignedPerm.expMul_eq_moveC]
  have hw := admissibleTransformationWith_congr_on_determining_block 𝔖.D.toSeqDom .mean
    (fun u : GLN ↦ Logarithm.principalLog (u : Mat)) p
    (fun j hj ↦ (Nat.add_le_add_left (by norm_num) _).trans
      (RetainedInteriorAveragesStep.level_size _ (hj.trans_le p.property.1)))
    (agreesOnDeterminingBlock_cast hb) (agreesOnDeterminingBlock_cast he)
    _ (mem_blockSites_iff.1 hx₀)
  unfold relativeGauge principalAdmissibleTransformation
  rw [hw]
  refine ((exists_anchorBound_relativeGauge G S.L).choose_spec.choose_spec.2.2
    rfl 𝔖.D p U A H t ht ht' ?_ ?_ ?_).2 x hx₀
  · intro q hq
    have h := hU.1 _ p.2.1 q (plaquettesIn_mono (subset_inter hx' hs) hq)
    rw [SupportField.plaqDev_extend_congr 1 U _ (plaquettesIn_mono hx' hq),
      SupportField.extend_restrict] at h
    exact h.trans (mul_le_mul_of_nonneg_right hα (sq_nonneg _))
  · intro b h
    have hy := (mem_bondsIn.1 h).1
    refine ⟨hB.form_mem b (bondsIn_mono hx' h), ?_⟩
    rw [← sc_eq_of_mem_blockSites hy]
    exact (mul_norm_le_unitNorm (𝔖.D.spacingAt_pos _).le b.1).trans
      ((hB.unitNorm_le _ (hx hy)).trans hτ)
  intro b h
  rw [← sc_eq_of_mem_blockSites (mem_bondsIn.1 h).1]
  exact hH b h

namespace Label.AreSmallOld

open IsSmallOld Blocks

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {m i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} {x : Site C.size}
  {B : FlowBase N C.toScales} {θ : Site C.size → ℝ} {f : Form1 N C.size}
  {z k g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "R" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX m
local notation "Y" => Label.stageFrameDomain ℓ P X m
local notation "ord" => OperationParams.oldOrder P n
local notation "hole" => Label.chainNbhd ℓ P 𝒳 2
local notation "Mc" => C.L ^ 𝔫.cubeTest.eMc
local notation "added" => IsAddedStageEnd h𝒳 hX hL 𝔫 m

private theorem cell_of_end (hx : x ∈
    ({(C.cells i hi).centre b.2, (C.cells i hi).centre (b.2 + unit _ b.1)} :
      Finset (Site C.size))) : x ∈ C.bondCells hi b := by
  rcases mem_insert.1 hx with rfl | hx
  · exact C.centre_mem_bondCells_left hi b
  rw [mem_singleton.1 hx]
  exact C.centre_mem_bondCells_right hi b

/-- In (c) the relative move is small also at the far end of an added
boundary row and on its whole determining block. This costs up to two
more cells in the distance from the complement. -/
theorem IsAddedStageEnd.strip (ha : added x) (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n) :
    ∀ y ∈ (R).D.blockSites ((R).D.blockPoint x), y ∈ (R).Y ∧ StageStrip ℓ P X m y
      (if x ∈ (R).D.Ω n then (C.M * C.R n : ℝ) else (C.L * C.M * C.R (ord + 1) : ℝ)) := by
  obtain ⟨i, hi, b, hb, hy, hd, hx⟩ := ha
  intro v hv
  have hx₀ := (R).D.mem_blockSites_blockPoint x
  obtain ⟨j, hj, T, hij, he, hT, hsub, _, ht⟩ := stageStraight_region hm hR hb hy hd
  have hxT : x ∈ T := by
    rcases mem_insert.1 hx with rfl | hx
    · exact (Scales.mem_bondsWithin.1 ht).1
    rw [mem_singleton.1 hx]
    exact (Scales.mem_bondsWithin.1 ht).2
  have hsc : (R).D.toDomSeq.sc x ≤ j := by
    rw [he]
    split_ifs with ho
    · exact DomainSeq.sc_le_of_notMem fun h ↦ notMem_empty _
        ((chainOldΩ_of_gt n.lt_succ_self) ▸ h𝒳.stageΩ_subset_chainOldΩ hX m _ h)
    obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 ((stageFrame_hole_cells hb hy ho hd).2 (cell_of_end hx))
    refine DomainSeq.sc_le_of_notMem fun h ↦ ?_
    have H := h𝒳.distGE_chainOldΩ_chainNbhd hL 𝔫.eMc_add_two_le (le_refl ord) x
      (h𝒳.stageΩ_subset_chainOldΩ hX m _ h) w hw
    rw [Nat.sub_self, pow_zero, mul_one, mul_assoc] at H
    rw [mul_assoc] at hxw
    omega
  rw [sc_eq_of_mem_blockSites hx₀] at hsc
  have hvY : v ∈ (R).Y := by
    apply hsub
    apply hT.of_dvd (C.cells_side_dvd_cells ((R).D.blockPoint x).2.1 hj hsc) x hxT
    rwa [CubeGrid.mem_sites.1 hx₀]
  have hvx := (CubeGrid.dinf_le_side_sub_one_of_mem_sites hv hx₀).trans
    ((Nat.sub_le ..).trans (Nat.pow_le_pow_right C.L_pos hsc))
  refine ⟨hvY, ?_⟩
  simp only [← stageAddedEnd_outer_iff hm hR hb hy hd hx]
  split_ifs with ho
  · rw [ite_eq_left ho] at he
    subst j
    have hdist := ((C.cells i hi).dinf_centre_add_unit_le b.2 b.1).trans
      (Nat.pow_le_pow_right C.L_pos hij)
    obtain ⟨y, hy', hxy'⟩ : ∃ y ∈ (R).boundarySites n Y, dinf x y ≤ C.L ^ n := by
      rcases Scales.mem_bondsMeeting.1 (mem_inter.1 ho).2 with h | h
      · refine ⟨_, h, ?_⟩
        rcases mem_insert.1 hx with rfl | hx
        · simp
        rw [mem_singleton.1 hx, dinf_comm]
        exact hdist
      refine ⟨_, h, ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      · exact hdist
      simp [mem_singleton.1 hx]
    obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 (mem_inter.1 hy').2
    refine .inl ⟨rfl, (Nat.sub_le ..).trans hR, 6 * Mc * C.L ^ n + 2 * C.L ^ n, ?_,
      mem_siteNbhd.2 ⟨w, hw, ?_⟩⟩
    swap
    · have := dinf_triangle v x w
      have := dinf_triangle x y w
      change dinf y w ≤ 6 * Mc * C.L ^ n at hyw
      omega
    have hs := 𝔫.toBoundaryParams.sq_mul_le_pi_side hL (Nat.zero_le C.k)
    rw [CubeSystem.pi_side, pow_zero, mul_one, mul_one] at hs
    have hM : 2 * (6 * Mc + 3) ≤ C.M := by
      change 28 * 28 * Mc ≤ C.M at hs
      have := pow_pos C.L_pos 𝔫.cubeTest.eMc
      omega
    have hl := Nat.mul_le_mul_right (C.L ^ n)
      (hM.trans (Nat.le_mul_of_pos_right C.M (show 0 < C.R n from pow_pos C.L_pos _)))
    rw [mul_assoc 2, add_mul] at hl
    have := Nat.pow_le_pow_right C.L_pos hm.le
    omega
  rw [ite_eq_right ho] at he
  subst j
  apply stageStrip_hole (h𝒳 := h𝒳) (hX := hX) (𝔟 := 𝔫.toBoundaryParams) hL
    (stageFrameDomain_subset (mem_sdiff.1 hvY).1)
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 ((stageFrame_hole_cells hb hy ho hd).2 (cell_of_end hx))
  refine mem_siteNbhd.2 ⟨w, hw, (dinf_triangle v x w).trans ?_⟩
  change _ ≤ 9 * Mc * C.L ^ ord
  rw [mul_assoc] at hxw ⊢
  have := Nat.le_mul_of_pos_left (C.L ^ ord) (pow_pos C.L_pos 𝔫.cubeTest.eMc)
  omega

/-- The changed rows of (b) have no shared ends. At the outer strip
their order would have to be at least `n`. At the hole the clearance of
`D_j` excludes even the other end of a changed row. -/
theorem not_added_of_stageFine (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    (hd : b ∈ (R).D.layerBonds i hi) {hj : i < n} (hh : ord ≤ i)
    (hf : b ∈ ℓ.stageFineBonds P X i hj) (hx : x ∈
      ({(C.cells i hi).centre b.2, (C.cells i hi).centre (b.2 + unit _ b.1)} :
        Finset (Site C.size))) : ¬ added x := by
  intro ha
  have ho : x ∉ (R).D.Ω n := by
    intro ho
    have ho' := (R).D.Ω_anti hj ho
    rcases mem_insert.1 hx with rfl | hx
    · exact ((R).D.mem_layerBonds.1 hd).2.1 ho'
    rw [mem_singleton.1 hx] at ho'
    exact ((R).D.mem_layerBonds.1 hd).2.2 ho'
  obtain ⟨j, hj', c, hc, hy, hc', he⟩ := ha
  have hn := mt (stageAddedEnd_outer_iff hm hR hc hy hc' he).mp ho
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 ((stageFrame_hole_cells hc hy hn hc').2 (cell_of_end he))
  obtain ⟨y, hy, hyD⟩ : ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧
      (C.cells i hi).centre y ∈ ℓ.stageDomain P X i := by
    rcases Scales.mem_bondsMeeting.1 (mem_stageFineBonds.1 hf).1 with h | h
    exacts [⟨_, .inl rfl, h⟩, ⟨_, .inr rfl, h⟩]
  obtain ⟨hyX, hyR⟩ := mem_inter.1 hyD
  have H := h𝒳.distGE_chainOldΩ_chainNbhd hL 𝔫.eMc_add_two_le hh _
    ((h𝒳.mem_chainOldΩ_iff hX hyX).2 (mem_sdiff.1 hyR).1) w hw
  rw [add_mul, add_mul, mul_assoc 27, mul_assoc 27, mul_comm (C.L ^ (i - ord)) Mc,
    mul_assoc Mc, ← pow_add, Nat.sub_add_cancel hh, mul_assoc 4] at H
  have hxy := C.dinf_centre_le_of_mem_bondCells (cell_of_end hx) hy
  have hle := Nat.mul_le_mul_left Mc (Nat.pow_le_pow_right C.L_pos hh)
  have hle' := Nat.le_mul_of_pos_left (C.L ^ i) (pow_pos C.L_pos 𝔫.cubeTest.eMc)
  have := dinf_triangle ((C.cells i hi).centre y) x w
  rw [dinf_comm x] at hxy
  rw [mul_assoc] at hxw
  omega

variable [NeZero N] [CompactSpace G.carrier]
  {U : GField G C.size} {α β τ a t δ d : ℝ} {V : Config N C.size}

local notation "D" => IsSmallOld.stageLocalSeq (h𝒳 X hX) hL 𝔫 m
local notation "gaugeChart" => exists_anchorBound_relativeGauge G C.L
local notation "cg₀" => Exists.choose (Exists.choose_spec gaugeChart)
local notation "paste" => stageCutoffGauge h𝒳 hX hL 𝔫 m B f z k

/-- Core `lem:stage-frame` (c). The raw relative gauge includes the
gauging of the move. The cost of removing the latter in the frame is
charged only on the outer strip. Both bounds hold also for inverses. -/
theorem IsAddedStageEnd.anchorBound {η : ℝ} (ha : added x) (hm : ord + m < n)
    (hR : P.depth + 2 ≤ C.R n)
    (hU : restrict (R).X U ∈ regularFields (R).D (R).X 𝔫.cubeTest.hG α)
    (hB : IsBaseRep R 𝔫.cubeTest.hG β τ U.toConfig B.form B.config)
    (hα : α ≤ Exists.choose gaugeChart) (hτ : τ ≤ Exists.choose gaugeChart)
    (hk : ∀ y ∈ (R).Y, ∃ w v : GLN, k y = w * v ∧ ‖(w : Mat) - 1‖ ≤ 1 / 4 ∧ v ∈ G.carrier)
    (hf : ∀ y ∈ siteNbhd Y 1, ∀ l, StageStrip ℓ P X m y l →
      unitNorm V f ((D).spacingAt y) y + ChainFar.gaugeError (z y) ≤
        a * Real.exp (-(δ / 4) * l))
    (ho : a * Real.exp (-(δ / 4) * (C.M * C.R n : ℝ)) ≤ d)
    (hi : a * Real.exp (-(δ / 4) * (C.L * C.M * C.R (ord + 1) : ℝ)) ≤ d)
    (hd : 2 * d ≤ Exists.choose gaugeChart) (hη : 2 * (cg₀ * (2 * d) + 2 * d) ≤ η)
    (hs : η ≤ 1 / 32) :
    AnchorBound ((paste x)⁻¹ * k x) η := by
  have H := ha.strip hm hR
  have hu (y) (hy : y ∈ (R).D.blockSites ((R).D.blockPoint x)) :
      unitNorm V f ((D).spacingAt y) y + ChainFar.gaugeError (z y) ≤ d := by
    refine (hf y (subset_siteNbhd _ _ (mem_sdiff.1 (H y hy).1).1) _ (H y hy).2).trans ?_
    split <;> assumption
  have hx := (R).D.mem_blockSites_blockPoint x
  have hz : AnchorBound (z x) d := max_le_iff.mp
    ((le_add_of_nonneg_left (unitNorm_nonneg ((D).spacingAt_pos x).le)).trans (hu x hx))
  have hd₀ := hz.nonneg
  have hg : 1 ≤ cg₀ := (gaugeChart).choose_spec.choose_spec.2.1
  have hp := mul_nonneg (zero_le_one.trans hg) (mul_nonneg zero_le_two hd₀)
  have hz' : AnchorBound ((k x)⁻¹ * (z x)⁻¹ * k x) (2 * d) := by
    obtain ⟨w, v, he, hw, hv⟩ := hk x (H x hx).1
    rw [he]
    have h := hz.inv.conj_of_norm_mul_le (Units.norm_mul_norm_inv_le_two norm_one.le w hw)
    constructor
    · simpa [mul_inv_rev, mul_assoc] using
        (LatticePaths.norm_conj_sub_one' (G.unitary _ (inv_mem hv))).trans_le h.1
    · simpa [mul_inv_rev, mul_assoc] using
        (LatticePaths.norm_conj_sub_one' (G.unitary _ (inv_mem hv))).trans_le h.2
  classical
  unfold stageCutoffGauge stageAddedGauge
  rw [ite_eq_left ha]
  split
  · have hmove := hB.anchorBound_moveGauge (H := stageOuterForm k f) hU hα hτ
      (by positivity) hd (x := x) (fun y hy ↦ (H y hy).1) (by
        intro b hb
        have hy := (mem_bondsIn.1 hb).1
        have hyY := (H b.2 hy).1
        obtain ⟨w, v, he, hw, hv⟩ := hk b.2 hyY
        have hsize := (le_add_of_nonneg_right ((norm_nonneg _).trans
          (le_max_left _ _))).trans (hu _ hy)
        have hnorm := (mul_norm_le_unitNorm ((D).spacingAt_pos b.2).le b.1).trans hsize
        simp only [stageOuterForm, AdF1, Pi.inv_apply, he]
        refine (mul_le_mul (stageStar_unit_le hm (subset_siteNbhd _ _ (mem_sdiff.1 hyY).1))
          (norm_Ad_mul_le_two hw hv _).2 (norm_nonneg _) ((D).spacingAt_pos _).le).trans ?_
        linarith only [hnorm])
    rw [mul_inv_rev, inv_inv, mul_inv_rev, mul_assoc]
    exact (hmove.mul hz' (by linarith) (by linarith)).mono hη
  rw [mul_inv_rev]
  exact hz'.mono (by linarith)

local notation "baseRow" => fun (j : ℕ) (hj : j ≤ C.k) ↦
  Config.gauge (C.complexAverage j hj B.config)
    (fun y ↦ (g (CubeGrid.centre (C.cells j hj) y))⁻¹ * k (CubeGrid.centre (C.cells j hj) y))
local notation "inner" => stageInnerForm θ k f
local notation "moved" => expMul (C.spacing 0 : ℂ) inner B.config

variable (h𝒳 hX hL 𝔫 m B θ f k g) in
/-- The exponent in `eq:link-data` with one gauge on all rows.
The branch is independent of the fields. On a changed row the
logarithmic correction is identically zero. -/
def stageSharedExponent (E : LayerValues Mat C.toScales) : LayerValues Mat C.toScales :=
  fun j μ y ↦ if hj : j ≤ C.k then
    if (μ, y) ∈ (R).D.layerBonds j hj then
      E j μ y + bondRows (baseRow j hj) (C.complexAverage j hj moved) (μ, y)
    else 0
  else 0

variable {E F : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales} {η : ℝ}

variable (h𝒳 hX hL 𝔫 m B θ f k g E F η) in
/-- Two alternatives on common cells of `lem:stage-frame` (b),(c).
Keep the original source and gauge on changed cells. Else pay once
for both the endpoint mismatch and the cutoff. -/
def StageSharedCells : Prop :=
  ∀ i hi, ∀ b ∈ (R).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (R).Y →
    if b ∈ (R).D.layerBonds i hi then
      (F i b.1 b.2 = E i b.1 b.2 ∧
        (∀ x ∈ ({(C.cells i hi).centre b.2, (C.cells i hi).centre (b.2 + unit _ b.1)} :
          Finset (Site C.size)), g x = k x) ∧
        ∀ d ∈ bondsIn (C.bondCells hi b), inner d.1 d.2 = 0) ∨
      (E i b.1 b.2 = 0 ∧ IsStageTransition G (baseRow i hi)
        (C.complexAverage i hi moved) b (F i b.1 b.2) η)
    else F i b.1 b.2 = 0

namespace StageSharedCells

variable (h : h𝒳.StageSharedCells hX hL 𝔫 m B θ f k g E F η)
include h

omit [NeZero N] [CompactSpace G.carrier] in
/-- The link spends the larger of the two budgets, including the
correction at shared ends (`lem:stage-frame` (d)). -/
theorem isLinkExponent {s : ℝ} (hs : (R).IsLinkExponent G E s) :
    (R).IsLinkExponent G F (max s η) := by
  have zero (i hi b) (hb : b ∈ (R).D'.layerBonds i hi)
      (hy : b ∈ C.bondsWithin i hi (R).Y) (hd : b ∉ (R).D.layerBonds i hi) :
      F i b.1 b.2 = 0 := by simpa only [ite_eq_right hd] using h i hi b hb hy
  have H (i hi b) (hb : b ∈ (R).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (R).Y) :
      F i b.1 b.2 ∈ G.lieC ∧ ‖F i b.1 b.2‖ ≤ max s η := by
    suffices F i b.1 b.2 = E i b.1 b.2 ∨
        (F i b.1 b.2 ∈ G.lieC ∧ ‖F i b.1 b.2‖ ≤ η) by
      rcases this with e | ht
      · rw [e]
        exact ⟨hs.mem i hi b hb hy, (hs.norm_le i hi b hb hy).trans (le_max_left ..)⟩
      exact ⟨ht.1, ht.2.trans (le_max_right ..)⟩
    have hh := h i hi b hb hy
    split_ifs at hh with hd
    · rcases hh with ⟨e, -⟩ | ⟨-, ht⟩
      exacts [.inl e, .inr ⟨ht.mem, ht.norm_le⟩]
    exact .inl (hh.trans (hs.eq_zero i hi b hb hy hd).symm)
  exact ⟨fun i hi b hb hy ↦ (H i hi b hb hy).1, zero, fun i hi b hb hy ↦ (H i hi b hb hy).2⟩

omit [NeZero N] [CompactSpace G.carrier] in
/-- At any observation site the extra term of `lem:stage-frame` (ii)
is at most the uniform logarithm bound, even on the strips themselves. -/
theorem dataNorm_le (hη : 0 ≤ η) (hδ : 0 ≤ δ) (x : Site C.size) :
    (R).dataNorm δ F x ≤ (R).dataNorm δ E x + η := by
  refine (dataNorm_le_iff (add_nonneg dataNorm_nonneg hη)).2 fun i hi b hb hy ↦ ?_
  have hh := h i hi b hb hy
  split_ifs at hh
  · rcases hh with ⟨he, -⟩ | ⟨-, ht⟩
    · rw [he]
      exact ((dataNorm_le_iff dataNorm_nonneg).1 le_rfl i hi b hb hy).trans
        (le_add_of_nonneg_right hη)
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ)
        (DomainSeq.siteDist_nonneg _ _ _)))).trans
          (ht.norm_le.trans (le_add_of_nonneg_left dataNorm_nonneg))
  rw [hh, norm_zero, mul_zero]
  exact add_nonneg dataNorm_nonneg hη

end StageSharedCells

variable {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {W : ComplexData N C.toScales}
  {A : StageForms N C n P}

local notation "nextCfg" => pairLabelConfig (h𝒳 X hX) hL 𝔫 Z W A (m + 1)
local notation "src" => fun u proof ↦ Label.stageFrameExponent ℓ P X 𝔫.cubeTest.r (ord + m)
  proof nextCfg (A m proof) u
local notation "chart" => IsThirdRowComparison.exists_stage_average 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L
local notation "ε" => Exists.choose chart
local notation "K₀" => Exists.choose (And.right (Exists.choose_spec chart))

/-- The two-cell test in (b). Apply case (4) of `prop:third-configuration`
with the uncut base average for both `A` and `M`. The only small factors
left are the two endpoint changes and the cutoff quotient. -/
theorem stageSharedCells (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    (hcol : (R).D'.HasCollar (R).Y)
    (hU : restrict (R).X U ∈ regularFields (R).D (R).X 𝔫.cubeTest.hG α)
    (hα : 0 ≤ α) (hα' : α ≤ ε)
    (hB : IsBaseRep R 𝔫.cubeTest.hG β τ U.toConfig B.form B.config) (hτ : τ ≤ ε)
    (ht : 0 ≤ t) (ht' : t ≤ ε) (hK : K₀ * t ≤ η)
    (hs : η ≤ 1 / 32) (hl : 34 * η ≤ (exists_bondRows_mem_lieC G).choose)
    (hmem : ∀ d ∈ bondsIn (R).Y, inner d.1 d.2 ∈ G.lieC)
    (hsize : ∀ x ∈ (R).Y, unitNorm U.toConfig inner ((R).D.spacingAt x) x ≤ t)
    (hg : ∀ i hi, ∀ b ∈ (R).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (R).Y →
      b ∈ (R).D.layerBonds i hi → ∀ x ∈ ({(C.cells i hi).centre b.2,
        (C.cells i hi).centre (b.2 + unit _ b.1)} : Finset (Site C.size)),
      added x → IsThirdRowFactor G η ((paste x)⁻¹ * k x)) :
    h𝒳.StageSharedCells hX hL 𝔫 m B θ f k paste (src k hm)
      (h𝒳.stageSharedExponent hX hL 𝔫 m B θ f k paste (src k hm)) (68 * η) := by
  classical
  have hη := (mul_nonneg (zero_le_one.trans (chart).choose_spec.2.choose_spec.1) ht).trans hK
  intro i hi b hb hy
  unfold stageSharedExponent
  rw [dite_eq_left hi]
  split_ifs with hd
  swap
  · rfl
  by_cases hz : src k hm i b.1 b.2 = 0
  · refine .inr ⟨hz, ?_⟩
    rw [hz, zero_add]
    have hfac (x) (he : x ∈ ({(C.cells i hi).centre b.2,
        (C.cells i hi).centre (b.2 + unit _ b.1)} : Finset (Site C.size))) :
        IsThirdRowFactor G η ((paste x)⁻¹ * k x) := by
      by_cases hx : added x
      · exact hg i hi b hb hy hd x he hx
      simpa only [stageCutoffGauge, ite_eq_right hx, inv_mul_cancel] using
        (IsThirdRowFactor.one G hη)
    obtain ⟨hx, hy'⟩ := Scales.mem_bondsWithin.1 hy
    have hsub := hcol.containsLayerBlocks 𝔫.two_mul_L_le_mul_pow_eMc i hi b hb hx hy'
    have hX' := hsub.trans (R).Y_subset_X
    obtain ⟨hM, hAd, hI⟩ := (chart).choose_spec.2.choose_spec.2 rfl C.two_le_mT (R).D
      C.two_mul_L_le_mul_pow_eM hα hα' hU (Scales.mem_bondsMeeting.2
        ((R).D.mem_layerBonds.1 hd).1) hX' (I := inner) ht ht' (hB.eq.mono hX')
      (fun d h ↦ ⟨hB.form_mem d (bondsIn_mono hX' h),
        (mul_norm_le_unitNorm ((R).D.spacingAt_pos _).le d.1).trans
          ((hB.unitNorm_le _ (hsub (mem_bondsIn.1 h).1)).trans hτ)⟩)
      (fun d h ↦ ⟨hmem _ (bondsIn_mono hsub h),
        (mul_norm_le_unitNorm ((R).D.spacingAt_pos _).le d.1).trans
          (hsize _ (hsub (mem_bondsIn.1 h).1))⟩)
    let M := C.complexAverage i hi B.config
    let V := M.gauge fun y ↦ (paste ((C.cells i hi).centre y))⁻¹ * k ((C.cells i hi).centre y)
    have H : IsThirdRowComparison G η (V b.1 b.2) (C.complexAverage i hi moved b.1 b.2) :=
      .stage hM hAd (hfac _ (mem_insert_self ..))
        (hfac _ (mem_insert_of_mem (mem_singleton_self _)))
        (by rw [mul_inv_cancel]; exact .one G hη) (hI.mono hK)
    have hq := H.quotient hs
    obtain ⟨-, hlog⟩ := (exists_bondRows_mem_lieC G).choose_spec
    obtain ⟨h₁, h₂, h₃⟩ := hlog
      (V := V) (V₀ := C.complexAverage i hi moved) (b := b) hq.1 hq.2 hl
    exact ⟨rfl, h₁, h₂.trans_eq (by ring), h₃⟩
  obtain ⟨hj, he, hf⟩ := stageFrameExponent_support (b := b) hz
  have hzero : ∀ d ∈ bondsIn (C.bondCells hi b), inner d.1 d.2 = 0 :=
    fun _ h ↦ stageInnerForm_eq_zero_of_stageFine (h𝒳 := h𝒳) (hX := hX) (hL := hL)
      (by omega) hf hθ h
  have heq (x) (hx : x ∈ ({(C.cells i hi).centre b.2,
      (C.cells i hi).centre (b.2 + unit _ b.1)} : Finset (Site C.size))) : paste x = k x :=
    ite_eq_right (not_added_of_stageFine hm hR hd (by omega) hf hx)
  refine .inl ⟨add_eq_left.2 ?_, heq, hzero⟩
  refine bondRows_eq_of_eq_expU_mul (by simpa using Real.log_pos one_lt_two) ?_
  simp only [Config.gauge]
  erw [heq _ (mem_insert_self ..), heq _ (mem_insert_of_mem (mem_singleton_self _)),
    inv_mul_cancel, inv_mul_cancel, inv_one, mul_one, smul_zero, expU_zero, one_mul, one_mul]
  exact Scales.complexAverage_congr fun d h ↦ by
    rw [expMul, hzero d h, smul_zero, expU_zero, one_mul]

local notation "current" => pairLabelConfig (h𝒳 X hX) hL 𝔫 Z W A m

/-- The rows in `eq:link-data` with the pasted transformation. The two
added cases use just the relative move. Only common rows use (b). -/
theorem StageSharedCells.isStageLinkData {hm : ord + m < n}
    (h : h𝒳.StageSharedCells hX hL 𝔫 m B θ f k paste (src k hm) F η)
    (hR : P.depth + 2 ≤ C.R n)
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    (ha : ∀ l ∈ ({m, m + 1} : Finset ℕ), ∀ i hi, ∀ b ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 l i hi,
      b ∈ C.bondsWithin i hi (ℓ.componentSupport X) →
      (h𝒳 X hX).pairLabelData hL 𝔫 Z W A l i b.1 b.2 =
        C.complexAverage i hi ((h𝒳 X hX).pairLabelConfig hL 𝔫 Z W A l) b.1 b.2)
    (hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) current
      ((expMul (C.spacing 0 : ℂ) f nextCfg).gauge z))
    (hframe : EqOnBondsIn (R).Y nextCfg (B.config.gauge k))
    (hblocks : (R).D'.ContainsLayerBlocks (R).Y) :
    (R).IsStageLinkData n Y (stageLinkArgument B inner (stageOuterForm k f) F)
      paste (C.complexAverages current) := by
  classical
  intro i hi b hb hy
  have H := h i hi b hb hy
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hy
  have hsub := hblocks i hi b hb h₁ h₂
  have hk := hframe.mono hsub
  rw [Scales.complexAverages_of_le _ hi]
  simp only [stageLinkArgument]
  split_ifs at H with hd
  · have hn : b ∉ (R).boundaryBonds n Y i hi := fun he ↦
      (mem_sdiff.1 (mem_inter.1 he).1).2 hd
    rw [ite_eq_right hn, stageCommonRow hm hd hb hy hk (fun l hl hd ↦ ha l hl i hi b hd
        (Scales.bondsWithin_mono (h𝒳.stageFrameSupport_subset_componentSupport hX) hy))]
    rcases H with ⟨he, hg, hz⟩ | ⟨hz, ht⟩
    · have hu : EqOnBondsIn (C.bondCells hi b) moved B.config := fun d h ↦ by
        rw [expMul, hz d h, smul_zero, expU_zero, one_mul]
      rw [he, Scales.complexAverage_congr hu, hg _ (mem_insert_self ..),
        hg _ (mem_insert_of_mem (mem_singleton_self _))]
    rw [ht.recover]
    dsimp only at hz ⊢
    rw [hz, smul_zero, expU_zero, one_mul]
    simp only [Config.gauge]
    have cancel (u v w z M : GLN) :
        u * M * v⁻¹ = w * (w⁻¹ * u * M * (z⁻¹ * v)⁻¹) * z⁻¹ := by group
    exact cancel _ _ _ _ _
  have hrel := hc.mono (hsub.trans (sdiff_subset.trans stageFrameDomain_subset))
  have hg (x) (hx : x ∈ ({(C.cells i hi).centre b.2,
      (C.cells i hi).centre (b.2 + unit _ b.1)} : Finset (Site C.size))) :
      paste x = if b ∈ (R).boundaryBonds n Y i hi then
        z x * k x * ((R).D.moveGauge (stageOuterForm k f) B.config x)⁻¹ else z x * k x := by
    have hx' : added x := ⟨i, hi, b, hb, hy, hd, hx⟩
    simp only [stageCutoffGauge, ite_eq_left hx', stageAddedGauge,
      stageAddedEnd_outer_iff hm hR hb hy hd hx]
  split_ifs with ho
  · rw [stageFrame_boundary_average (g := paste) (R).D hrel hk (fun x hx ↦ by
        rw [hg x hx, ite_eq_left ho, stageOuterForm, inv_mul_cancel_right]),
      Scales.complexAverage_gauge, Config.gauge]
    rfl
  have hcut := (stageFrame_hole_cells hb hy ho hd).2
  rw [H, smul_zero, expU_zero, one_mul, stageFrame_hole_average (g := paste) (A := inner)
    hrel hk (fun d h ↦ (stageInnerForm_support hθ d.1).1 (hcut (mem_bondsIn.1 h).1))
    (fun x hx ↦ (hg x hx).trans (ite_eq_right ho)), Scales.complexAverage_gauge, Config.gauge]
  rfl

variable {𝕍 : Type} [NormedAddCommGroup 𝕍] [NormedSpace ℂ 𝕍]
  {T : StageFrameData G C.toScales 𝕍} {ν : FlowNumbers} {Q Qℝ : Set 𝕍}
  {p : 𝕍} {Cl Cfl cg ϑf ϑ s : ℝ} {Cβ : ℝ → ℝ} {c : 𝕍 → Config N C.size}
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L eMc : ℕ} {K : MinimiserConstants G r L}

local notation "parent" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX (m + 1)
local notation "Y₊" => Label.stageFrameDomain ℓ P X (m + 1)
local notation "k₊" => StageFrameData.gauge T parent p
local notation "gₘ" => stageCutoffGauge h𝒳 hX hL 𝔫 m B f z k₊
local notation "Fₘ" => fun proof ↦ stageSharedExponent h𝒳 hX hL 𝔫 m B θ f k₊ gₘ (src k₊ proof)
local notation "ρ" => Exists.choose (DomainSeq.exists_complexAverages_complexAxialMinimiser_eq
  𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L)

/-- Core `lem:stage-frame` (b)–(d), using the strip estimate of
`IsStageFramePair.relative_move_on_strips` and the actual gauge of the
parent link. At shared ends only group membership of the change of
frame is an input. Its smallness follows from the strip and block bounds. -/
theorem linkData_of_parent (h : (h𝒳 X hX).IsStageFramePair hL 𝔫 Z W A m s)
    (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (ha : 0 ≤ 𝔫.cubeTest.a₀v) (ha' : 𝔫.cubeTest.a₀v ≤ ρ)
    (hZ : 0 ≤ Z.bound) (hr₀ : Z.radius ≤ ρ) (hBρ : Z.bound * Z.radius ≤ ρ)
    (hp : p ∈ Q)
    (hT : T.Ready parent 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n Y₊ Q Qℝ Cl Cfl cg Cβ c)
    (hc : c p = nextCfg) (he : B.config = T.config p)
    (hrp : (parent).HasStageRestriction n Y₊ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf ϑ (T.a + T.b)
      U (T.argument p) (c p) (T.transform p))
    (hϑ : ϑ ≤ 1 / 16) (hflow : 2 * (|cg| * stageFlowSize Cl (T.a + T.b)) + T.γ ≤ 1 / 16)
    (hrel : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) current
      ((expMul (C.spacing 0 : ℂ) f nextCfg).gauge z))
    (hf : ∀ y ∈ siteNbhd Y 1, ∀ l, StageStrip ℓ P X m y l →
      unitNorm nextCfg f ((D).spacingAt y) y + ChainFar.gaugeError (z y) ≤
        a * Real.exp (-(δ / 4) * l))
    (ho : a * Real.exp (-(δ / 4) * (C.M * C.R n : ℝ)) ≤ d)
    (hi : a * Real.exp (-(δ / 4) * (C.L * C.M * C.R (ord + 1) : ℝ)) ≤ d)
    (hd : 2 * d ≤ Exists.choose gaugeChart) (hη : 2 * (cg₀ * (2 * d) + 2 * d) ≤ η)
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    (hcol : (R).D'.HasCollar (R).Y)
    (hU : restrict (R).X U ∈ regularFields (R).D (R).X 𝔫.cubeTest.hG α)
    (hα : 0 ≤ α) (hα' : α ≤ min ε (Exists.choose gaugeChart))
    (hB : IsBaseRep R 𝔫.cubeTest.hG β τ U.toConfig B.form B.config)
    (hτ : τ ≤ min ε (Exists.choose gaugeChart))
    (ht : 0 ≤ t) (ht' : t ≤ ε) (hK : K₀ * t ≤ η)
    (hs : η ≤ 1 / 32) (hl : 34 * η ≤ (exists_bondRows_mem_lieC G).choose)
    (hmem : ∀ d ∈ bondsIn (R).Y, stageInnerForm θ k₊ f d.1 d.2 ∈ G.lieC)
    (hsize : ∀ x ∈ (R).Y, unitNorm U.toConfig (stageInnerForm θ k₊ f)
      ((R).D.spacingAt x) x ≤ t)
    (hgroup : ∀ i hi, ∀ b ∈ (R).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (R).Y →
      b ∈ (R).D.layerBonds i hi → ∀ x ∈ ({(C.cells i hi).centre b.2,
        (C.cells i hi).centre (b.2 + unit _ b.1)} : Finset (Site C.size)),
      added x → (gₘ x)⁻¹ * k₊ x ∈ G.complexified ⊔ G.carrier) :
    h𝒳.StageSharedCells hX hL 𝔫 m B θ f k₊ gₘ (src k₊ hm) (Fₘ hm) (68 * η) ∧
    (R).IsStageLinkData n Y (stageLinkArgument B (stageInnerForm θ k₊ f)
      (stageOuterForm k₊ f) (Fₘ hm)) gₘ (C.complexAverages current) := by
  obtain ⟨hα₁, hα₂⟩ := le_min_iff.mp hα'
  obtain ⟨hτ₁, hτ₂⟩ := le_min_iff.mp hτ
  have hk (y) (hy : y ∈ (R).Y) := stageStar_gauge hm hT hp hrp hϑ hflow
    (subset_siteNbhd _ _ (mem_sdiff.1 hy).1) (stageFrameSupport_mono (Nat.le_succ m) hy)
  have hcells := stageSharedCells (Z := Z) (W := W) (A := A) hm hR hθ hcol hU hα hα₁ hB hτ₁
    ht ht' hK hs hl hmem hsize (z := z) (fun i hi' b hb hy hD x hx hax ↦
      ⟨hgroup i hi' b hb hy hD x hx hax, (hax.anchorBound hm hR hU hB hα₂ hτ₂ hk hf ho hi
        hd hη hs).1⟩)
  have hh := hT.state.config p hp
  rw [hc, ← he] at hh
  exact ⟨hcells, hcells.isStageLinkData hR hθ (h.stage_averages hm h𝔫 ha ha' hZ hr₀ hBρ)
    hrel (hh.mono (stageFrameSupport_mono (Nat.le_succ m)))
    (hcol.containsLayerBlocks 𝔫.two_mul_L_le_mul_pow_eMc)⟩

end Label.AreSmallOld
end CoreLean.WilsonLoop
