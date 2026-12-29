module

public import CoreLean.WilsonLoop.Core.ThirdConfigFinalLink
public import CoreLean.WilsonLoop.Core.WilsonTailAtData

/-!
# The boundary datum of the third configuration

## Main statements

* `third_boundary_average` recovers the outer datum of the actual third minimiser.
* `thirdTransform_boundary` identifies the third gauge on both cells with the extension
  of the second gauge from the determining set of the given label.
* `third_boundary_flow_iff` computes the remaining condition in the library convention.

## Implementation notes

Both moves use the given sequence. The Core normalises the chain transports to one.
The library move preserves the transports of the base, so its covariance involves
the site gauge. The quotient between the site and block gauges involves just the flow.

## References

Core `def:chain-pair` (v), `lem:third-sequence`, `lem:gauged-covariance`,
`prop:third-configuration`, “Boundary bonds”.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

namespace Label.AreSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
  {F : ThirdSurfaceFields N C}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "old" => chainOldSeq h𝒳 hL
local notation "h₁" => thirdTransform h𝒳 hL mc (ThirdSurfaceFields.gauge F)
  (ThirdSurfaceFields.v F) χ kX k₂
local notation "leftEnd" => CubeGrid.centre (C.cells i hi) (Prod.snd b)
local notation "rightEnd" => CubeGrid.centre (C.cells i hi)
  (Prod.snd b + unit _ (Prod.fst b))
local notation "near₉" => siteNbhd hole (9 * C.L ^ mc * C.L ^ hₛ)

local notation "lab" => Label.toDomainSeq ℓ
local notation "loc" => Label.labelSeqOn ℓ (StageNumbers.toBoundaryParams 𝔫) D₁

/-- Outside `4M_c a_h` the cut in Core `lem:third-sequence` does not change
the localised label sequence. This includes the region after the last reset
in `prop:membership-through`. -/
theorem mem_thirdSetting_iff_of_far {P' : OperationParams} {𝔟 : BoundaryParams C G}
    {ho : ℓ.AreSmallOld P' 𝒳} {Y : Finset (Site C.size)} {x : Site C.size}
    (hx : x ∉ siteNbhd (ℓ.chainNbhd P' 𝒳 2) (4 * C.L ^ 𝔟.eMc * C.L ^ P'.oldOrder n))
    (j : ℕ) :
    x ∈ (ho.thirdSetting 𝔟 hL Y).D'.Ω j ↔ x ∈ (ℓ.labelSeqOn 𝔟 Y).Ω j := by
  unfold thirdSetting outerSetting labelSeqOn
  rw [DomainSeq.holeSetting_D', DomainSeq.localisedSeq_Ω, DomainSeq.localisedSeq_Ω,
    DomainSeq.cutSeq_Ω, mem_inter, mem_inter]
  refine and_congr_left' ?_
  rcases le_or_gt j (P'.oldOrder n) with hj | hj
  · rw [cutΩ_of_le hj, mem_inter]
    refine and_iff_left (mem_union_left _ ?_)
    by_contra h
    have := P'.oldOrder_le n
    have := ℓ.ord_le
    obtain ⟨w, hw, hd⟩ := exists_dinf_le_four_mul_of_notMem_minimalDomain (by omega)
      𝔟.M₁_le hj (by have := 𝔟.heMc; omega) h
    rw [dinf_comm] at hd
    exact hx (mem_siteNbhd.2 ⟨w, by simpa using hw, hd⟩)
  rw [cutΩ_of_gt hj]

/-- Away from the hole, localisation introduces exactly the same domains as
the refinement at the third link (Core `lem:third-sequence`). -/
theorem mem_thirdSetting_iff_labelSeqOn {x : Site C.size} (hx : x ∉ near₉) (j : ℕ) :
    x ∈ (𝔖₁).D'.Ω j ↔ x ∈ (loc).Ω j := by
  exact mem_thirdSetting_iff_of_far (fun h ↦ hx
    (siteNbhd_mono Subset.rfl (by gcongr; norm_num) h)) j

/-- On both cells of an outer bond the label and the old sequence have the
same domains, even if the cells meet the outer shell of a component.
The cells miss the surface and every stage cut-off (`prop:third-configuration`). -/
theorem third_boundary_cells (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hb : b ∈ (𝔖₁).boundaryBonds n D₁ i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    {x : Site C.size} (hx : x ∈ C.bondCells hi b) :
    x ∉ near₉ ∧ (∀ X ∈ 𝒳, x ∉ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n)) ∧
    ∀ j, x ∈ (old).Ω j ↔ x ∈ (lab).Ω j := by
  have hl := (mem_sdiff.1 (mem_inter.1 hb).1).1
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (outerSetting_Ω_succ _) hl
  have hxD : x ∈ D₁ := (mem_sdiff.1 (third_cells hc hl hy hx)).1
  obtain ⟨y, hyb, hcy⟩ : ∃ y ∈ (𝔖₁).boundarySites n D₁, y ∈ C.bondCells hi b :=
    (Scales.mem_bondsMeeting.1 (mem_inter.1 hb).2).elim
      (fun h ↦ ⟨_, h, C.centre_mem_bondCells_left hi b⟩)
      fun h ↦ ⟨_, h, C.centre_mem_bondCells_right hi b⟩
  have hd := (Scales.dinf_le_two_mul_of_mem_bondCells hx hcy).trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos hin))
  have hf : x ∉ near₉ := by
    intro hw
    obtain ⟨X, hX, ht⟩ := h𝒳.exists_treatedBox_of_mem_siteNbhd hL
      𝔫.toBoundaryParams.eMc_add_two_le hw
    exact h𝒳.notMem_boundarySites_of_dinf_le (𝔟 := 𝔫.toBoundaryParams) (hL := hL)
      hY.subset_of_nonempty_inter (mem_treatedBoxRegion.2
        ⟨X, hX, (ht x (by rw [dinf_self, add_zero, mul_assoc]; omega)).1⟩) hxD hd hyb
  have hout (X) (hX : X ∈ 𝒳) : x ∉ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) := by
    intro h
    obtain ⟨z, hz, hxz⟩ := mem_siteNbhd.1 h
    obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 (mem_inter.1 hyb).2
    have hbound := 𝔫.toBoundaryParams.twelve_mul_le_pi_side hL ℓ.ord_le
    rw [CubeSystem.pi_side, mul_assoc] at hbound
    have hle := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos mc)
    have hp := pow_pos C.L_pos n
    have hr : C.M * C.L ^ n ≤ C.M * C.R n * C.L ^ n :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
    have hZX : x ∈ (C.pi n ℓ.ord_le).unionSites X := by
      by_contra hn
      have := ℓ.distGE_componentInterior X 2 z hz x (mem_compl.2 hn)
      rw [dinf_comm] at this
      omega
    have hXY := hY.subset_of_nonempty_inter.subset_of_mem_unionSites hX hZX hxD
    have hdist := ℓ.distGE_componentInterior X 2 z hz w
      (mem_compl.2 fun h ↦ mem_compl.1 hw (unionSites_mono hXY h))
    have ht := dinf_triangle z x w
    rw [dinf_comm z x] at ht
    rw [mul_assoc] at hyw
    have := dinf_triangle x y w
    omega
  refine ⟨hf, hout, fun j ↦ ⟨fun hj ↦ ?_, fun h ↦ h𝒳.Ω_subset_chainOldΩ j h⟩⟩
  cases j with
  | zero => simp [DomainSeq.Ω_zero]
  | succ j =>
    rcases h𝒳.mem_chainOldΩ_succ_iff.1 hj with hl | ⟨X, hX, hs⟩
    · exact hl
    by_cases h : hₛ ≤ j
    · by_cases hn : j < n
      · exact (hout X hX (subset_siteNbhd _ _
          ((h𝒳 X hX).stageDomain_subset_componentInterior_two h hn hs))).elim
      simp [stageDomain_eq_empty_of_le (le_of_not_gt hn)] at hs
    simp [stageDomain_eq_empty_of_lt (lt_of_not_ge h)] at hs

/-- The endpoint compatibility with the block gauge of `lem:gauged-covariance`
holds throughout the two averaging cells of each boundary bond. -/
theorem thirdTransform_boundary (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hχ : ∀ X ∈ 𝒳, ∀ z, χ X z ≠ 0 → z ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hb : b ∈ (𝔖₁).boundaryBonds n D₁ i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    {x : Site C.size} (hx : x ∈ C.bondCells hi b) :
    (h₁) x = k₂ (bc (lab).toDomSeq x) := by
  obtain ⟨hf, hs, he⟩ := third_boundary_cells hY hc hb hy hx
  have hz : ¬ ∃ X ∈ 𝒳, χ X x ≠ 0 := by
    rintro ⟨X, hX, h⟩
    exact hs X hX (hχ X hX _ h)
  rw [thirdTransform, ite_eq_right hf, dite_eq_right hz, DomainSeq.bc_eq_of_mem_Ω_iff he]

local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂

/-- At a site of the third domain away from the hole, the second refinement
has the old scale and centre (`lem:second-sequence`). -/
theorem mem_secondSetting_iff_old (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    {x : Site C.size} (hx : x ∈ D₁) (hf : x ∉ near₉) (j : ℕ) :
    x ∈ (𝔖₂).D'.Ω j ↔ x ∈ (old).Ω j := by
  change x ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL D₂).Ω j ↔ x ∈ ℓ.chainOldΩ _ _ j
  rcases le_or_gt j n with hj | hj
  · rw [outerSeqOn, DomainSeq.localisedSeq_Ω_of_le hj, mem_inter, and_iff_left
      (CubeSystem.mem_minimalDomain_of_enlargeSites_subset (by omega) 𝔫.toBoundaryParams.M₁_le
        𝔫.toBoundaryParams.eMc_add_two_le h₁₂ hx (by simp) hj)]
    exact h𝒳.mem_chainOuterSeq_Ω_iff_of_notMem_siteNbhd hL _ _ (fun h ↦ hf
      (siteNbhd_mono Subset.rfl (by rw [mul_assoc]; omega) h)) j
  rw [outerSeqOn, DomainSeq.localisedSeq_Ω_of_lt hj, chainOldΩ_of_gt hj]

variable [NeZero N] [CompactSpace G.carrier] {Z : ℓ.ChainCentre G}
  {A : ℓ.ChainArguments N} {Wp : Finset (Site C.size)} {a : ℝ}

local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₁ D₂ D₃ Z A
local notation "c₂" => secondConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₂ D₃ Z A
local notation "Z₁" => Label.thirdLink (ROperationParams.toOperationParams P) 𝒳
  (StageNumbers.toBoundaryParams 𝔫) D₁ Z
local notation "V" => DomainSeq.linkData lab (ChainCentre.pairLabelData
  (ROperationParams.toOperationParams P) 𝒳 Z A D₁) (ChainArguments.form₁ A) c₂
local notation "supp" => D₁ ⊓ (Wp ⊔ Label.treatedRegion ℓ 𝒳)

/-- Recover the prescribed datum of `def:chain-pair` (v) on the support of
the third minimiser, at both inner and outer bonds. -/
theorem thirdConfig_average (hc : (loc).HasCollar supp)
    (ha : 0 ≤ a) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc a (thirdAverageRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L))
    (hd : (loc).IsMinimiserAtDefined 𝔫.cubeTest.hG supp a Z₁ V)
    (hb : b ∈ (loc).layerBonds i hi) (hy : b ∈ C.bondsWithin i hi supp) :
    C.complexAverages c₁ i b.1 b.2 = (V) i b.1 b.2 := by
  have hl : 2 * C.L ≤ 27 * C.L ^ mc :=
    Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  rw [thirdConfig, DomainSeq.linkMinimiser_eq_minimiserAt]
  exact (DomainSeq.exists_complexAverages_minimiserAt_eq
    𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L).choose_spec.2 rfl C.two_le_mT _ hl _ hc a Z₁ ha
    hp.a₀v_le hz hp.radius_le hp.bound_mul_radius_le _ hd i hi b hb
      (hc.containsLayerBlocks hl i hi b hb (Scales.mem_bondsWithin.1 hy).1
        (Scales.mem_bondsWithin.1 hy).2)

/-- Boundary bonds are outer bonds of the localised label. Their datum uses the
gauged move of the given label (`prop:third-configuration`, “Boundary bonds”). -/
theorem third_boundary_average (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y) (hc' : (loc).HasCollar supp)
    (ha : 0 ≤ a) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc a (thirdAverageRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L))
    (hd : (loc).IsMinimiserAtDefined 𝔫.cubeTest.hG supp a Z₁ V)
    (hs : (𝔖₁).Y ⊆ supp)
    (hb : b ∈ (𝔖₁).boundaryBonds n D₁ i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y) :
    C.complexAverages c₁ i b.1 b.2 =
      C.complexAverages (ℓ.toDomainSeq.gaugedMove A.form₁ c₂) i b.1 b.2 := by
  obtain ⟨hl, hn⟩ := mem_sdiff.1 (mem_inter.1 hb).1
  have hb' : b ∈ (loc).layerBonds i hi := by
    refine (DomainSeq.mem_layerBonds_congr fun j x _ hx ↦ mem_thirdSetting_iff_labelSeqOn
      (third_boundary_cells hY hc hb hy (x := x) ?_).1 j).1 hl
    rcases hx with rfl | rfl
    exacts [C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b]
  rw [thirdConfig_average hc' ha hz hp hd hb' (Scales.bondsWithin_mono hs hy),
    DomainSeq.linkData_of_notMem (D := lab) hi hn, Scales.complexAverages_of_le _ hi]

variable {g₂ u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {W₂ : Config N C.size}

local notation "H" => AdF1 (fun x ↦ (k₂ x)⁻¹) (ChainArguments.form₁ A)
local notation "row" => Scales.complexAverages (CubeSystem.toScales C)
  (DomainSeq.gaugedMove lab H W₂) i (Prod.fst b) (Prod.snd b)
local notation "ratio" x:arg => g₂ (bc (DomainSeq.toDomSeq lab) x) * (g₂ x)⁻¹

/-- In the normalisation of `DomainSeq.gaugedMove_gauge`, the condition for
the boundary identity of `prop:third-configuration` is parallel transport
of two flow quotients. Here `u` is the product of the frame and boundary
factor of `eq:link`. The block extensions cancel exactly. -/
theorem third_boundary_flow_iff (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (hχ : ∀ X ∈ 𝒳, ∀ z, χ X z ≠ 0 → z ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hk : ∀ x, k₂ x = u (bc (𝔖₂).D'.toDomSeq x) * (g₂ x)⁻¹)
    (hb : b ∈ (𝔖₁).boundaryBonds n D₁ i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hV : C.complexAverages c₁ i b.1 b.2 =
      C.complexAverages (ℓ.toDomainSeq.gaugedMove A.form₁ c₂) i b.1 b.2)
    (hW : EqOnBondsIn (𝔖₁).Y c₂ (W₂.gauge k₂))
    (hchart : ∀ x ∈ C.bondCells hi b, ℓ.toDomainSeq.MoveChartAt H W₂ x)
    (hAd : ∀ z ∈ (𝔖₁).Y, ∀ M, ‖Ad (k₂ z) M‖ ≤ 2 * ‖M‖) :
    (C.complexAverages c₁).transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2 = row ↔
      ratio leftEnd * row = row * (ratio rightEnd) := by
  have he {x} (hx : x ∈ C.bondCells hi b) :
      ((h₁) x)⁻¹ * k₂ x = ratio x := by
    obtain ⟨hf, -, hΩ⟩ := third_boundary_cells hY hc hb hy hx
    have hD := (mem_sdiff.1 (third_cells hc (mem_sdiff.1 (mem_inter.1 hb).1).1 hy hx)).1
    have hbc := DomainSeq.bc_eq_of_mem_Ω_iff fun j ↦
      (mem_secondSetting_iff_old (hL := hL) h₁₂ hD hf j).trans (hΩ j)
    rw [thirdTransform_boundary hY hc hχ hb hy hx, ← hbc, hk, hk, bc_bc, mul_inv_rev, inv_inv,
      mul_assoc, inv_mul_cancel_left]
  rw [third_boundary_iff hc hb hy hV hW hchart hAd,
    he (C.centre_mem_bondCells_left hi b), he (C.centre_mem_bondCells_right hi b)]

end Label.AreSmallOld

end CoreLean.WilsonLoop
