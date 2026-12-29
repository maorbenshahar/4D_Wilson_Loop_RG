module

public import CoreLean.WilsonLoop.Core.AwayFromOldRegion
public import CoreLean.WilsonLoop.Core.AxialGaugeBlock
public import CoreLean.WilsonLoop.Core.ChainFarFrames
public import CoreLean.WilsonLoop.Core.ChainSecondBonds
public import CoreLean.WilsonLoop.Core.ChainSecondTransform

/-!
# The determining blocks of the outer bonds in the chain

## Main statements

* `DomainSeq.outerBlocks_subset` and `DomainSeq.sc_le_on_outerBlocks` lift the
  support and scale tests from the two cells to the patch used for the average.
* `Label.AreSmallOld.outerCells_second` and `outerCells_third` compare the
  current scale with that of the preceding localised sequence.
* `ChainFar.Comparison.Bounds.patch` transports the form back by the preceding
  axial gauge, using the same radius on all three links.

## References

Core `lem:chain-far`, “The differences of the data”, `lem:kept-anchors`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open DomainSeq SequenceIndex SmallFieldBlocks ChainFar AverageHolo Transports

variable {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R] [NeZero R'] {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}
  {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}

namespace DomainSeq

/-- Containment of the full patch in a union of preceding blocks, Core
`lem:chain-far`. The scale test is needed only on the two cells. -/
theorem outerBlocks_subset {W : Finset (Site S.size)} (hw : D'.IsBlockUnion W)
    (hc : S.bondCells hi b ⊆ W)
    (hs : ∀ x ∈ S.bondCells hi b, D.toDomSeq.sc x ≤ D'.toDomSeq.sc x) :
    D.outerBlocks hi b ⊆ W := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := mem_biUnion.1 hy
  have h := (blockSites_subset_of_sc_le (D.mem_blockSites_blockPoint x) (hs x hx)).2 hy
  have hp := D'.mem_blockSites_blockPoint x
  have aux {j : ℕ} (hj : j ≤ S.k) (heq : j = (D'.blockPoint x).val.1) :
      y ∈ (S.cells j hj).sites ((S.cells j hj).cubeOf x) := by
    subst j
    rw [CubeGrid.mem_sites.1 hp]
    exact h
  exact hw x (hc hx) (aux _ (sc_eq_of_mem_blockSites hp))

/-- The same scale comparison holds on all determining blocks of both
cells of the outer bond, Core `lem:chain-far`. -/
theorem sc_le_on_outerBlocks
    (hs : ∀ x ∈ S.bondCells hi b, D.toDomSeq.sc x ≤ D'.toDomSeq.sc x) :
    ∀ y ∈ D.outerBlocks hi b, D.toDomSeq.sc y ≤ D'.toDomSeq.sc y := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := mem_biUnion.1 hy
  obtain ⟨hle, hsub⟩ := blockSites_subset_of_sc_le (D.mem_blockSites_blockPoint x) (hs x hx)
  rwa [sc_eq_of_mem_blockSites hy, sc_eq_of_mem_blockSites (hsub hy)]

end DomainSeq

namespace Label.AreSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {Y₁ Y₂ Y₃ : Finset (Site C.size)} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

local notation "𝒵" => ℓ.treatedRegion 𝒳
local notation "Λ" => ℓ.treatedBoxRegion P.toOperationParams 𝒳
local notation "𝒟" => h𝒳.chainNewSeq hL
local notation "D₃" => h𝒳.newSeqOn 𝔟 hL Y₃
local notation "D₂" => h𝒳.outerSeqOn 𝔟 hL Y₂
local notation "Dₒ" => outerSeq[h𝒳, hL, 𝔟]
local notation "𝒴" => ℓ.chainOuterRegion P.toOperationParams 𝒳

/-- A tested bond is disjoint from the boxes, including both cells,
Core `lem:chain-far`. Either end in a box would put the first end in `𝒵`. -/
theorem bondCells_subset_compl_boxes (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hin : i ≤ n) (hz : (C.cells i hi).centre b.2 ∉ 𝒵) :
    C.bondCells hi b ⊆ Λᶜ := by
  have hoff : b ∉ C.bondsMeeting i hi Λ :=
    fun h ↦ hz (h𝒳.centre_mem_treatedRegion_of_mem_bondsMeeting hin h)
  rw [Scales.mem_bondsMeeting, not_or] at hoff
  exact C.bondCells_subset hi
    (h𝒳.isUnion_treatedBoxRegion.compl.of_dvd (C.cells_side_dvd_cells hi ℓ.ord_le hin))
    (mem_compl.2 hoff.1) (mem_compl.2 hoff.2)

/-- Removing the preceding box rotation is harmless on every site of
the patch in the proof of Core `lem:chain-far`. -/
theorem bc_notMem_boxes_outerBlocks (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {d d' : ℕ} {hd : d ≤ C.mT} {hd' : d' ≤ C.mT}
    {E : DomainSeq C.toScales d hd 27} {F : DomainSeq C.toScales d' hd' 27}
    (he : E.Ω (n + 1) = ∅) (hf : F.Ω (n + 1) = ∅)
    (hin : i ≤ n) (hz : (C.cells i hi).centre b.2 ∉ 𝒵) :
    ∀ x ∈ E.outerBlocks hi b, bc F.toDomSeq x ∉ Λ := by
  have hu := isBlockUnion_of_isUnion (D := E) ℓ.ord_le h𝒳.isUnion_treatedBoxRegion.compl
    fun x _ ↦ sc_le_of_notMem (by rw [he]; exact notMem_empty x)
  have h := outerBlocks_subset hu (h𝒳.bondCells_subset_compl_boxes hin hz)
    (D := E) (fun _ _ ↦ le_rfl)
  intro x hx
  exact fun hb ↦ mem_compl.1 (h hx) ((bc_toDomSeq_mem_iff (D := F) ℓ.ord_le
    h𝒳.isUnion_treatedBoxRegion (sc_le_of_notMem (by rw [hf]; exact notMem_empty x))).1 hb)

/-- The first configuration is available at the scale of the outer sequence
on both cells of a supported second bond (Core `lem:chain-far`). -/
theorem outerCells_second (hY : (C.pi n ℓ.ord_le).enlargeSites 1 Y₂ ⊆ Y₃)
    (hin : i ≤ n) (hc : C.bondCells hi b ⊆ Y₂ ∩ (𝒴 ∩ ℓ.supportPlus)) :
    C.bondCells hi b ⊆ Y₃ ∩ ℓ.chainNewSupport 𝒳 ∧
      ∀ x ∈ C.bondCells hi b, (Dₒ).toDomSeq.sc x ≤ (D₃).toDomSeq.sc x := by
  refine ⟨hc.trans (inter_subset_inter ((CubeGrid.subset_enlargeSites _ 1 _).trans hY)
    (inter_subset_right.trans subset_union_left)), fun x hx ↦ ?_⟩
  have hy := (mem_inter.1 (hc (C.centre_mem_bondCells_left hi b))).1
  have hd : Blocks.dinf x ((C.cells i hi).centre b.2) ≤ 2 * C.L ^ n := by
    have := C.dinf_centre_le_of_mem_bondCells hx (Or.inl rfl)
    have := Nat.pow_le_pow_right C.L_pos hin
    omega
  apply ((D₃).toDomSeq.mem_iff x _).1
  exact (D₃).mem_toDomSeq_Ω.2 ((mem_newSeqOn_Ω_iff hY hy hd).2
    (h𝒳.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le _
      ((Dₒ).mem_toDomSeq_Ω.1 ((Dₒ).toDomSeq.mem_sc x))))

/-- Third outer bonds outside the treated region use the second support,
even if the domain of the third link has been cut (Core `lem:chain-far`). -/
theorem outerCells_third (hY : (C.pi n ℓ.ord_le).enlargeSites 1 Y₁ ⊆ Y₂)
    (hin : i ≤ n) (hz : (C.cells i hi).centre b.2 ∉ 𝒵)
    (hc : C.bondCells hi b ⊆ Y₁) (hw : C.bondCells hi b ⊆ ℓ.supportPlus) :
    C.bondCells hi b ⊆ Y₂ ∩ (𝒴 ∩ ℓ.supportPlus) ∧
      ∀ x ∈ C.bondCells hi b, ℓ.toDomainSeq.toDomSeq.sc x ≤ (D₂).toDomSeq.sc x := by
  have hoff := h𝒳.bondCells_subset_compl_boxes hin hz
  constructor
  · intro x hx
    refine mem_inter.2 ⟨hY (CubeGrid.subset_enlargeSites _ 1 _ (hc hx)),
      mem_inter.2 ⟨mem_compl.2 ?_, hw hx⟩⟩
    intro h
    obtain ⟨X, hX, hx'⟩ := mem_chainNbhd.1 h
    exact mem_compl.1 (hoff hx) (mem_treatedBoxRegion.2 ⟨X, hX,
      (h𝒳 X hX).oldNbhd_oldOrder_three_subset_treatedBox
        (oldNbhd_mono (by norm_num : 2 ≤ 3) hx')⟩)
  intro x hx
  have hn : ℓ.toDomainSeq.toDomSeq.sc x ≤ n :=
    sc_le_of_notMem (by rw [show ℓ.toDomainSeq.Ω (n + 1) = ∅ from ℓ.Ω_of_lt _ n.lt_succ_self]
                        exact notMem_empty x)
  apply ((D₂).toDomSeq.mem_iff x _).1
  apply (D₂).mem_toDomSeq_Ω.2
  rw [outerSeqOn, localisedSeq_Ω_of_le hn, mem_inter]
  exact ⟨(h𝒳.mem_chainOuterSeq_Ω_iff hL _ _ (mem_compl.1 (hoff hx)) _).2
    (chainOldΩ_subset_chainNewΩ _ (h𝒳.Ω_subset_chainOldΩ _ (ℓ.toDomainSeq.toDomSeq.mem_sc x))),
    CubeSystem.mem_minimalDomain_of_enlargeSites_subset (by omega) 𝔟.M₁_le 𝔟.eMc_add_two_le hY
      (hc (C.centre_mem_bondCells_left hi b)) ((C.dinf_centre_le_of_mem_bondCells hx
        (Or.inl rfl)).trans (by have := Nat.pow_le_pow_right C.L_pos hin; omega)) hn⟩

end Label.AreSmallOld


namespace ChainFar.Comparison

open RetainedSmallField.SignedPerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {Q : Numbers} {m r : ℝ}
  {d d' k T T' M : ℕ} {hd : d ≤ S.mT} {hd' : d' ≤ S.mT} {hk : k ≤ S.mT}
  {𝔖 : LocalisedSetting hd T hd' T'} {D₀ : DomainSeq S k hk M}
  {a p : Comparison G S} {I Ip : ComplexData N S} {W Wp : Config N S.size}
  {X : Finset (Site S.size)}

local notation "Y" => D.outerBlocks hi b
local notation "g" => D'.moveGauge p.K p.base.toConfig

/-- One choice of radii for Core `lem:chain-far`. Take the small fields
at half the chart radius. There is no loss from changing scales. -/
theorem exists_patch_radius [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ r m : ℝ, 0 < r ∧ 0 < m ∧ HasOuterAverageChart G L r ∧ 2 * m ≤ r := by
  obtain ⟨r, hr, hc⟩ := exists_outerAverageChart hG L
  exact ⟨r, r / 2, hr, half_pos hr, hc, by linarith⟩

/-- Patch test at the second and third link in Core `lem:chain-far`.
The two representatives are only needed on the determining blocks. The
inverse of the preceding gauge doubles the radius at most. -/
theorem Bounds.patch (hp : p.Bounds D' Q m) (hG : G.LieInput)
    (hb : b ∉ D.layerBonds i hi) (hr : 0 ≤ r) (hm : 2 * m ≤ r)
    (hc : S.bondCells hi b ⊆ X) (hx : D'.Ω 1 ⊆ X) (hu : D'.PlaqDevLE X r p.base)
    (hΩ : S.bondCells hi b ⊆ D.Ω i)
    (hs : ∀ x ∈ S.bondCells hi b, D.toDomSeq.sc x ≤ D'.toDomSeq.sc x)
    (hd : ∀ j, D.Ω j ⊆ 𝔖.D.Ω j) (h₀ : ∀ j, D.Ω j ⊆ D₀.Ω j)
    (hy : Y ⊆ a.sites)
    (h : a.actual i b.1 b.2 = D.linkData I a.F W i b.1 b.2)
    (h' : a.plain i b.1 b.2 = D.linkData Ip 0 Wp i b.1 b.2)
    (hf : D.InBlockDisc G Y (r / 2) a.F)
    (hg : ∀ x ∈ Y, a.gauge x = (g x)⁻¹)
    (hg' : ∀ x ∈ Y, g x ∈ G.complexified)
    (hw : EqOnBondsIn Y W (D'.gaugedMove p.K p.base.toConfig))
    (hwp : EqOnBondsIn Y Wp (D'.gaugedMove p.P p.base.toConfig)) :
    a.Patch D₀ D 𝔖 (p.error D') r 1 hi b := by
  have had x (hxy : x ∈ Y) (E : Matrix (Fin N) (Fin N) ℂ) :
      ‖Ad (a.gauge x) E‖ ≤ 2 * ‖E‖ := by
    rw [hg x hxy]
    simpa only [mul_one] using
      (norm_Ad_mul_le_two (hp.gauge x) G.carrier.one_mem E).2
  have sc := sc_le_on_outerBlocks hs
  have hsub := outerBlocks_subset (isBlockUnion_of_Ω_one_subset hx) hc hs
  refine ⟨fun x _ ↦ (D₀.toDomSeq.mem_iff x _).1 (D₀.mem_toDomSeq_Ω.2
    (h₀ _ (D.mem_toDomSeq_Ω.1 (D.toDomSeq.mem_sc x)))), ?_, ?_⟩
  · intro x hxy
    rw [one_mul]
    exact ⟨hy hxy, S.spacing_monotone ((𝔖.D.toDomSeq.mem_iff x _).1
      (𝔖.D.mem_toDomSeq_Ω.2 (hd _ (D.mem_toDomSeq_Ω.1 (D.toDomSeq.mem_sc x))))),
      fun E ↦ (had x hxy E).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))⟩
  refine hp.outerModels hb hr le_rfl (by linarith) h h'
    (outerPatch_of_plaqDevLE hr hu hsub hΩ sc) ?_
    (fun x hx ↦ by rw [one_mul]; exact S.spacing_monotone (sc x hx)) hw hwp ?_
  · intro c hcy
    have hx := (mem_bondsIn.1 hcy).1
    refine ⟨GaugeGroup.Ad_mem_lieC hG (by rw [hg _ hx]; exact inv_mem (hg' _ hx))
      (hf c hcy).1, ?_⟩
    exact (mul_le_mul_of_nonneg_left (had _ hx _) (D.spacingAt_pos _).le).trans
      (by rw [mul_left_comm]; linarith [(hf c hcy).2])
  · intro c hcy
    rw [AdF1, AdF1, hg _ (mem_bondsIn.1 hcy).1, ← Ad_mul, mul_inv_cancel, Ad_one]

omit [NeZero N] in
/-- Initial patch in Core `lem:chain-far`. Both comparisons start at the
same configuration. The unlocalised sequence supplies the plaquette test. -/
theorem patch_initial {A : Form1 N S.size} {U : GField G S.size}
    (hb : b ∉ D.layerBonds i hi) (hr : 0 ≤ r)
    (hc : S.bondCells hi b ⊆ X) (hx : D.Ω 1 ⊆ X) (hu : D.PlaqDevLE X r U)
    (hΩ : S.bondCells hi b ⊆ D.Ω i)
    (hd : D.spacingAt = 𝔖.D.spacingAt) (hy : Y ⊆ a.sites) (hg : ∀ x ∈ Y, a.gauge x = 1)
    (h : a.actual i b.1 b.2 = D.linkData I a.F W i b.1 b.2)
    (h' : a.plain i b.1 b.2 = D.linkData Ip 0 W i b.1 b.2)
    (hf : D.InBlockDisc G Y r a.F) (ha : D.InBlockDisc G Y (r / 2) A)
    (hw : EqOnBondsIn Y W (expMul (S.spacing 0 : ℂ) A U.toConfig)) :
    a.Patch D D 𝔖 0 r 1 hi b := by
  have hsub := outerBlocks_subset (isBlockUnion_of_Ω_one_subset hx) hc (D := D)
    (fun _ _ ↦ le_rfl)
  have he : EqOnBondsIn Y a.F (AdF1 a.gauge a.F) := by
    intro c hcy
    rw [AdF1, hg _ (mem_bondsIn.1 hcy).1, Ad_one]
  refine ⟨fun _ _ ↦ le_rfl, ?_, outerModels_initial hb hr h h'
    (outerPatch_of_plaqDevLE hr hu hsub hΩ (fun _ _ ↦ le_rfl)) ha ?_ hw he⟩
  · intro x hx
    refine ⟨hy hx, by rw [hd, one_mul], fun E ↦ ?_⟩
    rw [hg x hx, Ad_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  · intro c hc
    rw [← he c hc]
    exact hf c hc

end ChainFar.Comparison

namespace ChainFar.Comparison

open Label Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
  {d k : ℕ} {hd : d ≤ C.mT} {hk : k ≤ C.mT}
  {D : DomainSeq C.toScales d hd 27} {E : DomainSeq C.toScales k hk 27}
  {D' Dp : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27}
  {𝔖 𝔖p : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27}
  {X Xp T : Finset (Site C.size)} {W Wp U : Config N C.size}
  {V Vp I Ip : ComplexData N C.toScales} {F : Form1 N C.size}
  {p : Comparison G C.toScales} {Q : Numbers} {m β r : ℝ} {prev : Site C.size → ℝ}
  {Zr : MinimiserCentre G C.toScales} {h₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "𝒟" => h𝒳.chainNewSeq hL
local notation "g" => Dp.moveGauge p.K p.base.toConfig
local notation "Y" => D.outerBlocks hi b

/-- The patch at the **extended prescriptions** of the next supported
link. Here `D` is the outer sequence for link 2 and the label sequence for
link 1. The box gauges of both links disappear (Core `lem:chain-far`). -/
theorem Supported.patch_atCentre
    (hp : p.Supported Q h𝒳 hL 𝔟 E Dp 𝔖p Xp V Vp W Wp prev β r 1)
    (hbnd : p.Bounds Dp Q m) (hr : 0 ≤ r) (hm : 2 * m ≤ r)
    (hb : b ∉ D.layerBonds i hi) (hin : i ≤ n)
    (hz : (C.cells i hi).centre b.2 ∉ ℓ.treatedRegion 𝒳) (hbX : b ∈ C.bondsWithin i hi X)
    (hh : ∀ x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳, h₀ x = 1)
    (hc : C.bondCells hi b ⊆ Xp) (hx : Dp.Ω 1 ⊆ Xp) (hu : Dp.PlaqDevLE Xp r p.base)
    (hΩ : C.bondCells hi b ⊆ D.Ω i)
    (hs : ∀ x ∈ C.bondCells hi b, D.toDomSeq.sc x ≤ Dp.toDomSeq.sc x)
    (hd : ∀ j, D.Ω j ⊆ 𝔖.D.Ω j) (h₀' : ∀ j, D.Ω j ⊆ (𝒟).Ω j)
    (hn : Dp.Ω (n + 1) = ∅) (hy : Y ⊆ T)
    (hf : D.InBlockDisc G Y (r / 2) F) (hg : ∀ x ∈ Y, g x ∈ G.complexified) :
    (atCentre D' 𝔟.hG X Zr (D.linkData I F W) (D.linkData Ip 0 Wp) h₀ F
      (g)⁻¹ U T).Patch 𝒟 D 𝔖 (p.error Dp) r 1 hi b := by
  have hdn := subset_empty.1 ((h₀' (n + 1)).trans_eq chainNewSeq_Ω_succ)
  have hsub := outerBlocks_subset (isBlockUnion_of_Ω_one_subset hx) hc hs
  obtain ⟨hw, hwp⟩ := hp.moves hsub (h𝒳.bc_notMem_boxes_outerBlocks hdn hn hin hz)
  refine hbnd.patch 𝔟.hG hb hr hm hc hx hu hΩ hs hd h₀' hy (I := I) (Ip := Ip)
    ?_ ?_ hf (fun _ _ ↦ rfl) hg hw hwp
  · have hoff : b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳) :=
      fun h ↦ hz (h𝒳.centre_mem_treatedRegion_of_mem_bondsMeeting hin h)
    rw [Scales.mem_bondsMeeting, not_or] at hoff
    simp only [atCentre, ofMoves]
    rw [ComplexData.piecewise_apply_of_mem hi hbX,
      ComplexData.transform, dite_eq_left hi, Pi.inv_apply, Pi.inv_apply, hh _ hoff.1, hh _ hoff.2]
    simp
  · simp only [atCentre, ofMoves]
    rw [ComplexData.piecewise_apply_of_mem hi hbX]

end ChainFar.Comparison

end CoreLean.WilsonLoop
