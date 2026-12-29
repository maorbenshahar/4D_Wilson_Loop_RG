module

public import CoreLean.WilsonLoop.Core.ChainSourceFinalTests
public import CoreLean.WilsonLoop.Core.ThirdConfigFinalLink
public import CoreLean.WilsonLoop.Core.LastStageNear
public import CoreLean.WilsonLoop.Core.StageFrameSettings

/-!
# The exponent of the second link against the sources of the third

In Core `prop:chain-excess` the exponent `E°₂` of the second link is formed with
the averages of the old sequence. On a layer `i < n` it is at most
`C₂₈ (a_i/a_n) ς`, on the bonds with an end in the reduced region of a component.
If the component is in `Y₁`, such a bond is also read by the third link, with
the number `ς a_i/a_n + δ'_n` or `r'_h`, or it is a bond of a stage. At a bond of a
stage the cut-off of `prop:third-configuration` is one, so that the box source
`𝔅` is comparable to `ς`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid RetainedSmallField SmallFieldBlocks

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {Λ₁ : LinkObjects N C.toScales G} {T : ChainStageData ℓ} {p : MoveExcessParams}

local notation "πₙ" => CubeSystem.pi C n (Label.ord_le ℓ)
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₃)
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₂)
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₁)
local notation "old" => chainOldSeq h𝒳 hL
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "rad" => Scales.L (CubeSystem.toScales C) ^
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)) *
  Scales.L (CubeSystem.toScales C) ^
    OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))

variable {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
local notation "leftEnd" => CubeGrid.centre (C.cells i hi) (Prod.snd b)
local notation "rightEnd" =>
  CubeGrid.centre (C.cells i hi) (Prod.snd b + unit _ (Prod.fst b))

include h𝒳 in
/-- A bond with an end in the reduced region of the components lies in one box
(Core `def:reduced-regions`). -/
theorem exists_bondsWithin_treatedBox (hin : i ≤ n)
    (hr : b ∈ C.bondsMeeting i hi (ℓ.chainReducedRegion P.toOperationParams 𝒳)) :
    ∃ X ∈ 𝒳, b ∈ C.bondsWithin i hi (ℓ.treatedBox P.toOperationParams X) := by
  have hd := (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
  have key {v w : Site C.size} (hv : v ∈ ℓ.chainReducedRegion P.toOperationParams 𝒳)
      (hvw : dinf v w ≤ C.L ^ i) : ∃ X ∈ 𝒳, v ∈ ℓ.treatedBox P.toOperationParams X ∧
        w ∈ ℓ.treatedBox P.toOperationParams X := by
    obtain ⟨X, hX, hvX⟩ := mem_biUnion.1 hv
    have H := h𝒳 X hX
    refine ⟨X, hX, H.reducedRegion_self_subset_treatedBox hvX, ?_⟩
    rw [H.reducedRegion_self] at hvX
    refine mem_oldNbhd_succ_of_dinf_le (by have := H.isActive.baseOrder_add_one_lt; omega) hvX ?_
    rw [H.M_mul_R_mul_pow_baseOrder_succ_eq]
    exact hvw.trans ((Nat.pow_le_pow_right C.L_pos hin).trans
      (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)))
  rcases Scales.mem_bondsMeeting.1 hr with h | h
  · obtain ⟨X, hX, h₁, h₂⟩ := key h hd
    exact ⟨X, hX, Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩⟩
  · obtain ⟨X, hX, h₁, h₂⟩ := key h ((dinf_comm _ _).trans_le hd)
    exact ⟨X, hX, Scales.mem_bondsWithin.2 ⟨h₂, h₁⟩⟩

variable {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- The centre of a cell in `D_j` lies in `𝖣_X`, since a bond between two points of
the cell is in `𝖻(D_j)` (Core `prop:third-configuration`). -/
theorem centre_mem_stageCells (hL : 3 ≤ C.L) {j : ℕ} (hj : j < n)
    {v : Site C.size} (hv : v ∈ ℓ.stageDomain P.toOperationParams X j)
    {c : (C.cells (j + 1) (hj.trans_le ℓ.ord_le)).Idx}
    (hc : v = (C.cells (j + 1) (hj.trans_le ℓ.ord_le)).centre c) :
    v ∈ ℓ.stageCells P.toOperationParams X := by
  classical
  have hk := (hj.trans_le ℓ.ord_le).le
  have hvΩ := (mem_sdiff.1 (mem_inter.1 hv).2).2
  have hs : sc v ≤ j := DomainSeq.sc_le_of_notMem hvΩ
  have hcen : (C.cells j hk).centre ((C.cells j hk).cubeOf v) = v := by
    rw [hc]
    exact Scales.centre_cubeOf_centre hk _ (Nat.le_succ j) c
  have hw : (C.cells j hk).centre ((C.cells j hk).cubeOf v + unit _ 0) ∉ ℓ.Ω (j + 1) := by
    intro hw
    have hd := (C.cells j hk).dinf_centre_add_unit_le ((C.cells j hk).cubeOf v) 0
    rw [hcen, hc, dinf_comm] at hd
    have hnear := (near_cubeOf_iff_dinf_centre_le (g := C.cells (j + 1) (hj.trans_le ℓ.ord_le))
      (r := 0)).2 (hd.trans (by
        have h₂ : 2 * C.L ^ j + 1 ≤ C.L ^ (j + 1) := by
          rw [pow_succ']
          have := pow_pos C.L_pos j
          have : 3 * C.L ^ j ≤ C.L * C.L ^ j := Nat.mul_le_mul_right _ hL
          omega
        rw [Scales.cells_side, Scales.cells_side]
        omega))
    have he := Cubes.near_zero.1 hnear
    refine hvΩ (ℓ.toDomainSeq.isUnion_cells (hj.trans_le ℓ.ord_le) _ hw (mem_sites.2 ?_))
    rw [hc, cubeOf_centre, ← hc]
    rw [← hc] at he
    exact he.symm
  refine mem_filter.2 ⟨mem_univ _, j, hj, (0, (C.cells j hk).cubeOf v),
    mem_stageFineBonds.2 ⟨Scales.mem_bondsMeeting.2 (.inl (by rwa [hcen])), fun h ↦ ?_⟩, .inl ?_⟩
  · refine (Scales.mem_bondsMeeting.1 h).elim (fun h ↦ hvΩ ?_) hw
    rw [hcen] at h
    exact h
  · have h := ℓ.toDomainSeq.bc_centre_of_sc_le hk ((C.cells j hk).cubeOf v) (by rwa [hcen])
    rw [hcen] at h ⊢
    exact h

/-- An active bond of the old sequence in a box of `Y₁` is a bond of `𝐁₀` of the
third link, or one of its ends is within one unit of the set `𝖣_X`
(Core `prop:second-configuration`(ii), `prop:third-configuration`(ii)). -/
theorem isBoxRow_or_exists_stageCells (hin : i < n)
    (hb : b ∈ (𝔖₂).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₂).Y)
    (ho : b ∈ (old).layerBonds i hi) (hX : X ∈ 𝒳) (hX₁ : X ⊆ Y₁)
    (hbX : b ∈ C.bondsWithin i hi (ℓ.treatedBox P.toOperationParams X)) :
    h𝒳.IsBoxRow hL 𝔫 Y₁ T ⟨⟨i, Nat.lt_succ_of_le hi⟩, b⟩ ∨
      ∃ v, (v = leftEnd ∨ v = rightEnd) ∧
        ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf v z ≤ C.L ^ sc z := by
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hbX
  obtain ⟨hy₁, hy₂⟩ := Scales.mem_bondsWithin.1 hy
  have H := h𝒳 X hX
  have hsub := H.treatedBox_subset_unionSites
  have hcomp {X'} (hX' : X' ∈ 𝒳) {v : Site C.size} (hv : v ∈ (πₙ).unionSites X')
      (hv' : v ∈ (πₙ).unionSites X) : X' = X :=
    eq_of_mem_unionSites_of_mem_largeComponents (h𝒳 X' hX').mem_largeComponents
      H.mem_largeComponents hv hv'
  have hends {A : Finset (Site C.size)} (h : b ∈ C.bondsMeeting i hi A) :
      ∃ v, (v = leftEnd ∨ v = rightEnd) ∧ v ∈ ℓ.treatedBox P.toOperationParams X ∧ v ∈ A :=
    (Scales.mem_bondsMeeting.1 h).elim (fun h ↦ ⟨_, .inl rfl, hb₁, h⟩)
      fun h ↦ ⟨_, .inr rfl, hb₂, h⟩
  obtain ⟨hoΩ, ho₁, ho₂⟩ := (DomainSeq.mem_layerBonds _).1 ho
  by_cases hl : b ∈ ℓ.toDomainSeq.layerBonds i hi
  · by_cases hs : ∃ X' ∈ 𝒳, b ∈ ℓ.stageFineBonds P.toOperationParams X' i hin
    · obtain ⟨X', hX', hs⟩ := hs
      obtain ⟨v, -, hvX, hv⟩ := hends (mem_stageFineBonds.1 hs).1
      obtain rfl := hcomp hX' (mem_inter.1 hv).1 (hsub hvX)
      exact .inr ⟨_, .inl rfl, stage_plateau hl hin hs (C.centre_mem_bondCells_left hi b)⟩
    push Not at hs
    refine .inl ?_
    have hold {v : Site C.size} (hv : v ∈ (𝔖₂).Y) (hvX : v ∈ ℓ.treatedBox P.toOperationParams X) :
        v ∉ ℓ.oldNbhd X (P.oldOrder n) 1 := fun h ↦ (mem_sdiff.1 hv).2
      ((h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) (hsub hvX)).2
        (oldNbhd_mono (by norm_num) h))
    have hbox : b ∈ H.boxBonds hL i hi := by
      refine (H.mem_boxBonds hL).2 ⟨(DomainSeq.mem_layerBonds _).2 ?_,
        Scales.mem_bondsMeeting.2 (.inl (mem_sdiff.2 ⟨hb₁, hold hy₁ hb₁⟩)),
        fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (hold hy₁ hb₁) (hold hy₂ hb₂)⟩
      have hiff {v : Site C.size} (hv : v ∈ ℓ.treatedBox P.toOperationParams X) (k : ℕ) :=
        h𝒳.mem_stageSeq_Ω_iff hX hL (i := k) (hsub hv)
      rw [hiff hb₁, hiff hb₂, hiff hb₁, hiff hb₂]
      exact ⟨hoΩ, ho₁, ho₂⟩
    have hmono := (πₙ).unionSites_mono hX₁
    refine ⟨⟨hl, fun _ _ ↦ hs, .inl ⟨hin, X, hX, hbox⟩⟩, ?_, ?_, hin, X, hX, hbox⟩
    swap
    · exact Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨hmono (hsub hb₁), (mem_sdiff.1 hy₁).2⟩,
        mem_sdiff.2 ⟨hmono (hsub hb₂), (mem_sdiff.1 hy₂).2⟩⟩
    -- The refinement for `Y₁` has the domains of the label, off the hole.
    obtain ⟨-, hl₁, hl₂⟩ := (DomainSeq.mem_layerBonds _).1 hl
    refine (DomainSeq.mem_layerBonds _).2 ⟨?_, fun h ↦ hl₁ ((𝔖₁).Ω_subset _ h),
      fun h ↦ hl₂ ((𝔖₁).Ω_subset _ h)⟩
    have hmin {v : Site C.size} (hv : v ∈ ℓ.treatedBox P.toOperationParams X) :
        v ∈ minimalΩ C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁
          ((πₙ).unionSites Y₁) n i :=
      DomainSeq.localisedSeq_Ω_subset_minimalSeq i
        ((h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((πₙ).unionSites Y₁)).Ω_anti hin.le
          (treatedBox_subset_newSeqOn_Ω hX hX₁ hv))
    have key {v : Site C.size} (hvX : v ∈ ℓ.treatedBox P.toOperationParams X) (hv : v ∈ ℓ.Ω i)
        (hv' : i ≤ P.oldOrder n → v ∈ (𝔖₂).D'.Ω i) : v ∈ (𝔖₁).D'.Ω i := by
      refine (Finset.ext_iff.1 (h𝒳.outerSetting_Ω 𝔫.toBoundaryParams hL (D := ℓ.toDomainSeq)
        h𝒳.Ω_subset_chainOldΩ _ i) v).2 (mem_inter.2 ⟨mem_inter.2 ⟨hv, hmin hvX⟩, ?_⟩)
      rcases le_or_gt i (P.oldOrder n) with hio | hio
      · exact (mem_inter.1 ((Finset.ext_iff.1 (h𝒳.outerSetting_Ω 𝔫.toBoundaryParams hL
          (D := old) (fun _ ↦ subset_rfl) _ i) v).1 (hv' hio))).2
      rw [min_eq_right hio.le, minimalΩ_of_le le_rfl]
      refine subset_minimalDomain_of_distGE_two_mul 𝔫.toBoundaryParams.M₁_le ?_ ?_
        (ℓ.toDomainSeq.Ω_anti (Nat.succ_le_of_lt hio) hv)
      · exact Nat.add_le_add 𝔫.toBoundaryParams.heMc ((P.oldOrder_le n).trans ℓ.ord_le)
      · exact (h𝒳.distGE_compl_chainOuterRegion hL 𝔫.toBoundaryParams.eMc_add_two_le).mono
          (Nat.le_add_right _ _) Subset.rfl (h𝒳.Ω_subset_chainOldΩ _)
    rcases le_or_gt i (P.oldOrder n) with hio | hio
    · have hx {v : Site C.size} (hv : v ∈ (𝔖₂).D'.Ω i) : v ∈ ℓ.Ω i := by
        have := (𝔖₂).Ω_subset i hv
        rwa [secondSetting_D, chainOldSeq_Ω, chainOldΩ_of_le_oldOrder hio] at this
      exact ((DomainSeq.mem_layerBonds _).1 hb).1.imp (fun h ↦ key hb₁ (hx h) fun _ ↦ h)
        fun h ↦ key hb₂ (hx h) fun _ ↦ h
    · exact ((DomainSeq.mem_layerBonds _).1 hl).1.imp
        (fun h ↦ key hb₁ h fun h' ↦ (hio.not_ge h').elim)
        fun h ↦ key hb₂ h fun h' ↦ (hio.not_ge h').elim
  -- One end is in a set `D_{i-1}`, as no end is in `Ω_i`.
  refine .inr ?_
  have hno : b ∉ C.bondsMeeting i hi (ℓ.Ω i) := fun h ↦ hl ((DomainSeq.mem_layerBonds _).2
    ⟨Scales.mem_bondsMeeting.1 h, fun h ↦ ho₁ (h𝒳.Ω_subset_chainOldΩ _ h),
      fun h ↦ ho₂ (h𝒳.Ω_subset_chainOldΩ _ h)⟩)
  obtain ⟨v, hve, hvX, hv⟩ := hends (Scales.mem_bondsMeeting.2 hoΩ)
  have hvn : v ∉ ℓ.Ω i := fun h ↦ hno (Scales.mem_bondsMeeting.2 (by
    rcases hve with rfl | rfl
    exacts [.inl h, .inr h]))
  obtain _ | j := i
  · exact (hvn (ℓ.Ω_zero ▸ mem_univ v)).elim
  obtain ⟨X', hX', hd⟩ := (h𝒳.mem_chainOldΩ_succ_iff.1 hv).resolve_left hvn
  obtain rfl := hcomp hX' (mem_inter.1 hd).1 (hsub hvX)
  refine ⟨v, hve, v, ?_, by simp⟩
  rcases hve with he | he
  exacts [centre_mem_stageCells (by omega) (by omega) hd he,
    centre_mem_stageCells (by omega) (by omega) hd he]

local notation "Dₙ" => chainNewSeq h𝒳 hL
local notation "J₁" => LinkObjects.argument Λ₁
local notation "𝔅" => stageBoxSource h𝒳 hL 𝔫 ν Y₁ Y₃ T
local notation "𝔏" => lateChainSource h𝒳 hL 𝔫 ν Y₁ Y₃ Z (LinkObjects.cutoff Λ₁) J₁ T p
local notation "lateE" => lateExponentBound h𝒳 hL 𝔫 ν Y₁ T p
local notation "stages" => StageSourceData (P := P) 𝒳 ν Y₁ T p
local notation "loss" => Real.exp ((1 + 4 * (Scales.L (CubeSystem.toScales C) : ℝ)) *
  FlowNumbers.rate ν)
local notation "Row" => (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i))

/-- The layer of a bond of the old sequence next to `𝒲₂` is at most `h`
(Core `prop:chain-excess`, `r'_h` on the near bonds). -/
theorem le_oldOrder_of_mem_layerBonds (ho : b ∈ (old).layerBonds i hi)
    (hn : b ∈ C.bondsMeeting i hi (siteNbhd hole (9 * (rad)))) : i ≤ ord := by
  by_contra! hi'
  have hd := (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
  rw [Scales.cells_side] at hd
  have hpair {v w : Site C.size} (hv : v = leftEnd ∨ v = rightEnd)
      (hw : w = leftEnd ∨ w = rightEnd) : dinf v w ≤ C.L ^ i := by
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    exacts [by simp, hd, (dinf_comm _ _).trans_le hd, by simp]
  obtain ⟨v, hv, hvn⟩ : ∃ v, (v = leftEnd ∨ v = rightEnd) ∧ v ∈ siteNbhd hole (9 * (rad)) :=
    (Scales.mem_bondsMeeting.1 hn).elim (fun h ↦ ⟨_, .inl rfl, h⟩) fun h ↦ ⟨_, .inr rfl, h⟩
  obtain ⟨w, hw, hwΩ⟩ : ∃ w, (w = leftEnd ∨ w = rightEnd) ∧ w ∈ (old).Ω i :=
    ((DomainSeq.mem_layerBonds _).1 ho).1.elim (fun h ↦ ⟨_, .inl rfl, h⟩)
      fun h ↦ ⟨_, .inr rfl, h⟩
  obtain ⟨u, hu, hvu⟩ := mem_siteNbhd.1 hvn
  have h := h𝒳.distGE_chainNbhd_chainOldΩ_of_lt hL hi' u hu w hwΩ
  have hij : C.L ^ i = C.L * C.L ^ (i - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have ht := dinf_triangle u v w
  rw [dinf_comm u v] at ht
  have hvw := hpair hv hw
  have hmc : 1 ≤ C.L ^ 𝔫.toBoundaryParams.eMc := pow_pos C.L_pos _
  have hr : rad ≤ C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ (i - 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (by omega))
  have hM : 28 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ i) ≤ C.M * C.L ^ (i - 1) := by
    calc
      _ ≤ C.L * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ i) := Nat.mul_le_mul_right _ hL
      _ = C.L ^ (𝔫.toBoundaryParams.eMc + 2) * C.L ^ (i - 1) := by rw [hij]; ring
      _ ≤ _ := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right C.L_pos 𝔫.toBoundaryParams.eMc_add_two_le)
  have h₁ := Nat.mul_le_mul_left (C.L ^ 𝔫.toBoundaryParams.eMc)
    (Nat.pow_le_pow_right C.L_pos (Nat.sub_le i 1))
  have h₂ := Nat.le_mul_of_pos_left (C.L ^ i) hmc
  have h₃ := pow_pos C.L_pos i
  omega

/-- The box part of the bound `lateExponentBound`, which is one of the terms of `𝔑'''`
in Core `prop:chain-excess`. -/
theorem StageSourceData.box_le_lateExponentBound (D : stages) {c : Row}
    (hc : h𝒳.IsBoxRow hL 𝔫 Y₁ T c) :
    p.C₃₁ * (if c.2 ∈ C.bondsMeeting c.1 c.1.is_le (siteNbhd hole (9 * (rad))) then T.r'
      else T.ς * C.spacing c.1 / C.spacing n + p.δ') ≤ lateE c := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hc
  unfold lateExponentBound
  rw [ite_eq_left (And.intro h₁ (And.intro h₂ h₃)), ite_eq_left h₄]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sSup_nonneg ?_)) D.coeff
  rintro _ ⟨X, ⟨hX, hY, -⟩, rfl⟩
  refine sum_nonneg fun i _ ↦ add_nonneg (D.remainder_nonneg hX hY _) ?_
  have := D.omega X hX hY
  have := D.stage
  have := D.datum
  have := (D.data 0).1.trans (D.data 0).2
  split <;> positivity

/-- On the layers `i < n` the size `ς a_i/a_n` of the exponent of the second link is
paid by the sources of the third form in `eq:chain-excess`: by `𝔑'''` on the
bonds of `𝐁₀`, and by `𝔅` in the old unit on the bonds of the stages. -/
theorem StageSourceData.old_row_le (D : stages) (h₃₁ : 1 ≤ p.C₃₁)
    (hr' : T.ς * (C.spacing ord / C.spacing n) ≤ T.r')
    (h₁₃ : (πₙ).unionSites Y₁ ⊆ (πₙ).unionSites Y₃)
    (hone : ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ C.L ^ sc z) →
      T.χ X y ≠ 0)
    (hin : i < n) (hb : b ∈ (𝔖₂).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₂).Y)
    (ho : b ∈ (old).layerBonds i hi) (hX : X ∈ 𝒳) (hX₁ : X ⊆ Y₁)
    (hbX : b ∈ C.bondsWithin i hi (ℓ.treatedBox P.toOperationParams X)) :
    T.ς * (C.spacing i / C.spacing n) ≤ 𝔏 leftEnd +
      C.L * (loss) * ((old).spacingAt leftEnd / (Dₙ).spacingAt leftEnd * 𝔅 leftEnd) := by
  have hς := D.size
  have hi₀ := C.spacing_pos i
  have hn₀ := C.spacing_pos n
  have hB : 0 ≤ 𝔅 leftEnd := (stageBoxSource_mem D.rate hς _).1
  have hq : 0 ≤ (old).spacingAt leftEnd / (Dₙ).spacingAt leftEnd :=
    div_nonneg ((old).spacingAt_pos _).le ((Dₙ).spacingAt_pos _).le
  have hlate := D.late_terms_le (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₃ := Y₃) (Z := Z)
    (Λ₁ := Λ₁) leftEnd
  rcases h𝒳.isBoxRow_or_exists_stageCells (hL := hL) (𝔫 := 𝔫) (T := T) hin hb hy ho hX hX₁ hbX
    with hc | ⟨v, hv, hz⟩
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ ((D.box_le_lateExponentBound hc).trans (hlate.2.2.2 _ rfl))
    refine le_trans ?_ (le_mul_of_one_le_left ?_ h₃₁)
    · split
      · next hnear =>
        refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (C.spacing_monotone (le_oldOrder_of_mem_layerBonds ho hnear)) hn₀.le) hς) hr'
      · rw [mul_div_assoc]
        exact le_add_of_nonneg_right D.datum
    · have := D.third
      have := D.datum
      split <;> positivity
  · refine le_trans ?_ (le_add_of_nonneg_left hlate.1)
    obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hbX
    have hvX : v ∈ ℓ.treatedBox P.toOperationParams X := by
      rcases hv with rfl | rfl
      exacts [hb₁, hb₂]
    have hvn := ((𝔖₃).D'.toDomSeq.mem_iff v n).1 (treatedBox_subset_newSeqOn_Ω hX
      ((πₙ).unionSites_subset_unionSites.1 (((πₙ).unionSites_mono hX₁).trans h₁₃)) hvX)
    have hd : (𝔖₃).D'.siteDist leftEnd v ≤ 8 * C.L := by
      rw [DomainSeq.siteDist_comm]
      refine ((𝔖₃).D'.siteDist_le_of_dinf_le (c := 2)
        (C.mul_L_le_mul_pow (by decide) 𝔫.one_le_eMc) (x := v) ?_).trans_eq (by push_cast; ring)
      have hvb : v ∈ C.bondCells hi b := by
        rcases hv with rfl | rfl
        exacts [C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b]
      exact (Scales.dinf_le_two_mul_of_mem_bondCells hvb (C.centre_mem_bondCells_left hi b)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (hin.le.trans hvn)))
    have hw : 1 ≤ stageBoxWeight ℓ P ν X v := by
      refine le_trans ?_ (le_supOn (a := v) hvX)
      simp
    have h := D.box_weight_le_of_siteDist (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₃ := Y₃) hX hX₁ le_rfl
      (hone v hz) (y := v) (by simp) (by simp) hd
    have h₁ := (le_mul_of_one_le_left hς hw).trans h
    have h₂ := mul_le_mul h₁ (spacing_div_le_of_layer (h𝒳 := h𝒳) (hL := hL) ho)
      (by positivity) (by positivity)
    exact h₂.trans_eq (by ring)

end CoreLean.WilsonLoop.Label.AreSmallOld
