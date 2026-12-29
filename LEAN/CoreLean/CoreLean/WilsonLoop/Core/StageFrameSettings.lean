module

public import CoreLean.WilsonLoop.Core.ChainFieldParameters
public import CoreLean.WilsonLoop.Core.ChainSecondSetting
public import CoreLean.WilsonLoop.Core.LinkFamilyFrameBase
public import CoreLean.WilsonLoop.Core.StageReadLayerBonds
public import CoreLean.WilsonLoop.Core.StepRegionsTreated

/-!
# The stage domains and their refinements in the frame

## Main definitions

* `Label.stageFrameDomain` removes layers of the fine partition `π_n`.
* `Label.stageFrameSupport` deletes `𝒲₂` and `Label.AreSmallOld.stageFrameSetting` gives
  the two sequences, support and field domain of the resulting refinement.

## Main statements

The domains of the given and refined sequences increase with the stage.
The restriction from the whole component uses `isFiner_stageLocalisation`.
The proposed application of `lem:frame-base` between successive stages has a domain
obstruction, recorded in `not_isFrameSetting_stageFrameSetting`.

## Implementation notes

The interior `X^{∼-2}` uses the coarser partition `𝗋_n`. The distance estimate
keeps the cost of each deleted layer explicit.

## References

Core `lem:stage-frame`, `lem:frame-base`, `def:successive-sequences`, `eq:hole-sequence`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

/-- Deleting `k` layers costs at most `k` cube sides of clearance
(Core `lem:stage-frame`, geometry of `𝖸_m`). -/
theorem DistGE.compl_unionSites_shrink {s : ℕ} [NeZero s] {g : CubeGrid s}
    {X : Finset g.Idx} {A : Finset (Site s)} {d k : ℕ}
    (h : DistGE (k * g.side + d) (g.unionSites X)ᶜ A) :
    DistGE d (g.unionSites (shrink k X))ᶜ A := by
  induction k generalizing d with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.succ_mul, add_assoc] at h
    have hd := (ih h).compl_unionSites_shrink_inner (isUnion_unionSites _)
    rwa [inner_unionSites, shrink_shrink] at hd

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- `𝖸_m` of Core `lem:stage-frame`, for `0 ≤ m ≤ N + 1`. -/
def stageFrameDomain (m : ℕ) : Finset (Site C.size) :=
  (C.pi n ℓ.ord_le).unionSites (shrink (P.depth + 2 - m) X)

/-- `Y'_m` of Core `lem:stage-frame`, the support of the stage in the frame. -/
def stageFrameSupport (m : ℕ) : Finset (Site C.size) :=
  ℓ.stageFrameDomain P X m \ ℓ.chainNbhd P 𝒳 2

variable {ℓ P 𝒳 X} {m k : ℕ}

theorem stageFrameDomain_mono (hm : m ≤ k) :
    ℓ.stageFrameDomain P X m ⊆ ℓ.stageFrameDomain P X k :=
  unionSites_mono (shrink_anti_left (Nat.sub_le_sub_left hm _) _)

theorem stageFrameSupport_mono (hm : m ≤ k) :
    ℓ.stageFrameSupport P 𝒳 X m ⊆ ℓ.stageFrameSupport P 𝒳 X k :=
  sdiff_subset_sdiff (stageFrameDomain_mono hm) Subset.rfl

theorem stageFrameDomain_subset :
    ℓ.stageFrameDomain P X m ⊆ (C.pi n ℓ.ord_le).unionSites X :=
  unionSites_mono (shrink_subset _ _)

/-- The neighbourhood of `𝖸_m` lies in `𝖸_{m+1}` through the last step
(Core `lem:stage-frame`). -/
theorem enlargeSites_stageFrameDomain_subset (hm : m ≤ P.depth + 1) :
    (C.pi n ℓ.ord_le).enlargeSites 1 (ℓ.stageFrameDomain P X m) ⊆
      ℓ.stageFrameDomain P X (m + 1) := by
  rw [stageFrameDomain, stageFrameDomain, enlargeSites_unionSites_subset_iff, shrink_shrink,
    show P.depth + 2 - (m + 1) + 1 = P.depth + 2 - m by omega]

/-- The distance from `X^{∼-2}` to the complement of `𝖸_m` is at least one side of
`𝗋_n` whenever the deleted layers fit in that side (Core `lem:stage-frame`). -/
theorem distGE_stageFrameDomain (h : P.depth + 2 - m ≤ C.R n) :
    DistGE (C.M * C.R n * C.L ^ n) (ℓ.componentInterior X 2) (ℓ.stageFrameDomain P X m)ᶜ := by
  refine DistGE.symm (DistGE.compl_unionSites_shrink
    ((distGE_componentInterior X 2).symm.mono ?_ Subset.rfl Subset.rfl))
  rw [CubeSystem.pi_side, two_mul]
  exact Nat.add_le_add_right ((Nat.mul_le_mul_right _ h).trans_eq (by ring)) _

/-- The stage domains increase from the label towards the reduced sequence
(Core `def:successive-sequences`). -/
theorem IsSmallOld.stageΩ_mono (hX : ℓ.IsSmallOld P X) (hm : m ≤ k) (i : ℕ) :
    ℓ.stageΩ P X m i ⊆ ℓ.stageΩ P X k i := by
  rcases le_or_gt i (P.oldOrder n + m) with hi | hi
  · rw [stageΩ_of_le hi, stageΩ_of_le (hi.trans (Nat.add_le_add_left hm _))]
  rw [stageΩ_of_gt hi]
  exact hX.Ω_subset_stageΩ k i

namespace AreSmallOld

variable {N : ℕ} {G : GaugeGroup N} (h𝒳 : ℓ.AreSmallOld P 𝒳)
  (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (hX : X ∈ 𝒳)

include h𝒳 hX in
/-- The old sequence of the chain contains every stage of each treated component
(Core `lem:stage-frame`, step `N`). -/
theorem stageΩ_subset_chainOldΩ (m i : ℕ) : ℓ.stageΩ P X m i ⊆ ℓ.chainOldΩ P 𝒳 i := by
  rcases le_or_gt i (P.oldOrder n + m) with hi | hi
  · rw [stageΩ_of_le hi]
    intro x hx
    by_cases hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X
    · exact (h𝒳.mem_chainOldΩ_iff hX hxX).2 hx
    apply h𝒳.Ω_subset_chainOldΩ i
    have he := reducedΩ_inter_compl (ℓ := ℓ) (P := P) (X := X) i
    exact (mem_inter.1 (he.subset (mem_inter.2 ⟨hx, mem_compl.2 hxX⟩))).1
  rw [stageΩ_of_gt hi]
  exact h𝒳.Ω_subset_chainOldΩ i

/-- The setting of `ℛ_m` (Core `lem:stage-frame`). The field domain is unpunctured
as required by (G2). -/
def stageFrameSetting (m : ℕ) : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27 :=
  h𝒳.outerSetting 𝔟 hL ((h𝒳 X hX).stageSeq hL m) (h𝒳.stageΩ_subset_chainOldΩ hX m)
    (ℓ.stageFrameDomain P X m)

local notation "R" => stageFrameSetting h𝒳 𝔟 hL hX

@[simp] theorem stageFrameSetting_D (m : ℕ) : (R m).D = (h𝒳 X hX).stageSeq hL m := rfl

@[simp] theorem stageFrameSetting_Y (m : ℕ) : (R m).Y = ℓ.stageFrameSupport P 𝒳 X m := rfl

@[simp] theorem stageFrameSetting_X (m : ℕ) :
    (R m).X = (C.pi n ℓ.ord_le).enlargeSites 1 (ℓ.stageFrameDomain P X m) := rfl

/-- The three intersections of Core `lem:stage-frame`. The formula holds without
a connectedness hypothesis on the shrunken domain. -/
theorem outerSetting_Ω {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
    (hD : ∀ i, D.Ω i ⊆ ℓ.chainOldΩ P 𝒳 i) (Y : Finset (Site C.size)) (i : ℕ) :
    (h𝒳.outerSetting 𝔟 hL D hD Y).D'.Ω i =
      D.Ω i ∩ minimalΩ C.toScales 𝔟.eMc 𝔟.M₁ Y n i ∩
        minimalΩ C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.chainOuterRegion P 𝒳) (P.oldOrder n)
          (min i (P.oldOrder n)) := by
  unfold outerSetting
  rw [DomainSeq.holeSetting_D', DomainSeq.localisedSeq_Ω, DomainSeq.cutSeq_Ω,
    cutΩ_empty, inter_right_comm, minimalΩ_of_le (min_le_right _ _)]
  · rfl
  intro j hj
  refine (D.Ω_anti hj).trans (subset_minimalDomain_of_distGE_two_mul 𝔟.M₁_le ?_ ?_)
  · exact Nat.add_le_add 𝔟.heMc ((P.oldOrder_le n).trans ℓ.ord_le)
  exact (h𝒳.distGE_compl_chainOuterRegion hL 𝔟.eMc_add_two_le).mono
    (Nat.le_add_right _ _) Subset.rfl (hD _)

theorem stageFrameSetting_Ω (m i : ℕ) :
    (R m).D'.Ω i = ℓ.stageΩ P X m i ∩
      minimalΩ C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.stageFrameDomain P X m) n i ∩
      minimalΩ C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.chainOuterRegion P 𝒳) (P.oldOrder n)
        (min i (P.oldOrder n)) :=
  h𝒳.outerSetting_Ω 𝔟 hL _ _ i

variable {m k : ℕ}

/-- The refined domains increase too, so the spacings increase by
`DomainSeq.spacingAt_le_of_Ω_subset` (Core `lem:stage-frame`, step (a)). -/
theorem stageFrameSetting_Ω_mono (hm : m ≤ k) (i : ℕ) :
    (R m).D'.Ω i ⊆ (R k).D'.Ω i := by
  rw [stageFrameSetting_Ω, stageFrameSetting_Ω]
  exact inter_subset_inter (inter_subset_inter ((h𝒳 X hX).stageΩ_mono hm i)
    (minimalSeq_Ω_mono (he := 𝔟.heMc) (hn := ℓ.ord_le) (M₁ := 𝔟.M₁)
      (stageFrameDomain_mono hm) i)) Subset.rfl

/-- Comparison with the second link, including the last stage (Core `lem:stage-frame`). -/
theorem stageFrameSetting_Ω_subset_secondSetting {Y : Finset (Site C.size)}
    (hY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y) (m i : ℕ) :
    (R m).D'.Ω i ⊆ (h𝒳.secondSetting 𝔟 hL Y).D'.Ω i := by
  unfold secondSetting
  rw [stageFrameSetting_Ω]
  change _ ⊆ (h𝒳.outerSetting 𝔟 hL (h𝒳.chainOldSeq hL) (fun _ ↦ Subset.rfl) Y).D'.Ω i
  rw [h𝒳.outerSetting_Ω 𝔟 hL (D := h𝒳.chainOldSeq hL) (fun _ ↦ Subset.rfl)]
  exact inter_subset_inter (inter_subset_inter (h𝒳.stageΩ_subset_chainOldΩ hX m i)
    (minimalSeq_Ω_mono (he := 𝔟.heMc) (hn := ℓ.ord_le) (M₁ := 𝔟.M₁)
      (stageFrameDomain_subset.trans hY) i)) Subset.rfl

/-- The inclusion of supports in step (a) of Core `lem:stage-frame` after deleting
the common hole from the enlarged domain. -/
theorem stageFrameSetting_sdiff_subset (hm : m ≤ P.depth + 1) :
    (R m).X \ ℓ.chainNbhd P 𝒳 2 ⊆ (R (m + 1)).Y :=
  sdiff_subset_sdiff (enlargeSites_stageFrameDomain_subset hm) Subset.rfl

/-- The refinement on `Y'_m` is finer than the localisation of the same stage
to the whole component, the comparison for step (b) of Core `lem:stage-frame`. -/
theorem isFiner_stageLocalisation (hm : m ≤ P.depth + 1) :
    (R m).IsFiner (((h𝒳 X hX).stageSeq hL m).localisedSetting 𝔟.eMc 𝔟.M₁
      ((C.pi n ℓ.ord_le).unionSites X) 𝔟.heMc 𝔟.eMc_le_eM le_rfl n ℓ.ord_le
      (subset_empty.1 ((h𝒳.stageΩ_subset_chainOldΩ hX m _).trans_eq
        (chainOldΩ_of_gt n.lt_succ_self))) _ (𝔟.two_mul_le_pi_side hL ℓ.ord_le)) where
  X_subset := (enlargeSites_stageFrameDomain_subset hm).trans stageFrameDomain_subset
  unit_le _ _ := le_rfl
  Ω_subset i := by
    rw [stageFrameSetting_Ω, DomainSeq.localisedSetting_D', DomainSeq.localisedSeq_Ω]
    exact inter_subset_left.trans (inter_subset_inter Subset.rfl
      (minimalSeq_Ω_mono (he := 𝔟.heMc) (hn := ℓ.ord_le) (M₁ := 𝔟.M₁)
        stageFrameDomain_subset i))

/-! ### The common hole in step (a) -/

include h𝒳 hX in
/-- There is a point of `𝒲₂` in `X^{∼-2}` for every treated component
(Core `eq:old-component`). -/
theorem exists_mem_chainNbhd_componentInterior :
    ∃ x ∈ ℓ.chainNbhd P 𝒳 2, x ∈ ℓ.componentInterior X 2 := by
  have ha := h𝒳 X hX
  have hn := ha.oldOrder_lt
  have hw : (ℓ.oldNbhd X (P.oldOrder n) 2).Nonempty := by
    rw [oldNbhd_of_lt hn, unionSites_nonempty]
    exact (ha.oldCubes_nonempty le_rfl hn).mono (subset_enlargeIter _ _)
  obtain ⟨x, hx⟩ := hw
  exact ⟨x, mem_chainNbhd.2 ⟨X, hX, hx⟩,
    ha.oldNbhd_subset_componentInterior_two le_rfl hn (by norm_num) hx⟩

/-- **Obstruction in Core `lem:stage-frame` (a).** If the stage contains the interior
as in the statement, its field domain meets the hole. It cannot lie in any support
which excludes that hole, including the next stage and the second link. -/
theorem not_isFiner_stageFrameSetting
    (hint : ℓ.componentInterior X 2 ⊆ ℓ.stageFrameDomain P X m)
    {Y : Finset (Site C.size)} {𝔖 : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27}
    (hY : 𝔖.Y = Y \ ℓ.chainNbhd P 𝒳 2) : ¬ (R m).IsFiner 𝔖 := by
  obtain ⟨x, hx, hi⟩ := h𝒳.exists_mem_chainNbhd_componentInterior hX
  intro hf
  have hx' := hf.X_subset ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _ (hint hi))
  rw [hY] at hx'
  exact (mem_sdiff.1 hx').2 hx

variable [NeZero N] [CompactSpace G.carrier]
  {ν : FlowNumbers} {B₃ c t t' : ℝ} {U : GField G C.size}
  {Z Z' : MinimiserCentre G C.toScales}

/-- The successive settings of Core `lem:stage-frame` fail the first inclusion
of `lem:frame-base` whenever the deleted layers fit in one side of `𝗋_n`. -/
theorem not_isFrameSetting_stageFrameSetting (h : P.depth + 2 - m ≤ C.R n) :
    ¬ (R m).IsFrameSetting (R (m + 1)) 𝔟.hr 𝔟.hG ν B₃ c U t t' Z Z' := by
  have hM : 0 < C.M := pow_pos C.L_pos _
  have hR : 0 < C.R n := pow_pos C.L_pos _
  have hd := (distGE_stageFrameDomain (ℓ := ℓ) (X := X) h).symm
  refine fun hf ↦ h𝒳.not_isFiner_stageFrameSetting 𝔟 hL hX ?_
    (Y := ℓ.stageFrameDomain P X (m + 1)) rfl hf.isFiner
  exact fun x hx ↦ hd.mem_of_dinf_le (by positivity) hx (by simp)

/-- At the last stage the same obstruction to `lem:frame-base` needs no numerical
hypothesis. Two layers of `𝗋_n` cover at least two layers of `π_n` (Core `lem:stage-frame`). -/
theorem not_isFrameSetting_secondSetting (Y₂ : Finset (Site C.size)) :
    ¬ (R P.depth).IsFrameSetting (h𝒳.secondSetting 𝔟 hL Y₂) 𝔟.hr 𝔟.hG ν B₃ c U t t' Z Z' := by
  refine fun hf ↦ h𝒳.not_isFiner_stageFrameSetting 𝔟 hL hX ?_ (Y := Y₂) rfl hf.isFiner
  rw [stageFrameDomain, show P.depth + 2 - P.depth = 2 by omega]
  exact componentInterior_subset_unionSites_shrink X

end AreSmallOld

end Label

end CoreLean.WilsonLoop
