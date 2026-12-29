module

public import CoreLean.WilsonLoop.Core.ChainFarCutLayer
public import CoreLean.WilsonLoop.Core.ChainPairDomains
public import CoreLean.WilsonLoop.Core.ChainSecondSetting
public import CoreLean.WilsonLoop.Core.ConnectedRefinement
public import CoreLean.WilsonLoop.Core.DomainSites
public import CoreLean.WilsonLoop.Core.StepRegionDistance

/-!
# The domain of the third link

## Main statements

* `Label.AreSmallOld.chainFarCut_mem_domainSites` cuts the third domain on
  any subdivision of the order grid, including the grid itself.
* `Label.chainFarCutBonds_near` locates both ends of a new layer bond.
* `Label.chainFarCutBonds_separated` separates them from both ends of every
  boundary bond of the original localisation.

## References

Core `lem:chain-far`, “The domain of the third link”, `def:treated-components`(ii),
`def:localised-sequence`, `def:minimal-sequence`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label

open Blocks CubeGrid Cubes DomainSeq

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {𝔟 : BoundaryParams C G} {Y : Finset (Site C.size)} {g : CubeGrid C.size}

local notation "πₙ" => C.pi n ℓ.ord_le

variable (ℓ 𝒳 Y) in
/-- The union of `X⁻` for the treated components contained in the domain
(Core `lem:chain-far`). This shrink uses `π_n`, even on a subdivided domain. -/
def chainFarHoles : Finset (Site C.size) :=
  (ℓ.componentsIn 𝒳 Y).biUnion fun X ↦ (C.pi n ℓ.ord_le).unionSites (shrink 1 X)

variable (ℓ 𝒳 Y) in
/-- The retained sites of `Y₁°` in Core `lem:chain-far`. -/
def chainFarCut : Finset (Site C.size) := Y \ ℓ.chainFarHoles 𝒳 Y

/-- The domain is unchanged in the case of the plain frame, Core `lem:chain-far`. -/
theorem chainFarCut_of_empty (h : ℓ.componentsIn 𝒳 Y = ∅) : ℓ.chainFarCut 𝒳 Y = Y := by
  simp [chainFarCut, chainFarHoles, h]

/-- `Y₁°∼ ⊆ Y₁∼` on the domain grid in Core `lem:chain-far`. -/
theorem chainFarCut_enlarge_subset :
    g.enlargeSites 1 (ℓ.chainFarCut 𝒳 Y) ⊆ g.enlargeSites 1 Y :=
  g.enlargeSites_mono 1 sdiff_subset

/-- The outer layer of a treated component in Core `lem:chain-far`, on the
order grid. The short box condition excludes wrapping in all directions. -/
theorem IsSmallOld.isConn_outer_layer {X : Finset (πₙ).Idx} (hX : ℓ.IsSmallOld P X) :
    IsConn (X \ shrink 1 X) := by
  have h := hX.isBox_inter n hX.oldOrder_lt.le le_rfl
  rw [inter_eq_right.2 hX.unionSites_subset_Z] at h
  exact (isBox_of_isBox_unionSites h).isConn_outer_layer
    (inShortBox_of_inShortBox_unionSites hX.inShortBox)
    (isConn_of_mem_largeComponents hX.mem_largeComponents).nonempty

/-- **The connected localisation domain of the third link**, Core `lem:chain-far`.
The grid of the domain may be any subdivision of `π_n`. -/
theorem AreSmallOld.chainFarCut_mem_domainSites (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hg : g.side ∣ (πₙ).side) (hY : Y ∈ g.domainSites) : ℓ.chainFarCut 𝒳 Y ∈ g.domainSites := by
  obtain ⟨D, hD, rfl⟩ := mem_domainSites.1 hY
  let s := ℓ.componentsIn 𝒳 (g.unionSites D)
  let B := CubeGrid.refine g πₙ
  let K := fun X ↦ B (shrink 1 X)
  have hB (X) : g.unionSites (B X) = (πₙ).unionSites X := unionSites_refine hg X
  have hm (X) (hx : X ∈ s) := h𝒳 X (mem_componentsIn.1 hx).1
  refine mem_domainSites.2 ⟨D \ s.biUnion K, hD.remove_boxes (B := B) ?_ ?_ ?_ ?_, ?_⟩
  · intro X hx
    rw [← unionSites_subset_unionSites (g := g), hB]
    exact (mem_componentsIn.1 hx).2
  · intro X hx X' hx' hne
    have hd := Cubes.disjoint_of_mem_components (hm _ hx).mem_largeComponents
      (hm _ hx').mem_largeComponents hne
    exact disjoint_left.2 fun _ hc hc' ↦ disjoint_left.1 hd (mem_refine.1 hc) (mem_refine.1 hc')
  · intro X _ c hc
    exact mem_shrink.2 fun d hd ↦ mem_refine.2
      (mem_shrink.1 (mem_refine.1 hc) _ (CubeGrid.Near.parent hg hd))
  · intro X hx
    have he : B X \ K X = B (X \ shrink 1 X) := by
      ext
      simp [K, B]
    rw [he]
    exact CubeGrid.IsConn.refine hg (hm _ hx).isConn_outer_layer
  · rw [unionSites_sdiff, chainFarCut, chainFarHoles]
    congr 1
    ext x
    simp only [mem_unionSites, mem_biUnion, K, B, mem_refine, parent_cubeOf hg, s]

/-- No bond in the domain with both ends outside `𝒵` is removed, at any scale
(Core `lem:chain-far`). -/
theorem bondsWithin_chainFarCut {j : ℕ} {hj : j ≤ C.k} :
    C.bondsWithin j hj (Y \ ℓ.treatedRegion 𝒳) ⊆ C.bondsWithin j hj (ℓ.chainFarCut 𝒳 Y) := by
  apply Scales.bondsWithin_mono
  intro x hx
  refine mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, fun h ↦ (mem_sdiff.1 hx).2 ?_⟩
  obtain ⟨X, hX, hxX⟩ := mem_biUnion.1 h
  exact unionSites_subset_treatedRegion (mem_componentsIn.1 hX).1
    (unionSites_mono (shrink_subset _ _) hxX)


/-- The new layer bonds of the cut sequence, Core `lem:chain-far`. We form the
full difference on the torus, then restrict to bonds in the domain when using
the outer layer. In particular, layer zero extends into the excised sets. -/
def chainFarCutBonds (ℓ : Label C n) (𝔟 : BoundaryParams C G)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (Y : Finset (Site C.size))
    (j : ℕ) (hj : j ≤ C.k) : Finset (Fin 4 × Site (C.cellNum j)) :=
  (ℓ.labelSeqOn 𝔟 (ℓ.chainFarCut 𝒳 Y)).layerBonds j hj \
    (ℓ.labelSeqOn 𝔟 Y).layerBonds j hj

variable {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)}

/-- The localised sequence on the cut domain refines the one on the original
domain, as required for comparing their distances in `lem:chain-far`. -/
theorem chainFarCut_Ω_subset (i : ℕ) :
    (ℓ.labelSeqOn 𝔟 (ℓ.chainFarCut 𝒳 Y)).Ω i ⊆ (ℓ.labelSeqOn 𝔟 Y).Ω i :=
  localisedSeq_Ω_mono (fun _ ↦ Subset.rfl) sdiff_subset i

/-- **Both ends of a cut bond are within `(4 M_c + 1) a_n` of the excised
sets** (Core `lem:chain-far`). One end has lost membership in the minimal
domain at the next scale. Locality in the *difference* of the domains
excludes the old boundary from the estimate. -/
theorem chainFarCutBonds_near (hL : 28 ≤ C.L) (hb : b ∈ ℓ.chainFarCutBonds 𝔟 𝒳 Y j hj) :
    j < n ∧ b ∈ C.bondsWithin j hj
      (siteNbhd (ℓ.chainFarHoles 𝒳 Y) ((4 * C.L ^ 𝔟.eMc + 1) * C.L ^ n)) := by
  obtain ⟨hb, hn⟩ := mem_sdiff.1 hb
  obtain ⟨y, hy, h₁, h₂⟩ := exists_end_mem_sdiff_of_notMem_layerBonds
    (chainFarCut_Ω_subset j) hb hn
  have hjn : j < n := le_of_mem_Ω (localisedSeq_Ω_of_lt n.lt_succ_self) h₁
  rw [labelSeqOn, localisedSeq_Ω_of_le hjn, mem_inter] at h₁ h₂
  have hnear : (C.cells j hj).centre y ∈ siteNbhd (ℓ.chainFarHoles 𝒳 Y)
      (4 * C.L ^ 𝔟.eMc * C.L ^ n) := by
    have hbad : ¬ DistGE (minimalDepth C.toScales 𝔟.eMc 𝔟.M₁ (j + 1))
        (Y \ ℓ.chainFarCut 𝒳 Y) {(C.cells j hj).centre y} :=
      fun h ↦ h₂ ⟨h₁.1, singleton_subset_iff.1
        (subset_minimalDomain_of_distGE_sdiff (singleton_subset_iff.2 h₁.2) h)⟩
    obtain ⟨z, hz, hd⟩ := exists_dinf_le_of_not_distGE hbad
    refine mem_siteNbhd.2 ⟨z, ?_, ?_⟩
    · exact by_contra fun h ↦ (mem_sdiff.1 hz).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hz).1, h⟩)
    · rw [dinf_comm]
      exact (hd.trans (minimalDepth_le_four_mul ((by norm_num : 11 ≤ 28).trans hL)
        𝔟.M₁_le _)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hjn))
  rw [add_mul, one_mul]
  exact ⟨hjn, Scales.mem_bondsWithin_siteNbhd_of_end hy hnear hjn.le⟩


private theorem cut_width (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (hn : n ≤ C.k) :
    0 < (C.M - 8 * C.L ^ 𝔟.eMc - 2) * C.L ^ n ∧
    (C.M - 8 * C.L ^ 𝔟.eMc - 2) * C.L ^ n +
      (4 * C.L ^ 𝔟.eMc + 1) * C.L ^ n + (4 * C.L ^ 𝔟.eMc + 1) * C.L ^ n =
      (C.pi n hn).side := by
  have h := 𝔟.twelve_mul_le_pi_side hL hn
  rw [C.pi_side] at h ⊢
  have hp := pow_pos C.L_pos n
  have := Nat.le_of_mul_le_mul_right h hp
  have := pow_pos C.L_pos 𝔟.eMc
  rw [← add_mul, ← add_mul]
  exact ⟨Nat.mul_pos (by omega) hp, congrArg (· * C.L ^ n) (by omega)⟩

private theorem cut_near_component (hL : 28 ≤ C.L) {x : Site C.size}
    (hx : x ∈ siteNbhd (ℓ.chainFarHoles 𝒳 Y) ((4 * C.L ^ 𝔟.eMc + 1) * C.L ^ n)) :
    ∃ X ∈ ℓ.componentsIn 𝒳 Y, x ∈ (πₙ).unionSites X := by
  obtain ⟨z, hz, hd⟩ := mem_siteNbhd.1 hx
  obtain ⟨X, hX, hzX⟩ := mem_biUnion.1 hz
  have h := distGE_unionSites_shrink πₙ X 1
  rw [one_mul] at h
  refine ⟨X, hX, h.symm.mem_of_dinf_le (πₙ).side_pos hzX (hd.trans ?_)⟩
  have := (cut_width 𝔟 hL ℓ.ord_le).2
  omega

/-- **Both ends lie in `𝒵`**, even for the full layer difference. This suffices
for the inner support bound of `lem:chain-far`. -/
theorem chainFarCutBonds_treated (hL : 28 ≤ C.L) (hb : b ∈ ℓ.chainFarCutBonds 𝔟 𝒳 Y j hj) :
    b ∈ C.bondsWithin j hj (ℓ.treatedRegion 𝒳) := by
  refine Scales.bondsWithin_mono ?_ (chainFarCutBonds_near hL hb).2
  intro x hx
  obtain ⟨X, hX, hx⟩ := cut_near_component hL hx
  exact unionSites_subset_treatedRegion (mem_componentsIn.1 hX).1 hx

/-- On the domain of the third link both ends of a cut bond lie in the retained
outer layers, Core `lem:chain-far`. -/
theorem chainFarCutBonds_outer_layer (hL : 28 ≤ C.L) (hb : b ∈ ℓ.chainFarCutBonds 𝔟 𝒳 Y j hj)
    (hy : b ∈ C.bondsWithin j hj (ℓ.chainFarCut 𝒳 Y)) :
    b ∈ C.bondsWithin j hj ((ℓ.componentsIn 𝒳 Y).biUnion fun X ↦
      (πₙ).unionSites (X \ shrink 1 X)) := by
  have h {x : Site C.size} (hx : x ∈ ℓ.chainFarCut 𝒳 Y)
      (hd : x ∈ siteNbhd (ℓ.chainFarHoles 𝒳 Y) ((4 * C.L ^ 𝔟.eMc + 1) * C.L ^ n)) :
      x ∈ (ℓ.componentsIn 𝒳 Y).biUnion fun X ↦ (πₙ).unionSites (X \ shrink 1 X) := by
    obtain ⟨X, hX, hxX⟩ := cut_near_component hL hd
    refine mem_biUnion.2 ⟨X, hX, ?_⟩
    rw [unionSites_sdiff]
    exact mem_sdiff.2 ⟨hxX, fun hz ↦ (mem_sdiff.1 hx).2 (mem_biUnion.2 ⟨X, hX, hz⟩)⟩
  have hd := Scales.mem_bondsWithin.1 (chainFarCutBonds_near hL hb).2
  obtain ⟨hl, hr⟩ := Scales.mem_bondsWithin.1 hy
  exact Scales.mem_bondsWithin.2 ⟨h hl hd.1, h hr hd.2⟩


/-- The sites removed from `Y₁` have the full order-grid side as clearance
from the complement of `Y₁`, Core `lem:chain-far`. -/
theorem chainFarHoles_distGE :
    DistGE (C.M * C.L ^ n) (ℓ.chainFarHoles 𝒳 Y) Yᶜ := by
  intro x hx y hy
  obtain ⟨X, hX, hxX⟩ := mem_biUnion.1 hx
  have h := distGE_unionSites_shrink πₙ X 1
  rw [one_mul, C.pi_side] at h
  exact h x hxX y (mem_compl.2 fun hyX ↦ mem_compl.1 hy ((mem_componentsIn.1 hX).2 hyX))

/-- **Separation from the old boundary bonds**, Core `lem:chain-far`. Both
ends of the new bond are separated from both ends of the old one, even when
the scales of the two bonds differ. Distances are in units of `a₀`. -/
theorem chainFarCutBonds_separated (hL : 28 ≤ C.L)
    (hb : b ∈ ℓ.chainFarCutBonds 𝔟 𝒳 Y j hj)
    {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
    (hc : c ∈ (ℓ.labelSeqOn 𝔟 Y).layerBonds i hi) (ho : c ∉ ℓ.toDomainSeq.layerBonds i hi)
    {u : Site (C.cellNum j)} {v : Site (C.cellNum i)}
    (hu : u = b.2 ∨ u = b.2 + unit _ b.1) (hv : v = c.2 ∨ v = c.2 + unit _ c.1) :
    0 < (C.M - 8 * C.L ^ 𝔟.eMc - 2) * C.L ^ n ∧
    (C.M - 8 * C.L ^ 𝔟.eMc - 2) * C.L ^ n ≤
      dinf ((C.cells j hj).centre u) ((C.cells i hi).centre v) - 1 := by
  obtain ⟨hp, he⟩ := cut_width 𝔟 hL ℓ.ord_le
  rw [C.pi_side] at he
  have h := chainFarHoles_distGE (ℓ := ℓ) (𝒳 := 𝒳) (Y := Y)
  rw [← he] at h
  refine ⟨hp, h.siteNbhd.symm.siteNbhd.symm _ ?_ _ ?_⟩
  · obtain ⟨hl, hr⟩ := Scales.mem_bondsWithin.1 (chainFarCutBonds_near hL hb).2
    rcases hu with rfl | rfl
    exacts [hl, hr]
  · obtain ⟨hl, hr⟩ := Scales.mem_bondsWithin.1 (bondsWithin_siteNbhd_of_notMem_layerBonds
      ((by norm_num : 11 ≤ 28).trans hL) 𝔟.M₁_le (ℓ.Ω_of_lt _ n.lt_succ_self) hc ho)
    rcases hv with rfl | rfl
    exacts [hl, hr]

end CoreLean.WilsonLoop.Label
