module

public import CoreLean.WilsonLoop.Core.ComponentAttachedBoundary
public import CoreLean.WilsonLoop.Core.SeparatedLabels
public import CoreLean.WilsonLoop.Core.LabelGaugeGroup

/-!
# Boundary domains reaching above the old order — Core `prop:lumped-real`

Use `eq:old-component` at the step from `max h (j-1)`. For domains born
by order `h` this gives the printed `4 R_{h+1}`. For later domains it gives
`4 R_j`, as in `lem:lumped-oscillation`(6). The latter need not imply the
printed bound when the radius drops. The common bound uses `R_n`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop.Label

open Blocks CubeGrid Cubes

variable {C : CubeSystem} {n j w k : ℕ} {P : OperationParams} {ℓ : Label C n}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hj : j ≤ C.k} {Y : Finset (C.pi j hj).Idx}

namespace IsSmallOld

/-- A relic whose added layers meet the ancestor lies in the ancestor.
Use the last collar in `eq:old-component`, then isolation of the relics. -/
theorem relic_subset_of_layers (hX : ℓ.IsSmallOld P X) (hiso : ℓ.IsolatedRelics)
    (hR : 11 ≤ C.R n) (hjn : j ≤ n) (hw : w ≤ 3)
    {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics) (hrj : r.1 ≤ j)
    {z : Site C.size} (hz : z ∈ ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)
    (hzr : z ∈ (C.pi j hj).unionSites (enlargeIter (w + 3) (C.relicCubes j hj r))) :
    r.2 ⊆ ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X := by
  obtain ⟨-, ⟨u, hu, -, hzu⟩, hrZ, -⟩ := ℓ.exists_dinf_le_of_mem_relicLayers hw hr hrj hzr
  have hlt := hX.oldOrder_lt
  have hz' := inter_Z_subset_oldNbhd (ℓ := ℓ) (X := X) (j := n - 1) (by omega) 0
    (mem_inter.mpr ⟨ℓ.Z_mono (by omega) (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩)
  have hsep := (distGE_oldNbhd (ℓ := ℓ) (X := X) (j := n - 1) (by omega) 0 10).symm
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hsep
  have hwidth : dinf u z ≤ 10 * (C.M * C.R n * C.L ^ n) := by
    rw [dinf_comm]
    refine hzu.trans ((Nat.mul_le_mul_right _ (show 2 * C.R j + 7 ≤ 10 * C.R j by
      have := hR.trans (C.R_le_R hjn ℓ.ord_le)
      omega)).trans ?_)
    rw [show 10 * C.R j * (C.M * C.L ^ j) = 10 * (C.M * C.R j * C.L ^ j) by ring]
    exact Nat.mul_le_mul_left _ (C.M_mul_R_mul_pow_le hjn ℓ.ord_le)
  have huX : u ∈ (C.pi n ℓ.ord_le).unionSites X := by
    rw [hX.unionSites_eq_oldNbhd]
    exact hsep.mem_of_dinf_le (Nat.mul_pos (by decide) (C.one_le_M_mul_R_mul_pow n)) hz' hwidth
  have hrX := hX.relic_subset_unionSites_of_mem_siteNbhd hr (subset_siteNbhd _ _ hu) huX
  exact subset_inter (hrZ.trans (ℓ.Z_mono (hX.relic_scale_le_oldOrder hiso hr hrX))) hrX

/-- A point of attachment gives a point of the thickened domain near the
ancestor, including for attachment through a relic (`lem:support-reach`). -/
theorem exists_near_ancestor (hX : ℓ.IsSmallOld P X) (hiso : ℓ.IsolatedRelics)
    (hR : 11 ≤ C.R n) (hjn : j ≤ n) (hw : w ≤ 3) (hk : k ≤ C.R j / 8 + 4)
    (ha : ¬ Disjoint (ℓ.boundarySupport j hj w k Y)
      (ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)) :
    ∃ x ∈ (C.pi j hj).unionSites (enlargeIter w Y),
      ∃ z ∈ ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X,
        dinf x z ≤ 3 * (C.M * C.R j * C.L ^ j) := by
  obtain ⟨z, hs, hz⟩ := not_disjoint_iff.mp ha
  rcases ℓ.mem_boundarySupport.mp hs with hs | hs | ⟨r, hr, hs⟩
  · exact ⟨z, hs, z, hz, by simp⟩
  · obtain ⟨⟨x, hx, hzx⟩, -⟩ := ℓ.exists_dinf_le_of_mem_largeLayers hs
    refine ⟨x, hx, z, hz, ?_⟩
    rw [dinf_comm, show 3 * (C.M * C.R j * C.L ^ j) = 3 * C.R j * (C.M * C.L ^ j) by ring]
    have := hR.trans (C.R_le_R hjn ℓ.ord_le)
    exact hzx.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨hr, hrj, hn⟩ := ℓ.mem_nearRelics.mp hr
  have hrZ := hX.relic_subset_of_layers hiso hR hjn hw hr hrj hz hs
  unfold DistGE at hn
  push Not at hn
  obtain ⟨x, hx, y, hy, hxy⟩ := hn
  have hrk := hrj.trans hj
  rw [CubeSystem.relicPlus, dite_eq_left hrk] at hy
  obtain ⟨c, hc, hcy⟩ := mem_enlargeIter.mp (mem_unionSites.mp hy)
  obtain ⟨u, hu, hyu⟩ := (C.r r.1 hrk).exists_cubeOf_eq_dinf_le hcy.symm
  rw [C.r_side] at hyu
  refine ⟨x, hx, u, hrZ (mem_inner.mp hc (mem_sites.mpr hu)), ?_⟩
  have := C.M_mul_R_mul_pow_le hrj hj
  have := C.one_le_M_mul_R_mul_pow j
  have := dinf_triangle x y u
  omega

private theorem exists_high_point (hX : ℓ.IsSmallOld P X) (hsep : ℓ.Separated)
    (hR : 11 ≤ C.R n) (hjn : j + 1 ≤ n) {hj' : j + 1 ≤ C.k}
    {A : Finset (C.pi (j + 1) hj').Idx} (hw : w ≤ 3) (hk : k ≤ C.R (j + 1) / 8 + 4)
    (ho : ¬ Disjoint ((C.pi (j + 1) hj').unionSites A) (ℓ.Ω (j + 1)))
    (hi : P.oldOrder n < ℓ.layerIndex (ℓ.boundarySupport (j + 1) hj' w k A) (j + 1)) :
    ∃ p ∈ (C.pi (j + 1) hj').unionSites (enlargeIter w A), p ∈ ℓ.Ω (max (P.oldOrder n) j + 1) := by
  by_cases h : P.oldOrder n ≤ j
  · obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.mp ho
    rw [max_eq_right h]
    exact ⟨p, unionSites_mono (subset_enlargeIter _ _) hp, hp'⟩
  have hjh : j + 1 ≤ P.oldOrder n := by omega
  rw [max_eq_left (by omega : j ≤ P.oldOrder n)]
  let S := ℓ.boundarySupport (j + 1) hj' w k A
  have hm : ¬ Disjoint S (ℓ.Ω (P.oldOrder n + 1)) := by
    intro hd
    refine hi.not_ge (max_le (Finset.sup_le fun i hi' ↦ ?_) hjh)
    change i ≤ P.oldOrder n
    by_contra hh
    exact (mem_filter.mp hi').2 (hd.mono_right (ℓ.toDomainSeq.Ω_anti (by omega)))
  obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.mp hm
  refine ⟨p, ?_, hp'⟩
  by_contra hnot
  obtain ⟨z, hz, hdist⟩ := ℓ.exists_dinf_le_of_mem_support hw hk hp hnot
  have hfar := hsep _ hX.isActive.one_le_oldOrder hX.oldOrder_lt p hp' z (ℓ.Z_mono hjh hz)
  have hsmall := hR.trans (C.R_le_R hjn ℓ.ord_le)
  have hle := C.M_mul_R_mul_pow_le (show j + 1 ≤ P.oldOrder n + 1 by omega)
    (hX.oldOrder_lt.trans_le ℓ.ord_le)
  have hd := hdist.trans (Nat.mul_le_mul_right _
    (show 2 * C.R (j + 1) + 8 ≤ 3 * C.R (j + 1) by omega))
  rw [show 3 * C.R (j + 1) * (C.M * C.L ^ (j + 1)) =
    3 * (C.M * C.R (j + 1) * C.L ^ (j + 1)) by ring] at hd
  rw [show 8 * C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) =
    8 * (C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)) by ring] at hfar
  have := C.one_le_M_mul_R_mul_pow (j + 1)
  omega

/-- Linear size in `prop:lumped-real`. The step of `eq:old-component` is
chosen at the larger of the old order and the predecessor of the birth scale. -/
theorem linSize_of_attached (hX : ℓ.IsSmallOld P X) (hsep : ℓ.Separated)
    (hiso : ℓ.IsolatedRelics) (hR : 11 ≤ C.R n) (j : Fin n)
    {A : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx} (hA : A ∈ ℓ.boundaryDomains j)
    (hw : w ≤ 3) (hk : k ≤ C.R (j + 1) / 8 + 4)
    (ha : ¬ Disjoint (ℓ.boundarySupport (j + 1) (ℓ.succ_le_k j) w k A)
      (ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X))
    (hi : P.oldOrder n < ℓ.layerIndex
      (ℓ.boundarySupport (j + 1) (ℓ.succ_le_k j) w k A) (j + 1)) :
    4 * (C.R (max (P.oldOrder n) j.val + 1) : ℝ) ≤
      (C.pi (j + 1) (ℓ.succ_le_k j)).linSize A := by
  classical
  obtain ⟨hconn, ho, -⟩ := mem_filter.mp hA
  obtain ⟨p, hp, hp'⟩ := hX.exists_high_point hsep hR j.2 hw hk ho hi
  obtain ⟨x, hx, z, hz, hxz⟩ := hX.exists_near_ancestor hiso hR
    (j := j.val + 1) j.2 hw hk ha
  let l := max (P.oldOrder n) j.val
  have hl : l < n := max_lt hX.oldOrder_lt j.2
  have hz' := inter_Z_subset_oldNbhd (ℓ := ℓ) (X := X) hl 0
    (mem_inter.mpr ⟨ℓ.Z_mono (le_max_left _ _) (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩)
  have hfar := distGE_oldNbhd (ℓ := ℓ) (X := X) hl 0 8 z hz' p (mem_compl.mpr (by
    rw [zero_add, ← hX.sdiff_Ω l (le_max_left _ _) hl]
    exact fun he ↦ (mem_sdiff.mp he).2 hp'))
  rw [dinf_comm] at hfar
  obtain ⟨c, hc, hcx⟩ := mem_enlargeIter.mp (mem_unionSites.mp hx)
  obtain ⟨y, hy, hxy⟩ := (C.pi (j + 1) _).exists_cubeOf_eq_dinf_le hcx.symm
  rw [C.pi_side, dinf_comm] at hxy
  have hd := Label.dist_le_linSize (mem_domains.mp hconn) hw (z := z) hp
    (mem_unionSites.mpr (hy ▸ hc) : y ∈ (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites A)
  have hji : j.val + 1 ≤ l + 1 := Nat.succ_le_succ (le_max_right _ _)
  have hr := C.M_mul_R_mul_pow_le hji (hl.trans_le ℓ.ord_le)
  have h9 := Nat.mul_le_mul_right (C.M * C.L ^ (j.val + 1))
    (show w + 6 ≤ C.R (j.val + 1) by
      have := hR.trans (C.R_le_R (show j.val + 1 ≤ n from j.2) ℓ.ord_le)
      omega)
  rw [add_mul, show C.R (j.val + 1) * (C.M * C.L ^ (j.val + 1)) =
    C.M * C.R (j.val + 1) * C.L ^ (j.val + 1) by ring] at h9
  have hpow := Nat.mul_le_mul_left C.M (Nat.pow_le_pow_right C.L_pos hji)
  have hs := Nat.mul_le_mul_left (C.R (l + 1)) hpow
  rw [show C.R (l + 1) * (C.M * C.L ^ (l + 1)) = C.M * C.R (l + 1) * C.L ^ (l + 1)
    by ring] at hs
  have hgap : dinf y z + 6 * (C.M * C.L ^ (j.val + 1)) +
      4 * (C.R (l + 1) * (C.M * C.L ^ (j.val + 1))) ≤ dinf p z := by
    have := dinf_triangle y x z
    omega
  have hp0 : 0 < C.M * C.L ^ (j.val + 1) := C.pi_side (ℓ.succ_le_k j) ▸
    (C.pi (j + 1) (ℓ.succ_le_k j)).side_pos
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr hp0)
  have hgap' := Nat.cast_le (α := ℝ) |>.mpr hgap
  push_cast at hd hgap' ⊢
  unfold l at hgap'
  linarith only [hd, hgap']

end IsSmallOld

end CoreLean.WilsonLoop.Label
