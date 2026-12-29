module

public import CoreLean.WilsonLoop.Core.ChainCutRegularData
public import CoreLean.WilsonLoop.Core.OldRegionStageLayers
public import CoreLean.WilsonLoop.Core.StageFrameSettings
public import CoreLean.WilsonLoop.Core.WilsonLocalComplexData

/-!
# Separation of the changed rows in a stage

## Main statements

`half_le_siteDist_stageFrame_outer` and `half_le_siteDist_stageFrame_hole` locate the
initial centres of the changed rows relative to the two boundary strips.

## Implementation notes

We allow any strip width that leaves half the clearance, accounting for the possible
displacement from the second end of the changed bond. At the hole the weighted distance
uses only the layers through the old order up to the first exit from the ball.

## References

Core `lem:stage-frame` (c), `def:label-data`, `def:successive-sequences`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Label.IsSmallOld

open Blocks

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  {m j t : ℕ} {x : Site C.size} {b : Fin 4 × Site (C.cellNum j)}

/-- The outer strip of `lem:stage-frame` (c). One end of the bond lies in the double
interior. Its initial centre may be a mesh step closer to the complement. -/
theorem half_le_siteDist_stageFrame_outer (hhj : P.oldOrder n ≤ j) (hj : j < n)
    (hb : b ∈ ℓ.stageFineBonds P X j hj) (hm : P.depth + 2 - m ≤ C.R n)
    (ht : 2 * (t + C.L ^ j) ≤ C.M * C.R n * C.L ^ n)
    (hx : x ∈ siteNbhd (ℓ.stageFrameDomain P X m)ᶜ t) :
    (C.M * C.R n : ℝ) / 2 ≤ (hX.stageLocalSeq hL 𝔫 m).siteDist x
      ((C.cells j (hj.trans_le ℓ.ord_le).le).centre b.2) := by
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx
  have hD := (hX.stageDomain_subset_oldNbhd j).trans
    (hX.oldNbhd_subset_componentInterior_two hhj hj le_rfl)
  have hdist := (distGE_stageFrameDomain (ℓ := ℓ) (X := X) hm).symm w hw
  have h : C.M * C.R n * C.L ^ n ≤
      2 * dinf x ((C.cells j (hj.trans_le ℓ.ord_le).le).centre b.2) := by
    rw [dinf_comm x w] at hxw
    have h₂ := dinf_triangle w x ((C.cells j (hj.trans_le ℓ.ord_le).le).centre b.2)
    rcases Scales.mem_bondsMeeting.1 (mem_stageFineBonds.1 hb).1 with h | h
    · have := hdist _ (hD h)
      omega
    · have h₃ := hdist _ (hD h)
      have he : dinf ((C.cells j (hj.trans_le ℓ.ord_le).le).centre b.2)
          ((C.cells j (hj.trans_le ℓ.ord_le).le).centre (b.2 + unit _ b.1)) ≤ C.L ^ j :=
        (C.cells j (hj.trans_le ℓ.ord_le).le).dinf_centre_add_unit_le b.2 b.1
      have := dinf_triangle w ((C.cells j (hj.trans_le ℓ.ord_le).le).centre b.2)
        ((C.cells j (hj.trans_le ℓ.ord_le).le).centre (b.2 + unit _ b.1))
      omega
  refine le_trans ?_ ((hX.stageLocalSeq hL 𝔫 m).dinf_div_pow_le_siteDist
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) _ _)
  have hpos : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  rw [div_le_div_iff₀ (by norm_num) (by positivity), mul_comm _ (2 : ℝ)]
  exact_mod_cast h

include hX hL in
private theorem stageFineBonds_clearance (hhj : P.oldOrder n ≤ j) (hj : j < n)
    (hb : b ∈ ℓ.stageFineBonds P X j hj) {w : Site C.size}
    (hw : w ∈ ℓ.oldNbhd X (P.oldOrder n) 2) :
    C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤
      dinf w ((C.cells j (hj.trans_le ℓ.ord_le).le).centre b.2) + C.L ^ P.oldOrder n := by
  have hd := distGE_oldNbhd (ℓ := ℓ) (X := X) hX.oldOrder_lt 2 1 w hw
  rcases hhj.eq_or_lt with rfl | hlt
  · have hout {y} (hy : y ∈ ℓ.stageDomain P X (P.oldOrder n)) :
        y ∈ (ℓ.oldNbhd X (P.oldOrder n) 3)ᶜ := by
      obtain ⟨hyX, hyD⟩ := mem_inter.1 hy
      rw [← hX.reducedRegion_oldOrder_add_one]
      exact mem_compl.2 ((mem_reducedΩ_iff_of_mem_unionSites (by omega) hyX).1
        (mem_sdiff.1 hyD).1)
    rcases Scales.mem_bondsMeeting.1 (mem_stageFineBonds.1 hb).1 with h | h
    · have := hd _ (hout h)
      omega
    · have h₁ := hd _ (hout h)
      have h₂ : dinf ((C.cells _ (hj.trans_le ℓ.ord_le).le).centre b.2)
          ((C.cells _ (hj.trans_le ℓ.ord_le).le).centre (b.2 + unit _ b.1)) ≤
          C.L ^ P.oldOrder n :=
        (C.cells _ (hj.trans_le ℓ.ord_le).le).dinf_centre_add_unit_le b.2 b.1
      have := dinf_triangle w ((C.cells _ (hj.trans_le ℓ.ord_le).le).centre b.2)
        ((C.cells _ (hj.trans_le ℓ.ord_le).le).centre (b.2 + unit _ b.1))
      omega
  · have := hd _ (mem_compl.2 fun h ↦
      hX.notMem_bondsMeeting_oldNbhd_seven_of_mem_stageFineBonds hL hlt hj hb
        (Scales.mem_bondsMeeting.2 (.inl (oldNbhd_mono (by norm_num) h))))
    omega

/-- The hole strip of `lem:stage-frame` (c). The witness in the hole is in the component
`X`. In particular, on `X` this is the local part of the common hole by
`AreSmallOld.mem_chainNbhd_iff_of_mem_unionSites`. -/
theorem half_le_siteDist_stageFrame_hole (hhj : P.oldOrder n ≤ j) (hj : j < n)
    (hb : b ∈ ℓ.stageFineBonds P X j hj) (hm : m ≤ P.depth)
    (ht : 2 * (t + C.L ^ P.oldOrder n) ≤ C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1))
    (hx : x ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2) t) :
    (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) / 2 ≤ (hX.stageLocalSeq hL 𝔫 m).siteDist x
      ((C.cells j (hj.trans_le ℓ.ord_le).le).centre b.2) := by
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx
  let σ := C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)
  let d := σ - t - C.L ^ P.oldOrder n
  have hd : σ ≤ 2 * d := by unfold d σ; omega
  rw [DomainSeq.siteDist_comm]
  refine le_trans ?_ ((hX.stageLocalSeq hL 𝔫 m).div_pow_le_siteDist_of_ball
    (m := P.oldOrder n) (r := d) ?_ ?_)
  · have hpos : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h : (σ : ℝ) ≤ d * 2 := by exact_mod_cast hd.trans_eq (mul_comm _ _)
    refine le_trans (le_of_eq ?_) h
    unfold σ
    push_cast
    ring
  · intro y hy
    apply hX.notMem_stageLocalSeq_Ω_of_mem_oldNbhd hL 𝔫 hm
    by_contra h
    have h₁ := distGE_oldNbhd (ℓ := ℓ) (X := X) hX.oldOrder_lt 2 1 w hw y (mem_compl.2 h)
    have h₂ := dinf_triangle w x y
    rw [dinf_comm x w] at hxw
    have := pow_pos C.L_pos (P.oldOrder n)
    unfold d σ at hy
    omega
  · have h₁ := hX.stageFineBonds_clearance hL hhj hj hb hw
    have h₂ := dinf_triangle w x ((C.cells j (hj.trans_le ℓ.ord_le).le).centre b.2)
    rw [dinf_comm x w] at hxw
    rw [dinf_comm]
    unfold d σ
    omega

end CoreLean.WilsonLoop.Label.IsSmallOld
