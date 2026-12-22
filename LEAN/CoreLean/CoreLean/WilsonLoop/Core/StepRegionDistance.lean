import CoreLean.WilsonLoop.Core.SiteNeighbourhood
import CoreLean.WilsonLoop.Core.StepRegions
import CoreLean.WilsonLoop.Lattice.RootedForest

/-!
# The distances of the regions of a step — the remark after `def:step-regions`

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-regions`, the remark
after it) forms the regions `Ω_{n+1}` and `Λ_{n+1}` of the order `n + 1` of a label (`Label.step`)
with two margins:

* the new domain `Ω_{n+1}` lies at the distance `8 M R_{n+1} a_{n+1}` (eight cubes of `𝗋_{n+1}`)
  from the region `Z_n = Λ_nᶜ` of large fields (`Label.distGE_Z_of_mem_newRegions`);
* the new region `Λ_{n+1} ⊆ Ω^{∼-2}_{n+1}` lies at the distance `2 M R_{n+1} a_{n+1}` (two cubes
  of `𝗋_{n+1}`) from the complement of `Ω_{n+1}` (`StepChoice.newΛ_subset_shrink_two`).

This file states both for the label formed by the step, in the form of `DistGE` and in the form
of the sites within a given radius, and the general facts on distances which the arguments with
them use: the distance of a neighbourhood of a set (`siteNbhd`), the ends of the bonds of
`T^{(j)}` which meet a set, and the cells of `T^{(m)}` against the cubes of the grids of a step.

## Main statements

* `CoreLean.WilsonLoop.DistGE.siteNbhd`: the `d`-neighbourhood of `A` is at the distance `D` from
  a set at the distance `D + d` from `A`.
* `CoreLean.WilsonLoop.Scales.centre_mem_siteNbhd_of_mem_bondsMeeting`: the ends of a bond of
  `T^{(j)}` with an end in a set lie within `a_j` of it.
* `CoreLean.WilsonLoop.CubeSystem.pow_le_r_side`, `CubeSystem.pow_le_m_side`: `a_m` is at most the
  sides of the cubes of `𝗋_j` and `𝗆_j` for `m ≤ j`.
* `CoreLean.WilsonLoop.Label.distGE_D₂_Z`: the region `D₂` of a step, where the gauge is fixed, is
  five cubes of `𝗋_{n+1}` from `Z_n`.
* `CoreLean.WilsonLoop.Label.distGE_step_Ω_succ_compl_Λ`,
  `CoreLean.WilsonLoop.Label.distGE_step_Λ_succ_compl_Ω_succ`: the two margins of a step.
* `CoreLean.WilsonLoop.Label.mem_step_Λ_of_dinf_le`,
  `CoreLean.WilsonLoop.Label.notMem_step_Λ_succ_of_dinf_le`: the sites within `8 M R_{n+1} a_{n+1}`
  of `Ω_{n+1}` lie in `Λ_n`, those within `2 M R_{n+1} a_{n+1}` of `Ω_{n+1}ᶜ` outside `Λ_{n+1}`.

## Implementation notes

* Distances are `ℓ^∞`-distances on the torus of the fine sites, in units of `a₀ = 1`; the side of
  the cubes of `𝗋_{n+1}` is `M R_{n+1} L^{n+1}` (`CubeSystem.r_side`).
* `DistGE.siteNbhd`, `Scales.centre_mem_siteNbhd_of_mem_bondsMeeting` and the bounds
  `CubeSystem.pow_le_r_side`, `CubeSystem.pow_le_m_side` belong next to their definitions
  (`Core/SiteNeighbourhood.lean`, `Core/MinimalSequence.lean`, `Core/Scales.lean`); they are here
  to spare the many dependents of those files a rebuild.

## References

* Core, `def:step-regions`, the remark after it.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

/-! ### The distance of a neighbourhood -/

section Dist

variable {n : ℕ} [NeZero n] {D d : ℕ} {A B : Finset (Site n)}

/-- **The distance of a neighbourhood**: if `A` is at the distance `D + d` from `B`, its closed
`ℓ^∞`-neighbourhood of radius `d` is at the distance `D` from `B` (the triangle inequality).  Its
home is next to `siteNbhd` (`Core/SiteNeighbourhood.lean`) or `DistGE` (`Core/SiteSets.lean`); it
is here to spare their dependents a rebuild. -/
theorem DistGE.siteNbhd (h : DistGE (D + d) A B) : DistGE D (siteNbhd A d) B := by
  intro x hx z hz
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
  have := h y hy z hz
  have := dinf_triangle y x z
  rw [dinf_comm] at hxy
  omega

end Dist

/-! ### The ends of the bonds which meet a set -/

namespace Scales

variable {S : Scales}

/-- **The ends of a bond of `T^{(j)}` with an end in a set lie within `a_j` of the set**: the two
ends of a bond are the centres of neighbouring cells of `T^{(j)}`, at the `ℓ^∞`-distance at most
`a_j = L^j` (`CubeGrid.dinf_centre_add_unit_le`).  Its home is next to `Scales.bondsMeeting`
(`Core/MinimalSequence.lean`); it is here to spare the dependents of that file a rebuild. -/
theorem centre_mem_siteNbhd_of_mem_bondsMeeting {j : ℕ} {hj : j ≤ S.k}
    {Ω : Finset (Site S.size)} {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ S.bondsMeeting j hj Ω)
    {y : Site (S.cellNum j)} (hy : y ∈ bondEnds b) :
    (S.cells j hj).centre y ∈ siteNbhd Ω (S.L ^ j) := by
  have hu := (S.cells j hj).dinf_centre_add_unit_le b.2 b.1
  rw [bondEnds, Sym2.mem_iff] at hy
  rw [mem_siteNbhd]
  rcases mem_bondsMeeting.1 hb with h | h
  · rcases hy with rfl | rfl
    · exact ⟨_, h, (dinf_self _).le.trans (Nat.zero_le _)⟩
    · exact ⟨_, h, by rw [dinf_comm]; exact hu⟩
  · rcases hy with rfl | rfl
    · exact ⟨_, h, hu⟩
    · exact ⟨_, h, (dinf_self _).le.trans (Nat.zero_le _)⟩

end Scales

/-! ### The cells against the cubes of a step -/

namespace CubeSystem

variable (C : CubeSystem) {m j : ℕ}

/-- **`a_m ≤ M R_j a_j` for `m ≤ j`**: the side of the cells of `T^{(m)}` is at most that of the
cubes of `𝗋_j`.  Its home is next to `CubeSystem.r_side` (`Core/Scales.lean`). -/
theorem pow_le_r_side (hmj : m ≤ j) (hj : j ≤ C.k) : C.L ^ m ≤ (C.r j hj).side := by
  rw [C.r_side hj]
  exact (Nat.pow_le_pow_right C.L_pos hmj).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)))

/-- **`a_m ≤ M₂ R_j a_j` for `m ≤ j`**: the side of the cells of `T^{(m)}` is at most that of the
cubes of `𝗆_j`.  Its home is next to `CubeSystem.m_side` (`Core/Scales.lean`). -/
theorem pow_le_m_side (hmj : m ≤ j) (hj : j ≤ C.k) : C.L ^ m ≤ (C.m j hj).side := by
  rw [C.m_side hj]
  exact (Nat.pow_le_pow_right C.L_pos hmj).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)))

end CubeSystem

/-! ### The margins of a step -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {hLR : 27 < 8 * C.L * C.R (n + 1)}

variable (ℓ hk) in
/-- **`D₂` is five cubes of `𝗋_{n+1}` from `Z_n`** (Core, `def:step-regions`(ii)):
`D₂ ⊆ 𝕋 \ Z'^{∼5}_n`, and `Z_n` lies in `Z'_n`. -/
theorem distGE_D₂_Z {P : Finset (C.s (n + 1) hk).Idx} :
    DistGE (5 * (C.r (n + 1) hk).side) ((C.r (n + 1) hk).unionSites (ℓ.D₂ hk P)) (ℓ.Z n) :=
  ((C.r (n + 1) hk).distGE_unionSites (Y := ℓ.Zp hk) fun _ hc c' hc' hn ↦
    mem_compl.1 hc (mem_union_right _ (mem_enlargeIter.2 ⟨c', hc', hn.symm⟩))).mono le_rfl
      Subset.rfl (ℓ.Z_subset_unionSites_Zp hk)

/-- **`Ω_{n+1}` is eight cubes of `𝗋_{n+1}` from `Z_n`** (Core, the remark after
`def:step-regions`): for the label formed by a step, the new domain `Ω_{n+1}` is at the distance
`8 M R_{n+1} a_{n+1}` from the complement of `Λ_n` (`distGE_Z_of_mem_newRegions`). -/
theorem distGE_step_Ω_succ_compl_Λ :
    DistGE (8 * (C.r (n + 1) hk).side) ((ℓ.step σ hLR).Ω (n + 1)) ((ℓ.step σ hLR).Λ n)ᶜ := by
  rw [step_Ω_succ, step_Λ_of_ne _ _ (by omega), C.r_side, ← mul_assoc, ← mul_assoc]
  exact ℓ.distGE_Z_of_mem_newRegions σ.region.2

/-- **`Λ_{n+1}` is two cubes of `𝗋_{n+1}` from the complement of `Ω_{n+1}`** (Core,
`def:step-regions`(vi)): for the label formed by a step, `Λ_{n+1} ⊆ Ω^{∼-2}_{n+1}`
(`StepChoice.newΛ_subset_shrink_two`) is at the distance `2 M R_{n+1} a_{n+1}` from
`Ω_{n+1}ᶜ`. -/
theorem distGE_step_Λ_succ_compl_Ω_succ :
    DistGE (2 * (C.r (n + 1) hk).side) ((ℓ.step σ hLR).Λ (n + 1))
      ((ℓ.step σ hLR).Ω (n + 1))ᶜ := by
  rw [step_Λ_succ, step_Ω_succ, ← unionSites_compl]
  refine ((C.r (n + 1) hk).distGE_unionSites (r := 2) ?_).mono le_rfl
    (unionSites_mono σ.newΛ_subset_shrink_two) Subset.rfl
  exact fun c hc c' hc' hn ↦ mem_compl.1 hc' (mem_shrink.1 hc c' hn)

/-- **The sites near `Ω_{n+1}` lie in `Λ_n`** (Core, the remark after `def:step-regions`): for the
label formed by a step, a site within the `ℓ^∞`-distance `8 M R_{n+1} a_{n+1}` of a site of
`Ω_{n+1}` lies in `Λ_n` (`distGE_step_Ω_succ_compl_Λ`). -/
theorem mem_step_Λ_of_dinf_le {x z : Site C.size} (hx : x ∈ (ℓ.step σ hLR).Ω (n + 1))
    (hd : dinf z x ≤ 8 * (C.r (n + 1) hk).side) : z ∈ (ℓ.step σ hLR).Λ n :=
  distGE_step_Ω_succ_compl_Λ.symm.mem_of_dinf_le
    (by have := (C.r (n + 1) hk).side_pos; omega) hx hd

/-- **The sites near the complement of `Ω_{n+1}` lie outside `Λ_{n+1}`** (Core,
`def:step-regions`(vi)): for the label formed by a step, a site within the `ℓ^∞`-distance
`2 M R_{n+1} a_{n+1}` of a site outside `Ω_{n+1}` lies outside `Λ_{n+1}`
(`distGE_step_Λ_succ_compl_Ω_succ`). -/
theorem notMem_step_Λ_succ_of_dinf_le {x z : Site C.size} (hx : x ∉ (ℓ.step σ hLR).Ω (n + 1))
    (hd : dinf z x ≤ 2 * (C.r (n + 1) hk).side) : z ∉ (ℓ.step σ hLR).Λ (n + 1) :=
  distGE_step_Λ_succ_compl_Ω_succ.notMem_of_dinf_le (mem_compl.2 hx)
    (fun h ↦ hx ((ℓ.step σ hLR).Λ_subset_Ω _ h)) hd

end Label

end WilsonLoop

end CoreLean
