import CoreLean.WilsonLoop.Core.CubeLayers
import CoreLean.WilsonLoop.Core.StepRegionDistance

/-!
# The part of `Λ_n` near the first domain of a step — `prop:boundary-change`(i)

The boundary field of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:boundary-field`(i)) reads the data between the new region `Λ_{n+1}` of small fluctuation
fields and the region `Z_n = Λ_nᶜ` of large fields.  At the order `n = 0`, `Λ₀ = 𝕋`, and the tests
of the first step say something about the data in `Ω₁^∼` only.  This file has the set
`Λ_n ∩ Ω₁^∼`, for the cubes of `𝗋₁`, which is `Λ_n` for `n ≥ 1` and `Ω₁^∼` for `n = 0`, and its
distance from the new domain.

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.enlargeROne`: `X^∼` with the cubes of `𝗋₁`, for a set of sites.
* `CoreLean.WilsonLoop.Label.boundaryHull`: `Λ_n ∩ Ω₁^∼` for a region `Ω_{n+1}` of a step from the
  order `n`.

## Main statements

* `CoreLean.WilsonLoop.Label.boundaryHull_of_one_le`, `Label.boundaryHull_zero`: `Λ_n ∩ Ω₁^∼` is
  `Λ_n` for `n ≥ 1` and `Ω₁^∼` for `n = 0`.
* `CoreLean.WilsonLoop.Label.distGE_step_Ω_succ_compl_boundaryHull`: `Ω_{n+1}` is a cube of
  `𝗋_{n+1}` from the complement of `Λ_n ∩ Ω₁^∼`.

## References

* Core, `def:step-regions` and the remark after it, `def:boundary-field`(i),
  `prop:boundary-change`.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

/-! ### The enlargement with the cubes of `𝗋₁` -/

/-- The cubes which meet a union of cubes of the grid are the cubes of this union.  Its home is next
to `CubeGrid.meeting` (`Core/SiteNeighbourhood.lean`); it is here to spare the many dependents of
that file a rebuild. -/
@[simp]
theorem CubeGrid.meeting_unionSites {n : ℕ} [NeZero n] {g : CubeGrid n} (Y : Finset g.Idx) :
    g.meeting (g.unionSites Y) = Y := by
  ext c
  rw [mem_meeting_iff_exists_cubeOf_eq]
  exact ⟨fun ⟨x, hx, hxc⟩ ↦ hxc ▸ mem_unionSites.1 hx,
    fun hc ↦ ⟨g.centre c, mem_unionSites.2 (by rwa [cubeOf_centre]), cubeOf_centre c⟩⟩

namespace CubeSystem

variable (C : CubeSystem)

/-- **`X^∼` with the cubes of `𝗋₁`** (Core, `def:localisation`(ii)): the union of the cubes of `𝗋₁`
which meet the set `X` and of the cubes which touch these; the torus if there is no scale `1`. -/
noncomputable def enlargeROne (X : Finset (Site C.size)) : Finset (Site C.size) :=
  if h : 1 ≤ C.k then (C.r 1 h).unionSites (enlarge ((C.r 1 h).meeting X)) else univ

variable {C}

theorem enlargeROne_of_one_le (h : 1 ≤ C.k) (X : Finset (Site C.size)) :
    C.enlargeROne X = (C.r 1 h).unionSites (enlarge ((C.r 1 h).meeting X)) :=
  dite_eq_left h

theorem subset_enlargeROne (X : Finset (Site C.size)) : X ⊆ C.enlargeROne X := by
  unfold enlargeROne
  split_ifs
  · exact (subset_unionSites_meeting X).trans (unionSites_mono (subset_enlarge _))
  · exact subset_univ _

/-- `X^∼` is a union of cubes of `𝗋₁`. -/
theorem isUnion_enlargeROne (h : 1 ≤ C.k) (X : Finset (Site C.size)) :
    (C.r 1 h).IsUnion (C.enlargeROne X) := by
  rw [enlargeROne_of_one_le h]
  exact isUnion_unionSites _

/-- For a union of cubes of `𝗋₁`, `X^∼` is the enlargement of this union. -/
theorem enlargeROne_unionSites (h : 1 ≤ C.k) (Y : Finset (C.r 1 h).Idx) :
    C.enlargeROne ((C.r 1 h).unionSites Y) = (C.r 1 h).unionSites (enlarge Y) := by
  rw [enlargeROne_of_one_le h, meeting_unionSites]

end CubeSystem

/-! ### The regions of a label and `Ω₁` -/

namespace Label

section Region

variable {C : CubeSystem} {ord : ℕ}

/-- `Λ_n ⊆ Ω₁` for `n ≥ 1`: the regions of a label decrease (Core, `def:label`(i)). -/
theorem Λ_subset_Ω_one (ℓ : Label C ord) {n : ℕ} (hn : 1 ≤ n) : ℓ.Λ n ⊆ ℓ.Ω 1 :=
  (ℓ.Λ_subset_Ω n).trans (ℓ.toDomainSeq.Ω_anti hn)

end Region

/-! ### The part of `Λ_n` in `Ω₁^∼` -/

section Step

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}

variable (ℓ) in
/-- **`Λ_n ∩ Ω₁^∼` for a region `Ω_{n+1}` of a step from the order `n`**, with the first domain
`Ω₁` of the new sequence (`Label.stepSeq`) and the cubes of `𝗋₁`.  It is `Λ_n` for `n ≥ 1`
(`boundaryHull_of_one_le`) and `Ω₁^∼` for `n = 0` (`boundaryHull_zero`). -/
noncomputable def boundaryHull (hLR : 27 < 8 * C.L * C.R (n + 1)) (Ω : ℓ.newRegions hk) :
    Finset (Site C.size) :=
  ℓ.Λ n ∩ C.enlargeROne ((ℓ.stepSeq hLR Ω).Ω 1)

variable {hLR : 27 < 8 * C.L * C.R (n + 1)}

theorem boundaryHull_subset (Ω : ℓ.newRegions hk) : ℓ.boundaryHull hLR Ω ⊆ ℓ.Λ n :=
  inter_subset_left

/-- For `n ≥ 1`, `Λ_n ∩ Ω₁^∼ = Λ_n`. -/
theorem boundaryHull_of_one_le (hn : 1 ≤ n) (Ω : ℓ.newRegions hk) :
    ℓ.boundaryHull hLR Ω = ℓ.Λ n := by
  rw [boundaryHull, stepSeq_Ω_of_ne Ω (by omega)]
  exact inter_eq_left.2 ((ℓ.Λ_subset_Ω_one hn).trans (CubeSystem.subset_enlargeROne _))

/-- For `n = 0`, `Λ₀ ∩ Ω₁^∼ = Ω₁^∼`, the enlargement of the region `Ω₁` of the step. -/
theorem boundaryHull_zero {ℓ : Label C 0} {hk : 0 < C.k} {hLR : 27 < 8 * C.L * C.R (0 + 1)}
    (Ω : ℓ.newRegions hk) :
    ℓ.boundaryHull hLR Ω =
      (C.r (0 + 1) hk).unionSites (enlarge (Ω : Finset (C.r (0 + 1) hk).Idx)) := by
  rw [boundaryHull, ℓ.Λ_zero, univ_inter]
  exact (congrArg C.enlargeROne (stepSeq_Ω_succ Ω)).trans (CubeSystem.enlargeROne_unionSites hk _)

/-! ### The distance from the new domain -/

variable {σ : ℓ.StepChoice hk}

/-- **`Ω_{n+1}` is a cube of `𝗋_{n+1}` from the complement of `Λ_n ∩ Ω₁^∼`**, for the label formed
by a step: for `n ≥ 1` the complement is `Z_n`, at eight cubes (`distGE_step_Ω_succ_compl_Λ`; Core,
the remark after `def:step-regions`), and for `n = 0` it is the complement of `Ω₁^∼`, at one. -/
theorem distGE_step_Ω_succ_compl_boundaryHull :
    DistGE (C.r (n + 1) hk).side ((ℓ.step σ hLR).Ω (n + 1))
      (ℓ.boundaryHull hLR σ.region)ᶜ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [boundaryHull_zero, step_Ω_succ]
    simpa using (C.r (0 + 1) hk).distGE_unionSites_enlargeIter
      (σ.region : Finset (C.r (0 + 1) hk).Idx) 0 1
  · have h := distGE_step_Ω_succ_compl_Λ (σ := σ) (hLR := hLR)
    rw [step_Λ_of_ne σ hLR (j := n) (by omega)] at h
    rw [boundaryHull_of_one_le hn]
    exact h.mono (by omega) Subset.rfl Subset.rfl

end Step

end Label

end WilsonLoop

end CoreLean
