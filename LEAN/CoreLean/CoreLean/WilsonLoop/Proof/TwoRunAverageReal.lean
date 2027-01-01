module

import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.RegularRealPoints
import CoreLean.WilsonLoop.Core.TwoRunCubes
public import CoreLean.WilsonLoop.Core.TwoRunFields
import CoreLean.WilsonLoop.Core.TwoRunShiftedArgument
import CoreLean.WilsonLoop.Proof.TwoRunFineAction

/-!
# Reality and support of the averaged parameter field

In the proof of Supplement `prop:two-run-parameter-fields`, one inserts the average
`Y(𝓗^B)` into the linearising equation of run A before computing the residual
`eq:parameter-residual`. Here we show that this average is a real form in the retained
space of run A.

## Main statements

* `SeqDom.IsLocalShift.boxR_subset_preimage_enlargement` puts a bond or plaquette
  rectangle in the fine enlargement of any set containing its first corner.
* `TwoRunStep.IsParameter.boxR_subset_preimage_Y` places the whole box of a bond
  starting in `Z^A(σ)` in the region where the curvature hypothesis holds.
* `TwoRunStep.exists_fieldB_mem_lie_and_movedAverageAt` gives reality of `𝓗^B` and the
  one-bond average at every such bond, with a common threshold.
* `TwoRunStep.exists_averagedField_mem_lie` gives reality on all bonds and a retained
  representative of the actual average.

## Implementation notes

The box lies within `2a₀` of the first endpoint. The enlargement of `Z^B(σ)` contains
all sites of run B within `4a₀` of `Z^A(σ)`, even though its radius is expressed in the
spacings of run B. On bonds outside the retained set the support theorem gives zero
without using a curvature bound there.

The two smallness thresholds control different parts of the argument. Reality of the
solution uses uniqueness for the real triple. Reality of its average also needs the
relative average on the box of the bond. Taking the minimum before choosing the step
makes both conclusions available for the same data.

## References

* Supplement `def:two-run-step`, `lem:moved-average`(i), `eq:moved-average-field`,
  `lem:two-run-linearising`, `eq:shifted-argument`, `eq:two-run-linearising`,
  `prop:two-run-parameter-fields`, `eq:parameter-residual`.
-/

public section

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RegularAverages
  WalkLocal

/-! ### Boxes in the fine lattice of a local shift -/

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (sh : A.IsLocalShift)

/-- Every site in the rectangle of a coarse plaquette lies within `2a₀` of its first
corner in the torus. Taking the two directions equal gives the rectangle of a bond
in Supplement `lem:moved-average`(i). -/
theorem dist_le_of_mem_boxR
    {y : Site (nn (hS A) A.mT (A.k + 1) 1)} {μ ν : Fin 4}
    {z : Site (SequenceAverages.N0 sh.fine)}
    (hz : z ∈ boxR (up (hS A) A.mT (A.k + 1) 0 y) (loD (hS A)) (hiD (hS A) μ ν)) :
    dist (sh.fine.ef z) (A.ef (y.cast (nn_succ_succ (hS A) A.mT A.k 0))) ≤ 2 * a0 A := by
  -- The coordinate bounds still control the torus distance across a periodic boundary.
  have hd : Blocks.dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ 3 * hS A + 1 := by
    refine LatticePaths.dinf_le_of_mem_boxR_of_bounds hz fun i ↦ ?_
    simp only [loD, hiD]
    split <;> omega
  have hL : 3 * hS A + 1 ≤ 2 * A.L := by
    have := L_eq A
    omega
  rw [← sh.ef_up]
  refine (WalkFamilies.dist_ef_eq (S := sh.fine) z _).trans_le ?_
  rw [← L_mul_a0_fine (s := sh), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd.trans hL) (a0_pos sh.fine).le

variable {Z : Set (Tor (ellT A.L A.mT))}

/-- The enlargement of `Z` in run B includes the closed ball of radius `4a₀` around
each point of `Z`, where `a₀` is the spacing of run A (Supplement `def:two-run-step`).
The next scale in run B is at least scale one, whose spacing is `a₀`. -/
theorem mem_enlargement_of_dist {p q : Tor (ellT A.L A.mT)} (hp : p ∈ Z)
    (hq : dist q p ≤ 4 * a0 A) :
    q ∈ retainedTripleSetEnlargement (S := sh.fine) Z := by
  refine ⟨p, hp, hq.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  rw [← L_mul_a0_fine (s := sh)]
  exact L_mul_a0_fine_le_sp _

/-- **The full rectangle is in the enlargement** (Supplement `lem:moved-average`(i)).
This applies to the box of a bond when `μ = ν` and of a plaquette otherwise. It needs
only membership of its first corner in `Z`, with no condition on the other corners. -/
theorem boxR_subset_preimage_enlargement (μ ν : Fin 4)
    (y : Site (nn (hS A) A.mT (A.k + 1) 1))
    (hy : A.ef (y.cast (nn_succ_succ (hS A) A.mT A.k 0)) ∈ Z) :
    boxR (up (hS A) A.mT (A.k + 1) 0 y) (loD (hS A)) (hiD (hS A) μ ν) ⊆
      sh.fine.ef ⁻¹' retainedTripleSetEnlargement (S := sh.fine) Z := by
  intro z hz
  refine sh.mem_enlargement_of_dist hy ((sh.dist_le_of_mem_boxR hz).trans ?_)
  exact mul_le_mul_of_nonneg_right (by norm_num) (a0_pos A).le

end Lattices.SeqDom.IsLocalShift

/-! ### The averaging region of a step -/

namespace WilsonLoop.TwoRunStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

section Region

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- **The averaging box lies in the region of run B** (Supplement `lem:moved-average`(i)
in `prop:two-run-parameter-fields`). Only the first endpoint of the bond of run A
needs to belong to `Z^A(σ)`. -/
theorem IsParameter.boxR_subset_preimage_Y (hs : T.IsParameter Yc σ s)
    (μ : Fin 4) (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1))
    (hy : T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)) ∈ T.zA Yc σ) :
    boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ) ⊆
      T.shift.fine.ef ⁻¹' T.Y := by
  have hbox := T.shift.boxR_subset_preimage_enlargement μ μ y (T.zA_subset_zB hs hy)
  exact fun _ hz ↦ hs.mem_of_mem_enlargement (hbox hz)

end Region

/-! ### The average of the real solution -/

variable (hG ν)

/-- **The average at the field of run B** (Supplement `prop:two-run-parameter-fields`).
For small real data, `𝓗^B` is real and the one-bond conclusions `MovedAverageAt` of
`lem:moved-average` hold at every bond starting in `Z^A(σ)`. The constants are
uniform in the step and the bond. -/
theorem exists_fieldB_mem_lie_and_movedAverageAt (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ)
        (𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
        (∀ μ x, T.fieldB Yc σ s 𝔟 μ x ∈ G.lie) ∧
        ∀ (μ : Fin 4) (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)),
          T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)) ∈ T.zA Yc σ →
          MovedAverageAt (h := hS T.A) (m := T.A.mT) (k := T.A.k) G T.quadB.U
            (a0 T.shift.fine) T.spacing (T.fieldB Yc σ s 𝔟) μ y C C := by
  obtain ⟨c₁, hc₁, hreal⟩ := exists_fieldB_mem_lie hG ν
  obtain ⟨c₂, hc₂, C, hC, hmove⟩ := exists_movedAverageAt_fieldB hG ν hGc
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, C, hC, ?_⟩
  intro T hT Yc σ s 𝔟 h𝔟 hb
  obtain ⟨hT₁, hT₂⟩ := le_min_iff.mp hT
  obtain ⟨hb₁, hb₂⟩ := le_min_iff.mp hb
  refine ⟨hreal T hT₁ Yc σ s 𝔟 h𝔟 hb₁, fun μ y hy ↦ ?_⟩
  exact hmove T hT₂ Yc σ s 𝔟 h𝔟 hb₂ μ y (h𝔟.isParameter.boxR_subset_preimage_Y μ y hy)

/-- **The averaged solution is a real retained field of run A** (Supplement
`prop:two-run-parameter-fields`). For small real data, the form `Y(𝓗^B)` of
`eq:moved-average-field` has values in `𝔤` everywhere and belongs to the retained space
on `Z^A(σ)`. This supplies the membership needed at the shifted argument of
`lem:two-run-linearising` before forming `eq:parameter-residual`. -/
theorem exists_averagedField_mem_lie (hGc : IsClosed G.mats) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ)
        (𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
        (∀ μ x, T.averagedField Yc σ s 𝔟 μ x ∈ G.lie) ∧
        ∃ Y : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ),
          Y.val = T.averagedField Yc σ s 𝔟 := by
  obtain ⟨c, hc, C, -, H⟩ := exists_fieldB_mem_lie_and_movedAverageAt hG ν hGc
  refine ⟨c, hc, ?_⟩
  intro T hT Yc σ s 𝔟 h𝔟 hb
  obtain ⟨hreal, hmove⟩ := H T hT Yc σ s 𝔟 h𝔟 hb
  have hY : ∀ μ x, T.averagedField Yc σ s 𝔟 μ x ∈ G.lie := by
    intro μ x
    -- On retained bonds the first endpoint gives access to the whole averaging box.
    by_cases hx : x ∈ SequenceOperators.bondsOf (T.A.ef ⁻¹' T.zA Yc σ) μ
    · obtain ⟨y, rfl⟩ : ∃ y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1),
          y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) = x :=
        (Site.castEquiv (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)).surjective x
      exact ((hmove μ y hx.1).real hreal).1
    -- On the other bonds the average vanishes by its support property.
    · rw [T.averagedField_apply_eq_zero 𝔟 hx]
      exact G.zero_mem_lie
  exact ⟨hY, T.exists_val_eq_averagedField Yc σ s 𝔟 fun μ x ↦ G.lie_subset_lieC (hY μ x)⟩

end WilsonLoop.TwoRunStep

end CoreLean
