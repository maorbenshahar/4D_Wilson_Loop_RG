module

public import CoreLean.WilsonLoop.Core.ComparisonBounds
public import CoreLean.WilsonLoop.Core.SupportLandauChart

/-!
# The moved form on a support decays away from the rows

For a family `φ` of forms on the fine lattice of upstream's sequences, which depends on the rows
`B`, one on each bond of the layers, `RetainedVariational.HasRowDecay` is the bound of
`prop:comparison`(ii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) for one move: at each
site `x` the left side of `eq:comparison` is at most `C ∑_{c'} e^{-δ d(y(x), c'_-)} ‖B(c')‖`, not
only `C ‖B‖_∞` as in `eq:background-bounds`.  This file proves it for the moved form of upstream's
moved minimiser on a support.

## Main definitions

* `CoreLean.RetainedVariational.HasRowDecay`: the bound for all rows of a complex polydisc.
* `HasRowDifferenceDecay`: the estimate between two arbitrary rows of the polydisc.

## Main statements

* `CoreLean.RetainedVariational.RetainedSupportedInnerBackgroundAt.hasRowDecay_movedForm`: the moved
  form of an inner background field decays.

## References

* Core, `prop:comparison`(ii), `eq:comparison`, `lem:support-moved-minimiser`,
  `thm:background-field`(iv).
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean.RetainedVariational

open Lattices SequenceIndex SequenceOperators PairConcrete WalkLocal SFBounds LatticeKappa
  WalkFamilies

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (G) in
/-- **A family of forms decays away from the rows** (Core, `prop:comparison`(ii), the first line of
`eq:comparison`): for all rows `B` with values in `𝔤^c` and `‖B‖_∞ ≤ r`, at each site `x` with the
point `y(x)` of its block, the left side of `eq:comparison` for `φ(B)` is at most
`C ∑_{c'} e^{-δ d(y(x), c'_-)} ‖B(c')‖`. -/
def HasRowDecay (U : Config N (SequenceAverages.N0 S)) (δ C r : ℝ)
    (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)) : Prop :=
  ∀ B ∈ rowPolydiscC G (LBond S) r, ∀ x,
    siteFieldSize U (φ B) x ≤ C * retainedComparisonMoment S δ Finset.univ B (blockPoint x)

/-- The bound persists on a smaller polydisc. -/
theorem HasRowDecay.mono {U : Config N (SequenceAverages.N0 S)} {δ C r r' : ℝ}
    {φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)} (h : HasRowDecay G U δ C r φ)
    (hr : r' ≤ r) : HasRowDecay G U δ C r' φ :=
  fun B hB ↦ h B ⟨hB.1, hB.2.trans hr⟩

variable (G) in
/-- The segment estimate of Core `thm:background-field`(iv), `lem:stage-frame` (c).
Only the difference of the two sets of rows enters the moment. -/
def HasRowDifferenceDecay (U : Config N (SequenceAverages.N0 S)) (δ C r : ℝ)
    (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)) : Prop :=
  ∀ B ∈ rowPolydiscC G (LBond S) r, ∀ P ∈ rowPolydiscC G (LBond S) r, ∀ x,
    siteFieldSize U (φ B - φ P) x ≤
      C * retainedComparisonMoment S δ Finset.univ (B - P) (blockPoint x)

namespace HasRowDifferenceDecay

variable {U : Config N (SequenceAverages.N0 S)} {δ C r r' : ℝ}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}

/-- Restrict the two endpoints to a smaller polydisc. -/
theorem mono (h : HasRowDifferenceDecay G U δ C r φ) (hr : r' ≤ r) :
    HasRowDifferenceDecay G U δ C r' φ :=
  fun B hB P hP ↦ h B (rowPolydiscC_mono hr hB) P (rowPolydiscC_mono hr hP)

/-- Take the unmoved endpoint in the segment estimate of `prop:comparison`(ii). -/
theorem hasRowDecay (h : HasRowDifferenceDecay G U δ C r φ)
    (h₀ : 0 ≤ r → φ 0 = 0) : HasRowDecay G U δ C r φ := by
  intro B hB x
  have hr := (norm_nonneg B).trans hB.2
  simpa only [h₀ hr, sub_zero] using h B hB 0 (zero_mem_rowPolydiscC hr) x

end HasRowDifferenceDecay

/-- Integrate on the inner domain and include the explicit exterior rows, as in
Core `lem:support-moved-minimiser` and `lem:stage-frame` (c). The estimate holds at every
fine site, including the boundary of the support. -/
theorem RetainedSupportedInnerBackgroundAt.hasRowDifferenceDecay_movedForm [NeZero N]
    {hG : G.LieInput}
    {Ω : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {V₀ : LBond S → Matˣ} {D F₀} {r δ βb B₆ B₆' : ℝ}
    (h : RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ r δ βb B₆ B₆') (hU : IsGField G U)
    (hδ : 0 < δ) (hB₆ : 0 ≤ B₆) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hr1 : S.toContSeq.r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (W : Set (Site (SequenceAverages.N0 S))) (hΩ : S.IsWide Ω) :
    HasRowDifferenceDecay G U δ (2 * (B₆ + 48 * Real.exp (4 * δ))) r
      (retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀) := by
  intro B hB P hP x
  have key := retained_support_moved_segment hG W Ω hΩ U hU V₀ D F₀ hδ hB₆ hRM hr1 h P B
    hP.1 hB.1 hP.2 hB.2 Finset.univ (fun c hc ↦ absurd (Finset.mem_univ c) hc)
    (blockPoint x) x rfl
  simp only [blockPoint_coe, SmallFieldBlocks.sc_bc] at key
  rw [siteFieldSize, two_mul, add_mul]
  exact add_le_add key.1 key.2.1

/-- **The moved form on a support decays away from the rows** (Core, `lem:support-moved-minimiser`,
`prop:comparison`(ii) for the moves from `0` to `B`): the inner part by the decay of the derivative
of the inner background field, the exterior part directly.  This is upstream's comparison of two
moves, with the first at `0`. -/
theorem RetainedSupportedInnerBackgroundAt.hasRowDecay_movedForm [NeZero N] {hG : G.LieInput}
    {W : Set (Site (SequenceAverages.N0 S))} {Ω : Set (Tor (ellT S.L S.mT))} {hΩ : S.IsWide Ω}
    {U : Config N (SequenceAverages.N0 S)} {V₀ : LBond S → Matˣ} {D F₀} {r δ βb B₆ B₆' : ℝ}
    (h : RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ r δ βb B₆ B₆') (hU : IsGField G U)
    (hδ : 0 < δ) (hB₆ : 0 ≤ B₆) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hr1 : S.toContSeq.r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (h₀ : retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀ 0 = 0) :
    HasRowDecay G U δ (2 * (B₆ + 48 * Real.exp (4 * δ))) r
      (retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀) :=
  (h.hasRowDifferenceDecay_movedForm hU hδ hB₆ hRM hr1 W hΩ).hasRowDecay fun _ ↦ h₀

end CoreLean.RetainedVariational
