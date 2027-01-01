module

public import CoreLean.WilsonLoop.Proof.HistoryKeyedTerms
public import CoreLean.WilsonLoop.Proof.HistoryWeight

/-!
# The bound of the dressed loops on a history fibre

[WL] `lem:term-bound` bounds the dressed loop of a term by `e^B ∏_X e^{C_w P(X)}`, with the history
volumes `P(X)` of `eq:history-quantities` continued through the retained components of the second
class.  For the terms of a run grouped by label and history
(`ParameterConstants.TubeSetting.historyStoppingTerms`) this file proves that the bound holds if
and only if the carried loop of every term of the density, divided by the normalisation, is at most
`e^B e^{C_w P}` on the support of the term, where `P` is the total history volume by descent.

## Main statements

* `RegionHistory.prod_exp_historyVolume_largeComponents`: `∏_X e^{b P(X)} = e^{b P}`, over the
  components of the last region of a label, for the volumes of a history with the same last region.
* `ParameterConstants.TubeSetting.volume_descentHistory_of_historyKeyOf_eq`: the volumes by descent
  at the key of a term of the density are those of its history.
* `ParameterConstants.TubeSetting.prod_exp_volume_descentHistory`: `∏_X e^{b P(X)} = e^{b P}` at
  the key of a term of the density.
* `ParameterConstants.TubeSetting.dressedLoopBoundWith_historyStoppingTerms_iff`: the bound of the
  grouped terms in terms of the carried loops.

## Implementation notes

The label and the history by descent have the same region at the last order only.  At the earlier
orders the history also contains the regions continued through the second class, so the total volume
is that of the history and not that of the label.

The equivalence is a statement about one run: a bound of the carried loops with a number `B`
independent of the run is not proved here.

## References

* [WL] `thm:stopping-identity`, `eq:history-quantities`, `eq:attached-weight`, `lem:term-bound`,
  `eq:term-bound`.
* Supplement `S-def:matched-terms`(iii).
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal

namespace CoreLean.WilsonLoop

/-- **`∏_X e^{b P(X)} = e^{b P}` for the volumes of a history** ([WL] `eq:history-quantities`,
`eq:attached-weight`): the product over the components `X` of the last region of a label, with the
volumes `P(X)` of a history whose last region is the same, and its total volume `P`.  The regions at
the earlier orders may differ. -/
theorem RegionHistory.prod_exp_historyVolume_largeComponents {C : CubeSystem} {n : ℕ}
    (R : RegionHistory C n) (ℓ : Label C n) (h : ℓ.Z n = R.Z n) (b : ℝ) :
    (∏ X : ℓ.largeComponents, Real.exp (b * R.historyVolume ((C.pi n ℓ.ord_le).unionSites X.1))) =
      Real.exp (b * R.historyVolume Finset.univ) := by
  rw [← Real.exp_sum, ← mul_sum, ← R.historyVolume_Z,
    ← R.sum_historyVolume_largeComponents ℓ h, Nat.cast_sum]
  exact congrArg (fun t ↦ Real.exp (b * t)) (sum_coe_sort ℓ.largeComponents fun X ↦
    (R.historyVolume ((C.pi n ℓ.ord_le).unionSites X) : ℝ))

namespace ParameterConstants.TubeSetting

variable {N : ℕ} {G : GaugeGroup N}
variable [CompactSpace G.carrier] [NeZero N] {L : ℕ} {PC : ParameterConstants L}
  (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
  (W : GField G (S.cubeSystem.cellNum 0) → ℂ) (hW : Measurable W)
  (n : ℕ) (hn : n ≤ S.k) (κ : ℂ)
variable (hfin : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞)
  (hB : ∃ B, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B)
  (D : S.StoppingTermsData 𝔇 β x W hW n hn κ)

variable {n hn} in
/-- The volumes by descent at a key are those of the history of every term `i` of the density with
this key ([WL] `eq:history-quantities`, Supplement `S-def:matched-terms`(iii)). -/
theorem volume_descentHistory_of_historyKeyOf_eq
    {k : (S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).expansion.Index}
    {i : (S.historyDensity 𝔇 β x n hn).Index}
    (hk : (S.historyDensity 𝔇 β x n hn).historyKeyOf hn (S.descentRegions 𝔇 β x n hn) i = k)
    (X : (S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).Component k) :
    (S.descentHistory 𝔇 β x W hW n hn κ hfin hB D).volume k X =
      (S.descentRegions 𝔇 β x n hn i).historyVolume X.sites := by
  subst hk
  exact congrArg HistoryCounts.volume ((S.historyDensity 𝔇 β x n hn).historyKey_counts hn
    ((S.historyDensity 𝔇 β x n hn).labelOf i) (S.descentRegions 𝔇 β x n hn i) X.2)

variable {n hn} in
/-- **The attached weights at the key of a term** ([WL] `eq:attached-weight`): the product of
`e^{b P(X)}` over the components of a key, with the volumes by descent, is `e^{b P}` with the total
volume `P` of the history by descent of every term `i` of the density with this key. -/
theorem prod_exp_volume_descentHistory
    {k : (S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).expansion.Index}
    {i : (S.historyDensity 𝔇 β x n hn).Index}
    (hk : (S.historyDensity 𝔇 β x n hn).historyKeyOf hn (S.descentRegions 𝔇 β x n hn) i = k)
    (b : ℝ) :
    ∏ X, Real.exp (b * (S.descentHistory 𝔇 β x W hW n hn κ hfin hB D).volume k X) =
      Real.exp (b * (S.descentRegions 𝔇 β x n hn i).historyVolume univ) := by
  simp only [S.volume_descentHistory_of_historyKeyOf_eq 𝔇 β x W hW κ hfin hB D hk]
  subst hk
  exact (S.descentRegions 𝔇 β x n hn i).prod_exp_historyVolume_largeComponents
    ((S.historyDensity 𝔇 β x n hn).term i).label (S.descentRegions_Z_last 𝔇 β x n hn i).symm b

/-- **The bound `eq:term-bound` on the terms with histories, term by term of the density** ([WL]
`lem:term-bound`, `thm:stopping-identity`): the dressed loops of the terms of a run grouped by label
and history are at most `e^B ∏_X e^{C_w P(X)}` on the support, with the volumes by descent, if and
only if `C_w ≥ 0` and on the support of every term `i` of the density the carried loop divided by
`κ` is at most `e^B e^{C_w P}`, with the total volume `P` of the history of `i` by descent.

The key of `ℓ₀` is a key even if no term of the density has it; then it has no fields, and the bound
says nothing there. -/
theorem dressedLoopBoundWith_historyStoppingTerms_iff {B Cw : ℝ} :
    (S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).DressedLoopBoundWith
      (S.descentHistory 𝔇 β x W hW n hn κ hfin hB D).volume B Cw ↔
      0 ≤ Cw ∧ ∀ i y, ((S.historyDensity 𝔇 β x n hn).term i).integrand y ≠ 0 →
        ‖S.carriedLoop 𝔇 β x W hW n hn i y / κ‖ ≤
          Real.exp B *
            Real.exp (Cw * (S.descentRegions 𝔇 β x n hn i).historyVolume Finset.univ) := by
  refine ⟨fun h ↦ ⟨h.weightConstant_nonneg, fun i y hy ↦ ?_⟩,
    fun h ↦ ⟨fun k ⟨⟨i, hi⟩, y⟩ hy ↦ ?_, h.1⟩⟩
  · -- the field `y` of the term `i` is a field of the group of its key
    rw [← S.prod_exp_volume_descentHistory 𝔇 β x W hW κ hfin hB D rfl Cw]
    exact h.norm_dressedLoop_le _ ⟨⟨i, rfl⟩, y⟩ hy
  · -- a field of the group of a key is a field of one of its terms
    rw [S.prod_exp_volume_descentHistory 𝔇 β x W hW κ hfin hB D hi Cw]
    exact h.2 i y hy

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
