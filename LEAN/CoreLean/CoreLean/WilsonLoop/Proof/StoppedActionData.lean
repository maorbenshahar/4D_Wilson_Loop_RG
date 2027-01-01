module

public import CoreLean.WilsonLoop.Proof.StoppingRuns
import CoreLean.WilsonLoop.Core.GridTestsSymm
import CoreLean.WilsonLoop.Core.LabelNoLargeFieldsAt

/-!
# Cutoffs and couplings for the action at the stopping order

The proof of Supplement `prop:two-run-stopping` cancels the action counterterms above
a common order against the position-dependent coupling. The remaining coefficient is
`-g_l⁻²` at order `l` in run A and uses order `l + 1` in run B. This file supplies the
data for that cancellation in each run.

## Main statements

* `Label.AreCutoffs.eq_one_of_Z_eq_empty` gives unit cutoffs through any order `l`
  with no large fields, allowing large fields at later orders.
* `ZeroCouplingSetting.WLConstruction.IsRunDensities.stopped_action_data` gives the
  vanishing coupling defects, the running inverse squares and the cutoffs of each
  term of the density at any order up to the stopping step.

## Implementation notes

The history factor is indexed by the step from `j` to `j + 1`. Thus at order `n` the
defect vanishes for `j < n`, while the coupling identity includes `j = n`. The data at
`n = K - j_q` are available from `HasDensities.forallStoppingRuns_exists_isRunDensities`.
For a young pair, `ComponentHistory.IsYoung.Z_eq_empty` applies before the birth
threshold, shifted by one in run B by `PreservesHistory.isYoung_succ_iff`.

## References

* Supplement `prop:two-run-stopping`, `eq:stopped-density`.
* [WL] `eq:beta-definition`, `eq:history-factor`, `eq:young-old`.
* Core `def:density`(i), `eq:coupling-defect`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

/-- In Supplement `prop:two-run-stopping`, the absence of large fields at order `l`
makes every cutoff of orders `1, …, l` identically one by Core `def:density`(i).
No condition on the large-field regions after `l` is needed. -/
theorem Label.AreCutoffs.eq_one_of_Z_eq_empty {C : CubeSystem} {n l : ℕ}
    {ℓ : Label C n} {φ : ℕ → Site C.size → ℝ} (hφ : ℓ.AreCutoffs φ)
    (hl : l ≤ n) (hZ : ℓ.Z l = ∅) :
    ∀ j ∈ range l, φ (j + 1) = 1 := by
  intro j hj
  have hjl : j + 1 ≤ l := mem_range.mp hj
  have hjn := hjl.trans hl
  funext x
  apply (hφ (j + 1) (hjn.trans ℓ.ord_le) (Nat.succ_pos j) hjn).eq_one
  rw [Label.innerΛ, Label.Λ_eq_univ_of_Z_eq_empty hZ hjl, CubeGrid.shrinkSites,
    inner_univ, Cubes.shrink_univ, CubeGrid.unionSites_univ]
  exact mem_univ x

namespace ZeroCouplingSetting.WLConstruction

/-- The data for the action cancellation in Supplement `eq:stopped-density` at order
`n ≤ K - j_q`. The run density hypothesis is assumed here (expected from [WL]
`thm:densities`(ii), `lem:infinite-volume`(i)). With the given coefficients of
`eq:beta-definition`, the flow makes each defect of Core `eq:coupling-defect` vanish
by [WL] `eq:history-factor`.
The inverse squares agree with the flow through `n`, and in each term the cutoffs are
one through any order with empty large-field region. -/
theorem IsRunDensities.stopped_action_data
    {N L : ℕ} [NeZero N] [NeZero L] {G : GaugeGroup N} [CompactSpace G.carrier]
    {P : ZeroCouplingSetting G L} {T : TermConstants} {w : P.WLConstruction T}
    {g : ℝ} {hg : 0 < g} {hle : g ≤ w.rg.constants.γ₀} {mT q K n : ℕ}
    {hk : n + w.rg.stoppingIndex g q ≤ K} {K₀ : DensityConstructionConstants}
    {𝔇 : RunData (w.levelTubeSetting hg hle K q mT n hk).cubeSystem G}
    {𝒮 : DensitySpaces N (w.levelTubeSetting hg hle K q mT n hk).cubeSystem}
    {D : DensityCouplings N (w.levelTubeSetting hg hle K q mT n hk).cubeSystem}
    (h : w.IsRunDensities K₀ (w.levelTubeSetting hg hle K q mT n hk) 𝔇 𝒮
      (w.rg.invSq K g) D) :
    (∀ j < n, D.couplingDefect j = 0) ∧
    (∀ j ≤ n, (D.coupling j ^ 2)⁻¹ = w.rg.invSq K g j) ∧
    ∀ i : ((w.levelTubeSetting hg hle K q mT n hk).historyDensity 𝔇
        (w.flowCoeff hg hle K) (w.rg.invSq K g) n le_rfl).Index,
      ∀ l ≤ n, (((w.levelTubeSetting hg hle K q mT n hk).historyDensity 𝔇
        (w.flowCoeff hg hle K) (w.rg.invSq K g) n le_rfl).term i).label.Z l = ∅ →
        ∀ j ∈ range l, (((w.levelTubeSetting hg hle K q mT n hk).historyDensity 𝔇
          (w.flowCoeff hg hle K) (w.rg.invSq K g) n le_rfl).term i).action.cutoff (j + 1) = 1 := by
  have hx := isHistory_levelTubeSetting (hg := hg) (hle := hle) (mT := mT) hk
  have hD := h.isHistoryDensities
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [← hD.historyCoeff_eq_couplingDefect hx hj]
    have hjK := hj.trans_le ((Nat.le_add_right n _).trans hk)
    exact historyCoeff_flowCoeff_eq_zero (w := w) (hg := hg) (hle := hle) hjK
  · intro j hj
    rw [hD.coupling_eq, ← zpow_neg_two_eq_inv_sq]
    exact ParameterConstants.TubeSetting.parameterSystem_coupling_zpow _ _ (hx.pos hj).le
  · rw [flowCoeff_eq_add]
    intro i l hl hZ
    exact ((hD.isDensity n le_rfl).term i).cutoff.eq_one_of_Z_eq_empty hl hZ

end ZeroCouplingSetting.WLConstruction

end CoreLean.WilsonLoop
