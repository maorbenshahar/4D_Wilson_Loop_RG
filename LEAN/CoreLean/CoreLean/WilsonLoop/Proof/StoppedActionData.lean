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

* `Label.innerΛ_eq_univ_of_Z_eq_empty` gives the full torus as the inner region
  at every order through `l` if there are no large fields at `l`.
* `Label.AreCutoffs.eq_one_of_Z_eq_empty` gives unit cutoffs through any order `l`
  with no large fields, allowing large fields at later orders.
* `CoreTerm.IsDensityTerm.cutoff_eq_one_of_Z_eq_empty` applies this cutoff identity
  to any term satisfying Core `def:density`.
* `IsRunDensities.couplingDefect_eq_zero` gives vanishing defects at each step `j < n`.
* `IsRunDensities.inv_coupling_sq_eq_invSq` identifies the inverse squares of the
  couplings with the flow at each order `j ≤ n`.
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

/-- In Supplement `prop:two-run-stopping`, if there are no large fields at order `l`,
the inner region of Core `def:density`(i) is the full torus at every order `j ≤ l`. -/
theorem Label.innerΛ_eq_univ_of_Z_eq_empty {C : CubeSystem} {n l j : ℕ}
    {ℓ : Label C n} {hj : j ≤ C.k} (hZ : ℓ.Z l = ∅) (hjl : j ≤ l) :
    ℓ.innerΛ j hj = univ := by
  rw [Label.innerΛ, Label.Λ_eq_univ_of_Z_eq_empty hZ hjl, CubeGrid.shrinkSites,
    inner_univ, Cubes.shrink_univ, CubeGrid.unionSites_univ]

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
  rw [Label.innerΛ_eq_univ_of_Z_eq_empty hZ hjl]
  exact mem_univ x

/-- In Supplement `prop:two-run-stopping`, a term of Core `def:density`(i) with no
large fields at order `l` has unit cutoffs at all positive orders through `l`. -/
theorem CoreTerm.IsDensityTerm.cutoff_eq_one_of_Z_eq_empty
    {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {C : CubeSystem} {t : CoreTerm C G n} {c : DensityConstants C G}
    {D : DensityCouplings N C} {Sp : DensitySpaces N C} (ht : t.IsDensityTerm c D Sp)
    {l : ℕ} (hl : l ≤ n) (hZ : t.label.Z l = ∅) :
    ∀ j ∈ range l, t.action.cutoff (j + 1) = 1 :=
  ht.cutoff.eq_one_of_Z_eq_empty hl hZ

/-- The cutoff identity of Supplement `prop:two-run-stopping` under the original
history density hypothesis. At positive orders the concrete history does not satisfy
this hypothesis. Use the terms of a Core run for [WL] `thm:densities`(ii). -/
theorem ParameterConstants.TubeSetting.IsHistoryDensities.cutoff_eq_one_of_Z_eq_empty
    {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
    {𝒮 : DensitySpaces N S.cubeSystem} {K₉ ℓr : ℝ} {β₁ βc : ℕ → (ℕ → ℝ) → ℝ}
    {x : ℕ → ℝ} {D : DensityCouplings N S.cubeSystem}
    (h : S.IsHistoryDensities 𝔇 𝒮 K₉ ℓr β₁ βc x D) {n : ℕ} {hn : n ≤ S.k}
    (i : (S.historyDensity 𝔇 (β₁ + βc) x n hn).Index) {l : ℕ} (hl : l ≤ n)
    (hZ : ((S.historyDensity 𝔇 (β₁ + βc) x n hn).term i).label.Z l = ∅) :
    ∀ j ∈ range l, ((S.historyDensity 𝔇 (β₁ + βc) x n hn).term i).action.cutoff (j + 1) = 1 :=
  ((h.isDensity n hn).term i).cutoff_eq_one_of_Z_eq_empty hl hZ

namespace ZeroCouplingSetting.WLConstruction

variable
  {N L : ℕ} [NeZero N] [NeZero L] {G : GaugeGroup N} [CompactSpace G.carrier]
  {P : ZeroCouplingSetting G L} {T : TermConstants} {w : P.WLConstruction T}
  {g : ℝ} {hg : 0 < g} {hle : g ≤ w.rg.constants.γ₀} {mT q K n : ℕ}
  {hk : n + w.rg.stoppingIndex g q ≤ K} {K₀ : DensityConstructionConstants}
  {𝔇 : RunData (w.levelTubeSetting hg hle K q mT n hk).cubeSystem G}
  {𝒮 : DensitySpaces N (w.levelTubeSetting hg hle K q mT n hk).cubeSystem}
  {D : DensityCouplings N (w.levelTubeSetting hg hle K q mT n hk).cubeSystem}

/-- Along the flow with the coefficients of [WL] `eq:beta-definition`, the defect
of Core `eq:coupling-defect` in [WL] `eq:history-factor` vanishes at every step. -/
theorem IsRunDensities.couplingDefect_eq_zero
    (h : w.IsRunDensities K₀ (w.levelTubeSetting hg hle K q mT n hk) 𝔇 𝒮
      (w.rg.invSq K g) D) :
    ∀ j < n, D.couplingDefect j = 0 := by
  intro j hj
  have hx := isHistory_levelTubeSetting (hg := hg) (hle := hle) (mT := mT) hk
  rw [← h.isHistoryDensities.historyCoeff_eq_couplingDefect hx hj]
  have hjK := hj.trans_le ((Nat.le_add_right n _).trans hk)
  exact historyCoeff_flowCoeff_eq_zero (w := w) (hg := hg) (hle := hle) hjK

/-- The inverse squares of the couplings of the run density agree with the flow
through order `n`, including the last order in Supplement `eq:stopped-density`. -/
theorem IsRunDensities.inv_coupling_sq_eq_invSq
    (h : w.IsRunDensities K₀ (w.levelTubeSetting hg hle K q mT n hk) 𝔇 𝒮
      (w.rg.invSq K g) D) :
    ∀ j ≤ n, (D.coupling j ^ 2)⁻¹ = w.rg.invSq K g j := by
  intro j hj
  have hx := isHistory_levelTubeSetting (hg := hg) (hle := hle) (mT := mT) hk
  rw [h.isHistoryDensities.coupling_eq, ← zpow_neg_two_eq_inv_sq]
  exact ParameterConstants.TubeSetting.parameterSystem_coupling_zpow _ _ (hx.pos hj).le

/-- The data for the action cancellation in Supplement `eq:stopped-density` at order
`n ≤ K - j_q`. The run density hypothesis is assumed here (expected from [WL]
`thm:densities`(ii), `lem:infinite-volume`(i)). The defects vanish, the inverse
squares agree with the flow through `n`, and in each term the cutoffs are one
through any order with empty large-field region. -/
theorem IsRunDensities.stopped_action_data
    (h : w.IsRunDensities K₀ (w.levelTubeSetting hg hle K q mT n hk) 𝔇 𝒮
      (w.rg.invSq K g) D) :
    (∀ j < n, D.couplingDefect j = 0) ∧
    (∀ j ≤ n, (D.coupling j ^ 2)⁻¹ = w.rg.invSq K g j) ∧
    ∀ i : ((w.levelTubeSetting hg hle K q mT n hk).historyDensity 𝔇
        (w.flowCoeff hg hle K) (w.rg.invSq K g) n le_rfl).Index,
      ∀ l ≤ n, (((w.levelTubeSetting hg hle K q mT n hk).historyDensity 𝔇
        (w.flowCoeff hg hle K) (w.rg.invSq K g) n le_rfl).term i).label.Z l = ∅ →
        ∀ j ∈ range l, (((w.levelTubeSetting hg hle K q mT n hk).historyDensity 𝔇
          (w.flowCoeff hg hle K) (w.rg.invSq K g) n le_rfl).term i).action.cutoff (j + 1) = 1 :=
  ⟨h.couplingDefect_eq_zero, h.inv_coupling_sq_eq_invSq,
    fun i _ hl ↦ h.isHistoryDensities.cutoff_eq_one_of_Z_eq_empty (hn := le_rfl) i hl⟩

end ZeroCouplingSetting.WLConstruction

end CoreLean.WilsonLoop
