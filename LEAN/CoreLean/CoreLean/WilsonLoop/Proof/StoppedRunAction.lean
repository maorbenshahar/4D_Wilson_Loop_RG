module

public import CoreLean.WilsonLoop.Proof.StoppedActionData
public import CoreLean.WilsonLoop.Proof.StoppedCounterterms
public import CoreLean.WilsonLoop.Proof.StoppedDensityRate
import CoreLean.WilsonLoop.Proof.StoppedLayers

/-!
# Action cancellation for the densities of two stopped runs

## Main definitions

* `DensityCouplings.lateAction` combines the negative Wilson action at order `n`
  with the action counterterms of orders `l + 1` through `n`.

## Main statements

* `ZeroCouplingSetting.WLConstruction.IsRunDensities.lateAction_eq` reduces this expression
  for a term with empty large-field region at `l` to the negative action times the running
  inverse square at `l`.
* `StoppingTerms.Matching.PreservesHistory.empty_before_youngDepth` gives the two empty
  regions for a young pair, including the all-small-field pair.

## Implementation notes

The common order `l = K - H` is computed with the interval length of run A. Apply the
action identity to each representative of the matched histories at `K, n, l` in run A
and `K + 1, n + 1, l + 1` in run B. The shift includes the extra order of run B among
the unit cutoffs. Each identity holds on the run's own configuration space, before
taking real parts in the estimate of the difference.

## References

* Supplement `def:matched-terms`(iii), `lem:matched-terms`, `prop:two-run-stopping`,
  `eq:stopped-density`.
* [WL] `eq:position-coupling`, `eq:regular-part`, `thm:densities`, `def:construction`,
  `eq:history-factor`, `eq:young-old`.
* Core `eq:coupling-defect`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

namespace DensityCouplings

variable {N : ℕ} {C : CubeSystem} (D : DensityCouplings N C)
  (φ : ℕ → Site C.size → ℝ) (l n : ℕ) (U : Config N C.size)

/-- The action contribution in Supplement `prop:two-run-stopping`. The counterterms
through `l` remain with the centred regular terms of [WL] `eq:regular-part`. -/
def lateAction : ℂ :=
  -weightedAction (invCouplingSq D.coupling φ n) U -
    ∑ j ∈ Ico l n, ((D.β (j + 1) + D.βc (j + 1) : ℝ) : ℂ) *
      weightedAction (φ (j + 1)) U

/-- In Supplement `eq:stopped-density`, the step indexed by `j` uses both coefficients
and the cutoff of order `j + 1` in [WL] `eq:regular-part`. -/
theorem lateAction_def :
    D.lateAction φ l n U =
      -weightedAction (invCouplingSq D.coupling φ n) U -
        ∑ j ∈ Ico l n, ((D.β (j + 1) + D.βc (j + 1) : ℝ) : ℂ) *
          weightedAction (φ (j + 1)) U :=
  rfl

end DensityCouplings

namespace ZeroCouplingSetting.WLConstruction

variable
  {N L : ℕ} [NeZero N] [NeZero L] {G : GaugeGroup N} [CompactSpace G.carrier]
  {P : ZeroCouplingSetting G L} {T : TermConstants} {w : P.WLConstruction T}
  {g : ℝ} {hg : 0 < g} {hle : g ≤ w.rg.constants.γ₀} {mT q K n : ℕ}
  {hk : n + w.rg.stoppingIndex g q ≤ K} {K₀ : DensityConstructionConstants}
  {𝔇 : RunData (w.levelTubeSetting hg hle K q mT n hk).cubeSystem G}
  {𝒮 : DensitySpaces N (w.levelTubeSetting hg hle K q mT n hk).cubeSystem}
  {D : DensityCouplings N (w.levelTubeSetting hg hle K q mT n hk).cubeSystem}

local notation "S₀" => w.levelTubeSetting hg hle K q mT n hk
local notation "ρ₀" => ParameterConstants.TubeSetting.historyDensity S₀ 𝔇
  (w.flowCoeff hg hle K) (w.rg.invSq K g) n le_rfl

/-- The cancellation in Supplement `prop:two-run-stopping` for a term of the run density.
The run density data are assumed here (expected from [WL] `thm:densities`(ii) and
`def:construction`). Emptiness at `l` suffices for the term's own cutoffs, and the flow
makes every later defect in `eq:history-factor` vanish. -/
theorem IsRunDensities.lateAction_eq
    (h : w.IsRunDensities K₀ S₀ 𝔇 𝒮 (w.rg.invSq K g) D)
    (i : (ρ₀).Index) {l : ℕ} (hl : l ≤ n) (hZ : ((ρ₀).term i).label.Z l = ∅)
    (U : Config N (S₀).cubeSystem.size) :
    D.lateAction ((ρ₀).term i).action.cutoff l n U =
      -(w.rg.invSq K g l : ℂ) * action U := by
  obtain ⟨hz, hg', hφ⟩ := h.stopped_action_data
  rw [DensityCouplings.lateAction_def, D.neg_action_sub_counterterms hl (hφ i l hl hZ)
    (fun j hj ↦ hz j (mem_Ico.mp hj).2), hg' l hl]

end ZeroCouplingSetting.WLConstruction

/-- In Supplement `prop:two-run-stopping`, a pair young in the sense of [WL] `eq:young-old`
has empty large-field regions at the common cut, at orders `l` and `l + 1` respectively.
A history-preserving matching on shifted grids is assumed here (expected from Supplement
`def:matched-terms`(iii) and `lem:matched-terms`). -/
theorem StoppingTerms.Matching.PreservesHistory.empty_before_youngDepth
    {W W' : ℂ} {L n l j K : ℕ} {A : StoppingTerms W L n} {B : StoppingTerms W' L (n + 1)}
    {M : A.Matching B} {H : A.ComponentHistory} {J : B.ComponentHistory}
    (hM : M.PreservesHistory H J) (hC : A.cubeSystem.IsShift B.cubeSystem)
    (S : ComparisonScales) (hK : n + j = K) (hl : l + S.intervalLength K = K)
    (hj : 4 * (j + 1) ≤ S.intervalLength K)
    {i : A.expansion.Index} (hy : H.IsYoung (n - S.youngDepth K) i) :
    l ≤ n ∧ (A.label i).Z l = ∅ ∧ (B.label (M i)).Z (l + 1) = ∅ := by
  have hlt : l < n - S.youngDepth K := by
    rw [S.youngDepth_eq]
    omega
  have hln := hlt.le.trans (Nat.sub_le _ _)
  have hy' := (hM.isYoung_succ_iff hC _ i).mpr hy
  exact ⟨hln, hy.Z_eq_empty hlt hln,
    hy'.Z_eq_empty (Nat.succ_lt_succ hlt) (Nat.succ_le_succ hln)⟩

end CoreLean.WilsonLoop
