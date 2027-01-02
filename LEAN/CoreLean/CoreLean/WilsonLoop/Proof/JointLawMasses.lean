module

public import CoreLean.WilsonLoop.Proof.HistoryCoreRun
public import CoreLean.WilsonLoop.Proof.HistoryRunMassBound
public import CoreLean.WilsonLoop.Proof.RetainedHistoryKey

/-!
# Masses of labels with histories from equality of joint laws

## Main statements

* `MarkedDensity.SameJointLaw.sameHistoryMasses` selects a label and a history of regions
  when the step answers in the marks recover those regions.
* `TubeSetting.HasJointLaws.sameHistoryMasses` compares the concrete history measure with
  the selected run of the Core, with the histories by descent needed in [WL]
  `prop:large-field-weight`.

## Implementation notes

The test is constant one on the fields. Finiteness of the two total masses lets us recover
the masses from their real values. We test the step answers only through the current order.
Above it, every region history is extended by the whole torus.

## References

[WL] `thm:densities`, `eq:term-integral`, `eq:history-quantities`, `prop:large-field-weight`.
Core `thm:r-operation`, `eq:r-exponentiation`.
-/

public section

open scoped ENNReal

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N} {C : CubeSystem}

/-- The masses at a given label and history agree if both histories are read from the
step answers in the marks ([WL] `eq:history-quantities`) and the joint laws agree.
Several terms may have the same marks. -/
theorem MarkedDensity.SameJointLaw.sameHistoryMasses {hn : n ≤ C.k}
    {s s' : MarkedDensity C G n hn} [Finite s.density.Index] [Finite s'.density.Index]
    (h : s.SameJointLaw (fun _ _ ↦ 1) s' (fun _ _ ↦ 1))
    (hs : s.density.totalMass ≠ ∞) (hs' : s'.density.totalMass ≠ ∞)
    {R : s.density.Index → RegionHistory C n} {R' : s'.density.Index → RegionHistory C n}
    (hr : ∀ i j, j ≤ n → (R i).Z j = CubeSystem.stepSites (s.marks i) j)
    (hr' : ∀ i j, j ≤ n → (R' i).Z j = CubeSystem.stepSites (s'.marks i) j) :
    s.density.toDensityExpansion.SameHistoryMasses s'.density.toDensityExpansion R R' := by
  intro ℓ r
  let p : Label C n × (C.HistorySlot n hn → Density.HistoryMark) → Prop :=
    fun k ↦ k.1 = ℓ ∧ ∀ j ≤ n, CubeSystem.stepSites k.2 j = r.Z j
  have mass_eq (d : MarkedDensity C G n hn) (H : d.density.Index → RegionHistory C n)
      (hH : ∀ i j, j ≤ n → (H i).Z j = CubeSystem.stepSites (d.marks i) j) :
      ∑' i : {i // p (d.key i)}, (d.density.term i.1).mass =
        ∑' i : {i // ((d.density.term i).label, H i) = (ℓ, r)}, (d.density.term i.1).mass := by
    have hp (i) : p (d.key i) ↔ ((d.density.term i).label, H i) = (ℓ, r) := by
      rw [Prod.mk.injEq]
      refine and_congr Iff.rfl ⟨fun e ↦ RegionHistory.ext (funext fun j ↦ ?_), fun e j hj ↦ ?_⟩
      · rcases le_or_gt j n with hj | hj
        · exact (hH i j hj).trans (e j hj)
        · rw [RegionHistory.Z_of_lt _ _ hj, RegionHistory.Z_of_lt _ _ hj]
      · rw [← e]
        exact (hH i j hj).symm
    exact (Equiv.subtypeEquivRight hp).tsum_eq fun i ↦ (d.density.term i.1).mass
  exact (mass_eq s R hr).symm.trans <|
    (TermExpansion.SameKeyLaw.tsum_mass_eq h hs hs' p).trans (mass_eq s' R' hr')

namespace ParameterConstants.TubeSetting

variable [NeZero N] [CompactSpace G.carrier] {L : ℕ} {PC : ParameterConstants L}
  {S : PC.TubeSetting}

/-- For [WL] `prop:large-field-weight`, the concrete history and a Core run give equal
masses to each label with its history by descent (`eq:history-quantities`). The joint laws
are assumed here (expected from Core `thm:step-density`, `eq:r-exponentiation`), as is
finiteness of the concrete mass (see `totalMass_historyDensity_ne_top`). -/
theorem HasJointLaws.sameHistoryMasses {𝔇 : RunData S.cubeSystem G} {β : ℕ → (ℕ → ℝ) → ℝ}
    {x : ℕ → ℝ} {R : S.HistoryRun G} (h : S.HasJointLaws 𝔇 β x R) (n : ℕ) (hn : n ≤ S.k)
    (hfin : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞) :
    (S.historyDensity 𝔇 β x n hn).toDensityExpansion.SameHistoryMasses
      (R.density n hn).density.toDensityExpansion (S.descentRegions 𝔇 β x n hn)
      (R.descentRegions n hn) := by
  refine (h n hn).sameHistoryMasses hfin (R.totalMass_ne_top n hn) ?_ ?_
  · intro i j hj
    rw [S.descentRegions_Z 𝔇 β x n hn i hj]
    exact (𝔇.stepSites_retainedMarks _ _ n hn i hj).symm
  · exact fun i j hj ↦ R.run.descentRegions_Z_eq_stepSites_index n hn i j hj

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
