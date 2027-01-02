module

public import CoreLean.WilsonLoop.Proof.HistoryCoreRun
public import CoreLean.WilsonLoop.Proof.HistoryRunMassBound
public import CoreLean.WilsonLoop.Proof.RetainedHistoryKey

/-!
# Masses of labels with histories from equality of joint laws

## Main statements

* `TermExpansion.SameKeyLaw.tsum_mass_eq` compares the masses selected by any key predicate.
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

/-- For finite expansions of finite total mass, equality of the laws of the constant
loop one gives equality of the sums of masses over any set of keys ([WL] `eq:term-integral`).
The two expansions may have different index and field spaces. -/
theorem TermExpansion.SameKeyLaw.tsum_mass_eq
    {V V' κ Ω : Type*} [MeasurableSpace V] [MeasurableSpace V'] [MeasurableSpace Ω]
    {𝔈 : TermExpansion V} {𝔈' : TermExpansion V'} [Finite 𝔈.Index] [Finite 𝔈'.Index]
    {k : 𝔈.Index → κ} {k' : 𝔈'.Index → κ}
    {obs : ∀ i, (𝔈.term i).Field → Ω} {obs' : ∀ i, (𝔈'.term i).Field → Ω}
    (h : 𝔈.SameKeyLaw k obs (fun _ _ ↦ 1) 𝔈' k' obs' (fun _ _ ↦ 1))
    (hfin : 𝔈.totalMass ≠ ∞) (hfin' : 𝔈'.totalMass ≠ ∞) (p : κ → Prop) :
    ∑' i : {i // p (k i)}, 𝔈.mass i.1 = ∑' i : {i // p (k' i)}, 𝔈'.mass i.1 := by
  have he := h p (fun _ _ ↦ 1) fun _ ↦ ⟨measurable_const, 1, by simp⟩
  rw [keyIntegral_one hfin, keyIntegral_one hfin', Complex.ofReal_inj] at he
  refine (ENNReal.toReal_eq_toReal_iff' ?_ ?_).mp he
  · exact ne_top_of_le_ne_top hfin (tsum_comp_le_tsum_of_injective Subtype.val_injective 𝔈.mass)
  · exact ne_top_of_le_ne_top hfin' (tsum_comp_le_tsum_of_injective Subtype.val_injective 𝔈'.mass)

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
