module

public import CoreLean.WilsonLoop.Core.TwoRunSequence
public import CoreLean.WilsonLoop.Proof.MatchedHistoryLabels
public import CoreLean.WilsonLoop.Proof.MatchedHistoryWeight
public import CoreLean.WilsonLoop.Proof.RunDescent

/-!
# Descent regions of matched histories

## Main definitions

`RegionHistory.AgreeShifted` compares the regions of the two runs at shared scales,
with no region at the extra step of run B.

## Main statements

* `CubeSystem.MarksAgreeShifted.descentSites_succ` identifies the surviving sites under blocking.
* `CubeSystem.MarksAgreeShifted.agreeShifted_descentRegions` applies this to arbitrary runs
  with trivial extra-step marks in run B.
* `RegionHistory.AgreeShifted.birthScale_blockPreimage` and
  `RegionHistory.AgreeShifted.historyVolume_blockPreimage` compare births and volumes.

## Implementation notes

A second-class treatment can erase the earlier region from the label. Read the step and
the first-class treatments from the marks instead. The trivial marks of the extra step come
from `ParameterConstants.TubeSetting.IsShift.exists_areMatched_isTrivialAtFirstStep`.

## References

[WL] `lem:matched-decomposition`, `eq:history-quantities`, `eq:young-old`.
Supplement `S-def:matched-terms`(i),(iii), `S-lem:matched-terms`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open CubeSystem Density

variable {C C' : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {hn' : n + 1 ≤ C'.k}

namespace CubeSystem

variable {𝔥 : C.HistorySlot n hn → HistoryMark}
  {𝔥' : C'.HistorySlot (n + 1) hn' → HistoryMark}

/-- At a shared step the mark over a site is the mark over its block
(Supplement `S-def:matched-terms`(i)). -/
theorem MarksAgreeShifted.markAt_succ (hC : C.IsShift C') (h : MarksAgreeShifted 𝔥 𝔥')
    {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (x : Site C'.size) :
    markAt 𝔥' (j + 1) x = markAt 𝔥 j (blockSite C.L C.size x) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hj)
  have hs := hC.isLift_s (hjn.trans hn) ((Nat.succ_le_succ hjn).trans hn')
  rw [markAt_succ_of_lt (Nat.succ_lt_succ hjn), markAt_succ_of_lt hjn, hs.cubeOf]
  exact h _ _ ⟨rfl, hs.sites_cubeEquiv _⟩

/-- The surviving sites of each shared step lift under blocking. First-class treatments
end descent in both runs at the same shared order (Supplement `S-def:matched-terms`(iii)). -/
theorem MarksAgreeShifted.descentSites_succ (hC : C.IsShift C') (h : MarksAgreeShifted 𝔥 𝔥')
    {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    descentSites 𝔥' (j + 1) = blockPreimage C.L C'.size (descentSites 𝔥 j) := by
  ext x
  simp only [mem_descentSites, mem_blockPreimage, mem_stepSites, mem_firstSites,
    h.markAt_succ hC hj hjn]
  refine and_congr_right fun _ ↦ ⟨fun hf i hi hin ↦ ?_, ?_⟩
  · have hfi := hf (i + 1) (Nat.succ_le_succ hi) (Nat.succ_le_succ hin)
    rwa [h.markAt_succ hC (hj.trans hi) hin] at hfi
  · rintro hf (_ | i) hi hin
    · omega
    have hji := Nat.le_of_succ_le_succ hi
    have hin' := Nat.le_of_succ_le_succ hin
    rw [h.markAt_succ hC (hj.trans hji) hin']
    exact hf i hji hin'

/-- No history descends from a trivial first step (Supplement `S-def:matched-terms`(i),(iii)). -/
theorem IsTrivialAtFirstStep.descentSites_one (h : IsTrivialAtFirstStep .trivial 𝔥) :
    descentSites 𝔥 1 = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  have hs := mem_stepSites.1 (mem_descentSites.1 hx).1
  have ht : markAt 𝔥 1 x = .trivial := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact markAt_succ_of_le le_rfl
    rw [markAt_succ_of_lt hn]
    exact h _ rfl
  simp [ht] at hs

end CubeSystem

/-- The large-field histories agree at shared scales, with no large fields at run B's
extra step ([WL] `lem:matched-decomposition`, Supplement `S-def:matched-terms`(iii)). -/
structure RegionHistory.AgreeShifted (R : RegionHistory C n)
    (R' : RegionHistory C' (n + 1)) : Prop where
  Z_one : R'.Z 1 = ∅
  Z_succ : ∀ j, 1 ≤ j → j ≤ n → R'.Z (j + 1) = blockPreimage C.L C'.size (R.Z j)

/-- The shifted marks and trivial extra step in Supplement `S-lem:matched-terms`
give agreement of the histories through relics ([WL] `eq:history-quantities`). -/
theorem CubeSystem.MarksAgreeShifted.agreeShifted_descentRegions
    {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
    {𝔇 : RunData C G} {𝔇' : RunData C' G} {ϱ : Density C G 0} {ϱ' : Density C' G 0}
    {f : ∀ i, (ϱ.term i).ComponentForm} {f' : ∀ i, (ϱ'.term i).ComponentForm}
    {a a' : ℕ → ℝ} {t : (𝔇.run f a n hn).Index} {t' : (𝔇'.run f' a' (n + 1) hn').Index}
    (hC : C.IsShift C') (h : MarksAgreeShifted (𝔇.runMarks f a n hn t)
      (𝔇'.runMarks f' a' (n + 1) hn' t'))
    (ht : IsTrivialAtFirstStep .trivial (𝔇'.runMarks f' a' (n + 1) hn' t')) :
    (𝔇.descentRegions f a n hn t).AgreeShifted (𝔇'.descentRegions f' a' (n + 1) hn' t') := by
  constructor
  · rw [𝔇'.descentRegions_Z _ _ _ _ _ (by omega)]
    exact ht.descentSites_one
  intro j hj hjn
  rw [𝔇'.descentRegions_Z _ _ _ _ _ (Nat.succ_le_succ hjn), 𝔇.descentRegions_Z _ _ _ _ _ hjn]
  exact h.descentSites_succ hC hj hjn

namespace RegionHistory.AgreeShifted

variable {R : RegionHistory C n} {R' : RegionHistory C' (n + 1)}

/-- Agreement also covers scale zero and the full torus above the final order.
This includes the birth of a nonempty set missed throughout the run ([WL] `eq:young-old`). -/
theorem Z_succ_all (h : R.AgreeShifted R') (j : ℕ) :
    R'.Z (j + 1) = blockPreimage C.L C'.size (R.Z j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_add, h.Z_one, R.Z_zero, blockPreimage_empty]
  rcases le_or_gt j n with hjn | hjn
  · exact h.Z_succ j hj hjn
  rw [R'.Z_of_lt _ (Nat.succ_lt_succ hjn), R.Z_of_lt _ hjn, blockPreimage_univ]

/-- Birth of a nonempty set occurs at the same shared scale, numbered one higher in run B
(Supplement `S-def:matched-terms`(iii), [WL] `eq:young-old`). -/
theorem birthScale_blockPreimage (h : R.AgreeShifted R') (hC : C.IsShift C')
    {X : Finset (Site C.size)} (hX : X.Nonempty) :
    R'.birthScale (blockPreimage C.L C'.size X) = R.birthScale X + 1 := by
  have hX' := (blockPreimage_nonempty hC.size_eq.symm C.odd_L).2 hX
  have hle (j : ℕ) : R'.birthScale (blockPreimage C.L C'.size X) ≤ j + 1 ↔
      R.birthScale X ≤ j := by
    rw [← nonempty_inter_Z_iff hX', ← nonempty_inter_Z_iff hX, h.Z_succ_all,
      ← blockPreimage_inter, blockPreimage_nonempty hC.size_eq.symm C.odd_L]
  refine le_antisymm ((hle _).2 le_rfl) ?_
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.one_le_iff_ne_zero.1 (one_le_birthScale (R := R') hX'))
  rw [hj]
  exact Nat.succ_le_succ ((hle j).1 hj.le)

/-- Blocking preserves the history volume of every set, counting predecessors through relics
([WL] `eq:history-quantities`). -/
theorem historyVolume_blockPreimage (h : R.AgreeShifted R') (hC : C.IsShift C')
    (X : Finset (Site C.size)) :
    R'.historyVolume (blockPreimage C.L C'.size X) = R.historyVolume X := by
  rw [R'.historyVolume_eq_sum_range_succ, historyVolume]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [h.Z_succ_all, ← blockPreimage_inter, hC.pointCount_succ_blockPreimage, hC.L_eq]

end RegionHistory.AgreeShifted

end CoreLean.WilsonLoop
