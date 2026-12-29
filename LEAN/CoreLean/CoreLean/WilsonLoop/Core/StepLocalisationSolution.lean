module

public import CoreLean.WilsonLoop.Core.CriticalBall
public import CoreLean.WilsonLoop.Core.ParameterFamilyAtOne
public import CoreLean.WilsonLoop.Core.StepSettingChart
public import CoreLean.RetainedDivergenceOperators

/-!
# The localisation field at parameters one

## Main statements

* `LocalisationChart.AtBackground.field_one` identifies the field of a chart at a background with
  the critical solution throughout the common ball, on complex Lie-valued inputs; on a step
  (`StepLocalisationChart.AtBackground`) the background is that of the step.

## Implementation notes

It is the case of the empty centre in `ParameterFamilies.field_one_eq_critical`, in the units of the
step.

## References

* Core `thm:critical`(iii), `lem:remainder-local`, `eq:parameter-step-field`.
* [WL] `sec:localisation-expansion` (a′).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  PartitionUnity MultiscaleAverages RetainedUnit RetainedVariational PairConcrete

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N}
  {S : Scales} {e n : ℕ} {hn : n ≤ S.k} {g : CubeGrid S.size}
  {E : Finset (Fin 4 × Site (S.cellNum n))} {hG : G.LieInput} {κ a₀ a : ℝ}
  {W : LocalisationWalkConstants L} {U : Config N S.size} {D : LocalisationChart S e hn g hG κ E}

local notation "Φ" => Quad.move (S := D.T) D.U D.v
local notation "rows" => D.T.localisationRows hG D.layer_eq E
local notation "Coarse" => Form1 N (S.cellNum n)

namespace LocalisationChart

variable (D) in
/-- The change of units cancels in the layer norm on complex Lie-valued inputs,
as in Core `prop:action-fluctuation`. -/
theorem layerNorm_rows_le
    {B : Coarse} (hb : ∀ μ x, B μ x ∈ G.lieC) :
    nearbyCriticalLayerNorm D.T (rows B) ≤ ‖B‖ := by
  apply Real.sSup_le _ (norm_nonneg _)
  rintro _ ⟨c, rfl⟩
  exact SeqDom.ac_mul_norm_localisationRows_le_of_mem_lieC hb c

/-- **Identification on the common ball** of Core `eq:parameter-step-field` and
`thm:critical`, for any chart at a background `U` (`LocalisationChart.AtBackground`) and a
critical ball at it, on any grid and with any selection of bonds. At parameters one the
subtraction of the value at zero disappears. This is `ParameterFamilies.field_one_eq_critical`
about the empty centre. -/
theorem AtBackground.field_one (hD : D.AtBackground W U) (hκ : 0 < κ)
    (A : CriticalBall D.T hG (Φ).U a₀ a) {ε : ℝ}
    (hr : Real.exp (112 * κ) * (Real.sqrt N * ε) ≤ D.c₁₂)
    {B : Coarse} (hb : ∀ μ x, B μ x ∈ G.lieC) (hB : ‖B‖ < min ε a) :
    D.field 1 B = Form1.cast D.size_eq.symm ((sp D.T.L D.T.k n : ℂ) •
      retainedCriticalSolution A.d (fun c ↦ rows B c.val)) := by
  have hmem : ∀ c, rows B c ∈ G.lieC := SeqDom.localisationRows_mem _ _ _ B
  have hJ : (Φ).J = current (aC D.T) hG (Φ).U := by
    rw [hD.quad]
    exact WalkLocal.retained_divergence_value_only_current _ _
  have hs : D.IsSmallData ∅ D.cells 1 (rows B) :=
    ⟨fun c _ ↦ hmem c, by
      rw [one_mul]
      refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ Real.sqrt N * ε) (Real.exp_pos _).le).trans hr
      refine le_trans ((retainedTripleSetLayerNorm_le _ _ _ (by positivity)).2 fun c ↦ ?_)
        (mul_le_mul_of_nonneg_left (hB.le.trans (min_le_left _ _)) (Real.sqrt_nonneg N))
      simpa only [rowsOf, retainedAverageLayerWeight, neg_neg, Real.rpow_one, one_mul] using
        SeqDom.ac_mul_norm_localisationRows_le hG D.layer_eq E B c.val⟩
  have hdef : D.IsDefinedAt ∅ D.cells 1 Φ :=
    ⟨D.centres.subset, fun _ _ ↦ by simpa using hκ,
      ⟨fun _ _ ↦ (G.lieCSubmodule hG).zero_mem, D.lie.2⟩, D.skew, D.adm.mono (Set.subset_univ _)⟩
  have h := ParameterFamilies.field_one_eq_critical hκ D.centres hdef hD.expands hJ
    (hD.radius.symm ▸ W.c₁₂_pos) hD.two_le_mT A hmem hs
    ((D.layerNorm_rows_le hb).trans (hB.le.trans (min_le_right _ _)))
  rw [← h, LocalisationChart.field, ParameterFamilies.field, LocalisationChart.solution,
    LocalisationChart.solution, map_zero]
  rfl

end LocalisationChart
end CoreLean.WilsonLoop
