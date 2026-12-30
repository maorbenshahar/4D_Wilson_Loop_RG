module

public import CoreLean.WilsonLoop.Proof.CrossWrapping
public import CoreLean.WilsonLoop.Proof.InsertionTotalRun
public import CoreLean.WilsonLoop.Proof.RemainderSum

/-!
# The old sum and the cross groups of a run

## Main statements

* `oldSum_runBounds_le` bounds the old sum of the term without large-field regions.
* `tsum_crossGroups_runBounds_le` bounds the cross groups of one generation by the
  perimeter at production times the production bound per traversal.
* `tsum_crossWeight_runBounds_le` spends the spare size exponent on θ in `eq:cross-bound`.

## Implementation notes

The inputs for the two species are the traversal clauses at production with the current
supremum, as in `DressedLoopForm.HasSpeciesProduction.of_madeWeight`. We use the consequence
`2 ≤ min(ν_×, c_att) a_k / M` of [WL] `lem:stopping-index` and the smallness of `γ_q`.
Both decays scale by `L^{k-j}`, including when the loop distance is infinite.

## References

[WL] `lem:cross-wrapping`(ii)–(iii), `eq:species-sums`, `eq:old-sum`.
-/

@[expose] public section

open Finset
open scoped ENNReal Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {N L : ℕ} {G : GaugeGroup N} {PC : ParameterConstants L} {S : PC.TubeSetting}
  {Λ : ℝ} {c : DressedRunConstants Λ PC.A₁ PC.p₀} {x : ℕ → ℝ} {j₀ k : ℕ}
  {E : Ensemble (S.cubeSystem.cellNum j₀) G} {hj₀ : j₀ ≤ S.mT + S.k}
  {t : CoreTerm S.cubeSystem G k} {d : Fin E.loops.length → ℕ}
  {F : DressedLoopForm t (S.loopPath hj₀ E) (d := d)}

/-- The fine separation needed by `DressedLoopForm.crossProduction_le` in [WL]
`lem:cross-wrapping`(i). Refinement scales the minimum distance between lattice loops,
including when the minimum exceeds one coarse bond. -/
theorem mul_loopDist_le_dinf_loopPath (hj : j₀ ≤ S.mT + S.k)
    (E : Ensemble (S.cubeSystem.cellNum j₀) G) (i i' : Fin E.loops.length) (hne : i ≠ i')
    (p : Fin (S.loopPath hj E i).length) (q : Fin (S.loopPath hj E i').length) :
    (L : ℕ∞) ^ j₀ * E.loopDist ≤
      Blocks.dinf ((S.loopPath hj E i).get p).site ((S.loopPath hj E i').get q).site := by
  sorry

/-- The two numerical inputs to [WL] `lem:cross-wrapping`(ii) at step `k`. -/
structure SpeciesSumConditions (S : PC.TubeSetting) (c : DressedRunConstants Λ PC.A₁ PC.p₀)
    (x : ℕ → ℝ) (j₀ k : ℕ) : Prop where
  /-- Iterated [WL] `eq:rho-ratio` along the tube history, with `(1 + β₀)^6 ≤ 3`. -/
  rho_le : ∀ j ∈ Icc 1 k, c.params.rho ((S.parameterSystem x).coupling j) ≤
    3 ^ (k - j) * c.params.rho ((S.parameterSystem x).coupling k)
  /-- [WL] `lem:stopping-index` and `min(ν_×, c_att) L² (log γ_q⁻²)^r ≥ 2` for `k ≤ K'`. -/
  scale_le : 2 ≤ min c.remainder.νx c.catt * (L : ℝ) ^ (j₀ - k) / S.cubeSystem.M

/-- [WL] `lem:cross-wrapping`(iii), first assertion. The species inputs remain a debt
of the run until `lem:space-inclusion`(ii) bounds the current sizes by the recorded ones. -/
theorem oldSum_runBounds_le {π : ∀ i, UnitaryRep G (d i)} {a : ℂ} {hG : G.LieInput}
    (h : F.IsDressed π c.toDressedLoopConstants (S.runBounds c x E k) a hG)
    (hZ : t.label.NoLargeFields) (hk : k ≤ j₀)
    (hc : S.SpeciesSumConditions c x j₀ k)
    (hx : F.HasSpeciesProduction c.toDressedLoopConstants {W | F.IsCrossSpecies W}
      (fun j ↦ (S.runBounds c x E j).crossProductionBound))
    (hw : F.HasSpeciesProduction c.toDressedLoopConstants {W | F.IsWrappingSpecies W}
      (fun j ↦ (S.runBounds c x E j).wrapProductionBound)) :
    F.oldSum c.toDressedLoopConstants ≤
      ENNReal.ofReal ((c.Cc + 8 * c.CS') * c.params.rho ((S.parameterSystem x).coupling k)) := by
  obtain ⟨hρ, hs⟩ := hc
  let ρ (j : ℕ) := c.params.rho ((S.parameterSystem x).coupling j)
  have hρk : 0 ≤ ρ k := c.params.rho_nonneg _
  have bound (P : Set (TermGroup S.cubeSystem (S.loopPath hj₀ E) t.label.ord_le))
      (r : ℝ) (D : ℕ∞) (hr : 0 ≤ r) (hD : ∀ m : ℕ, D = m → 2 ≤ r * m)
      (hp : F.HasSpeciesProduction c.toDressedLoopConstants P
        (fun j ↦ 2 * c.CS' * ρ j * expDecay (r * (L : ℝ) ^ (k - j)) D)) (𝔫) :
      ∑' W, {W | W ∈ P ∧ 𝔫 ∈ W.2.traversalsAt (L ^ k)}.indicator
        (F.withoutTheta.stepWeight c.toDressedLoopConstants) W ≤
          ENNReal.ofReal (4 * c.CS' * ρ k) := by
    have hCS := c.CS'_nonneg
    exact (hp.tsum_species_le_of_decay hCS hρk hρ PC.three_le_L hD 𝔫).trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) (expDecay_le_one hr D)))
  refine h.oldSum_le hZ le_rfl c.Cc_nonneg c.CS'_nonneg hρk ?_ ?_
  · let r := c.remainder.νx * (L : ℝ) ^ (j₀ - k) / S.cubeSystem.M
    have hr : 2 ≤ r := hs.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity))
    refine bound {W | F.IsCrossSpecies W} r E.loopDist (by linarith) ?_ ?_
    · intro m hm
      have hm' := E.one_le_loopDist
      rw [hm] at hm'
      exact hr.trans (le_mul_of_one_le_right (by linarith) (by exact_mod_cast hm'))
    intro j hj m
    have he : r * (L : ℝ) ^ (k - j) =
        c.remainder.νx * (L : ℝ) ^ (j₀ - j) / S.cubeSystem.M := by
      rw [show j₀ - j = j₀ - k + (k - j) by omega, pow_add]
      unfold r
      ring
    simp only [he]
    exact hx j hj m
  · let r := c.catt / S.cubeSystem.M
    have h0 := c.catt_pos
    have hr : 0 ≤ r := div_nonneg h0.le (by positivity)
    refine bound {W | F.IsWrappingSpecies W} r (S.cubeSystem.cellNum k) hr ?_ ?_
    · intro m hm
      have hm' : S.cubeSystem.cellNum k = m := by exact_mod_cast hm
      rw [← hm', div_mul_eq_mul_div]
      have ha : (L : ℝ) ^ (j₀ - k) ≤ S.cubeSystem.cellNum k := by
        exact_mod_cast S.pow_sub_le_cellNum hj₀
      exact hs.trans (div_le_div_of_nonneg_right
        (mul_le_mul (min_le_right _ _) ha (by positivity) h0.le) (by positivity))
    intro j hj m
    have he : r * (L : ℝ) ^ (k - j) * S.cubeSystem.cellNum k =
        c.catt * S.cubeSystem.cellNum j / S.cubeSystem.M := by
      rw [S.cellNum_eq_cellNum_mul_pow hj (hk.trans hj₀), Nat.cast_mul, Nat.cast_pow]
      unfold r
      ring
    simp only [expDecay_natCast, he]
    exact hw j hj m

/-- [WL] `lem:cross-wrapping`(iii), second assertion, with `P_j = L^{j₀-j} P_q`.
The bound per traversal is `2 C_{S'} ρ_j exp(-ν_× d_j / M)`. -/
theorem tsum_crossGroups_runBounds_le {j : ℕ} (hj : j ≤ k) (hj' : j ≤ j₀)
    (hx : F.HasWeightedSpeciesProduction c.toDressedLoopConstants {W | F.IsCrossSpecies W}
      (fun i ↦ (S.runBounds c x E i).crossProductionBound)) :
    ∑' W, (F.crossGroups j).indicator (fun W ↦
      ENNReal.ofReal (Real.exp (F.θ W + c.ν * W.2.size)) * F.stepNorm W) W ≤
      ENNReal.ofReal (E.perimeterSum * (L : ℝ) ^ (j₀ - j) *
        (S.runBounds c x E j).crossProductionBound) := by
  refine le_trans ?_ ((hx.tsum_crossGroups_le hj).trans ?_)
  · refine tsum_le_tsum fun W ↦ Set.indicator_le_indicator ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_rfl
    have he : 0 ≤ W.extent := InsertionGroup.extent_nonneg _ _ _
    exact add_le_add le_rfl (le_add_of_nonneg_right
      (mul_nonneg c.toDressedLoopConstants.extentRate_pos.le he))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact mul_le_mul' (by exact_mod_cast S.card_loopTraversals_loopPath_le E hj₀ hj') le_rfl

/-- The contribution of generation `j` to [WL] `eq:cross-bound` from the θ-free production
clause. The size rate `15/16` leaves exactly enough room for the current θ. -/
theorem tsum_crossWeight_runBounds_le {π : ∀ i, UnitaryRep G (d i)} {a : ℂ} {hG : G.LieInput}
    (h : F.IsDressed π c.toDressedLoopConstants (S.runBounds c x E k) a hG)
    {y : t.Field} (hy : t.integrand y ≠ 0) {j : ℕ} (hj : j ≤ k) (hj' : j ≤ j₀)
    (hx : F.HasSpeciesProduction c.toDressedLoopConstants {W | F.IsCrossSpecies W}
      (fun i ↦ (S.runBounds c x E i).crossProductionBound)) :
    ∑' W, (F.crossGroups j).indicator (fun W ↦
      ENNReal.ofReal (F.crossWeight c.toDressedLoopConstants a hG y W)) W ≤
      ENNReal.ofReal (E.perimeterSum * (L : ℝ) ^ (j₀ - j) *
        (S.runBounds c x E j).crossProductionBound) := by
  refine le_trans ?_ (tsum_crossGroups_runBounds_le (F := F.withoutTheta) hj hj' hx)
  refine tsum_le_tsum fun W ↦ Set.indicator_le_indicator' fun hW ↦ ?_
  rw [DressedLoopForm.crossWeight, ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_norm]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    (h.enorm_insertionAt_le_stepNorm hy W)
  simp only [DressedLoopForm.withoutTheta, Pi.zero_apply, zero_add, crossSizeRate]
  linarith [h.θ_le W hW.1.1]

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
