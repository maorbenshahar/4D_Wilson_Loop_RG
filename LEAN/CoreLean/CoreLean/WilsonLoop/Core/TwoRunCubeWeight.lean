module

public import CoreLean.WilsonLoop.Core.ArtefactIncrementSums
public import CoreLean.WilsonLoop.Core.LocalisedArtefactStepCube
public import CoreLean.WilsonLoop.Core.TwoRunFields
import CoreLean.CubeField5
import CoreLean.ParamLocR
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Cube weights on the two lattices of a step

## Main statements

* `WilsonLoop.TwoRunStep.cubeZeta_fine_centre` identifies the weights in the two sums of
  `eq:localised-artefact` at the centres of the first blocks of run B.
* `StepCubes.exists_abs_cubeZeta_sub_le` gives a Lipschitz bound on the whole torus.
* `StepCubes.exists_isLocalisedWeight_cubeZeta` gives the corresponding localised weight
  on the finest lattice of any sequence, for every positive width and every corner index.

## Implementation notes

Evenness of `ζ₀` turns a signed representative into distance from the centre on the circle.
This works across the cut even for a width equal to the period. The constant comes from
`zeta0_diff_bounds`. The support estimate uses a radius of `t` for a cube of width `t`,
enlarging the radius `2t/3` in the source.

## References

* Supplement `def:two-run-step`, `eq:localised-artefact`, `lem:localised-artefact`,
  `prop:two-run-remainder`(ii).
* Core `def:step-cubes`, `eq:cube-partition`, `lem:remainder-local`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages MultiscaleAverages WalkFamilies WilsonLoop

/-! ### Weights at the centres of the first blocks -/

/-- In `eq:localised-artefact` the centre of the first block indexed by `y` lies at the
same torus point as `y` in run A. This holds for every local shift. -/
theorem Lattices.SeqDom.IsLocalShift.ef_firstGrid_centre {A : SeqDom} (sh : A.IsLocalShift)
    (y : Site (SequenceAverages.N0 A)) :
    sh.fine.ef ((firstGrid (hS A) A.mT A.k).centre y) = A.ef y := by
  obtain ⟨z, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) y
  rw [firstGrid_centre_cast, sh.ef_up]

open StepCubes in
/-- The cube weight of run B at the centre of the first block equals that of run A at its
index (`def:two-run-step`, `eq:localised-artefact`). Both use the block exponent of the step. -/
theorem WilsonLoop.TwoRunStep.cubeZeta_fine_centre {N : ℕ} [NeZero N] {G : GaugeGroup N}
    {hG : G.LieInput} {ν : TwoRunNumbers} (T : TwoRunStep hG ν) {q : ℕ}
    (k : Fin 4 → Fin q) (y : Site (SequenceAverages.N0 T.A)) :
    cubeZeta (ellT T.A.L T.A.mT) (piSide (S := T.shift.fine) T.m (T.n + 1)) k
        (T.shift.fine.ef ((firstGrid (hS T.A) T.A.mT T.A.k).centre y)) =
      cubeZeta (ellT T.A.L T.A.mT) (piSide (S := T.A) T.m T.n) k (T.A.ef y) := by
  rw [piSide_fine_succ, T.shift.ef_firstGrid_centre]

namespace StepCubes

/-! ### Variation across the periodic cut -/

/-- A factor of `eq:cube-partition` depends only on the circle distance from its centre. -/
theorem zeta0_rep_sub_div {p : ℝ} [Fact (0 < p)] (x c : AddCircle p) (t : ℝ) :
    zeta0 (rep p (x - c) / t) = zeta0 (dist x c / t) := by
  rw [dist_eq_norm, RetainedSmallField.norm_eq_abs_rep]
  rcases abs_choice (rep p (x - c)) with h | h
  · rw [h]
  · rw [h, neg_div, zeta0_neg]

/-- The cube weight of `lem:localised-artefact` is Lipschitz for the sup distance on the torus.
The constant is uniform in the period, width and corner index, with no tiling condition. -/
theorem exists_abs_cubeZeta_sub_le :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {p : ℝ} [Fact (0 < p)] {t : ℝ}, 0 < t →
      ∀ {q : ℕ} (k : Fin 4 → Fin q) (x y : Fin 4 → AddCircle p),
        |cubeZeta p t k x - cubeZeta p t k y| ≤ K / t * dist x y := by
  obtain ⟨K, _, hK, _, hζ, _⟩ := zeta0_diff_bounds
  refine ⟨max 1 (4 * K), le_max_left _ _, ?_⟩
  intro p hp t ht q k x y
  have h₁ (u : ℝ) : |zeta0 u| ≤ 1 := by
    rw [abs_of_nonneg (zeta0_nonneg u)]
    exact zeta0_le_one u
  unfold cubeZeta
  refine le_trans (Finset.abs_prod_sub_prod_le _ (fun _ _ ↦ h₁ _) (fun _ _ ↦ h₁ _)) ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ (K / t * dist x y) ?_) ?_
  · intro μ _
    rw [zeta0_rep_sub_div, zeta0_rep_sub_div]
    refine (hζ _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos ht, div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((abs_dist_sub_le _ _ _).trans (dist_le_pi_dist x y μ)) hK) ht.le
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc,
      ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) ht.le)
      dist_nonneg

/-- The localised weight for `prop:two-run-remainder`(ii), on the finest lattice with any
width `t > 0`. We use support radius `t` and a uniform Lipschitz constant `K / t` in place
of the source's radius `2t/3` and constant `20 / t`. -/
theorem exists_isLocalisedWeight_cubeZeta :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (S : SeqDom) (t : ℝ), 0 < t →
      ∀ {q : ℕ} (k : Fin 4 → Fin q), IsLocalisedWeight (a0 S) t (K / t)
        (fun x ↦ cubeZeta (ellT S.L S.mT) t k (S.ef x)) := by
  obtain ⟨K, hK, hlip⟩ := exists_abs_cubeZeta_sub_le
  refine ⟨K, hK, fun S t ht q k ↦ ?_⟩
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun μ ↦ t * ((k μ : ℕ) + 1 / 2), fun x hx μ ↦ ?_⟩
  · rw [abs_of_nonneg (cubeZeta_nonneg _ _ _ _)]
    exact cubeZeta_le_one _ _ _ _
  · rw [mul_comm (a0 S), ← dist_ef_eq]
    exact hlip ht k _ _
  · obtain ⟨j, hj, hle⟩ := exists_int_abs_sub_le_of_cubeZeta_ne_zero (a := a0 S)
      (ellT_eq_N S.Lpos (SequenceAverages.N0_eq S)) ht k x hx μ
    exact ⟨j, hj, hle.trans (mul_le_of_le_one_left ht.le (by norm_num))⟩

end StepCubes

end CoreLean

end
