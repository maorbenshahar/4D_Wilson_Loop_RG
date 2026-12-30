module

public import CoreLean.TermGeometry2
public import CoreLean.WilsonLoop.Core.LocalisedArtefact

/-!
# The function of a cube of a step is a localised weight

The function `ζ_□` of a cube of the step `n` (Core, `eq:cube-partition`; upstream's
`StepCubes.stepZeta`) on the sites of the lattice of spacing `a₀` satisfies the hypotheses
`IsLocalisedWeight` of the summation of the localised blocking artefact (Supplement,
`lem:localised-artefact`) at the scale `M aₙ`, `M = L ^ m_M`.

## Main statements

* `CoreLean.WilsonLoop.exists_isLocalisedWeight_stepZeta`: `ζ_□` has values in `[0, 1]`, the
  Lipschitz constant `c / (M aₙ)`, and its support in a cube of side `2 M aₙ`.

## Implementation notes

The source has the Lipschitz constant `20 / (M aₙ)`, from the bound `5` of the derivative of its
function `ζ₀`.  Upstream's `StepCubes.zeta0` is built from `Real.smoothTransition` and has a bounded
derivative, with a constant which is not stated; so the constant `c` here is a number, the same for
all sequences, steps and cubes.

## References

* Core (`BALABAN_CORE.tex`), `def:step-cubes`, `eq:cube-partition`.
* Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:localised-artefact`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages StepCubes RetainedSmallField

/-- **The function `ζ_□` of a cube of a step is a localised weight** (Core, `def:step-cubes`,
`eq:cube-partition`): there is a number `c` such that, for every sequence, every step `n` and every
cube of the step, `ζ_□` on the lattice of spacing `a₀` has values in `[0, 1]`, the Lipschitz
constant `c / (M aₙ)` and its support in a cube of side `2 M aₙ`, `M = L ^ m_M`. -/
theorem exists_isLocalisedWeight_stepZeta : ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) {n : ℕ}, n ≤ S.k →
    ∀ k : Fin 4 → Fin (stepQ S n),
      IsLocalisedWeight (a0 S) ((S.L : ℝ) ^ S.mM * sp S.L S.k n)
        (c / ((S.L : ℝ) ^ S.mM * sp S.L S.k n)) (stepZeta S n k) := by
  obtain ⟨K₁, K₂, hK₁0, hK₂0, hK₁, hK₂⟩ := zeta0_diff_bounds
  refine ⟨4 * (2 * K₁ + 6), by positivity, fun S n hn k ↦ ?_⟩
  change IsLocalisedWeight (a0 S) (stepSide S n) (4 * (2 * K₁ + 6) / stepSide S n) _
  have hs := stepSide_pos S n
  refine ⟨fun x ↦ ?_, fun x x' ↦ ?_, fun μ ↦ stepSide S n * ((k μ : ℕ) + 1 / 2), fun x hx μ ↦ ?_⟩
  · rw [abs_of_nonneg (stepZeta_nonneg S n k x)]
    exact cubeZeta_le_one _ _ _ _
  · have hstep := (FwP_bounds (two_le_stepQ S n) hs (ellT_eq_stepQ S hn) hK₁0 hK₂0 hK₁ hK₂
      (fun k' ↦ if k' = k then 1 else 0) (fun _ ↦ by split_ifs <;> norm_num)
      fun _ ↦ by split_ifs <;> norm_num).1
    simp only [← scaleZeta_eq] at hstep
    have hd : (Blocks.d1 x x' : ℝ) ≤ 4 * Blocks.dinf x x' := by
      exact_mod_cast WalkFamilies.d1_le_four_dinf' x x'
    have ha0 := a0_pos S
    calc |stepZeta S n k x - stepZeta S n k x'|
        ≤ (2 * K₁ + 6) / stepSide S n * l1T (S.ef x - S.ef x') :=
          path_step (scaleZeta S n k) hstep _ _
      _ = (2 * K₁ + 6) / stepSide S n * (Blocks.d1 x x' * a0 S) := by rw [l1T_ef]
      _ ≤ (2 * K₁ + 6) / stepSide S n * (4 * Blocks.dinf x x' * a0 S) := by gcongr
      _ = _ := by ring
  · obtain ⟨j, hj, hle⟩ := exists_int_abs_sub_le_of_cubeZeta_ne_zero
      (ellT_eq_N (N := SequenceAverages.N0 S) S.Lpos (SequenceAverages.N0_eq S)) hs k x hx μ
    exact ⟨j, hj, hle.trans (by linarith)⟩

end CoreLean.WilsonLoop

end
