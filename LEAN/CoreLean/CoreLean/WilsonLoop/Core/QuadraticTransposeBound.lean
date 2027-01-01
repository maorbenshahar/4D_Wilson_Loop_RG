module

public import CoreLean.RetainedTripleSetWeightedCorrections
public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.RetainedLinearisingPairNorms
import CoreLean.RetainedTripleSetGradientSource
import CoreLean.WilsonLoop.Core.ParameterLineariseAnalytic

/-!
# The quadratic transpose in the residual of two runs

## Main statements

* `TwoRunStep.exists_constraintTranspose_quadratic_le` bounds the transpose of
  `2𝖢⁽²⁾(X, ·)` on arbitrary row data, including differences of currents on the same rows.
* `TwoRunStep.exists_retainedTripleSetQuadraticOperator_le` applies the bound to `HᵀJ`
  to estimate `Δ⁽²⁾X` before applying the Green operator.

## Implementation notes

The weight is constant one. At rate zero the scale factor in
`retainedAverageWeightLoss` is still `L³`. Its square is uniform over both runs since
the numbers fix `L`. Only the row bounds at the given parameter are needed for symmetry.

## References

* Supplement `prop:two-run-parameter-fields`, `eq:parameter-residual`.
* Core `lem:constraint-remainder`, `eq:remainder-transposes`, `def:operator-triple`,
  `prop:triple-fixed-points`.
-/

public section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom WalkLocal WalkFamilies
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {ν : TwoRunNumbers}

/-- The quadratic estimate of Core `eq:remainder-transposes` on the rows of either
run in Supplement `eq:parameter-residual`. The constant is uniform in the family and
parameter. The choice of linearising numbers is assumed here (expected from Supplement
`def:two-run-step` and `lem:two-run-linearising`). No smallness or Lie condition is
imposed on the form or the row data. -/
theorem exists_constraintTranspose_quadratic_le (hν : ν.IsLinearising hG) :
    ∃ C, 0 ≤ C ∧ ∀ {S : SeqDom} {m n : ℕ} {E : ParameterFamilies S hG m n ν.κfam}
      {b : ℝ}, ν.IsNumbersOf E b → 3 ≤ S.mM →
      ∀ {Yc : Set (Tor (ellT S.L S.mT))} {σ : Finset (Tor (ellT S.L S.mT))}
        {s : Tor (ellT S.L S.mT) → ℂ} {Φ : Quad S N}, E.IsDefinedAt Yc σ s Φ →
      ∀ (X : Form1 N (SequenceAverages.N0 S))
        (μ : retainedTripleSetRows (S := S) (ZSigma E.hD m n Yc σ) → Matrix (Fin N) (Fin N) ℂ),
      landauValueNorm (S := S) (fun _ ↦ 1) (-3)
        (retainedTripleSetConstraintTranspose (ZSigma E.hD m n Yc σ)
          (retainedTripleSetQuadraticDerivative _ Φ.U X).toLinearMap μ) ≤
        C * landauValueNorm (S := S) (fun _ ↦ 1) (-1) X *
          retainedTripleSetLayerOrderThreeNorm (S := S) (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) μ := by
  obtain ⟨c, ε, C₂, C₃, C_Q, C_K, -, -, -, hQ, -, hrows, hfor⟩ := hν.out
  refine ⟨16 * (N : ℝ) * (2 * C_Q * (ν.L : ℝ) ^ 6), by positivity, ?_⟩
  intro S m n E b num hm Yc σ s Φ hdef X μ
  have hrow := (hrows E Yc σ s Φ num.L_eq hm (num.ccube_eq ▸ hfor.ccube_mem) hdef).1
  have hRM : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 12)
      (Nat.cast_nonneg S.L)).trans E.twelve_mul_L_le
  have hw : RetainedAverageWeight S 0 (fun _ ↦ 1) := by
    rw [RetainedAverageWeight, zero_div]
    exact retainedLinearisingWeight_one 0 le_rfl
  have hM := retainedTripleSetLayerOrderThreeNorm_nonneg (ZSigma E.hD m n Yc σ)
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) μ
  have hμ := (retainedTripleSetLayerOrderThreeNorm_le _ _ μ hM).mp le_rfl
  have hloss : retainedAverageWeightLoss S 0 ^ 2 = (ν.L : ℝ) ^ 6 := by
    simp [retainedAverageWeightLoss, num.L_eq, ← pow_mul]
  -- The derivative restricts twice the mixed quadratic map to the selected rows.
  refine (retainedTripleSet_quadratic_transpose_on_form _ le_rfl hQ hRM hrow _
    hw X μ hM hμ).trans_eq ?_
  rw [hloss, ← mul_assoc (16 * (N : ℝ))]

/-- The quadratic operator of Core `def:operator-triple` in the proof of
`prop:triple-fixed-points`, bounded by the layer norm of the transposed current.
The choice of linearising numbers is assumed here (expected from Supplement
`def:two-run-step` and `lem:two-run-linearising`). The current and lift may be arbitrary. -/
theorem exists_retainedTripleSetQuadraticOperator_le (hν : ν.IsLinearising hG) :
    ∃ C, 0 ≤ C ∧ ∀ {S : SeqDom} {m n : ℕ} {E : ParameterFamilies S hG m n ν.κfam}
      {b : ℝ}, ν.IsNumbersOf E b → 3 ≤ S.mM →
      ∀ {Yc : Set (Tor (ellT S.L S.mT))} {σ : Finset (Tor (ellT S.L S.mT))}
        {s : Tor (ellT S.L S.mT) → ℂ} {Φ : Quad S N}, E.IsDefinedAt Yc σ s Φ →
      ∀ (op : RetainedTripleSetOperators hG (ZSigma E.hD m n Yc σ))
        (J X : Form1 N (SequenceAverages.N0 S)),
      landauValueNorm (S := S) (fun _ ↦ 1) (-3)
        (retainedTripleSetQuadraticOperator hG (ZSigma E.hD m n Yc σ) Φ.U J op X) ≤
        C * landauValueNorm (S := S) (fun _ ↦ 1) (-1) X *
          retainedTripleSetLayerOrderThreeNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
            (retainedTripleSetLiftTranspose hG _ op J) := by
  obtain ⟨C, hC, hbound⟩ := exists_constraintTranspose_quadratic_le hG hν
  refine ⟨C, hC, ?_⟩
  intro S m n E b num hm Yc σ s Φ hdef op J X
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, hrows, hfor⟩ := hν.out
  have hrow := (hrows E Yc σ s Φ num.L_eq hm (num.ccube_eq ▸ hfor.ccube_mem) hdef).1
  rw [retainedTripleSetQuadraticOperator_apply hG _ _ J op
    (retainedTripleSetQuadratic_symm _ _ hrow)]
  exact hbound num hm hdef X _

end CoreLean.WilsonLoop.TwoRunStep
