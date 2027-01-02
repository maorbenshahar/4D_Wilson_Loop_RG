module

public import CoreLean.WilsonLoop.Proof.LoopReverse
public import CoreLean.WilsonLoop.Proof.RecoveredStepFactor

/-!
# The recovered step factor under conjugation and reversal — [WL] `eq:recover-step`

The step factor recovered from the word ratios `D` (`LoopFunctional.recoveredStepFactor`) is
compared for `D`, for the conjugate ratios `C ↦ conj (D C)` and for the reversed ratios
`C ↦ D (C⁻¹)`.  It serves two of the identities of [WL] `prop:reflection-normalisation`,
`κ(C, χ̄) = conj (κ(C, χ))` and `κ(C⁻¹, χ) = κ(C, χ̄)`, and hence `cor:symmetries`(iii).

## Main definitions

* `LoopFunctional.reversed`: the function `C ↦ D (C⁻¹)`.

## Main statements

* `LoopFunctional.IsFlatOnGrid.conj`, `LoopFunctional.IsFlatOnDilations.conj`: if `D` has the flat
  form with the coefficients `a`, `ζ` and the remainders `E`, then `conj D` has it with the
  conjugate coefficients and remainders.
* `LoopFunctional.IsFlatOnGrid.recoveredStepFactor_conj`: the recovered step factor of `conj D` is
  the conjugate of that of `D`.
* `LoopFunctional.flatExponent_reverse`: the flat exponent of `C⁻¹` is that of `C` for the
  coefficients `a(-v)` and `ζ(-w, -v)`.
* `LoopFunctional.IsFlatOnGrid.recoveredStepFactor_reverse`: the recovered step factor of the
  reversed ratios on `C` is that of the ratios on `C⁻¹`.
* `LoopFunctional.isFlatOnGrid_reversed_flat`: the reversed exact flat ratios are flat on the grid.

## Implementation notes

* The proofs pass through the flat form, where both factors are `exp (A + B)`: `limUnder` does not
  commute with the conjugation where the limit does not exist.
* The flat form of `D` on the grid does not give that of the reversed ratios: it concerns the
  circuits of the orientations `+μ` only, and the ratios on them determine `a_{+μ}` only modulo
  `2πi / p`.  So `recoveredStepFactor_reverse` assumes it for both.

## References

* [WL] `eq:recover-step`, `cor:symmetries`(iii), `prop:reflection-normalisation`,
  `eq:exact-factorisation`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate

namespace CoreLean.WilsonLoop.LoopFunctional

variable {D E : LoopFunctional} {L d p n : ℕ} {a : Fin 4 × Bool → ℂ}
  {ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ}

/-! ### Conjugation -/

/-- The flat exponent for the conjugate coefficients is the conjugate flat exponent. -/
theorem flatExponent_conj (C : Loop n) :
    flatExponent (fun v ↦ conj (a v)) (fun v w ↦ conj (ζ v w)) C = conj (flatExponent a ζ C) := by
  simp [flatExponent, map_list_sum, Function.comp_def]

theorem squareValue_conj (μ ν : Fin 4) (s n : ℕ) :
    squareValue (fun n C ↦ conj (D n C)) μ ν s n = conj (D.squareValue μ ν s n) := by
  unfold squareValue
  split_ifs <;> simp

theorem circuitValue_conj (μ : Fin 4) (m : ℕ) :
    circuitValue (fun n C ↦ conj (D n C)) L p μ m = conj (D.circuitValue L p μ m) := by
  unfold circuitValue
  split_ifs <;> simp

/-- **The flat form on the grid of the conjugate ratios**: the coefficients and the remainders are
the conjugate ones. -/
theorem IsFlatOnGrid.conj (h : D.IsFlatOnGrid L d p a ζ E) :
    IsFlatOnGrid (fun n C ↦ conj (D n C)) L d p (fun v ↦ conj (a v)) (fun v w ↦ conj (ζ v w))
      (fun n C ↦ conj (E n C)) where
  square μ ν hμν := by
    obtain ⟨e, he, hD⟩ := h.square μ ν hμν
    refine ⟨fun m ↦ conj (e m), ?_, ?_⟩
    · simpa [Function.comp_def] using (Complex.continuous_conj.tendsto 0).comp he
    filter_upwards [hD] with m hm
    simpa [squareValue_conj, ← Complex.exp_conj, axisSum, squareCorner, Function.comp_def] using
      (Complex.continuous_conj.tendsto _).comp hm
  eq_exp_axis μ m hm := by
    rw [h.eq_exp_axis μ m hm, flatExponent_conj, ← Complex.exp_conj, map_add]
  abs_im_lt μ ν hμν := by
    have hc : (d : ℂ) * (axisSum (fun v ↦ conj (a v)) μ + axisSum (fun v ↦ conj (a v)) ν) =
        conj ((d : ℂ) * (axisSum a μ + axisSum a ν)) := by simp [axisSum]
    rw [hc, Complex.conj_im, abs_neg]
    exact h.abs_im_lt μ ν hμν
  norm_circuitValue_lt μ m := by
    rw [circuitValue_conj, Complex.norm_conj]
    exact h.norm_circuitValue_lt μ m

/-- **The flat form along the dilations of the conjugate ratios.** -/
theorem IsFlatOnDilations.conj [NeZero L] [NeZero p] {C : Loop p}
    (h : D.IsFlatOnDilations L p a ζ E C) :
    IsFlatOnDilations (fun n C ↦ conj (D n C)) L p (fun v ↦ conj (a v)) (fun v w ↦ conj (ζ v w))
      (fun n C ↦ conj (E n C)) C where
  eventually_eq_exp := by
    filter_upwards [h.eventually_eq_exp] with m hm
    rw [hm, flatExponent_conj, ← Complex.exp_conj, map_add]
  tendsto := by
    simpa [Function.comp_def] using (Complex.continuous_conj.tendsto 0).comp h.tendsto

/-- **The step factor recovered from the conjugate ratios is the conjugate step factor** ([WL]
`eq:recover-step`; the second identity of `eq:reflection-normalisation`).  The flat form of the
ratios on the grid and along the dilations of `C` is assumed here (expected from
`eq:exact-factorisation`). -/
theorem IsFlatOnGrid.recoveredStepFactor_conj [NeZero L] [NeZero p]
    (h : D.IsFlatOnGrid L d p a ζ E) (hp : 3 ≤ p) (hL : 2 ≤ L) (hd : 0 < d) {C : Loop p}
    (hC : D.IsFlatOnDilations L p a ζ E C) :
    recoveredStepFactor (fun n C ↦ conj (D n C)) L d p C =
      conj (D.recoveredStepFactor L d p C) := by
  rw [h.recoveredStepFactor_eq hp hL hd hC, h.conj.recoveredStepFactor_eq hp hL hd hC.conj,
    flatExponent_conj, Complex.exp_conj]

/-! ### Reversal -/

/-- **The reversed function of the loops** `C ↦ D (C⁻¹)`. -/
def reversed (D : LoopFunctional) : LoopFunctional := fun n C ↦ D n C.reverse

@[simp]
theorem reversed_apply (D : LoopFunctional) (C : Loop n) : D.reversed n C = D n C.reverse := rfl

/-- **The flat exponent of `C⁻¹`** is that of `C` for the coefficients `a(-v)` per traversal and
`ζ(-w, -v)` per corner. -/
theorem flatExponent_reverse (C : Loop n) :
    flatExponent a ζ C.reverse =
      flatExponent (fun v ↦ a (Loop.flip v)) (fun v w ↦ ζ (Loop.flip w) (Loop.flip v)) C := by
  rw [flatExponent, flatExponent, Loop.orients_reverse, List.map_reverse, List.sum_reverse,
    ((Loop.corners_reverse_perm C).map _).sum_eq]
  simp [Function.comp_def]

/-- **The flat form along the dilations of `C` of the reversed ratios**, from that of the ratios
along the dilations of `C⁻¹`. -/
theorem IsFlatOnDilations.reversed [NeZero L] [NeZero p] {C : Loop p}
    (h : D.IsFlatOnDilations L p a ζ E C.reverse) :
    D.reversed.IsFlatOnDilations L p (fun v ↦ a (Loop.flip v))
      (fun v w ↦ ζ (Loop.flip w) (Loop.flip v)) E.reversed C where
  eventually_eq_exp := by
    filter_upwards [h.eventually_eq_exp] with m hm
    simpa only [reversed_apply, ← flatExponent_reverse, Loop.refine_reverse] using hm
  tendsto := by simpa only [reversed_apply, Loop.refine_reverse] using h.tendsto

/-- **The step factor recovered from the reversed ratios on `C` is that recovered from the ratios
on `C⁻¹`** ([WL] `eq:recover-step`; for the third identity of `eq:reflection-normalisation`).  The
flat form of the ratios on the grid and along the dilations of `C⁻¹`, and that of the reversed
ratios on the grid with the coefficients `a(-v)` and `ζ(-w, -v)`, are assumed here (expected from
`eq:exact-factorisation`, which holds on all loops with the same coefficients). -/
theorem IsFlatOnGrid.recoveredStepFactor_reverse [NeZero L] [NeZero p]
    (h : D.IsFlatOnGrid L d p a ζ E)
    (h' : D.reversed.IsFlatOnGrid L d p (fun v ↦ a (Loop.flip v))
      (fun v w ↦ ζ (Loop.flip w) (Loop.flip v)) E.reversed)
    (hp : 3 ≤ p) (hL : 2 ≤ L) (hd : 0 < d) {C : Loop p}
    (hC : D.IsFlatOnDilations L p a ζ E C.reverse) :
    D.reversed.recoveredStepFactor L d p C = D.recoveredStepFactor L d p C.reverse := by
  rw [h.recoveredStepFactor_eq hp hL hd hC, h'.recoveredStepFactor_eq hp hL hd hC.reversed,
    flatExponent_reverse]

/-- **The hypothesis on the reversed ratios can be met**: the reversed exact flat ratios are flat
on the grid, with the coefficients `a(-v)` and `ζ(-w, -v)` and no remainder. -/
theorem isFlatOnGrid_reversed_flat [NeZero p] (hL : 2 ≤ L) (hd : 0 < d)
    (ha : ∀ μ ν : Fin 4, μ ≠ ν → |((d : ℂ) * (axisSum a μ + axisSum a ν)).im| < Real.pi) :
    (flat a ζ).reversed.IsFlatOnGrid L d p (fun v ↦ a (Loop.flip v))
      (fun v w ↦ ζ (Loop.flip w) (Loop.flip v)) (reversed 0) := by
  have e : (flat a ζ).reversed = flat (fun v ↦ a (Loop.flip v))
      (fun v w ↦ ζ (Loop.flip w) (Loop.flip v)) := by
    funext n C
    simp [flat, flatExponent_reverse]
  rw [e]
  refine (isFlatFactorisation_flat L d p fun μ ν h ↦ ?_).isFlatOnGrid hL hd
  simpa [axisSum, add_comm] using ha μ ν h

end CoreLean.WilsonLoop.LoopFunctional
