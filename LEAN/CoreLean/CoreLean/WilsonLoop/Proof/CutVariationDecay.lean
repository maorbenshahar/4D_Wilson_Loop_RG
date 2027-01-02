module

public import CoreLean.WilsonLoop.Core.Scales
import CoreLean.WilsonLoop.ForMathlib.Topology.MetricSpace.LayeredHolder
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Changing the data at the cut — decay over the layers and the Hölder quotient in the old unit

In Supplement `eq:cut-variation` the change of the minimiser under a change of the data at the cut
decays over the layers `j < h` by the factor `e^{-A (h - j - 2)₊}`, `A = 27 δ₂ M_c / 2`. For
`A ≥ 4 log L` this is at most `L⁸ (a_j / a_h)^{2 + D}`, which turns the bounds of the derivative in
the units `a_j` of the layers into bounds in the one unit `a_h`, also for its extension by zero
through the cut.

## Main statements

* `Real.exp_neg_mul_sub_two_le_rpow`: the decay against the power of the ratio of the spacings, the
  second inequality of `eq:cut-variation`.
* `Scales.sq_spacing_mul_norm_le_of_layer_decay`: the supremum of the derivative in the unit `a_h`.
* `Scales.rpow_spacing_mul_norm_indicator_sub_le`: its Hölder quotients in the unit `a_h`.

## Implementation notes

The field is an arbitrary function on a metric space with a layer at each point. Its bounds on the
layers are hypotheses (expected from the first inequality of `eq:cut-variation`). The differences
are ordinary ones; those of the source are formed with the transports of a gauge field.

## References

Supplement `eq:cut-variation`; Core `def:minimal-sequence` for the condition on `M_c`.
-/

public section

namespace CoreLean.WilsonLoop

/-- **The decay over the layers beats a power of the spacings** (the second inequality of Supplement
`eq:cut-variation`, at `s = 2 + D`): for `A ≥ 4 log L` and `0 ≤ s ≤ 4`,
`e^{-A (h - j - 2)₊} ≤ L⁸ (L^{j - h})^s`, for all layers `j` and `h`. -/
theorem _root_.Real.exp_neg_mul_sub_two_le_rpow {L A s : ℝ} (hL : 1 ≤ L)
    (hA : 4 * Real.log L ≤ A) (hs : 0 ≤ s) (hs' : s ≤ 4) (j h : ℕ) :
    Real.exp (-(A * (h - j - 2 : ℕ))) ≤ L ^ 8 * (L ^ ((j : ℤ) - h)) ^ s := by
  have hL₀ : 0 < L := one_pos.trans_le hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hrhs : L ^ 8 * (L ^ ((j : ℤ) - h)) ^ s =
      Real.exp (Real.log L * (8 + ((j : ℝ) - h) * s)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hL₀.le, ← Real.rpow_natCast,
      ← Real.rpow_add hL₀, Real.rpow_def_of_pos hL₀]
    push_cast
    rfl
  -- the exponents, in units of `log L`
  have hexp : -(4 * ((h - j - 2 : ℕ) : ℝ)) ≤ 8 + ((j : ℝ) - h) * s := by
    have hm : (h : ℝ) - j ≤ (h - j - 2 : ℕ) + 2 := by
      have : (h : ℤ) - j ≤ (h - j - 2 : ℕ) + 2 := by omega
      exact_mod_cast this
    have hm₀ : (0 : ℝ) ≤ (h - j - 2 : ℕ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hm hs]
  rw [hrhs, Real.exp_le_exp]
  calc -(A * (h - j - 2 : ℕ)) ≤ -(4 * Real.log L * (h - j - 2 : ℕ)) :=
        neg_le_neg (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
    _ = Real.log L * -(4 * ((h - j - 2 : ℕ) : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp hlog

namespace Scales

variable (S : Scales) {X E : Type*} [SeminormedAddCommGroup E] {A D K : ℝ}

/-- The decay over the layers in terms of the spacings. -/
private theorem exp_neg_le_rpow_spacing (hA : 4 * Real.log S.L ≤ A) (hD : 0 ≤ D) (hD' : D ≤ 2)
    (j h : ℕ) : Real.exp (-(A * (h - j - 2 : ℕ))) ≤
      S.L ^ 8 * (S.spacing j ^ (2 + D) / S.spacing h ^ (2 + D)) := by
  rw [← Real.div_rpow (S.spacing_pos j).le (S.spacing_pos h).le, S.spacing_div_spacing]
  exact Real.exp_neg_mul_sub_two_le_rpow (by exact_mod_cast S.L_pos) hA (by linarith)
    (by linarith) j h

/-- A bound with the weight `a_j^{2 + D}` and the decay over the layers, in the unit `a_h`. -/
private theorem rpow_spacing_mul_le (hA : 4 * Real.log S.L ≤ A) (hD : 0 ≤ D) (hD' : D ≤ 2)
    (hK : 0 ≤ K) {j h : ℕ} {t : ℝ}
    (ht : S.spacing j ^ (2 + D) * t ≤ K * Real.exp (-(A * (h - j - 2 : ℕ)))) :
    S.spacing h ^ (2 + D) * t ≤ K * S.L ^ 8 := by
  have hj : 0 < S.spacing j ^ (2 + D) := Real.rpow_pos_of_pos (S.spacing_pos j) _
  have hh : 0 < S.spacing h ^ (2 + D) := Real.rpow_pos_of_pos (S.spacing_pos h) _
  have h₁ := ht.trans (mul_le_mul_of_nonneg_left (S.exp_neg_le_rpow_spacing hA hD hD' j h) hK)
  refine le_of_mul_le_mul_left ?_ hj
  calc _ = S.spacing h ^ (2 + D) * (S.spacing j ^ (2 + D) * t) := by ring
    _ ≤ S.spacing h ^ (2 + D) *
        (K * (S.L ^ 8 * (S.spacing j ^ (2 + D) / S.spacing h ^ (2 + D)))) := by gcongr
    _ = _ := by field_simp

/-- **The derivative in the unit `a_h`** (Supplement `eq:cut-variation`): a vector `v` on the layer
`j` with `a_j² ‖v‖ ≤ K e^{-A (h - j - 2)₊}`, `A ≥ 4 log L`, satisfies
`a_h² ‖v‖ ≤ K L⁸ (a_j / a_h)^D`, for `0 ≤ D ≤ 2`. -/
theorem sq_spacing_mul_norm_le_of_layer_decay (hA : 4 * Real.log S.L ≤ A) (hD : 0 ≤ D)
    (hD' : D ≤ 2) (hK : 0 ≤ K) {j h : ℕ} {v : E}
    (hv : S.spacing j ^ 2 * ‖v‖ ≤ K * Real.exp (-(A * (h - j - 2 : ℕ)))) :
    S.spacing h ^ 2 * ‖v‖ ≤ K * S.L ^ 8 * (S.spacing j / S.spacing h) ^ D := by
  have hj := S.spacing_pos j
  have hh := S.spacing_pos h
  have hjD : 0 < S.spacing j ^ D := Real.rpow_pos_of_pos hj D
  have hhD : 0 < S.spacing h ^ D := Real.rpow_pos_of_pos hh D
  have h₁ := S.rpow_spacing_mul_le hA hD hD' hK (t := ‖v‖ / S.spacing j ^ D) (by
    rw [Real.rpow_add hj, Real.rpow_two]
    exact (by field_simp : _ = S.spacing j ^ 2 * ‖v‖).trans_le hv)
  rw [Real.rpow_add hh, Real.rpow_two] at h₁
  rw [Real.div_rpow hj.le hh.le]
  calc _ = S.spacing h ^ 2 * S.spacing h ^ D * (‖v‖ / S.spacing j ^ D) *
        (S.spacing j ^ D / S.spacing h ^ D) := by field_simp
    _ ≤ _ := by gcongr

/-- **The derivative has the `D` modulus `C Δ` in the unit `a_h`** (Supplement `eq:cut-variation`
and the extension by zero through the cut). Let `F` be a field on a set `Y` with the layers `j x`,
with the bounds of the second and third terms of `eq:cut-variation`, assumed here with the constant
`K = C Δ` (expected from its first inequality): the supremum bound, and the Hölder bound for the
pairs of `Y` closer than `c` times the spacing at one of the points. Let the points of `Y` with
`F x ≠ 0` be at a distance of at least `c a_{j x}` from the complement of `Y`, assumed here
(expected from Core `def:minimal-sequence`). If `A ≥ 4 log L`, the extension of `F` by zero
satisfies the Hölder bound in the unit `a_h` for all pairs, with the constant `2 c^{-D} L⁸ K`.

In the source `c` is the smaller of `1/4` and the constant of the distance to the surface. -/
theorem rpow_spacing_mul_norm_indicator_sub_le [PseudoMetricSpace X] {F : X → E} {Y : Set X}
    {j : X → ℕ} {h : ℕ} {c : ℝ} (hA : 4 * Real.log S.L ≤ A) (hD : 0 ≤ D) (hD' : D ≤ 2)
    (hK : 0 ≤ K) (hc : 0 < c) (hc' : c ≤ 1)
    (hF : ∀ x ∈ Y, S.spacing (j x) ^ 2 * ‖F x‖ ≤ K * Real.exp (-(A * (h - j x - 2 : ℕ))))
    (hloc : ∀ x ∈ Y, ∀ y ∈ Y, dist x y ≤ c * S.spacing (j x) →
      S.spacing (j x) ^ (2 + D) * ‖F x - F y‖ ≤
        K * Real.exp (-(A * (h - j x - 2 : ℕ))) * dist x y ^ D)
    (hY : ∀ x ∈ Y, F x ≠ 0 → ∀ y ∉ Y, c * S.spacing (j x) ≤ dist x y) (x y : X) :
    S.spacing h ^ (2 + D) * ‖Y.indicator F x - Y.indicator F y‖ ≤
      2 * c ^ (-D) * S.L ^ 8 * K * dist x y ^ D := by
  have hh := S.spacing_pos h
  have hhD : 0 < S.spacing h ^ (2 + D) := Real.rpow_pos_of_pos hh _
  -- the constant of both bounds, in the distances of the space
  set b : ℝ := K * S.L ^ 8 / S.spacing h ^ (2 + D) with hb
  have hb₀ : 0 ≤ b := by positivity
  have hsup : ∀ x ∈ Y, ‖F x‖ ≤ b * S.spacing (j x) ^ D := fun x hx ↦ by
    have h₁ := S.sq_spacing_mul_norm_le_of_layer_decay hA hD hD' hK (hF x hx)
    rw [Real.div_rpow (S.spacing_pos _).le hh.le] at h₁
    have hhD' : 0 < S.spacing h ^ D := Real.rpow_pos_of_pos hh D
    rw [hb, Real.rpow_add hh, Real.rpow_two]
    refine le_of_mul_le_mul_left (h₁.trans_eq ?_) (pow_pos hh 2)
    field_simp
  have hnear : ∀ x ∈ Y, ∀ y ∈ Y, dist x y ≤ c * S.spacing (j x) →
      ‖F x - F y‖ ≤ b * dist x y ^ D := fun x hx y hy hxy ↦ by
    have h₁ := S.rpow_spacing_mul_le hA hD hD'
      (mul_nonneg hK (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) D))
      ((hloc x hx y hy hxy).trans_eq (mul_right_comm _ _ _))
    rw [hb, div_mul_eq_mul_div, le_div_iff₀' hhD]
    exact h₁.trans_eq (mul_right_comm _ _ _)
  have hglobal := norm_indicator_sub_le_rpow (a := b) hD hc (fun x _ ↦ (S.spacing_pos (j x)).le)
    hb₀ hsup (fun x hx y hy hxy ↦ ?_) hY x y
  · have hcD : 1 ≤ c ^ (-D) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc hc' (by linarith)
    rw [max_eq_right (by nlinarith)] at hglobal
    refine (mul_le_mul_of_nonneg_left hglobal hhD.le).trans_eq ?_
    rw [hb]
    field_simp
  -- the larger of the two spacings is the one of `x` or the one of `y`
  · rcases max_choice (S.spacing (j x)) (S.spacing (j y)) with hm | hm <;> rw [hm] at hxy
    · exact hnear x hx y hy hxy
    · rw [dist_comm] at hxy ⊢
      rw [norm_sub_rev]
      exact hnear y hy x hx hxy

end Scales

end CoreLean.WilsonLoop
