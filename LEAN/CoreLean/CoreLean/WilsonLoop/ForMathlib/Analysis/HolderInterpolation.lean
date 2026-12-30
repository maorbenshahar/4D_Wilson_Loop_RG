module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Interpolation.KFunctional
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.Mean
public import Mathlib.Tactic.FieldSimp

/-!
# Hölder interpolation and discrete derivatives

## Main statements

* `norm_sub_le_rpow_mul_of_holder_of_bounded` interpolates a uniform bound and a Hölder bound.
* `norm_discreteDeriv_le_interp` bounds a forward derivative using its Hölder modulus and
  the supremum of the function.

## Implementation notes

A segment with `⌈t / a⌉₊` bonds reaches distance `t`, but every left endpoint is closer than
`t`. This permits the use of a real comparison length even below one lattice spacing.

## References

Supplement `lem:two-run-one-cube` (e) and `def:two-run-families`.
-/

public section

open Finset Real

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- Interpolate a uniform bound with the Hölder modulus in Supplement
`lem:two-run-one-cube` (e), including the endpoint `β = β₀`. -/
theorem norm_sub_le_rpow_mul_of_holder_of_bounded {f : X → E} {A b β₀ β : ℝ}
    (hβ : 0 < β) (hββ₀ : β ≤ β₀) (hb₀ : 0 ≤ b)
    (hA : ∀ x, ‖f x‖ ≤ A) (hb : ∀ x y, ‖f x - f y‖ ≤ b * dist x y ^ β₀) (x y : X) :
    ‖f x - f y‖ ≤ (2 * A) ^ (1 - β / β₀) * b ^ (β / β₀) * dist x y ^ β := by
  have h₀ := hβ.trans_le hββ₀
  have hθ : β / β₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h₀).2 hββ₀⟩
  have hxy : ‖f x - f y‖ ≤ 2 * A :=
    (norm_sub_le _ _).trans ((add_le_add (hA x) (hA y)).trans_eq (two_mul A).symm)
  refine (le_rpow_mul_rpow_of_le hθ (norm_nonneg _) hxy (hb x y)).trans_eq ?_
  rw [Real.mul_rpow hb₀ (by positivity), ← Real.rpow_mul dist_nonneg,
    mul_div_cancel₀ _ h₀.ne', mul_assoc]

variable [NormedSpace ℝ E]

/-- A segment estimate for Supplement `lem:two-run-one-cube` (e). Only the two endpoint
values and the variation of the derivative from the starting point enter the bound. -/
theorem norm_discreteDeriv_le_of_segment {f : ℤ → E} {x : ℤ} {a t S R : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hx : ‖f x‖ ≤ S) (hend : ‖f (x + ⌈t / a⌉₊)‖ ≤ S)
    (h : ∀ i : ℕ, i * a < t →
      ‖a⁻¹ • (f (x + i + 1) - f (x + i)) - a⁻¹ • (f (x + 1) - f x)‖ ≤ R) :
    ‖a⁻¹ • (f (x + 1) - f x)‖ ≤ 2 * S / t + R := by
  let k := ⌈t / a⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have htk : t ≤ k * a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  let D (i : ℕ) := a⁻¹ • (f (x + i + 1) - f (x + i))
  let M := (k : ℝ)⁻¹ • ∑ i ∈ range k, D i
  have hM : ‖M - a⁻¹ • (f (x + 1) - f x)‖ ≤ R := by
    refine norm_inv_smul_sum_sub_le hk (card_range k) fun i hi ↦ h i ?_
    exact (lt_div_iff₀ ha).mp (Nat.lt_ceil.mp (mem_range.mp hi))
  have hsum : ∑ i ∈ range k, D i = a⁻¹ • (f (x + k) - f x) := by
    simp only [D, ← Finset.smul_sum]
    congr 1
    simpa only [Nat.cast_succ, add_assoc, Nat.cast_zero, add_zero] using
      sum_range_sub (fun i : ℕ ↦ f (x + i)) k
  have hm : ‖M‖ ≤ 2 * S / t := by
    dsimp only [M]
    rw [hsum, smul_smul, ← mul_inv, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_eq_div]
    have hS := (norm_nonneg _).trans hx
    exact div_le_div₀ (by positivity) ((norm_sub_le _ _).trans
      ((add_le_add hend hx).trans_eq (two_mul S).symm)) ht htk
  rw [norm_sub_rev] at hM
  exact (norm_le_norm_sub_add _ M).trans ((add_le_add hM hm).trans_eq (add_comm ..))

/-- Supplement `lem:two-run-one-cube` (e), discrete interpolation in one lattice direction
with spacing `a` and comparison length `ℓ`. -/
theorem norm_discreteDeriv_le_interp {f : ℤ → E} {a ℓ S H β : ℝ}
    (ha : 0 < a) (haℓ : 2 * a ≤ ℓ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hS : ∀ x, ‖f x‖ ≤ S)
    (hH : ∀ x y, ‖a⁻¹ • (f (x + 1) - f x) - a⁻¹ • (f (y + 1) - f y)‖ ≤
      H * (a * |(x - y : ℝ)|) ^ β)
    (x : ℤ) :
    ‖a⁻¹ • (f (x + 1) - f x)‖ ≤
      4 * S ^ (β / (1 + β)) * H ^ (1 / (1 + β)) + 4 / ℓ * S := by
  have hℓ : 0 < ℓ := by linarith
  have hS₀ := (norm_nonneg _).trans (hS x)
  have hH₀ : 0 ≤ H := by
    have h := (norm_nonneg _).trans (hH 1 0)
    simp only [Int.cast_one, Int.cast_zero, sub_zero, abs_one, mul_one] at h
    exact nonneg_of_mul_nonneg_left h (by positivity)
  have bound (t : ℝ) (ht : 0 < t) :
      ‖a⁻¹ • (f (x + 1) - f x)‖ ≤ 2 * S / t + H * t ^ β := by
    refine norm_discreteDeriv_le_of_segment ha ht (hS x) (hS _) fun i hi ↦ ?_
    refine (hH (x + i) x).trans ?_
    rw [Int.cast_add, Int.cast_natCast, add_sub_cancel_left, abs_of_nonneg (by positivity),
      mul_comm a]
    gcongr
  rcases hH₀.eq_or_lt with h | hHpos
  · refine (bound (ℓ / 2) (by positivity)).trans_eq ?_
    rw [← h, Real.zero_rpow (by positivity : 1 / (1 + β) ≠ 0)]
    ring
  rcases hS₀.eq_or_lt with h | hSpos
  · have hz := (norm_sub_le _ _).trans (add_le_add (hS (x + 1)) (hS x))
    rw [← h, add_zero] at hz
    rw [norm_smul, le_antisymm hz (norm_nonneg _), mul_zero]
    positivity
  let t := (S / H) ^ (1 / (1 + β))
  have ht : 0 < t := by unfold t; positivity
  have hpow : H * t ^ β = S / t := by
    rw [eq_div_iff ht.ne', mul_assoc, ← Real.rpow_add_one ht.ne', add_comm β]
    unfold t
    rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (by positivity),
      Real.rpow_one, mul_div_cancel₀ _ hHpos.ne']
  have hbal : S / t = S ^ (β / (1 + β)) * H ^ (1 / (1 + β)) := by
    unfold t
    rw [Real.div_rpow hSpos.le hHpos.le, div_div_eq_mul_div, mul_div_right_comm,
      show β / (1 + β) = 1 - 1 / (1 + β) by field_simp; ring,
      Real.rpow_sub hSpos, Real.rpow_one]
  -- Compare over twice the balancing length, capped at half the block length.
  have hvar : H * (2 * t) ^ β ≤ 2 * (S / t) := by
    rw [Real.mul_rpow (by norm_num) ht.le, mul_left_comm, hpow]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le one_le_two hβ1).trans_eq (Real.rpow_one 2))
      (by positivity)
  have hpos : 0 ≤ S / t := by positivity
  rw [mul_assoc 4, ← hbal]
  rcases le_total (2 * t) (ℓ / 2) with h | h
  · refine (bound (2 * t) (by positivity)).trans ?_
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    linarith [show 0 ≤ 4 / ℓ * S by positivity]
  · refine (bound (ℓ / 2) (by positivity)).trans ?_
    have hle : H * (ℓ / 2) ^ β ≤ H * (2 * t) ^ β := by gcongr
    rw [show 2 * S / (ℓ / 2) = 4 / ℓ * S by ring]
    linarith
