module

public import CoreLean.WilsonLoop.Proof.YoungLoopRate
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecificLimits.Affine
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Decay of a polynomial initial error over a retained interval

## Main statements

* `eventually_mul_rpow_mul_pow_le_comparisonRate` bounds `B K^p q^m` by the comparison rate
  `w` of Supplement `eq:comparison-scales` after at least `H` steps, for every `0 ≤ q < 1`.
* `eventually_le_of_contraction` applies this to a recurrence with additive error at most
  `D w`. The threshold for `K` is uniform in the interval, the sequence and `D`.

## Implementation notes

Supplement `lem:young-constants` iterates the bounds on the birth maxima from `b₁ = K - 2H`.
The initial error has decayed by `l = K - H`, with `H = ⌊K^α / 8⌋` from `def:close-densities`.
Half the exponential decay absorbs the polynomial and the other half gives the rate `w`.
`le_geom_add_of_le_mul_add` iterates the recurrence from the initial order `b`.
-/

public section

namespace CoreLean.WilsonLoop.ComparisonScales

open Finset Filter

variable (S : ComparisonScales)

/-- The initial polynomial in Supplement `lem:young-constants` contributes at most `w`
after one retained interval. Both the power of `K` and the logarithmic power in
`eq:comparison-scales` may be arbitrary reals. -/
theorem eventually_mul_rpow_mul_pow_le_comparisonRate {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (B p : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ m : ℕ, S.intervalLength K ≤ m →
      B * (K : ℝ) ^ p * q ^ m ≤ S.comparisonRate K := by
  set a := 1 - q
  have ha : 0 < a := sub_pos.mpr hq'
  have hqa : q ≤ Real.exp (-a) := by
    simpa only [a, sub_sub_cancel] using Real.one_sub_le_exp_neg a
  have hc : 0 < a / 16 := by positivity
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / S.α) _ hc).comp
    ((tendsto_rpow_atTop S.α_pos).comp tendsto_natCast_atTop_atTop)).const_mul |B|
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_le_const one_pos,
    S.eventually_mul_exp_neg_le_comparisonRate hc (Real.exp a)] with K hB hw m hm
  simp only [Function.comp_apply] at hB
  rw [← Real.rpow_mul K.cast_nonneg, mul_div_cancel₀ _ S.α_pos.ne'] at hB
  -- Rounding H down costs at most a factor exp a.
  have hlag : (K : ℝ) ^ S.α / 8 ≤ m + 1 :=
    (S.lt_intervalLength_add_one K).le.trans (by gcongr)
  set E := Real.exp (-(a / 16) * (K : ℝ) ^ S.α) with hE
  have hpow : q ^ m ≤ E * (Real.exp a * E) := by
    calc q ^ m ≤ Real.exp (-a) ^ m := pow_le_pow_left₀ hq hqa m
      _ = Real.exp (m * -a) := (Real.exp_nat_mul _ _).symm
      _ ≤ E * (Real.exp a * E) := by
        rw [hE, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_left hlag ha.le]
  calc _ ≤ |B| * (K : ℝ) ^ p * (E * (Real.exp a * E)) := by
        gcongr
        exact le_abs_self B
    _ ≤ Real.exp a * E := by
        rw [← mul_assoc, mul_assoc |B|]
        exact mul_le_of_le_one_left (by positivity) hB
    _ ≤ S.comparisonRate K := hw

/-- Scalar iteration for the birth maxima in Supplement `lem:young-constants`.
The polynomial bound at `b` and the contraction with total additive error at most `D w`
are assumed here (expected from the separate estimates and `eq:two-run-density-operation`
in `lem:young-constants`). In particular, the additive bound must include the term
`s_i exp (-(i - b₀))`. No estimates before `b` are needed. -/
theorem eventually_le_of_contraction {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (B p : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ (b N : ℕ) (y : ℕ → ℝ) (D : ℝ), 0 ≤ D →
      y b ≤ B * (K : ℝ) ^ p →
      (∀ n ∈ Ico b N, y (n + 1) ≤ q * y n + D * S.comparisonRate K) →
      ∀ i ∈ Icc (b + S.intervalLength K) N,
        y i ≤ (1 + D / (1 - q)) * S.comparisonRate K := by
  filter_upwards [S.eventually_mul_rpow_mul_pow_le_comparisonRate hq hq' B p]
    with K hK b N y D hD hb hstep i hi
  obtain ⟨hbi, hiN⟩ := mem_Icc.mp hi
  set z := D / (1 - q) * S.comparisonRate K with hz
  have hz₀ : 0 ≤ z :=
    mul_nonneg (div_nonneg hD (sub_nonneg.mpr hq'.le)) (S.comparisonRate_nonneg K)
  have hfix : (1 - q) * z = D * S.comparisonRate K := by
    rw [hz, ← mul_assoc, mul_div_cancel₀ _ (sub_pos.mpr hq').ne']
  rw [add_mul, one_mul, ← sub_le_iff_le_add]
  calc y i - z ≤ q ^ (i - b) * (y b - z) := by
        refine sub_le_iff_le_add.mpr (le_geom_add_of_le_mul_add hq y z (by omega) ?_)
        intro k hk
        rw [hfix]
        exact hstep k (Ico_subset_Ico_right hiN hk)
    _ ≤ q ^ (i - b) * (B * (K : ℝ) ^ p) :=
      mul_le_mul_of_nonneg_left ((sub_le_self _ hz₀).trans hb) (pow_nonneg hq _)
    _ ≤ S.comparisonRate K := by rw [mul_comm]; exact hK _ (by omega)

end CoreLean.WilsonLoop.ComparisonScales
