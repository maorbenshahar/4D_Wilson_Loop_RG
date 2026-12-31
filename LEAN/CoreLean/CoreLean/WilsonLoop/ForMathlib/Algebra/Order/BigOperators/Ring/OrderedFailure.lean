module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Tactic.Linarith

/-!
# The excess of one ordered product over another

Let `a` and `b` be two families of factors in `[0, 1]`, indexed by a finite set `s` of a linear
order: the tests of two runs, in the order in which they are made. The excess
`(∏ b - ∏ a)⁺` is bounded by a telescoping sum in which the change of the factor `i` is
multiplied by the prefix `∏_{j < i} a j`. The `i`-th factors therefore need to be compared only
where all the preceding factors of the first product are positive.

## Main results

* `Finset.prod_sub_prod_le_sum_prod_lt_mul`: `∏ b - ∏ a ≤ ∑ i, (∏_{j < i} a j) * c i` if
  `b i - a i ≤ c i` whenever the prefix is positive and `a i < b i`.
* `Finset.prod_lt_mul_one_sub_le`: `(∏_{j < i} a j) * (1 - a i) ≤ 1 - ∏ a`, the first failure at
  `i` is a failure of the product.
* `Finset.posPart_prod_sub_prod_sub_failure_le`: if the change of the factor `i` is at most
  `d i * (1 - a i) + e i`, then after subtraction of the allowance `(∑ d) * (1 - ∏ a)` the
  excess is at most `∑ i, (∏_{j < i} a j) * e i`.
* `Finset.posPart_prod_sub_prod_sub_failure_le_one_sub`: the same remainder is at most
  `1 - ∏ a`.

## Implementation notes

The prefix is the product over the `j ∈ s` with `j < i`, so `s` may have gaps. The telescope is
Mathlib's `Finset.prod_sub_ordered`. The estimates `Finset.abs_prod_sub_prod_le` and
`Finset.posPart_prod_sub_prod_le` bound all differences without the prefix and require a
comparison of every pair of factors.

## References

Supplement `sec:two-run-density-operation`, `eq:excess-tests`.
-/

public section

namespace Finset

variable {ι R : Type*} [LinearOrder ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {s : Finset ι} {a b c d e : ι → R}

/-- **The telescoping bound with the prefix of the first product** (Supplement
`sec:two-run-density-operation`, displacement of the tests). The factors `a i` and `b i` are
compared only if all earlier factors `a j` are positive and `a i < b i`. -/
theorem prod_sub_prod_le_sum_prod_lt_mul (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, b i ∈ Set.Icc 0 1) (hc : ∀ i ∈ s, 0 ≤ c i)
    (h : ∀ i ∈ s, 0 < ∏ j ∈ s with j < i, a j → a i < b i → b i - a i ≤ c i) :
    ∏ i ∈ s, b i - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (∏ j ∈ s with j < i, a j) * c i := by
  have telescope := prod_sub_ordered s b fun i ↦ b i - a i
  simp only [sub_sub_cancel] at telescope
  rw [telescope, sub_sub_cancel]
  refine sum_le_sum fun i hi ↦ ?_
  have hprefix : 0 ≤ ∏ j ∈ s with j < i, a j :=
    prod_nonneg fun j hj ↦ ha j (mem_filter.1 hj).1
  have hsuffix : 0 ≤ ∏ j ∈ s with i < j, b j :=
    prod_nonneg fun j hj ↦ (hb j (mem_filter.1 hj).1).1
  have hsuffix_le : ∏ j ∈ s with i < j, b j ≤ 1 :=
    prod_le_one₀ (fun j hj ↦ (hb j (mem_filter.1 hj).1).1)
      fun j hj ↦ (hb j (mem_filter.1 hj).1).2
  rw [mul_right_comm, mul_comm]
  obtain hzero | hpos := hprefix.eq_or_lt
  · simp [← hzero]
  refine mul_le_mul_of_nonneg_left ?_ hprefix
  obtain hle | hlt := le_or_gt (b i) (a i)
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) hsuffix).trans (hc i hi)
  · exact (mul_le_of_le_one_right (sub_nonneg.2 hlt.le) hsuffix_le).trans (h i hi hpos hlt)

/-- If all factors before `i` pass and the factor `i` fails, the product fails:
`(∏_{j < i} a j) * (1 - a i) ≤ 1 - ∏ a` for factors in `[0, 1]`. -/
theorem prod_lt_mul_one_sub_le (ha : ∀ i ∈ s, a i ∈ Set.Icc 0 1) {i : ι} (hi : i ∈ s) :
    (∏ j ∈ s with j < i, a j) * (1 - a i) ≤ 1 - ∏ j ∈ s, a j := by
  have hprefix_le : ∏ j ∈ s with j < i, a j ≤ 1 :=
    prod_le_one₀ (fun j hj ↦ (ha j (mem_filter.1 hj).1).1)
      fun j hj ↦ (ha j (mem_filter.1 hj).1).2
  have hprod : ∏ j ∈ s, a j ≤ (∏ j ∈ s with j < i, a j) * a i := by
    have hnotMem : i ∉ s.filter (· < i) := by simp
    have hsub : insert i (s.filter (· < i)) ⊆ s := insert_subset hi (filter_subset _ _)
    rw [mul_comm, ← prod_insert hnotMem]
    exact prod_le_prod_of_subset_of_le_one₀ hsub (fun j hj ↦ (ha j hj).1)
      fun j hj _ ↦ (ha j hj).2
  linarith

/-- **The excess of an ordered product after the allowance for the densities** (Supplement
`eq:excess-tests`, the telescope with the A prefix on `{P_B > P_A}`). The allowance `d i`
multiplies the failure `1 - a i` and accounts for the change of the gauge density. The error
`e i` accounts for the displacement of the test, and keeps the prefix `∏_{j < i} a j`.

The factors are compared only where the second product is larger, all earlier factors `a j` are
positive and `a i < b i`. No comparison is needed after a first factor `a j = 0`. -/
theorem posPart_prod_sub_prod_sub_failure_le (ha : ∀ i ∈ s, a i ∈ Set.Icc 0 1)
    (hb : ∀ i ∈ s, b i ∈ Set.Icc 0 1) (hd : ∀ i ∈ s, 0 ≤ d i) (he : ∀ i ∈ s, 0 ≤ e i)
    (h : ∏ i ∈ s, a i < ∏ i ∈ s, b i → ∀ i ∈ s,
      0 < ∏ j ∈ s with j < i, a j → a i < b i → b i - a i ≤ d i * (1 - a i) + e i) :
    (∏ i ∈ s, b i - ∏ i ∈ s, a i - (∑ i ∈ s, d i) * (1 - ∏ i ∈ s, a i))⁺ ≤
      ∑ i ∈ s, (∏ j ∈ s with j < i, a j) * e i := by
  have hfailure : 0 ≤ 1 - ∏ i ∈ s, a i :=
    sub_nonneg.2 (prod_le_one₀ (fun i hi ↦ (ha i hi).1) fun i hi ↦ (ha i hi).2)
  have hrhs : 0 ≤ ∑ i ∈ s, (∏ j ∈ s with j < i, a j) * e i :=
    sum_nonneg fun i hi ↦
      mul_nonneg (prod_nonneg fun j hj ↦ (ha j (mem_filter.1 hj).1).1) (he i hi)
  rw [posPart_def]
  refine sup_le ?_ hrhs
  obtain hle | hlt := le_or_gt (∏ i ∈ s, b i) (∏ i ∈ s, a i)
  · linarith [mul_nonneg (sum_nonneg hd) hfailure]
  rw [sub_le_iff_le_add']
  calc ∏ i ∈ s, b i - ∏ i ∈ s, a i
      ≤ ∑ i ∈ s, (∏ j ∈ s with j < i, a j) * (d i * (1 - a i) + e i) :=
        prod_sub_prod_le_sum_prod_lt_mul (fun i hi ↦ (ha i hi).1) hb
          (fun i hi ↦ add_nonneg (mul_nonneg (hd i hi) (sub_nonneg.2 (ha i hi).2)) (he i hi))
          (h hlt)
    _ = ∑ i ∈ s, d i * ((∏ j ∈ s with j < i, a j) * (1 - a i)) +
          ∑ i ∈ s, (∏ j ∈ s with j < i, a j) * e i := by
        simp only [mul_add, sum_add_distrib, mul_left_comm]
    _ ≤ (∑ i ∈ s, d i) * (1 - ∏ i ∈ s, a i) +
          ∑ i ∈ s, (∏ j ∈ s with j < i, a j) * e i := by
        rw [sum_mul]
        gcongr with i hi
        · exact hd i hi
        · exact prod_lt_mul_one_sub_le ha hi

omit [LinearOrder ι] in
/-- The remainder of the excess in `Finset.posPart_prod_sub_prod_sub_failure_le` is at most the
failure `1 - ∏ a` of the first product (Supplement `eq:excess-tests`, `E_0 ≤ 1 - P_A`). No
comparison of the factors is needed. -/
theorem posPart_prod_sub_prod_sub_failure_le_one_sub (ha : ∀ i ∈ s, a i ∈ Set.Icc 0 1)
    (hb : ∀ i ∈ s, b i ∈ Set.Icc 0 1) (hd : ∀ i ∈ s, 0 ≤ d i) :
    (∏ i ∈ s, b i - ∏ i ∈ s, a i - (∑ i ∈ s, d i) * (1 - ∏ i ∈ s, a i))⁺ ≤
      1 - ∏ i ∈ s, a i := by
  have hfailure : 0 ≤ 1 - ∏ i ∈ s, a i :=
    sub_nonneg.2 (prod_le_one₀ (fun i hi ↦ (ha i hi).1) fun i hi ↦ (ha i hi).2)
  have hb_le : ∏ i ∈ s, b i ≤ 1 :=
    prod_le_one₀ (fun i hi ↦ (hb i hi).1) fun i hi ↦ (hb i hi).2
  rw [posPart_def]
  exact sup_le (by linarith [mul_nonneg (sum_nonneg hd) hfailure]) hfailure

end Finset
