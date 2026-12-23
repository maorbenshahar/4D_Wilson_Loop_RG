import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.PosPart

/-!
# The positive part of a difference of products

## Main result

* `Finset.posPart_prod_sub_prod_le` bounds the positive part by the sum of the absolute
  differences of the factors times the indicator of the support of the first product.

## Implementation notes

The absolute estimate is `Finset.abs_prod_sub_prod_le`. The real versions in
`CoreLean.Threshold.abs_prod_sub_prod_le` and `CoreLean.Blocks.DomSeq.abs_prod_sub_prod_le`
also bound the absolute difference. Taking the positive part in [WL] `lem:soft-shells`
allows us to keep the support of just one product.
-/

namespace Finset

variable {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The one-sided product estimate of [WL] `lem:soft-shells`. The product of the indicators
is the indicator that the first product is nonzero. Only the second family needs to be
nonnegative. -/
theorem posPart_prod_sub_prod_le (s : Finset ι) {a b : ι → R} (ha : ∀ i ∈ s, |a i| ≤ 1)
    (hb : ∀ i ∈ s, b i ∈ Set.Icc 0 1) :
    (∏ i ∈ s, a i - ∏ i ∈ s, b i)⁺ ≤
      (∑ i ∈ s, |a i - b i|) * ∏ i ∈ s, if a i ≠ 0 then 1 else 0 := by
  rw [prod_boole]
  split_ifs with h
  · rw [mul_one, posPart_def]
    exact (sup_le (le_abs_self _) (abs_nonneg _)).trans (abs_prod_sub_prod_le s ha fun i hi ↦
      (abs_of_nonneg (hb i hi).1).trans_le (hb i hi).2)
  · have hz : ∏ i ∈ s, a i = 0 := not_not.mp (mt prod_ne_zero_iff.mp h)
    rw [hz, mul_zero]
    exact (posPart_eq_zero.mpr (sub_nonpos.mpr (prod_nonneg fun i hi ↦ (hb i hi).1))).le

end Finset
