module

public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Products over the fibres of a map and of a coarser map

If `k' : ι → κ'` is constant on the fibres of `k : ι → κ`, every fibre of `k'` is a disjoint union
of fibres of `k`. Two functions on a finite type with the same products over the fibres of `k`
therefore have the same products over the fibres of `k'`.

## Main statements

* `finprod_subtype_eq_prod_filter`, `finsum_subtype_eq_sum_filter`: the product over a subtype as a
  product over a finset.
* `finprod_fiber_congr_of_factorsThrough`, `finsum_fiber_congr_of_factorsThrough`.
-/

public section

/-- The product over the subtype of a decidable predicate on a finite type, as a product over a
finset. -/
@[to_additive /-- The sum over the subtype of a decidable predicate on a finite type, as a sum over
a finset. -/]
theorem finprod_subtype_eq_prod_filter {ι M : Type*} [Fintype ι] [CommMonoid M] (p : ι → Prop)
    [DecidablePred p] (f : ι → M) : ∏ᶠ i : {i // p i}, f i = ∏ i with p i, f i := by
  rw [finprod_subtype_eq_finprod_cond]
  exact finprod_cond_eq_prod_of_cond_iff f (by simp)

/-- **Equal products over the fibres of a map give equal products over the fibres of a coarser
map.** That `k'` is coarser than `k` is the relation `Function.FactorsThrough`, so `k'` need not be
given as a composite with `k`. -/
@[to_additive /-- **Equal sums over the fibres of a map give equal sums over the fibres of a coarser
map.** That `k'` is coarser than `k` is the relation `Function.FactorsThrough`, so `k'` need not be
given as a composite with `k`. -/]
theorem finprod_fiber_congr_of_factorsThrough {ι κ κ' M : Type*} [Finite ι] [CommMonoid M]
    {k : ι → κ} {k' : ι → κ'} (hk : k'.FactorsThrough k) {f g : ι → M}
    (h : ∀ j, ∏ᶠ i : {i // k i = j}, f i = ∏ᶠ i : {i // k i = j}, g i) (j' : κ') :
    ∏ᶠ i : {i // k' i = j'}, f i = ∏ᶠ i : {i // k' i = j'}, g i := by
  classical
  have := Fintype.ofFinite ι
  have split (u : ι → M) : ∏ᶠ i : {i // k' i = j'}, u i =
      ∏ j ∈ ({i | k' i = j'} : Finset ι).image k, ∏ᶠ i : {i // k i = j}, u i := by
    rw [finprod_subtype_eq_prod_filter]
    refine (Finset.prod_image' u fun i hi ↦ ?_).symm
    rw [finprod_subtype_eq_prod_filter, Finset.filter_filter]
    refine Finset.prod_congr (Finset.filter_congr fun i' _ ↦ ?_) fun _ _ ↦ rfl
    exact ⟨fun hi' ↦ ⟨(hk hi').trans (Finset.mem_filter.1 hi).2, hi'⟩, And.right⟩
  rw [split, split]
  exact Finset.prod_congr rfl fun j _ ↦ h j
