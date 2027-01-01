module

public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Products over the fibres of a map and of a coarser map

If `k' : ι → κ'` is constant on the fibres of `k : ι → κ`, every fibre of `k'` is a disjoint union
of fibres of `k`. Two functions on a finite type with the same products over the fibres of `k`
therefore have the same products over the fibres of `k'`.

## Main statements

* `finprod_fiber`, `finsum_fiber`: the product over a fibre as a product over a finset.
* `finprod_fiber_congr_of_refines`, `finsum_fiber_congr_of_refines`.
-/

public section

/-- The product over the fibre of a map from a finite type, as a product over a finset. -/
@[to_additive /-- The sum over the fibre of a map from a finite type, as a sum over a finset. -/]
theorem finprod_fiber {ι κ M : Type*} [Fintype ι] [DecidableEq κ] [CommMonoid M]
    (k : ι → κ) (j : κ) (f : ι → M) :
    ∏ᶠ i : {i // k i = j}, f i = ∏ i with k i = j, f i := by
  rw [finprod_eq_prod_of_fintype]
  exact (Finset.prod_subtype _ (by simp) f).symm

/-- **Equal products over the fibres of a map give equal products over the fibres of a coarser
map.** The coarser map `k'` is given by the relation `k i = k i' → k' i = k' i'`, not as a composite
with `k`. -/
@[to_additive /-- **Equal sums over the fibres of a map give equal sums over the fibres of a coarser
map.** The coarser map `k'` is given by the relation `k i = k i' → k' i = k' i'`, not as a composite
with `k`. -/]
theorem finprod_fiber_congr_of_refines {ι κ κ' M : Type*} [Finite ι] [CommMonoid M]
    {k : ι → κ} {k' : ι → κ'} (hk : ∀ i i', k i = k i' → k' i = k' i') {f g : ι → M}
    (h : ∀ j, ∏ᶠ i : {i // k i = j}, f i = ∏ᶠ i : {i // k i = j}, g i) (j' : κ') :
    ∏ᶠ i : {i // k' i = j'}, f i = ∏ᶠ i : {i // k' i = j'}, g i := by
  classical
  have := Fintype.ofFinite ι
  have split (u : ι → M) : ∏ᶠ i : {i // k' i = j'}, u i =
      ∏ j ∈ ({i | k' i = j'} : Finset ι).image k, ∏ᶠ i : {i // k i = j}, u i := by
    rw [finprod_fiber]
    refine (Finset.prod_image' u fun i hi ↦ ?_).symm
    rw [finprod_fiber, Finset.filter_filter]
    refine Finset.prod_congr (Finset.filter_congr fun i' _ ↦ ?_) fun _ _ ↦ rfl
    exact ⟨fun hi' ↦ ⟨(hk _ _ hi').trans (Finset.mem_filter.1 hi).2, hi'⟩, And.right⟩
  rw [split, split]
  exact Finset.prod_congr rfl fun j _ ↦ h j
