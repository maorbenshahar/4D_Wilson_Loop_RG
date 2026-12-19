import Mathlib.Topology.Order.LeftRightNhds

/-!
# Properties eventually true on the right of a point

A property holds eventually in `𝓝[>] a` iff it holds on some interval `(a, u]`, `a < u`: the
form `∃ u > a, ∀ x, a < x → x ≤ u → p x` in which smallness conditions on a parameter are often
stated.  Combining such conditions is then `Filter.Eventually.and`.

## Main statements

* `eventually_nhdsGT_iff_exists_forall_le`: `∀ᶠ x in 𝓝[>] a, p x` iff `p` holds on some
  `(a, u]` with `a < u`; the `Filter.Eventually` form of `mem_nhdsGT_iff_exists_Ioc_subset`.
-/

open Set Filter

open scoped Topology

variable {α : Type*} [TopologicalSpace α] [LinearOrder α] [OrderTopology α]

/-- **A property holds eventually on the right of `a` iff it holds on some `(a, u]`**, `a < u`:
the `Filter.Eventually` form of `mem_nhdsGT_iff_exists_Ioc_subset`. -/
theorem eventually_nhdsGT_iff_exists_forall_le [NoMaxOrder α] [DenselyOrdered α] {a : α}
    {p : α → Prop} : (∀ᶠ x in 𝓝[>] a, p x) ↔ ∃ u, a < u ∧ ∀ x, a < x → x ≤ u → p x :=
  mem_nhdsGT_iff_exists_Ioc_subset.trans <| exists_congr fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h _ hx hxu ↦ h ⟨hx, hxu⟩, fun h _ hx ↦ h _ hx.1 hx.2⟩
