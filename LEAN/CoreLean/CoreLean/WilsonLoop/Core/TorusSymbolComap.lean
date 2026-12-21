import CoreLean.WilsonLoop.Core.TorusSymbol

/-!
# Symbols along a reindexing of the tori

The symbol of a family of tori indexed along a filter `l` (`IsTorusSymbolAlong`) speaks only of
the tori eventually along `l`.  So it is a symbol along every finer filter, and along the pullback
`l.comap f` of the family reindexed along any map `f : β → α`; conversely a symbol of the
reindexed family is one of the family when the range of `f` is in `l`.  Reindexing along the
inclusion of the indices where a property holds eventually along `l` turns the hypotheses of a
rule which hold eventually into hypotheses which hold everywhere: the rules of the symbols are
proved under the latter and read along `l` (`IsTorusSymbolAlong.of_comap_subtype`).

## Main statements

* `IsTorusSymbolAlong.filter_mono`: a symbol along `l` is a symbol along every `l' ≤ l`.
* `IsTorusSymbolAlong.comap`, `IsTorusSymbolAlong.of_comap`: symbols along a filter and along its
  pullbacks.
* `IsTorusSymbolAlong.of_comap_subtype`: the same along the indices where a property holds
  eventually.
-/

open Filter

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι] {E : Type*} [TopologicalSpace E] {α β : Type*} {l l' : Filter α}
  {K : α → ℕ} {S : Finset ℤ} {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
  {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}

namespace IsTorusSymbolAlong

/-- **A symbol along a filter is a symbol along every finer filter.** -/
theorem filter_mono (h : IsTorusSymbolAlong l K S g M) (hl : l' ≤ l) :
    IsTorusSymbolAlong l' K S g M where
  periodic_left := h.periodic_left
  periodic_right := h.periodic_right
  continuousOn := h.continuousOn
  eventually_apply_torusMomentum := h.eventually_apply_torusMomentum.filter_mono hl

/-- **A symbol along a filter is a symbol along its pullback** to any other indices of the tori:
the symbol is eventually the family along `l`, hence along `l.comap f`. -/
theorem comap (h : IsTorusSymbolAlong l K S g M) (f : β → α) :
    IsTorusSymbolAlong (l.comap f) (fun b ↦ K (f b)) S (fun b ↦ g (f b)) M where
  periodic_left := h.periodic_left
  periodic_right := h.periodic_right
  continuousOn := h.continuousOn
  eventually_apply_torusMomentum := h.eventually_apply_torusMomentum.comap f

/-- **A symbol on the tori of a set of indices in the filter is a symbol along the filter**: if the
range of `f : β → α` is in `l`, a symbol of the family pulled back along `f`, along
`Filter.comap f l`, is a symbol of the family along `l`.  With `f = Subtype.val` for a predicate
holding eventually along `l` (`IsTorusSymbolAlong.of_comap_subtype`), this reads a family whose
rules of the symbols hold only on the tori of large side, such as the tori of the chain which
admit the step, on all the tori. -/
theorem of_comap {f : β → α} (hf : Set.range f ∈ l)
    (h : IsTorusSymbolAlong (l.comap f) (fun b ↦ K (f b)) S (fun b ↦ g (f b)) M) :
    IsTorusSymbolAlong l K S g M where
  periodic_left := h.periodic_left
  periodic_right := h.periodic_right
  continuousOn := h.continuousOn
  eventually_apply_torusMomentum := by
    filter_upwards [Filter.eventually_comap.1 h.eventually_apply_torusMomentum, hf]
      with a ha ⟨b, hb⟩
    subst hb
    exact ha b rfl

/-- **A symbol along a subfamily which contains eventually every index is a symbol along the
filter**: `IsTorusSymbolAlong.of_comap` for the inclusion of the indices where `p` holds. -/
theorem of_comap_subtype {p : α → Prop} (hp : ∀ᶠ a in l, p a)
    (h : IsTorusSymbolAlong (l.comap ((↑) : Subtype p → α)) (fun b ↦ K b) S (fun b ↦ g b) M) :
    IsTorusSymbolAlong l K S g M :=
  h.of_comap (by rwa [Subtype.range_coe_subtype])

end IsTorusSymbolAlong

end CoreLean.WilsonLoop
