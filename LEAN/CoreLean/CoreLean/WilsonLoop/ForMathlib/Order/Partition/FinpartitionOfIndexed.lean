import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Partition.Finpartition
import Mathlib.Order.Setoid.Partition

/-!
# The finite partition of an indexed partition

An indexed partition `P : IndexedPartition (fun a ↦ (t a : Set α))` of a finite type `α` into
finite sets `t a`, `a : κ` (Mathlib's `IndexedPartition`: the sets are nonempty, pairwise disjoint
and cover `α`), is a finite partition of `univ` whose parts are the sets `t a`
(`Finpartition.ofIndexed`), and `a ↦ t a` is a bijection of the index type onto its parts
(`Finpartition.equivPartsOfIndexed`).  This is `Finpartition.ofExistsUnique` for the image of
`t`, with the index of the parts kept.

A Mathlib candidate, for `Mathlib/Order/Partition/Finpartition.lean`.

## Main definitions

* `Finpartition.ofIndexed`: the finite partition of `univ` into the sets `t a`.
* `Finpartition.equivPartsOfIndexed`: the bijection `a ↦ t a` of the index type onto the parts.

## Main statements

* `IndexedPartition.injective`: the sets of an indexed partition are distinct.
-/

open Finset

/-- **The sets of an indexed partition are distinct**, being nonempty and pairwise disjoint. -/
theorem IndexedPartition.injective {ι α : Type*} {s : ι → Set α} (P : IndexedPartition s) :
    Function.Injective s := fun _ _ h ↦ P.eq_of_mem (P.some_mem _) (h ▸ P.some_mem _)

namespace Finpartition

variable {κ α : Type*} [Fintype κ] [Fintype α] [DecidableEq α] {t : κ → Finset α}

/-- **The finite partition of an indexed partition**: the partition of `univ` into the sets `t a`,
for an indexed partition of `α` into the sets `t a`, `a : κ`. -/
@[simps! parts]
def ofIndexed (P : IndexedPartition fun a ↦ (t a : Set α)) : Finpartition (univ : Finset α) :=
  ofExistsUnique (univ.image t) (fun _ _ ↦ subset_univ _)
    (fun x _ ↦ ⟨t (P.index x), ⟨mem_image_of_mem t (mem_univ _), P.mem_index x⟩, by
      rintro _ ⟨hp, hxp⟩
      obtain ⟨b, -, rfl⟩ := mem_image.1 hp
      rw [P.eq_of_mem (s := fun a ↦ (t a : Set α)) hxp (P.mem_index x)]⟩)
    fun h₀ ↦ by
      obtain ⟨a, -, h₀⟩ := mem_image.1 h₀
      simpa [h₀] using P.some_mem a

/-- **The indices of an indexed partition are the parts of `ofIndexed`**: the bijection
`a ↦ t a`. -/
noncomputable def equivPartsOfIndexed (P : IndexedPartition fun a ↦ (t a : Set α)) :
    κ ≃ (ofIndexed P).parts :=
  Equiv.ofBijective (fun a ↦ ⟨t a, mem_image_of_mem t (mem_univ a)⟩)
    ⟨fun a b hab ↦ P.injective (congrArg ((↑) : Finset α → Set α) congr($hab.1)),
      fun p ↦ by
        obtain ⟨a, -, hp⟩ := mem_image.1 p.2
        exact ⟨a, Subtype.ext hp⟩⟩

@[simp]
theorem coe_equivPartsOfIndexed_apply (P : IndexedPartition fun a ↦ (t a : Set α)) (a : κ) :
    (equivPartsOfIndexed P a : Finset α) = t a :=
  rfl

end Finpartition
