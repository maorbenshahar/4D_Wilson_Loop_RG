module

public import CoreLean.WilsonLoop.Core.ExpansionDomains
public import CoreLean.WilsonLoop.Core.FieldReachedComponents

/-!
# The components of the parameters which are reached lie inside the next domain

In the expansions of a term (Core `def:term-pieces`) the parameters of the expansion `i` live on the
inner cubes, those of the sets `I_X`, and on the outer cubes `σ_i`.  The domain
`D°_{i+1} = B_i ∪ ⋃ I_X^∼`, `B_i = (D°_i ∪ σ_i)^∼`, is chosen such that every connected component of
these cubes which meets `D°_i^∼` lies in `D°_{i+1}` with a margin of one cube: such a component
consists of cubes of `σ_i` and of sets `I_X` which meet `B_i`, since two of the sets `I_X` are not
neighbours.  So a field with these parameters is the same on `D°_i^∼`, whether its pair is given on
`D°_{i+1}` or on a larger set (Core, the proof of `lem:term-pieces`(i)).

## Main statements

* `SimpleGraph.touchingPart_subset_of_adj`: a set which contains `s ∩ t` and with a vertex its
  neighbours in `s` contains the part of `s` which touches `t`.
* `Cubes.reachedPart_subset_shrink_expansionDomain`: the parameters which are reached from `D°_i^∼`
  lie in `(D°_{i+1})^{∼-1}`.
* `Cubes.expansionDomain_congr_of_lt`: the domain `D°_{i+1}` depends on the cubes of the expansions
  before it only.

## References

* Core `def:term-pieces`(i), `lem:term-pieces`(i), (ii).
-/

@[expose] public section

open Finset

noncomputable section

/-- **A set which contains `s ∩ t` and with a vertex its neighbours in `s`** contains the part of
`s` which touches `t`. -/
theorem SimpleGraph.touchingPart_subset_of_adj {α : Type*} [DecidableEq α] {Γ : SimpleGraph α}
    {s t q : Finset α} (h₀ : ∀ a ∈ s, a ∈ t → a ∈ q)
    (h : ∀ a ∈ q, a ∈ s → ∀ b ∈ s, Γ.Adj a b → b ∈ q) : Γ.touchingPart s t ⊆ q := fun a ha ↦ by
  obtain ⟨has, ht⟩ := mem_touchingPart.1 ha
  obtain ⟨b, hb, hbt⟩ := not_disjoint_iff.1 ht
  obtain ⟨-, hbs, hab⟩ := mem_part_componentsIn.1 hb
  have key {c : α} (hc : Γ.ReachableIn s b c) : c ∈ q := by
    induction hc with
    | refl => exact h₀ b hbs hbt
    | tail _ huv ih => exact h _ ih huv.2.1 _ huv.2.2 huv.1
  exact key hab.symm

namespace CoreLean.WilsonLoop.Cubes

variable {m : ℕ} [NeZero m] {κ : Type*} [Fintype κ] {I : κ → Finset (Fin 4 → ZMod m)}
  {D J A : Finset (Fin 4 → ZMod m)} {σ σ' : ℕ → Finset (Fin 4 → ZMod m)}

/-- The part which is reached grows with the set `A` from which it is reached. -/
theorem reachedPart_mono {T A' : Finset (Fin 4 → ZMod m)} (h : A ⊆ A') :
    reachedPart T J A ⊆ reachedPart T J A' :=
  inter_subset_inter_right (SimpleGraph.touchingPart_mono h)

/-- **The domains depend on the cubes of the expansions before them only** (Core
`def:term-pieces`(i): `Y₂(σ₁)`, `Y₃(σ₁, σ₂)`). -/
theorem expansionDomain_congr_of_lt {i : ℕ} (h : ∀ j < i, σ j = σ' j) :
    expansionDomain I D σ i = expansionDomain I D σ' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [expansionDomain, expansionDomain, ih fun j hj ↦ h j (hj.trans i.lt_succ_self),
      h i i.lt_succ_self]

/-- **The parameters of an expansion which are reached lie inside the next domain** (Core, the proof
of `lem:term-pieces`(i), with `def:term-pieces`(i)): if the sets `I_X` are not neighbours, a
connected component of the cubes `⋃ I_X ∪ σ_i` which meets `D°_i^∼` lies in `(D°_{i+1})^{∼-1}`. -/
theorem reachedPart_subset_shrink_expansionDomain
    (hI : Pairwise fun k l ↦ Disjoint (enlarge (I k)) (I l)) (i : ℕ) :
    reachedPart (univ.biUnion I ∪ σ i) J (enlarge (expansionDomain I D σ i)) ⊆
      shrink 1 (expansionDomain I D σ (i + 1)) := by
  set B := enlarge (expansionDomain I D σ i ∪ σ i) with hB
  have hσB : enlarge (σ i) ⊆ B := enlarge_mono subset_union_right
  -- the cubes of `σ_i` and of the sets `I_X` which meet `B_i`
  refine inter_subset_left.trans ((SimpleGraph.touchingPart_subset_of_adj
    (q := σ i ∪ meetingUnion I I B) (fun a ha haD ↦ ?_) fun a haq _ b hb hab ↦ ?_).trans ?_)
  · rcases mem_union.1 ha with ha | ha
    · obtain ⟨k, -, hk⟩ := mem_biUnion.1 ha
      exact mem_union_right _ (mem_meetingUnion.2
        ⟨k, ⟨a, mem_inter.2 ⟨hk, enlarge_mono subset_union_left haD⟩⟩, hk⟩)
    · exact mem_union_left _ ha
  · rcases mem_union.1 hb with hb | hb
    swap
    · exact mem_union_left _ hb
    obtain ⟨l, -, hl⟩ := mem_biUnion.1 hb
    refine mem_union_right _ (mem_meetingUnion.2 ⟨l, ?_, hl⟩)
    rcases mem_union.1 haq with ha | ha
    · exact ⟨b, mem_inter.2 ⟨hl, hσB (mem_enlarge.2 ⟨a, ha, touch_of_adj hab⟩)⟩⟩
    · obtain ⟨k, hk, hak⟩ := mem_meetingUnion.1 ha
      obtain rfl : k = l := by_contra fun hne ↦
        disjoint_left.1 (hI hne) (mem_enlarge.2 ⟨a, hak, touch_of_adj hab⟩) hl
      exact hk
  · rw [← enlargeIter_subset_iff, enlargeIter_one, expansionDomain_succ, ← hB]
    intro c hc
    obtain ⟨a, ha, hac⟩ := mem_enlarge.1 hc
    rcases mem_union.1 ha with ha | ha
    · exact mem_union_left _ (hσB (mem_enlarge.2 ⟨a, ha, hac⟩))
    · obtain ⟨k, hk, hak⟩ := mem_meetingUnion.1 ha
      exact mem_union_right _ (mem_meetingUnion.2 ⟨k, hk, mem_enlarge.2 ⟨a, hak, hac⟩⟩)

end CoreLean.WilsonLoop.Cubes
