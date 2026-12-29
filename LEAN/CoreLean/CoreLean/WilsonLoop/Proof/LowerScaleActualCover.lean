module

public import CoreLean.WilsonLoop.Proof.LowerScaleActualBody

/-!
# Coverage of the lower readings by the cube estimate

`TermAction.far_or_remainder_of_notMem_lowerCubeTerms` identifies the terms left
in a body after `prop:lower-scale-chain`, as in the proof of `lem:component-cost`.
Use the domain in `π_n` to locate the cell or the actual base point. In particular,
the result applies to the new-only list, which tests domains instead of reading sets.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop.TermAction

open CubeGrid

variable {N n : ℕ} {C : CubeSystem} {Pe : Type*} {T : TermAction N C Pe} {ℓ : Label C n}
  {B : Finset (C.pi n ℓ.ord_le).Idx} {I : Finset (TermIndex C)} {k : TermIndex C}

private theorem mem_unionSites_of_topDomain {j : ℕ} {hj : j ≤ C.k}
    {X : Finset (C.pi j hj).Idx} (hn : j < n) (hs : ℓ.topDomain hj X ⊆ B)
    {x : Site C.size} (hx : x ∈ (C.pi j hj).unionSites X) : x ∈ (C.pi n ℓ.ord_le).unionSites B := by
  rw [Label.topDomain, dite_eq_left hn] at hs
  exact unionSites_mono hs (C.unionSites_enlargeIter_three_subset_scaleDomain hn ℓ.ord_le X
    (unionSites_mono (Cubes.subset_enlargeIter 3 X) hx))

open Classical in
/-- Core `lem:component-cost`, the other terms of `prop:r-local-terms`(iii).
When the domain is in the chosen cubes, only far regular terms and R-terms
can remain. A domain crossing out of the chosen cubes needs a separate test. -/
theorem far_or_remainder_of_notMem_lowerCubeTerms (hi : I ⊆ T.terms ℓ)
    (hk : k ∈ Label.lowerReadings n I \ B.biUnion ℓ.lowerCubeTerms)
    (hs : T.termDomain ℓ k ⊆ B) :
    (∃ j hj z X, k = .regular j hj z X ∧
      X ∈ ℓ.farDomains hj (C.pointCube j hj (C.pi j hj) z) z) ∨
    (∃ j hj X, k = .rTerm j hj X) := by
  obtain ⟨hk, hout⟩ := mem_sdiff.1 hk
  obtain ⟨hk, hp, hn, hb⟩ := mem_filter.1 hk
  rcases mem_union.1 (hi hk) with hm | hm
  swap
  · obtain ⟨_, _, rfl⟩ := mem_image.1 hm
    exact (Nat.lt_irrefl 0 hp).elim
  obtain ⟨j, -, hm⟩ := mem_biUnion.1 hm
  have hjn : j.val + 1 < n := (T.scale_of_mem_scaleTerms ℓ hm).symm.trans_lt hn
  let l : Fin n := ⟨j.val + 1, hjn⟩
  have hl : l ∈ univ.filter (fun a : Fin n ↦ 1 ≤ (a : ℕ)) :=
    mem_filter.2 ⟨mem_univ _, Nat.succ_pos _⟩
  unfold scaleTerms regularIndices at hm
  simp only [ite_eq_left hjn, mem_union, mem_image, mem_sigma] at hm
  rcases hm with ((((⟨q, -, rfl⟩ | ⟨⟨z, X⟩, ⟨-, hX⟩, rfl⟩) |
    ⟨⟨z, X⟩, ⟨hz, hX⟩, rfl⟩) | ⟨z, -, rfl⟩) | ⟨X, -, rfl⟩) | ⟨X, -, rfl⟩
  · exfalso
    apply hout
    have hc := unionSites_mono hs
      (Label.lowerCellCube_subset_unionSites_cellDomain (self_mem_siteBox _ _))
    refine mem_biUnion.2 ⟨_, mem_unionSites.1 hc, mem_biUnion.2 ⟨l, hl,
      mem_union_left _ (mem_image.2 ⟨q, mem_inner.2 ?_, rfl⟩)⟩⟩
    exact ((isUnion_sites _).of_dvd (C.pi_side_dvd_pi_of_le hjn.le ℓ.ord_le)).centre_mem_iff
      q |>.1 (mem_sites_cubeOf _)
  · exact .inl ⟨_, _, z, X, rfl, hX⟩
  · exfalso
    apply hout
    have hc := mem_unionSites_of_topDomain (ℓ := ℓ) hjn hs
      (mem_pointsIn.1 (mem_filter.1 hX).2.1)
    refine mem_biUnion.2 ⟨_, mem_unionSites.1 hc, mem_biUnion.2 ⟨l, hl,
      mem_union_right _ (mem_biUnion.2 ⟨z, mem_pointsIn.2 (mem_sites_cubeOf _),
        mem_insert_of_mem ?_⟩)⟩⟩
    rw [ite_eq_left (mem_pointsIn.1 hz)]
    exact mem_image.2 ⟨X, hX, rfl⟩
  · exfalso
    apply hout
    have hc := mem_unionSites_of_topDomain (ℓ := ℓ) hjn hs
      (mem_unionSites.2 (Cubes.subset_enlarge _ (mem_singleton_self _)))
    exact mem_biUnion.2 ⟨_, mem_unionSites.1 hc, mem_biUnion.2 ⟨l, hl,
      mem_union_right _ (mem_biUnion.2 ⟨z, mem_pointsIn.2 (mem_sites_cubeOf _),
        mem_insert_self _ _⟩)⟩⟩
  · exact .inr ⟨_, _, X, rfl⟩
  · exact ((Real.exp_pos _).ne' hb).elim

end CoreLean.WilsonLoop.TermAction

end
