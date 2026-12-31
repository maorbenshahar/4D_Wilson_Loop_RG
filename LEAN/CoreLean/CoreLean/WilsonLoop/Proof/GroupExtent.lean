module

public import CoreLean.WilsonLoop.Proof.RootedSums

/-!
# The extent of a connected group — [WL] `lem:group-covering`(iv)

## Main statements

* `IsStepLoops.dinf_le_of_mem_traversalSites` bounds the diameter of one traversal.
* `InsertionGroup.reachIndex_le_div_add_one` and `InsertionGroup.extent_le_of_isTouchConn`
  bound the comparison radii and the extent in terms of the number of cubes of the domain.

## Implementation notes

Each traversal of an interval has a fine site in the domain. Thus in fine units the
diameter bound `N * side` of `lem:coarse-cubes` suffices for the first reach. The comparison
ball adds at most three increments and changing the centre costs at most one traversal
in addition to the diameter.

## References

[WL] `def:dressed-loop`(ii), `lem:coarse-cubes`, `lem:group-covering`(iv).
-/

@[expose] public section

open Finset CoreLean.Blocks

namespace CoreLean.WilsonLoop

variable {n m s M : ℕ} [NeZero n] [NeZero m] {κ : Type*}
  {γ : κ → List (Bond n)} {h : s * m = n} {ℓ : κ → Loop m} {Λ : ℝ} {a : ℕ}

/-- A traversal of `s` fine bonds has diameter at most `s` ([WL] `lem:group-covering`(iv)). -/
theorem IsStepLoops.dinf_le_of_mem_traversalSites [Finite κ] (hγ : IsStepLoops γ s m h ℓ Λ a)
    {t : κ × ℕ} {x y : Site n} (hx : x ∈ traversalSites γ s t)
    (hy : y ∈ traversalSites γ s t) : dinf x y ≤ s := by
  classical
  let _ := Fintype.ofFinite κ
  subst h
  have hs : 0 < s := Nat.pos_of_mul_pos_right (NeZero.pos (s * m))
  have key (z : Site (s * m)) (hz : z ∈ traversalSites γ s t) :=
    (hγ.exists_siteAt_mem_of_mem_traversalsMeetingSites hs
      (mem_traversalsMeetingSites_of_mem_traversalSites hz (mem_singleton_self z))).2
  obtain ⟨i, hi, hi', hix⟩ := key x hx
  obtain ⟨j, hj, hj', hjy⟩ := key y hy
  rw [← mem_singleton.1 hix, ← mem_singleton.1 hjy]
  rcases le_total i j with hij | hji
  · exact (Loop.dinf_siteAt_le _ hij).trans (by omega)
  · rw [dinf_comm]
    exact (Loop.dinf_siteAt_le _ hji).trans (by omega)

namespace InsertionGroup

variable [DecidableEq κ] {g : CubeGrid n} {W : InsertionGroup g γ} {t : κ × ℕ}

omit [NeZero n] in
/-- A traversal counted by a group has a site in its domain ([WL] `lem:group-covering`(iv)). -/
theorem exists_site_mem_domain (ht : t ∈ W.traversals M) :
    ∃ x ∈ traversalSites γ (g.side / M) t, g.cubeOf x ∈ W.domain := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
  exact ⟨((γ p.1).get p.2).site, mem_biUnion.2 ⟨p.2, by simp, by simp⟩,
    W.bondCubes_subset_domain hp (CubeGrid.cubeOf_site_mem_bondCubes _)⟩

/-- The least reach index is bounded by rounding up the number of cubes in units of
`C_box` ([WL] `lem:group-covering`(iv)). -/
theorem reachIndex_le_div_add_one (hg : g.side = M * s) (hW : Cubes.IsTouchConn W.domain)
    (ht : t ∈ W.traversals M) :
    W.reachIndex M (boxConstant * M) t ≤ #W.domain / boxConstant + 1 := by
  have hM : 0 < M := Nat.pos_of_mul_pos_right (hg ▸ g.side_pos : 0 < M * s)
  obtain ⟨x, hx, hxd⟩ := exists_site_mem_domain ht
  refine Nat.sInf_le ⟨Nat.le_add_left _ _, fun y hy ↦ mem_siteNbhd.2 ⟨x, hx, ?_⟩⟩
  refine (hW.dinf_le_card_mul_side (CubeGrid.mem_unionSites.1 hy) hxd).trans ?_
  rw [hg, Nat.mul_div_cancel_left _ hM]
  have hN := Nat.lt_mul_div_succ (#W.domain) (by unfold boxConstant; norm_num : 0 < boxConstant)
  calc #W.domain * (M * s)
      ≤ boxConstant * (#W.domain / boxConstant + 1) * (M * s) := Nat.mul_le_mul_right _ hN.le
    _ ≤ boxConstant * M * (#W.domain / boxConstant + 1 + 1) * s := by
      rw [Nat.mul_add _ (#W.domain / boxConstant + 1) 1, Nat.add_mul]
      exact le_add_right (by apply le_of_eq; ring)

/-- **[WL] `lem:group-covering`(iv), extent**, for any insertion group with a connected
domain, on the loops of a step. -/
theorem extent_le_of_isTouchConn [Finite κ] (hg : g.side = M * s)
    (hγ : IsStepLoops γ s m h ℓ Λ a) (hW : Cubes.IsTouchConn W.domain) :
    W.extent M (boxConstant * M) ≤ 2 * (#W.domain : ℝ) + 3 * boxConstant + 1 := by
  have hM : 0 < M := Nat.pos_of_mul_pos_right (hg ▸ g.side_pos : 0 < M * s)
  have hd : g.side / M = s := by rw [hg, Nat.mul_div_cancel_left _ hM]
  have hside : M * (g.side / M) = g.side := by rw [hd, ← hg]
  have hl : s ≤ g.side := by rw [hg]; exact Nat.le_mul_of_pos_left _ hM
  have hrad (u) (hu : u ∈ W.traversals M) :
      boxConstant * M * (W.reachIndex M (boxConstant * M) u + 2) * (g.side / M) ≤
        (#W.domain + 3 * boxConstant) * g.side := by
    rw [hd, hg]
    calc _
        ≤ boxConstant * M * (#W.domain / boxConstant + 1 + 2) * s := by
          gcongr
          exact reachIndex_le_div_add_one hg hW hu
      _ = (boxConstant * (#W.domain / boxConstant) + 3 * boxConstant) * (M * s) := by ring
      _ ≤ _ := by gcongr; exact Nat.mul_div_le _ _
  have hb : W.extentRadius M (boxConstant * M) ≤
      (2 * #W.domain + 3 * boxConstant + 1) * g.side := by
    refine Nat.sInf_le fun t ht z hz ↦ ?_
    obtain ⟨x, hx, hxd⟩ := exists_site_mem_domain ht
    refine mem_siteNbhd.2 ⟨x, hx, ?_⟩
    rw [add_mul, add_mul, mul_assoc 2, one_mul]
    rcases mem_union.1 hz with hz | hz
    · have := hW.dinf_le_card_mul_side (CubeGrid.mem_unionSites.1 hz) hxd
      omega
    obtain ⟨u, hu, hzu⟩ := mem_biUnion.1 hz
    obtain ⟨y, hy, hyd⟩ := exists_site_mem_domain hu
    obtain ⟨v, hv, hzv⟩ := mem_siteNbhd.1 hzu
    rw [hd] at hv hy
    have hvy := hγ.dinf_le_of_mem_traversalSites hv hy
    have hyx := hW.dinf_le_card_mul_side hyd hxd
    have hzv' := hzv.trans (hrad u hu)
    rw [add_mul] at hzv'
    exact (dinf_triangle z y x).trans
      ((Nat.add_le_add_right (dinf_triangle z v y) _).trans (by omega))
  rw [extent, hside, div_le_iff₀ (by exact_mod_cast g.side_pos : (0 : ℝ) < g.side)]
  exact_mod_cast hb

end InsertionGroup

end CoreLean.WilsonLoop
