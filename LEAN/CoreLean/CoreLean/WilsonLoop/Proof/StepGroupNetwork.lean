module

public import CoreLean.WilsonLoop.Proof.ClusterDiameter
public import CoreLean.WilsonLoop.Proof.StepGroupCovering
public import CoreLean.WilsonLoop.Proof.StepGroupGas

/-!
# The network of a group of the step and the diameter of a cluster

## Main definitions

`StepGroup.network` consists of the fine sites of the constituent bodies and the sites of
the bonds in the arcs. The union over a cluster is the network after [WL]
`eq:reference-partition`.

## Main statements

* `StepGroup.network_subset` puts the network inside the union of the domain cubes.
* `StepGroup.dinfDiam_biUnion_domain_le_of_isCluster` bounds the diameter of the union of
  the domains by one cube side per cube, counted with multiplicity.
* `StepGroup.dinfDiam_biUnion_network_le_of_isCluster` and
  `StepGroup.mul_dinfDiam_biUnion_network_le_cost` give the diameter and cost inequalities
  for the cluster tail.

## Implementation notes

We apply the cluster diameter estimate to the domains. Incompatible groups share a cube,
so the contact distance for these sets is zero. The coefficient `M L^(k+1)` in fine units is
`M L` in units of scale `k`. The source allows an extra cube side per group.

## References

[WL] `eq:bodies`, `lem:group-covering`(iv)–(v), `eq:reference-partition`, `def:amplitude`,
`eq:network-diameter`, `eq:cluster-tail`.
-/

@[expose] public section

open Finset CoreLean.Blocks

noncomputable section

namespace CoreLean.WilsonLoop.StepGroup

open TermConstituent

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk' : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k}
  {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)}
  {P : Finset (Finset (C.pi (k + 1) hk').Idx)}

section Network

variable [Finite κ]

open scoped Classical in
/-- The network of a group of the step in fine sites ([WL] after `eq:reference-partition`).
The bodies in `eq:bodies` include the groups of old occurrences and, through the supports
of marked polymers, the clusters of links and vacuum occurrences. Each arc contributes the
site of every bond in it. -/
def network (A : StepGroup hk' F P) : Finset (Site C.size) :=
  A.constituents.biUnion bodySites ∪
    A.toInsertionGroup.places.biUnion fun p ↦ {((γ p.1).get p.2).site}

/-- Membership in the network by a body or an arc ([WL] after `eq:reference-partition`). -/
theorem mem_network {A : StepGroup hk' F P} {x : Site C.size} :
    x ∈ A.network ↔ (∃ u ∈ A.constituents, x ∈ bodySites u) ∨
      ∃ p ∈ A.toInsertionGroup.places, x = ((γ p.1).get p.2).site := by
  simp only [network, mem_union, mem_biUnion, mem_singleton]

/-- The domain covers the network ([WL] `lem:group-covering`(iv)). -/
theorem network_subset (A : StepGroup hk' F P) :
    A.network ⊆ (C.pi (k + 1) hk').unionSites A.toInsertionGroup.domain := by
  intro x hx
  rcases mem_network.1 hx with ⟨u, hu, hx⟩ | ⟨p, hp, rfl⟩
  · exact CubeGrid.unionSites_mono ((bodyCubes_bounds u).1.trans (A.bodyCubes_subset_domain hu))
      (CubeGrid.subset_unionSites_meeting _ hx)
  · exact CubeGrid.mem_unionSites.2 (A.toInsertionGroup.bondCubes_subset_domain hp
      (CubeGrid.cubeOf_site_mem_bondCubes _))

end Network

variable [Fintype κ] {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r)

include hF hP hγ

/-- A domain has diameter at most one cube side per cube, in fine sites
([WL] `lem:group-covering`(iv), `eq:network-diameter`). -/
theorem dinfDiam_domain_le (A : StepGroup hk' F P) :
    dinfDiam ((C.pi (k + 1) hk').unionSites A.toInsertionGroup.domain) ≤
      (C.pi (k + 1) hk').side * #A.toInsertionGroup.domain :=
  (A.isTouchConn_domain hF hP hγ).dinfDiam_unionSites_le.trans_eq (Nat.mul_comm _ _)

variable (act : StepGroup hk' F P → ℂ) {Γ : Multiset (StepGroup hk' F P)}
  (hΓ : (gas act).IsCluster Γ)

include hΓ

open scoped Classical in
/-- The diameter of the union of the domains of a cluster, counting cubes with multiplicity
([WL] `eq:network-diameter`). A shared cube gives a common site by `lem:group-covering`(v). -/
theorem dinfDiam_biUnion_domain_le_of_isCluster :
    dinfDiam (Γ.toFinset.biUnion fun A ↦
        (C.pi (k + 1) hk').unionSites A.toInsertionGroup.domain) ≤
      (C.pi (k + 1) hk').side * (Γ.map fun A ↦ #A.toInsertionGroup.domain).sum := by
  let g := C.pi (k + 1) hk'
  let X (A : StepGroup hk' F P) := g.unionSites A.toInsertionGroup.domain
  have hdiam := hΓ.dinfDiam_biUnion_le X (s := 0) (by
    intro A _ B _ _ h
    obtain ⟨Δ, hA, hB⟩ := not_disjoint_iff.1 (not_disjoint_domain_of_incompatible hF h)
    refine ⟨g.centre Δ, CubeGrid.mem_unionSites.2 ?_, g.centre Δ,
      CubeGrid.mem_unionSites.2 ?_, (dinf_self _).le⟩ <;> rwa [CubeGrid.cubeOf_centre])
  rw [← Multiset.sum_map_mul_left]
  exact hdiam.trans (Multiset.sum_map_le_sum_map _ _ fun A _ ↦ A.dinfDiam_domain_le hF hP hγ)

open scoped Classical in
/-- **The diameter of the network of a cluster** ([WL] `eq:network-diameter`).
In fine units the coefficient is one cube side, saving the factor two in the source. -/
theorem dinfDiam_biUnion_network_le_of_isCluster :
    (dinfDiam (Γ.toFinset.biUnion network) : ℝ) ≤
      (C.pi (k + 1) hk').side * (Γ.map fun A ↦ A.toInsertionGroup.size C.M).sum := by
  have hsub := dinfDiam_mono (biUnion_mono (s := Γ.toFinset) fun A _ ↦ A.network_subset)
  have hd := hsub.trans (dinfDiam_biUnion_domain_le_of_isCluster hF hP hγ act hΓ)
  refine (Nat.cast_le.2 hd).trans ?_
  rw [Nat.cast_mul, Nat.cast_multiset_sum, Multiset.map_map]
  exact mul_le_mul_of_nonneg_left
    (Multiset.sum_map_le_sum_map _ _ fun A _ ↦ A.toInsertionGroup.card_domain_le_size C.M)
    (Nat.cast_nonneg _)

open scoped Classical in
/-- The additive cost `a°(Γ)` of [WL] `def:amplitude` controls the network diameter in fine
units with rate `ν / (32 · side)` (`eq:network-diameter`, for `eq:cluster-tail`). -/
theorem mul_dinfDiam_biUnion_network_le_cost {ν : ℝ} (hν : 0 ≤ ν) :
    ν / (32 * (C.pi (k + 1) hk').side) * dinfDiam (Γ.toFinset.biUnion network) ≤
      ν / 32 * (Γ.map fun A ↦ A.toInsertionGroup.size C.M).sum := by
  have hs : 0 < ((C.pi (k + 1) hk').side : ℝ) := Nat.cast_pos.2 (CubeGrid.side_pos _)
  have hd := dinfDiam_biUnion_network_le_of_isCluster hF hP hγ act hΓ
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
  rw [← mul_assoc, div_mul_eq_div_div, div_mul_cancel₀ _ hs.ne']

end CoreLean.WilsonLoop.StepGroup
