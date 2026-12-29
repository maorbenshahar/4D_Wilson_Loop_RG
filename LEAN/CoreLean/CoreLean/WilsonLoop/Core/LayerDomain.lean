module

public import CoreLean.CollarDomain

/-!
# A set with layers of cubes of the walks adjoined

The operators of a sequence of domains on a support are formed on a Dirichlet domain which consists
of a set and of layers of cubes of side `M_w a₀` around it (Core, after `def:step-setting`, "The
support of the step": `Ω₁` with `2(R_W + 12)` layers).  Upstream's `SeqDom.collarDomain` is `Ω₁`
with one layer.  Here the set and the number of layers are arbitrary: the first field of the chain
(Core `def:chain-fields`) needs the domain of `Ω₁ ∪ 𝒵`, with the set `𝒵` of the treated components.

## Main definitions

* `Lattices.SeqDom.layerDomain`: the union of the cubes of side `Ma₀` with a point within `k Ma₀` of
  a set `A`.

## Main statements

* `mem_layerDomain`, `exists_dist_le_of_mem_layerDomain`: it contains the points within `k Ma₀` of
  `A`, and lies within `(k + 1) Ma₀` of `A`.
* `isWide_layerDomain`: it is a wide Dirichlet domain if `Ω₁ ⊆ A` and `5L ≤ kM`.
* `gridDirichlet_layerDomain`: it is a union of cells of the walk grid, by
  `gridDirichlet_biUnion_cell`, which has this for every union of such cells.

## References

* Core `def:dirichlet-domain`, `def:step-setting`, `def:walk-cubes`, `def:chain-fields`.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

namespace Lattices.SeqDom

variable (S : SeqDom)

/-- **The set `A` with `k` layers of cubes adjoined** (Core, after `def:step-setting`): the union of
the cubes of side `Ma₀` which have a point within `k Ma₀` of `A`. -/
def layerDomain (k : ℕ) (A : Set (Tor (ellT S.L S.mT))) : Set (Tor (ellT S.L S.mT)) :=
  ⋃ c ∈ {c | c ∈ Lat (ellT S.L S.mT) S.collarSide ∧
    ∃ v ∈ cell S.collarSide c, ∃ y ∈ A, dist v y ≤ k * S.collarSide}, cell S.collarSide c

/-- Upstream's Dirichlet domain of a step on a support is `Ω₁` with one layer. -/
theorem layerDomain_one_Ω : S.layerDomain 1 (S.Ω 1) = S.collarDomain := by
  simp only [layerDomain, collarDomain, Nat.cast_one, one_mul]

variable {S} {k : ℕ} {A : Set (Tor (ellT S.L S.mT))}

/-- The domain contains the points within `k Ma₀` of the set. -/
theorem mem_layerDomain {z y : Tor (ellT S.L S.mT)} (hy : y ∈ A) (h : dist z y ≤ k * S.collarSide) :
    z ∈ S.layerDomain k A := by
  obtain ⟨c, hc, hz⟩ := cells_cover S.collarSide_pos z
  exact mem_iUnion₂.2 ⟨c, ⟨hc, z, hz, y, hy, h⟩, hz⟩

/-- The domain lies within `(k + 1) Ma₀` of the set. -/
theorem exists_dist_le_of_mem_layerDomain {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.layerDomain k A) :
    ∃ y ∈ A, dist z y ≤ (k + 1) * S.collarSide := by
  obtain ⟨c, ⟨-, v, hv, y, hy, h⟩, hzc⟩ := mem_iUnion₂.1 hz
  have h₁ : dist z c ≤ S.collarSide / 2 := Metric.mem_closedBall.1 hzc
  have h₂ : dist v c ≤ S.collarSide / 2 := Metric.mem_closedBall.1 hv
  refine ⟨y, hy, ?_⟩
  linarith only [dist_triangle z c y, dist_triangle c v y, h₁, dist_comm c v ▸ h₂, h]

/-- The domain contains the set. -/
theorem subset_layerDomain : A ⊆ S.layerDomain k A := fun z hz ↦
  mem_layerDomain hz (by rw [dist_self]; exact mul_nonneg k.cast_nonneg S.collarSide_pos.le)

/-- **The domain is wide** (Core `def:dirichlet-domain`), if the set contains `Ω₁` and the layers
have the thickness `5a₁` at least. -/
theorem isWide_layerDomain (hA : S.Ω 1 ⊆ A) (hk : 5 * S.L ≤ k * S.L ^ S.mM) :
    S.IsWide (S.layerDomain k A) := by
  refine Or.inr fun z ⟨y, hy, h⟩ ↦ mem_layerDomain (hA hy) (h.trans ?_)
  rw [sp_succ, collarSide, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (Lattices.sp_pos S.Lpos 0).le

/-- **A union of cells of the walk grid is a Dirichlet domain of the walks** (Core
`def:dirichlet-domain`(i)). -/
theorem gridDirichlet_biUnion_cell (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {A : Set (Tor (ellT S.L S.mT))} (hA : A ⊆ Lat (ellT S.L S.mT) S.collarSide) :
    WalkBridge.GridDirichlet S hM hR (⋃ c ∈ A, cell S.collarSide c) := by
  refine Or.inr fun y hy ↦ ?_
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
  choose g hg using hA hc
  have hcg : WalkBridge.qT (ellT S.L S.mT) (fun i ↦ (g i : ℝ) * S.collarSide) = c :=
    funext fun ν ↦ (hg ν).symm
  refine ⟨g, ?_⟩
  change dist y (WalkBridge.qT (ellT S.L S.mT) fun i ↦ (g i : ℝ) * S.collarSide) ≤
      S.collarSide / 2 ∧
    ∀ z, dist z (WalkBridge.qT (ellT S.L S.mT) fun i ↦ (g i : ℝ) * S.collarSide) ≤
      S.collarSide / 2 → z ∈ _
  rw [hcg]
  exact ⟨hyc, fun z hz ↦ mem_iUnion₂.2 ⟨c, hc, hz⟩⟩

/-- **The domain is a Dirichlet domain of the walks** (Core `def:dirichlet-domain`(i)): a union of
cells of the walk grid of scale zero. -/
theorem gridDirichlet_layerDomain (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) :
    WalkBridge.GridDirichlet S hM hR (S.layerDomain k A) :=
  gridDirichlet_biUnion_cell hM hR fun _ hc ↦ hc.1

end Lattices.SeqDom

end CoreLean
