module

public import CoreLean.WilsonLoop.Core.SiteNeighbourhood

/-!
# The sites of a set at a given distance from another set

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) selects points by their `ℓ^∞`-distance from a
union of cubes, often at half the side of the cubes: the corners of the plaquettes tested by
`χ_{h,1/2}` lie "at distance at least `½ M R_{h+1} a_{h+1}` from `W_h`" (`def:box-fluctuation`(v)),
and the set `𝖷_⋆` of `lem:label-data-real` is that of the points of `X` at the distance at least
`½ M R_{h+1} a_{h+1}` from `W_h^{∼2}`.  This file names the set of such sites.

## Main definitions

* `CoreLean.WilsonLoop.farSites d A T`: the sites `x` of `T` with `d < 2 |x - y|_∞` for every site
  `y` of `A`, the sites of `T` whose distance from the closed union of the cells of `A` is at least
  `d / 2`.

## Main statements

* `CoreLean.WilsonLoop.mem_farSites`: membership; `CoreLean.WilsonLoop.mem_farSites_iff_le_of_odd`:
  for odd `d` the strict inequality may be read as `d ≤ 2 |x - y|_∞`;
  `CoreLean.WilsonLoop.mem_farSites_iff_lt_two_mul_infDinf`: in terms of the distance `infDinf x A`
  from `x` to `A`.
* `CoreLean.WilsonLoop.farSites_anti`: the set decreases as the distance grows;
  `CoreLean.WilsonLoop.farSites_mono`: it increases with `T` and decreases as `A` grows.
* `CoreLean.WilsonLoop.farSites_disjoint`, `CoreLean.WilsonLoop.farSites_subset_sdiff`: it does not
  meet `A`.
* `CoreLean.WilsonLoop.sdiff_subset_farSites`: if `A` is at the distance `D > 0` from the
  complement of `B`, the sites of `T` outside `B` are at the distance `D + ½` from `A`.
* `CoreLean.WilsonLoop.farSites_eq_sdiff_siteNbhd`: it is `T` without the closed neighbourhood
  (`siteNbhd`) of `A` of radius `⌊d/2⌋`.

## Implementation notes

* **Points and cells.**  A site `x` is a point of the lattice, and a set `A` of sites stands for the
  closed union of the cells `Δ₀(y)`, `y ∈ A`, of side one (`DistGE`).  For `x ∉ A` the
  `ℓ^∞`-distance of the point `x` from the cell of `y` is `|x - y|_∞ - ½`, which is at least `d / 2`
  iff `d < 2 |x - y|_∞`.  So `farSites d A T` is the set of the sites of `T` at the distance at
  least `d / 2` from the union of the cells of `A`, as in `Label.oldFarSites`
  (`lem:label-data-real`).
  The distance is doubled to keep the half sides `½ M R_j L^j` of the cubes exact.  The sites of
  `A` themselves are excluded, also for `d = 0` (`farSites_zero`).
* **Odd distances.**  The doubled distances `M R_j L^j` of the Core are odd
  (`CubeSystem.odd_M_mul_R_mul_pow`), and for odd `d` the conditions `d < 2 |x - y|_∞` (cells) and
  `d ≤ 2 |x - y|_∞` (points) agree (`mem_farSites_iff_le_of_odd`): the two readings of "at distance
  at least `d / 2`" select the same sites.

## References

* Core, `def:box-fluctuation`(v), `lem:label-data-real`, `def:lattices`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

variable {n : ℕ}

/-- **The sites of `T` at the distance at least `d / 2` from `A`**, for `d > 0`: the sites `x ∈ T`
with `d < 2 |x - y|_∞` for every `y ∈ A`, that is, whose distance `|x - y|_∞ - ½` from the cell of
every site `y` of `A` is at least `d / 2` (see the module docstring; for `d = 0` the sites of `A`
are still excluded).  Core, `def:box-fluctuation`(v): the
plaquettes "with every corner at distance at least `½ M R_{h+1} a_{h+1}` from `W_h`". -/
def farSites (d : ℕ) (A T : Finset (Site n)) : Finset (Site n) :=
  {x ∈ T | ∀ y ∈ A, d < 2 * dinf x y}

variable {d d' D : ℕ} {A A' T T' B : Finset (Site n)} {x : Site n}

@[simp]
theorem mem_farSites : x ∈ farSites d A T ↔ x ∈ T ∧ ∀ y ∈ A, d < 2 * dinf x y :=
  mem_filter

theorem farSites_subset : farSites d A T ⊆ T :=
  filter_subset _ _

/-- **Monotonicity in the distance**: a site at the distance `d' / 2` from `A` is at every smaller
distance `d / 2`. -/
theorem farSites_anti : Antitone (farSites · A T) := fun _ _ h _ hx ↦
  mem_farSites.2 ⟨(mem_farSites.1 hx).1, fun y hy ↦ h.trans_lt ((mem_farSites.1 hx).2 y hy)⟩

/-- The sites far from `A` increase with `T` and decrease as `A` grows. -/
theorem farSites_mono (hA : A ⊆ A') (hT : T ⊆ T') : farSites d A' T ⊆ farSites d A T' :=
  fun _ hx ↦ mem_farSites.2 ⟨hT (mem_farSites.1 hx).1, fun y hy ↦ (mem_farSites.1 hx).2 y (hA hy)⟩

@[simp]
theorem farSites_empty : farSites d ∅ T = T :=
  filter_true_of_mem fun _ _ _ h ↦ absurd h (notMem_empty _)

/-- The sites far from `A` lie outside `A` (compare `sdiff_disjoint`). -/
theorem farSites_disjoint : Disjoint (farSites d A T) A :=
  disjoint_left.2 fun x hx hxA ↦ by
    have := (mem_farSites.1 hx).2 x hxA
    rw [dinf_self] at this
    omega

@[deprecated (since := "2026-12-29")] alias disjoint_farSites := farSites_disjoint

/-- The sites far from `A` are sites of `T` outside `A`. -/
theorem farSites_subset_sdiff : farSites d A T ⊆ T \ A :=
  subset_sdiff.2 ⟨farSites_subset, farSites_disjoint⟩

/-- **Points and cells agree at odd distances**: for odd `d`, the sites of `T` at the distance at
least `d / 2` from the cells of `A` are those at the point distance at least `d / 2` from the sites
of `A`, `d ≤ 2 |x - y|_∞`. -/
theorem mem_farSites_iff_le_of_odd (hd : Odd d) :
    x ∈ farSites d A T ↔ x ∈ T ∧ ∀ y ∈ A, d ≤ 2 * dinf x y := by
  obtain ⟨m, rfl⟩ := hd
  rw [mem_farSites]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  omega

/-- **The far sites by the distance to `A`**: `x ∈ T` is far from `A` iff `d < 2 infDinf(x, A)`,
the distance `infDinf x A` being `⊤` for `A = ∅` (compare `mem_siteNbhd_iff_infDinf_le`). -/
theorem mem_farSites_iff_lt_two_mul_infDinf :
    x ∈ farSites d A T ↔ x ∈ T ∧ (d : ℕ∞) < 2 * infDinf x A := by
  rw [mem_farSites]
  refine and_congr_right fun _ ↦ ?_
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [infDinf_empty]
  obtain ⟨y, hy, hxy⟩ := exists_infDinf_eq x hA
  rw [hxy]
  norm_cast
  refine ⟨fun h ↦ h y hy, fun h z hz ↦ h.trans_le (Nat.mul_le_mul_left 2 ?_)⟩
  have := infDinf_le (x := x) hz
  rw [hxy] at this
  exact_mod_cast this

/-- At the distance `0` the far sites are the sites outside `A`. -/
@[simp]
theorem farSites_zero [NeZero n] : farSites 0 A T = T \ A := by
  ext x
  rw [mem_farSites, mem_sdiff]
  refine and_congr_right fun _ ↦ ⟨fun h hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have := h x hx
    rw [dinf_self] at this
    omega
  · have : 0 < dinf x y := dinf_pos.2 fun hxy ↦ h (hxy ▸ hy)
    omega

/-- **A set far from the complement of `B` is far from the sites outside `B`**: if `A` is at the
distance `D > 0` from `Bᶜ` (`DistGE`), the sites of `T` outside `B` are at the index distance at
least `D + 1` from `A`, hence in `farSites d A T` for `d ≤ 2 D + 1`. -/
theorem sdiff_subset_farSites [NeZero n] (h : DistGE D A Bᶜ) (hD : 0 < D) (hd : d ≤ 2 * D + 1) :
    T \ B ⊆ farSites d A T := fun x hx ↦ by
  rw [mem_sdiff] at hx
  refine mem_farSites.2 ⟨hx.1, fun y hy ↦ ?_⟩
  have := h y hy x (mem_compl.2 hx.2)
  rw [dinf_comm] at this
  omega

/-- **The far sites are the complement of a neighbourhood**: `farSites d A T` is `T` without the
closed neighbourhood of `A` of radius `⌊d/2⌋`, the largest index distance which is not more than
`d / 2`. -/
theorem farSites_eq_sdiff_siteNbhd [NeZero n] : farSites d A T = T \ siteNbhd A (d / 2) := by
  ext x
  simp only [mem_farSites, mem_sdiff, mem_siteNbhd, not_exists, not_and, not_le]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  omega

end CoreLean.WilsonLoop
