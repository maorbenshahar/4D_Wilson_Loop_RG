import CoreLean.WilsonLoop.Core.SiteSets

/-!
# Neighbourhoods of sets of sites, and the cubes which meet a bond

Two pieces of the geometry of the groups of [WL] Section `sec:dressed-loops`(a) and the remark
before `def:dressed-loop`, on the fine lattice `(ℤ / n ℤ)⁴`:

* the *dependence set* `X^+_W` of a group is the closed `ℓ^∞`-neighbourhood of radius `8M` (in
  the units of the fine lattice) of its domain `X_W`, a union of cubes of a grid `π_j`.  Its sites
  are the sites within the `ℓ^∞`-distance `8M` of a site of `X_W`
  (`CoreLean.WilsonLoop.siteNbhd`).  Since `8M` is less than the side of a cube of `π_j`, it lies in
  the union `X_W^∼` of the cubes which touch `X_W`
  (`CoreLean.WilsonLoop.CubeGrid.siteNbhd_unionSites_subset_enlarge`);
* the domain `X_W` contains the cubes of `π_j` which *meet a fine bond* of the intervals of the
  group (`CoreLean.WilsonLoop.CubeGrid.bondCubes`).

## Main definitions

* `CoreLean.WilsonLoop.siteNbhd S ρ`: the sites within the `ℓ^∞`-distance `ρ` of a site of `S`.
* `CoreLean.WilsonLoop.CubeGrid.bondCubes g b`: the cubes of the grid `g` which meet the fine bond
  `b`, the cubes of its two ends.

## Main statements

* `CoreLean.WilsonLoop.mem_siteNbhd`, `CoreLean.WilsonLoop.mem_siteNbhd_iff_infDinf_le`: the
  neighbourhood is the set of the sites within the distance `ρ` of `S`.
* `CoreLean.WilsonLoop.CubeGrid.siteNbhd_unionSites_subset_enlargeIter`: the neighbourhood of
  radius at most `s r` of a union `X` of cubes of side `s` lies in `X^{∼r}`;
  `CoreLean.WilsonLoop.CubeGrid.siteNbhd_unionSites_subset_enlarge`: of radius at most `s`, in
  `X^∼`.

## Implementation notes

* **The neighbourhood is a set of sites.**  The closed neighbourhood of radius `ρ ∈ ℕ` of a union
  `X` of closed cubes of odd side is a subset of the torus; a site lies in it iff it lies within the
  index distance `ρ` of a site of `X`, the faces of the cubes lying at half-integer coordinates.
  The neighbourhood is not a union of cubes, and the configurations on it are those on the bonds
  between its sites.
* **The cubes which meet a bond.**  The ends of a fine bond are sites, which lie in the interiors
  of their cubes; a bond whose ends lie in two cubes crosses their common wall at its midpoint, a
  point of no third closed cube.  So the closed cubes which meet the closed bond are the cubes of
  its two ends.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section
  `sec:dressed-loops`(a) (the domain `X_W`) and the paragraph before `def:dressed-loop` (the
  dependence set `X^+_W`).
* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:grids`, `def:localisation`(ii).
-/

open Finset

namespace CoreLean.WilsonLoop

open Blocks

variable {n : ℕ} [NeZero n]

/-! ### The neighbourhoods of a set of sites -/

section SiteNbhd

variable {S S' : Finset (Site n)} {ρ ρ' : ℕ} {x : Site n}

/-- **The closed `ℓ^∞`-neighbourhood of radius `ρ` of a set of sites** (the dependence set `X^+_W`
of [WL], the paragraph before `def:dressed-loop`, with `ρ = 8M`): the sites within the
`ℓ^∞`-distance `ρ` of a site of `S`. -/
def siteNbhd (S : Finset (Site n)) (ρ : ℕ) : Finset (Site n) :=
  S.biUnion fun y ↦ siteBox y ρ

@[simp]
theorem mem_siteNbhd : x ∈ siteNbhd S ρ ↔ ∃ y ∈ S, dinf x y ≤ ρ := by
  simp [siteNbhd, mem_siteBox]

/-- The neighbourhood is the set of the sites within the distance `ρ` of `S`. -/
theorem mem_siteNbhd_iff_infDinf_le : x ∈ siteNbhd S ρ ↔ infDinf x S ≤ ρ := by
  rw [mem_siteNbhd]
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ (infDinf_le hy).trans (by exact_mod_cast hxy), fun h ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp at h
  · obtain ⟨y, hy, hxy⟩ := exists_infDinf_eq x hS
    exact ⟨y, hy, by rw [hxy] at h; exact_mod_cast h⟩

theorem subset_siteNbhd (S : Finset (Site n)) (ρ : ℕ) : S ⊆ siteNbhd S ρ :=
  fun x hx ↦ mem_siteNbhd.2 ⟨x, hx, by simp⟩

theorem siteNbhd_mono (hS : S ⊆ S') (hρ : ρ ≤ ρ') : siteNbhd S ρ ⊆ siteNbhd S' ρ' :=
  fun _ hx ↦
    let ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
    mem_siteNbhd.2 ⟨y, hS hy, hxy.trans hρ⟩

@[simp]
theorem siteNbhd_zero (S : Finset (Site n)) : siteNbhd S 0 = S := by
  ext x
  simp [mem_siteNbhd, dinf_eq_zero]

@[simp]
theorem siteNbhd_empty (ρ : ℕ) : siteNbhd (∅ : Finset (Site n)) ρ = ∅ := by
  simp [siteNbhd]

theorem siteNbhd_union (S S' : Finset (Site n)) (ρ : ℕ) :
    siteNbhd (S ∪ S') ρ = siteNbhd S ρ ∪ siteNbhd S' ρ :=
  union_biUnion

/-- The neighbourhood of a neighbourhood lies in the neighbourhood of the sum of the radii. -/
theorem siteNbhd_siteNbhd_subset (S : Finset (Site n)) (ρ ρ' : ℕ) :
    siteNbhd (siteNbhd S ρ) ρ' ⊆ siteNbhd S (ρ + ρ') := fun x hx ↦ by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
  obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 hy
  exact mem_siteNbhd.2 ⟨z, hz, (dinf_triangle x y z).trans (by omega)⟩

end SiteNbhd

namespace CubeGrid

variable (g : CubeGrid n)

/-! ### The neighbourhoods of the unions of cubes -/

variable {g} in
/-- **A site near a union of cubes lies in a cube near it**: a site within the distance `ρ ≤ s r`
of a union `X` of cubes of side `s` lies in a cube of `X^{∼r}`. -/
theorem cubeOf_mem_enlargeIter_of_mem_siteNbhd {X : Finset g.Idx} {ρ r : ℕ}
    (hρ : ρ ≤ g.side * r) {x : Site n} (hx : x ∈ siteNbhd (g.unionSites X) ρ) :
    g.cubeOf x ∈ Cubes.enlargeIter r X := by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
  refine Cubes.mem_enlargeIter.2 ⟨g.cubeOf y, mem_unionSites.1 hy, Cubes.Near.symm ?_⟩
  refine near_cubeOf_iff_dinf_centre_le.2 ?_
  have hy' := mem_siteBox.1 (sites_subset_siteBox (g.cubeOf y) (mem_sites_cubeOf y))
  have := dinf_triangle x y (g.centre (g.cubeOf y))
  omega

/-- **The neighbourhood of radius at most `s r` of a union `X` of cubes of side `s` lies in
`X^{∼r}`** (`def:localisation`(ii)). -/
theorem siteNbhd_unionSites_subset_enlargeIter {X : Finset g.Idx} {ρ r : ℕ}
    (hρ : ρ ≤ g.side * r) :
    siteNbhd (g.unionSites X) ρ ⊆ g.unionSites (Cubes.enlargeIter r X) := fun _ hx ↦
  mem_unionSites.2 (cubeOf_mem_enlargeIter_of_mem_siteNbhd hρ hx)

/-- **The neighbourhood of radius at most the side of a union `X` of cubes lies in `X^∼`**: the
dependence set `X^+_W` of a group, of radius `8M` less than the side of the cubes of the grids
`π_j`, `j ≥ 1`, lies in the union of the cubes which touch its domain `X_W` ([WL], the paragraph
before `def:dressed-loop`). -/
theorem siteNbhd_unionSites_subset_enlarge {X : Finset g.Idx} {ρ : ℕ} (hρ : ρ ≤ g.side) :
    siteNbhd (g.unionSites X) ρ ⊆ g.unionSites (Cubes.enlarge X) :=
  g.siteNbhd_unionSites_subset_enlargeIter (r := 1) (by rwa [mul_one])

/-! ### The cubes which meet a bond -/

omit [NeZero n]

/-- **The cubes which meet a fine bond** ([WL] `sec:dressed-loops`(a), the domain of a group):
the closed cubes of the grid which meet the closed bond `b` are the cubes of its two ends. -/
def bondCubes (b : Bond n) : Finset g.Idx := {g.cubeOf b.site, g.cubeOf b.plus}

variable {g}

@[simp]
theorem mem_bondCubes {b : Bond n} {c : g.Idx} :
    c ∈ g.bondCubes b ↔ c = g.cubeOf b.site ∨ c = g.cubeOf b.plus := by
  simp [bondCubes]

theorem cubeOf_site_mem_bondCubes (b : Bond n) : g.cubeOf b.site ∈ g.bondCubes b := by simp

theorem cubeOf_plus_mem_bondCubes (b : Bond n) : g.cubeOf b.plus ∈ g.bondCubes b := by simp

theorem bondCubes_nonempty (b : Bond n) : (g.bondCubes b).Nonempty :=
  ⟨_, cubeOf_site_mem_bondCubes b⟩

/-- A bond and its reverse meet the same cubes. -/
@[simp]
theorem bondCubes_rev [NeZero n] (b : Bond n) : g.bondCubes b.rev = g.bondCubes b := by
  ext c
  rw [mem_bondCubes, mem_bondCubes, Bond.rev_site, Bond.rev_plus, or_comm]

end CubeGrid

end CoreLean.WilsonLoop
