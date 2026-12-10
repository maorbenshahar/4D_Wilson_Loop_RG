import CoreLean.WilsonLoop.Core.ContractedLayers
import CoreLean.WilsonLoop.Core.CubeUnion
import CoreLean.WilsonLoop.Core.LinkedClasses
import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentsInCount

/-!
# The five geometric inequalities for the linear size — `lem:contracted-geometry`

Upstream's `CoreLean/ContractedGeometry.lean` and `CoreLean/ContractedCoarse.lean` prove the
inequalities of the Core's `lem:contracted-geometry` (`Continuum Limit Drafts/BALABAN_CORE.tex`)
for the infimum `CoreLean.Contracted.Grid.d` of `eq:contracted-size`, on upstream's grids of real
cubes, with families indexed by a `Fintype`.  This file states them for the linear size
`CubeGrid.linSizeRel` of our grids (`Core/LinearSize.lean`), with families indexed by a `Finset`,
together with `lem:cube-count`, and counts the components of unions of cubes.

## Main statements

* `Cubes.IsConn.subset_component`, `Cubes.IsConn.subset_of_mem_components`: a connected part of a
  union lies in one of its components.
* `Cubes.card_components_biUnion_le`, `Cubes.card_components_union_le`: a union has at most as
  many components as its pieces together; `Cubes.card_components_le_card`.
* `CubeGrid.linSizeRel_le_sum_linSize_add` (`lem:contracted-geometry`(i)),
  `CubeGrid.linSizeRel_le_sum_linSizeRel_of_separated` ((ii)),
  `CubeGrid.linSizeRel_le_sum_linSizeRel_of_subset` ((iv)): from upstream's `contracted_i`,
  `contracted_ii` and `contracted_iv`.
* `CubeGrid.card_le_linSize`, `CubeGrid.card_le_two_pow_nine_mul`: `lem:cube-count`,
  `#X ≤ 2⁸(2 + d(X)) ≤ 2⁹(1 + d(X))`, from upstream's `CoreLean.card_le_size`.
* `Cubes.enlargeIter_biUnion`, `CubeGrid.cover_biUnion`, `CubeGrid.activityCentre_biUnion`: the
  enlargement, the cover and `Z'₀` of a union are the unions.
* `Cubes.IsConn.cover_enlargeIter`: `Z'_l` is connected (`lem:contracted-geometry`(iii)).
* `CubeGrid.cover_eq_image_K`, `CubeGrid.d_coarse_eq`: the cover and the linear size of the
  coarser grid are upstream's.
* `CubeGrid.linSize_cover_enlargeIter_le`: `lem:contracted-geometry`(iii) for `l` layers, the
  absolute form, from `CoreLean.Contracted.Grid.contracted_iii_iterate_abs`
  (`Core/ContractedLayers.lean`).
* `CubeGrid.linSizeRel_cover_enlargeIter_le`: the relative form; stated, the case `l ≥ 2` not
  proved here.

## Implementation notes

* `Z'_l`, the smallest union of cubes of the coarser grid `G` which contains `Z^{∼l}`, is
  `CubeGrid.cover g G (Cubes.enlargeIter l Z)` for nested grids (`CubeGrid.cover_subset_iff`):
  `Z'_1` is `CubeGrid.meet g G Z`, and `Z'_3` is `CubeGrid.activityCentre g G Z`.
* The ratio `L` of the sides of nested grids is odd (`CubeGrid.odd_div_side`), so the grids of
  upstream's `CoreLean.Contracted.Grid.coarse` with `L = 2h + 1` cover all of them
  (`CubeGrid.meet_eq_prime`).

## References

* Core, `lem:contracted-geometry`(i)–(iv), `lem:cube-count`, `def:localisation`(i)–(iii), the
  proof of `lem:activity-sum` ("The linear size of `Z`").
-/

open Finset

namespace CoreLean.WilsonLoop

open SimpleGraph

/-! ### Components of unions of cubes -/

namespace Cubes

variable {m : ℕ} {X Y C : Finset (Fin 4 → ZMod m)} {c : Fin 4 → ZMod m}

/-- **A connected part of a union lies in the component of each of its cubes.** -/
theorem IsConn.subset_component (hY : IsConn Y) (hYX : Y ⊆ X) (hc : c ∈ Y) :
    Y ⊆ component X c := by
  rw [component_eq_part_componentsIn]
  exact subset_part_componentsIn_of_connected hY hYX hc

/-- **A connected part of a union lies in each component which it meets.** -/
theorem IsConn.subset_of_mem_components (hY : IsConn Y) (hYX : Y ⊆ X) (hC : C ∈ components X)
    (hYC : (Y ∩ C).Nonempty) : Y ⊆ C := by
  obtain ⟨c, hc⟩ := hYC
  obtain ⟨hcY, hcC⟩ := mem_inter.1 hc
  obtain ⟨d, -, rfl⟩ := mem_components.1 hC
  rw [← component_eq_of_mem hcC]
  exact hY.subset_component hYX hcY

/-- The components of a union are nonempty. -/
theorem nonempty_of_mem_components (hC : C ∈ components X) : C.Nonempty := by
  obtain ⟨d, hd, rfl⟩ := mem_components.1 hC
  exact ⟨d, self_mem_component hd⟩

/-- The components of a union lie in it. -/
theorem subset_of_mem_components (hC : C ∈ components X) : C ⊆ X := by
  obtain ⟨d, -, rfl⟩ := mem_components.1 hC
  exact component_subset X d

/-- The empty union has no components. -/
@[simp]
theorem components_empty : components (∅ : Finset (Fin 4 → ZMod m)) = ∅ := by
  classical
  simp [components]

/-- **A union has at most as many components as its pieces together** (Core, the proof of
`lem:activity-sum`, `eq:activity-sum-counts`). -/
theorem card_components_biUnion_le {ι : Type*} (I : Finset ι) (A : ι → Finset (Fin 4 → ZMod m)) :
    #(components (I.biUnion A)) ≤ ∑ i ∈ I, #(components (A i)) := by
  simp only [components_eq_parts_componentsIn]
  exact card_parts_componentsIn_biUnion_le I A

/-- `X ∪ Y` has at most as many components as `X` and `Y` together. -/
theorem card_components_union_le (X Y : Finset (Fin 4 → ZMod m)) :
    #(components (X ∪ Y)) ≤ #(components X) + #(components Y) := by
  simp only [components_eq_parts_componentsIn]
  exact card_parts_componentsIn_union_le X Y

/-- A union has at most as many components as cubes. -/
theorem card_components_le_card (X : Finset (Fin 4 → ZMod m)) : #(components X) ≤ #X := by
  rw [components_eq_parts_componentsIn]
  exact Finpartition.card_parts_le_card _

/-- A connected union has one component. -/
theorem card_components_of_isConn [NeZero m] (hX : IsConn X) : #(components X) = 1 := by
  rw [components_eq_singleton hX, card_singleton]

/-- The number of components of a union of cubes is that of the connected components of the
graph of its walls (upstream's `n_D` in `CoreLean.Contracted.Grid.contracted_i`). -/
theorem card_components_eq_natCard (X : Finset (Fin 4 → ZMod m)) :
    #(components X) =
      Nat.card ((wallGraph (ZMod m)).induce (X : Set (Fin 4 → ZMod m))).ConnectedComponent := by
  rw [components_eq_parts_componentsIn, natCard_connectedComponent_induce]

/-- `(⋃_i X_i)^{∼k} = ⋃_i X_i^{∼k}` (the sibling of `Cubes.enlargeIter_union`). -/
theorem enlargeIter_biUnion [NeZero m] {ι : Type*} (k : ℕ) (s : Finset ι)
    (X : ι → Finset (Fin 4 → ZMod m)) :
    enlargeIter k (s.biUnion X) = s.biUnion fun i ↦ enlargeIter k (X i) := by
  ext c'
  simp only [mem_enlargeIter, mem_biUnion]
  exact ⟨fun ⟨c, ⟨i, hi, hc⟩, hcc'⟩ ↦ ⟨i, hi, c, hc, hcc'⟩,
    fun ⟨i, hi, c, hc, hcc'⟩ ↦ ⟨c, ⟨i, hi, hc⟩, hcc'⟩⟩

end Cubes

/-! ### The inequalities (i), (ii) and (iv) -/

namespace CubeGrid

open Cubes

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- **`lem:contracted-geometry`(i)**: for a connected union `Y₀` of cubes, a finite family `𝒴` of
connected unions of cubes and a union `D` of cubes, `D` with `n_D` components, such that
`Y₀ = ⋃_{Y ∈ 𝒴} Y ∪ D`, `d(Y₀; D) ≤ ∑_{Y ∈ 𝒴} d(Y) + 3(#𝒴 + n_D - 1)`.  From upstream's
`CoreLean.Contracted.Grid.contracted_i`. -/
theorem linSizeRel_le_sum_linSize_add {Y₀ D : Finset g.Idx} (hY₀ : IsConn Y₀)
    (𝒴 : Finset (Finset g.Idx)) (h𝒴 : ∀ Y ∈ 𝒴, IsConn Y) (hcov : Y₀ = 𝒴.biUnion id ∪ D) :
    g.linSizeRel Y₀ D ≤
      ∑ Y ∈ 𝒴, g.linSize Y + 3 * ((#𝒴 : ℝ) + #(components D) - 1) := by
  have hDY₀ : D ⊆ Y₀ := hcov ▸ subset_union_right
  have h := Contracted.Grid.contracted_i (g := g.toContracted) hY₀ 𝒴
    (fun Y hY ↦ ⟨h𝒴 Y hY, hcov ▸ (subset_biUnion_of_mem id hY).trans subset_union_left⟩) D hcov
  rw [linSizeRel_of_isConn hY₀, inter_eq_left.2 hDY₀, card_components_eq_natCard]
  rw [sum_congr rfl fun Y hY ↦ linSize_of_isConn (h𝒴 Y hY)]
  linarith

/-- **`lem:contracted-geometry`(ii)**: for a connected union `Z` of cubes, connected unions
`Y_i ⊆ Z`, `i ∈ s`, of which no two have a cube in common or contain two cubes which share a wall
(they are pairwise separated in the graph of the walls), and a union `D ⊆ ⋃_i Y_i` of cubes,
`d(Z; D) ≤ ∑_i d(Y_i; D ∩ Y_i) + 18 #(Z \ ⋃_i Y_i)`.  From upstream's
`CoreLean.Contracted.Grid.contracted_ii`. -/
theorem linSizeRel_le_sum_linSizeRel_of_separated {ι : Type*} (s : Finset ι) {Z : Finset g.Idx}
    (hZ : IsConn Z) (Y : ι → Finset g.Idx) (hY : ∀ i ∈ s, IsConn (Y i)) (hYZ : ∀ i ∈ s, Y i ⊆ Z)
    (hsep : (s : Set ι).Pairwise fun i j ↦
      (wallGraph (ZMod g.num)).Separated (Y i : Set g.Idx) (Y j))
    {D : Finset g.Idx} (hD : D ⊆ s.biUnion Y) :
    g.linSizeRel Z D ≤ ∑ i ∈ s, g.linSizeRel (Y i) (D ∩ Y i) + 18 * #(Z \ s.biUnion Y) := by
  classical
  have hUZ : s.biUnion Y ⊆ Z := biUnion_subset.2 hYZ
  have h := Contracted.Grid.contracted_ii (g := g.toContracted) (ι := s) hZ (fun i ↦ Y i)
    (fun i ↦ hY i i.2) (fun i ↦ hYZ i i.2)
    (fun i j hij c hc c' hc' ↦ hsep i.2 j.2 (Subtype.coe_ne_coe.2 hij) c hc c' hc') D
    (by rwa [univ_eq_attach, attach_biUnion])
  rw [univ_eq_attach, attach_biUnion, sum_attach s fun i ↦ g.toContracted.d (Y i) (D ∩ Y i)] at h
  rw [linSizeRel_of_isConn hZ, inter_eq_left.2 (hD.trans hUZ)]
  refine h.trans_eq ?_
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  rw [linSizeRel_of_isConn (hY i hi), inter_assoc, inter_self]

/-- **`lem:contracted-geometry`(iv)**: for a connected union `Z` of cubes, connected unions
`Z_i ⊆ Z`, `i ∈ s`, and unions `D_i ⊆ Z_i` of cubes, possibly empty, with `Z₀ = ⋃_i Z_i` and
`D = ⋃_i D_i`, `d(Z; D) ≤ ∑_i d(Z_i; D_i) + 3 #(Z \ Z₀) + 3(#s - 1)`.  The Core states it for
the grid `π^{LM}_k` and `s ≠ ∅`; it holds on every grid and for every `s`.  From upstream's
`CoreLean.Contracted.Grid.contracted_iv`. -/
theorem linSizeRel_le_sum_linSizeRel_of_subset {ι : Type*} (s : Finset ι) {Z : Finset g.Idx}
    (hZ : IsConn Z) (Zi : ι → Finset g.Idx) (hZi : ∀ i ∈ s, IsConn (Zi i))
    (hZiZ : ∀ i ∈ s, Zi i ⊆ Z) (Di : ι → Finset g.Idx) (hDi : ∀ i ∈ s, Di i ⊆ Zi i) :
    g.linSizeRel Z (s.biUnion Di) ≤
      ∑ i ∈ s, g.linSizeRel (Zi i) (Di i) + 3 * #(Z \ s.biUnion Zi) + 3 * ((#s : ℝ) - 1) := by
  classical
  have h := Contracted.Grid.contracted_iv (g := g.toContracted) (ι := s) hZ (fun i ↦ Zi i)
    (fun i ↦ hZi i i.2) (fun i ↦ hZiZ i i.2) (fun i ↦ Di i) (fun i ↦ hDi i i.2)
  have hcard : ((univ.filter fun i : s ↦ Di i = ∅).card : ℝ) +
      (univ.filter fun i : s ↦ (Di i).Nonempty).card = #s := by
    have := card_filter_add_card_filter_not (s := (univ : Finset s)) fun i ↦ Di i = ∅
    simp only [← nonempty_iff_ne_empty, card_univ, Fintype.card_coe] at this
    exact_mod_cast this
  rw [hcard, univ_eq_attach, attach_biUnion, attach_biUnion,
    sum_attach s fun i ↦ g.toContracted.d (Zi i) (Di i)] at h
  rw [linSizeRel_of_isConn hZ, inter_eq_left.2 (biUnion_subset.2 fun i hi ↦ (hDi i hi).trans
    (hZiZ i hi))]
  refine h.trans_eq ?_
  congr 2
  refine sum_congr rfl fun i hi ↦ ?_
  rw [linSizeRel_of_isConn (hZi i hi), inter_eq_left.2 (hDi i hi)]

/-! ### The cubes of a domain -/

variable (g) in
/-- **`lem:cube-count`**, `eq:cube-count`, for the grids of the model: a connected union `X` of
cubes has `#X ≤ 2⁸(2 + d(X))`.  From upstream's `CoreLean.card_le_size`. -/
theorem card_le_linSize {X : Finset g.Idx} (hX : IsConn X) :
    (#X : ℝ) ≤ 2 ^ 8 * (2 + g.linSize X) := by
  rw [linSize_eq_size g hX]
  exact card_le_size (by exact_mod_cast g.side_pos) hX

variable (g) in
/-- **`lem:cube-count`**, the second form: `#X ≤ 2⁹(1 + d(X))` for a connected union `X`. -/
theorem card_le_two_pow_nine_mul {X : Finset g.Idx} (hX : IsConn X) :
    (#X : ℝ) ≤ 2 ^ 9 * (1 + g.linSize X) := by
  have := card_le_linSize g hX
  have := linSize_nonneg (g := g) X
  linarith

/-! ### `Z'_l` and the inequality (iii) -/

omit [NeZero n] in
variable (g G) in
/-- The cover of a union is the union of the covers (the sibling of `CubeGrid.cover_union`). -/
theorem cover_biUnion {ι : Type*} (s : Finset ι) (X : ι → Finset g.Idx) :
    cover g G (s.biUnion X) = s.biUnion fun i ↦ cover g G (X i) :=
  biUnion_image

variable (g G) in
/-- **`(⋃_i Z_i)'₀ = ⋃_i (Z_i)'₀`** (the sibling of `CubeGrid.activityCentre_union`). -/
theorem activityCentre_biUnion {ι : Type*} (s : Finset ι) (X : ι → Finset g.Idx) :
    activityCentre g G (s.biUnion X) = s.biUnion fun i ↦ activityCentre g G (X i) := by
  rw [activityCentre, enlargeIter_biUnion, cover_biUnion]
  rfl

/-- **`Z'_l` is connected** for a connected `Z` (Core, `lem:contracted-geometry`(iii)): `Z^{∼l}`
is connected, and the cover of a connected union is connected. -/
theorem _root_.CoreLean.WilsonLoop.Cubes.IsConn.cover_enlargeIter {Z : Finset g.Idx}
    (hZ : IsConn Z) (h : g.side ∣ G.side) (l : ℕ) :
    IsConn (CubeGrid.cover g G (enlargeIter l Z)) :=
  CubeGrid.IsConn.cover h (hZ.enlargeIter l)

/-- **The cover is the image under upstream's `K`**: for nested grids, the cover in `G` of a union
`Y` of cubes of `g` is `Y.image K` (the sibling of `CubeGrid.meet_eq_prime`). -/
theorem cover_eq_image_K (h : g.side ∣ G.side) {hh : ℕ}
    (hn : (Cubes.idxGrid g.num).n = (2 * hh + 1) * G.num) (Y : Finset g.Idx) :
    cover g G Y = Y.image (Contracted.Grid.K hn) :=
  image_congr fun c _ ↦ parent_eq_K h hn c

/-- Upstream's coarse grid `CoreLean.Contracted.Grid.coarse` of `g`, of the ratio
`2h + 1 = G.side / g.side`, has the linear size of `G`. -/
theorem d_coarse_eq (h : g.side ∣ G.side) {hh : ℕ} (hs : 2 * hh + 1 = G.side / g.side)
    (hn : g.toContracted.n = (2 * hh + 1) * G.num) (A B : Finset G.Idx) :
    (Contracted.Grid.coarse g.toContracted hh G.num hn).d A B = G.toContracted.d A B :=
  Contracted.Grid.d_congr (by rw [← side_mul_div_side h, ← hs]; push_cast; ring) A B

/-- **`lem:contracted-geometry`(iii) for `l` layers, the absolute form**: for nested grids of the
ratio `L = G.side / g.side`, an integer `l` with `1 ≤ l < L/2`, and a connected union `Z` of cubes
of `g`, the union `Z'_l` of the cubes of `G` which contain a cube of `Z^{∼l}` satisfies
`L d_G(Z'_l) ≤ (1 + 324 l / L) d_g(Z) + 162 l`.  From
`CoreLean.Contracted.Grid.contracted_iii_iterate_abs`; the Core's hypothesis `1 ≤ l` is not
needed. -/
theorem linSize_cover_enlargeIter_le (h : g.side ∣ G.side) {l : ℕ} (_hl : 1 ≤ l)
    (hlL : 2 * l < G.side / g.side) {Z : Finset g.Idx} (hZ : IsConn Z) :
    ((G.side / g.side : ℕ) : ℝ) * G.linSize (cover g G (enlargeIter l Z)) ≤
      (1 + 324 * l / ((G.side / g.side : ℕ) : ℝ)) * g.linSize Z + 162 * l := by
  set hh := (G.side / g.side - 1) / 2
  have hs : 2 * hh + 1 = G.side / g.side := two_mul_half_add_one h
  have hn : g.toContracted.n = (2 * hh + 1) * G.num := num_eq_of_two_mul_add_one hs h
  rw [linSize_of_isConn (IsConn.cover h (hZ.enlargeIter l)), linSize_of_isConn hZ,
    ← d_coarse_eq h hs hn, cover_eq_image_K h hn, ← hs]
  exact Contracted.Grid.contracted_iii_iterate_abs (by omega) hZ

/-- **`lem:contracted-geometry`(iii) for `l ≥ 2` layers, the relative form**: the case of
`CubeGrid.linSizeRel_cover_enlargeIter_le` which upstream does not cover.

Not proved here: upstream proves the case `l = 1` (`CoreLean.Contracted.Grid.contracted_iii`, here
`CubeGrid.linSizeRel_meet_le`); the Core's proof extends it to `l` layers through the three
properties of `D'_l` and `Z^{∼l}` in its proof. -/
theorem linSizeRel_cover_enlargeIter_le_of_two_le (h : g.side ∣ G.side) {l : ℕ} (hl : 2 ≤ l)
    (hlL : 2 * l < G.side / g.side) {Z D : Finset g.Idx} (hZ : IsConn Z) (hDZ : D ⊆ Z)
    (hD : D.Nonempty) :
    ((G.side / g.side : ℕ) : ℝ) *
        G.linSizeRel (cover g G (enlargeIter l Z)) (cover g G (enlargeIter l D)) ≤
      (1 + 486 * l / ((G.side / g.side : ℕ) : ℝ)) * g.linSizeRel Z D := by
  sorry

/-- **`lem:contracted-geometry`(iii) for `l` layers, the relative form**: for nested grids of the
ratio `L = G.side / g.side`, an integer `l` with `1 ≤ l < L/2`, a connected union `Z` of cubes of
`g` and a nonempty union `D ⊆ Z` of cubes, `L d_G(Z'_l; D'_l) ≤ (1 + 486 l / L) d_g(Z; D)`.
For `l = 1` it is `CubeGrid.linSizeRel_meet_le`, from upstream's
`CoreLean.Contracted.Grid.contracted_iii`; the case `l ≥ 2` is
`CubeGrid.linSizeRel_cover_enlargeIter_le_of_two_le`, not yet proved. -/
theorem linSizeRel_cover_enlargeIter_le (h : g.side ∣ G.side) {l : ℕ} (hl : 1 ≤ l)
    (hlL : 2 * l < G.side / g.side) {Z D : Finset g.Idx} (hZ : IsConn Z) (hDZ : D ⊆ Z)
    (hD : D.Nonempty) :
    ((G.side / g.side : ℕ) : ℝ) *
        G.linSizeRel (cover g G (enlargeIter l Z)) (cover g G (enlargeIter l D)) ≤
      (1 + 486 * l / ((G.side / g.side : ℕ) : ℝ)) * g.linSizeRel Z D := by
  obtain rfl | hl2 := eq_or_lt_of_le hl
  · have hlt : g.side < G.side := by
      have := side_mul_div_side h
      have := g.side_pos
      nlinarith
    have := linSizeRel_meet_le h hlt hZ hDZ hD
    rwa [enlargeIter_one, enlargeIter_one, ← meet_eq_cover_enlarge, ← meet_eq_cover_enlarge,
      Nat.cast_one, mul_one]
  · exact linSizeRel_cover_enlargeIter_le_of_two_le h hl2 hlL hZ hDZ hD

end CubeGrid

end CoreLean.WilsonLoop
