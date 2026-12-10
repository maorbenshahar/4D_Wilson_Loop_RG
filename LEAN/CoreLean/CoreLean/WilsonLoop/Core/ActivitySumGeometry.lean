import CoreLean.WilsonLoop.Core.LinearSizeBounds
import CoreLean.WilsonLoop.Core.StepFluctuationGeometry

/-!
# The geometry of the bound of the activities — `eq:activity-sum-counts`,
`eq:activity-sum-geometry`

The proof of the Core's `lem:activity-sum` (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the
activity `𝖧(Z)` of a polymer `Z` of `π_{n+1}` by a sum over the pairs `(𝐃, P)` of domains and of
bonds of the large fields with `Z'₀ ⊆ Z`, `Z₀ = Z₀(𝐃, P)`.  Two of its steps are geometric:

* "Two counts", `eq:activity-sum-counts`: the cubes of `Z₀` outside `Y₀ = Y₀(𝐃)` contain an end of a
  bond of `P`, and every component of `Z₀` contains a domain or an end of a bond of `P`;
* "The linear size of `Z`", `eq:activity-sum-geometry`:
  `d_{n+1}(Z) ≤ ½ ∑_{Y ∈ 𝐃} d_n(Y) + 15 #𝐃 + 314 #P + 3 #σ`, `σ` the cubes of `Z \ Z'₀`.

This file proves both, for unions of cubes of nested grids and for the cube geometry
`FluctuationGeometry` of the data, given the inequalities of `lem:contracted-geometry`
(`Core/LinearSizeBounds.lean`).

## Main definitions

* `CoreLean.WilsonLoop.FluctuationGeometry.IsGridGeometry`: a cube geometry on a grid whose domains
  are distinct connected unions of cubes with sizes at least their linear sizes, and whose bonds
  have at most two cubes.  The geometry of a step has it (`Scales.isGridGeometry_stepGeometry`).

## Main statements

* `CoreLean.WilsonLoop.Cubes.sum_components_sum_filter_subset`: a sum over a family of connected
  parts of a union is the sum over its components of the sums over the parts in them.
* `CoreLean.WilsonLoop.CubeGrid.sum_linSize_components_le`: `∑_c d(Z^c) ≤ ∑_{Y ∈ 𝐃} d(Y) + 3 #𝐃 +
  18 #(Z₀ \ Y₀)` over the components `Z^c` of `Z₀` (`lem:contracted-geometry`(i),(ii)).
* `CoreLean.WilsonLoop.CubeGrid.linSize_le_sum_linSize_add_of_activityCentre_subset`: the general
  form of `eq:activity-sum-geometry`, with the counts left as they are.
* `FluctuationGeometry.card_pairUnion_sdiff_baseUnion_le`,
  `FluctuationGeometry.card_components_pairUnion_le`: the two counts, for every geometry;
  `FluctuationGeometry.IsGridGeometry.card_pairUnion_sdiff_baseUnion_le` and
  `.card_components_pairUnion_le`: `#(Z₀ \ Y₀) ≤ 2 #P` and `m ≤ #𝐃 + m_# + 2 #P` on a grid, `m`
  the number of the components of `Z₀` and `m_#` that of `D^#` (`0` without marked factors).
* `FluctuationGeometry.IsGridGeometry.isDomainSummable`: `eq:domain-sum` for `κ ≥ κ_c`
  (`lem:cube-count`).
* `FluctuationGeometry.IsGridGeometry.card_pairUnion_le`:
  `#(Z₀) ≤ 2⁹ Σ_{Y ∈ 𝐃}(1 + d_n(Y)) + 2 #P` without marked factors.
* `FluctuationGeometry.IsGridGeometry.linSize_le_of_activityCentre_subset`:
  `eq:activity-sum-geometry`.

## Implementation notes

* **The counts.**  The Core counts `#(Z₀ \ Y₀) ≤ 32 #P`.  The ends of a bond are sites, and no
  site lies on the boundary of a cube (the centres are on `M a_n ℤ⁴` and the sides are odd), so
  every site lies in exactly one cube (`CubeGrid.cubeOf`), in the Core's geometry as in the model;
  a bond has at most two cubes (`Scales.card_endCubes_fluctuationGeometry_le`), and
  `#(Z₀ \ Y₀) ≤ 2 #P`.  The Core's `32` is a crude count, implied by this one.  The bound of the
  linear size keeps the Core's constants `15` and `314`; the general form
  `CubeGrid.linSize_le_sum_linSize_add_of_activityCentre_subset` gives `29/2` and `44` on a grid.
* **The marked factors.**  `lem:activity-sum` takes data without marked factors; the bound of the
  linear size assumes `IsEmpty 𝔊`, the counts do not.
* **The step `(iii)`.**  The bound uses `lem:contracted-geometry`(iii) for `l = 3` layers in its
  absolute form, `CubeGrid.linSize_cover_enlargeIter_le` (`Core/LinearSizeBounds.lean`).

## References

* Core, `lem:activity-sum` (its proof, "Two counts" and "The linear size of `Z`"),
  `eq:activity-sum-counts`, `eq:activity-sum-geometry`, `lem:contracted-geometry`,
  `def:fluctuation-activities`(ii),(iii).
-/

open Finset

namespace CoreLean.WilsonLoop

/-! ### Sums over the components -/

namespace Cubes

variable {m : ℕ}

/-- **A sum over connected parts of a union, by components**: if the sets `A y`, `y ∈ 𝒟`, are
connected parts of `X`, each lies in exactly one component of `X`, so that the sum of `f` over `𝒟`
is the sum over the components `C` of `X` of the sums over the `y` with `A y ⊆ C`. -/
theorem sum_components_sum_filter_subset {ι M : Type*} [AddCommMonoid M]
    (X : Finset (Fin 4 → ZMod m)) (𝒟 : Finset ι) (A : ι → Finset (Fin 4 → ZMod m))
    (hA : ∀ y ∈ 𝒟, IsConn (A y)) (hAX : ∀ y ∈ 𝒟, A y ⊆ X) (f : ι → M) :
    ∑ C ∈ components X, ∑ y ∈ 𝒟 with A y ⊆ C, f y = ∑ y ∈ 𝒟, f y := by
  classical
  rw [← sum_biUnion]
  · congr 1
    ext y
    simp only [mem_biUnion, mem_filter]
    refine ⟨fun ⟨_, _, hy, _⟩ ↦ hy, fun hy ↦ ?_⟩
    obtain ⟨c, hc⟩ := (hA y hy).nonempty
    exact ⟨component X c, mem_components.2 ⟨c, hAX y hy hc, rfl⟩, hy,
      (hA y hy).subset_component (hAX y hy) hc⟩
  · intro C hC C' hC' hCC'
    refine disjoint_filter.2 fun y hy hyC hyC' ↦ ?_
    obtain ⟨c, hc⟩ := (hA y hy).nonempty
    exact disjoint_left.1 (disjoint_of_mem_components hC hC' hCC') (hyC hc) (hyC' hc)

end Cubes

/-! ### The linear size of a polymer around a union of domains -/

namespace CubeGrid

open Cubes

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- A component `Y` of the union of the connected sets `A y` is the union of those in it, so that
`d(Y) ≤ ∑_{A y ⊆ Y} d(A y) + 3 #{y | A y ⊆ Y}` (`lem:contracted-geometry`(i), `D = ∅`). -/
theorem linSize_le_sum_filter_subset {ι : Type*} (𝒟 : Finset ι) (A : ι → Finset g.Idx)
    (hA : ∀ y ∈ 𝒟, IsConn (A y)) {Y : Finset g.Idx} (hY : Y ∈ components (𝒟.biUnion A)) :
    g.linSize Y ≤ ∑ y ∈ 𝒟 with A y ⊆ Y, g.linSize (A y) + 3 * #{y ∈ 𝒟 | A y ⊆ Y} := by
  classical
  have hcov : Y = ((𝒟.filter (A · ⊆ Y)).image A).biUnion id ∪ ∅ := by
    rw [union_empty]
    refine Subset.antisymm (fun c hc ↦ ?_) (biUnion_subset.2 fun Y' hY' ↦ ?_)
    · obtain ⟨y, hy, hcy⟩ := mem_biUnion.1 (subset_of_mem_components hY hc)
      have hyY := (hA y hy).subset_of_mem_components (subset_biUnion_of_mem A hy) hY
        ⟨c, mem_inter.2 ⟨hcy, hc⟩⟩
      exact mem_biUnion.2 ⟨A y, mem_image_of_mem _ (mem_filter.2 ⟨hy, hyY⟩), hcy⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hY'
      exact (mem_filter.1 hy).2
  have h := linSizeRel_le_sum_linSize_add (isConn_of_mem_components hY) _
    (fun Y' hY' ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hY'
      exact hA y (mem_filter.1 hy).1) hcov
  rw [components_empty, card_empty, Nat.cast_zero, add_zero] at h
  have hsum := sum_image_le_of_nonneg (s := 𝒟.filter (A · ⊆ Y)) (g := A)
    (f := fun Y' ↦ g.linSize Y') fun Y' _ ↦ linSize_nonneg Y'
  have hcard : ((#((𝒟.filter (A · ⊆ Y)).image A) : ℕ) : ℝ) ≤ #(𝒟.filter (A · ⊆ Y)) := by
    exact_mod_cast card_image_le
  exact h.trans (by linarith)

/-- A component `C` of `Z₀ ⊇ Y₀` is joined by the components of `Y₀` in it and by its cubes
outside `Y₀`: `d(C) ≤ ∑_{Y ⊆ C} d(Y) + 18 #(C \ Y₀)` over the components `Y` of `Y₀`
(`lem:contracted-geometry`(ii), `D = ∅`). -/
theorem linSize_le_sum_components_filter_subset {Y₀ Z₀ C : Finset g.Idx} (hY₀Z₀ : Y₀ ⊆ Z₀)
    (hC : C ∈ components Z₀) :
    g.linSize C ≤ ∑ Y ∈ components Y₀ with Y ⊆ C, g.linSize Y + 18 * #(C \ Y₀) := by
  classical
  set s := (components Y₀).filter (· ⊆ C)
  have hsep : (s : Set (Finset g.Idx)).Pairwise fun Y Y' ↦
      (wallGraph (ZMod g.num)).Separated (Y : Set g.Idx) Y' := by
    intro Y hY Y' hY' hYY'
    have hY := (mem_filter.1 (mem_coe.1 hY)).1
    have hY' := (mem_filter.1 (mem_coe.1 hY')).1
    rw [components_eq_parts_componentsIn] at hY hY'
    exact SimpleGraph.separated_of_mem_parts hY hY' hYY'
  have h := linSizeRel_le_sum_linSizeRel_of_separated s (isConn_of_mem_components hC)
    (fun Y ↦ Y) (fun Y hY ↦ isConn_of_mem_components (mem_filter.1 hY).1)
    (fun Y hY ↦ (mem_filter.1 hY).2) hsep (empty_subset _)
  beta_reduce at h
  simp only [empty_inter] at h
  -- a cube of `C ∩ Y₀` lies in its component in `Y₀`, which lies in `C`
  have hsub : C \ s.biUnion (fun Y ↦ Y) ⊆ C \ Y₀ := by
    intro c hc
    rw [mem_sdiff] at hc ⊢
    refine ⟨hc.1, fun hcY₀ ↦ hc.2 (mem_biUnion.2 ⟨component Y₀ c, mem_filter.2
      ⟨mem_components.2 ⟨c, hcY₀, rfl⟩, ?_⟩, self_mem_component hcY₀⟩)⟩
    exact (isConn_component hcY₀).subset_of_mem_components
      ((component_subset Y₀ c).trans hY₀Z₀) hC ⟨c, mem_inter.2 ⟨self_mem_component hcY₀, hc.1⟩⟩
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  exact_mod_cast card_le_card hsub

/-- **The linear sizes of the components of `Z₀`** (Core, the proof of `lem:activity-sum`, "The
linear size of `Z`"): if `Y₀ = ⋃_{y ∈ 𝒟} A y ⊆ Z₀` is a union of connected sets, the components
`Z^c` of `Z₀` satisfy `∑_c d(Z^c) ≤ ∑_{y ∈ 𝒟} d(A y) + 3 #𝒟 + 18 #(Z₀ \ Y₀)`. -/
theorem sum_linSize_components_le {ι : Type*} (𝒟 : Finset ι) (A : ι → Finset g.Idx)
    (hA : ∀ y ∈ 𝒟, IsConn (A y)) {Z₀ : Finset g.Idx} (hAZ₀ : ∀ y ∈ 𝒟, A y ⊆ Z₀) :
    ∑ C ∈ components Z₀, g.linSize C ≤
      ∑ y ∈ 𝒟, g.linSize (A y) + 3 * #𝒟 + 18 * #(Z₀ \ 𝒟.biUnion A) := by
  classical
  set Y₀ := 𝒟.biUnion A
  have hY₀Z₀ : Y₀ ⊆ Z₀ := biUnion_subset.2 hAZ₀
  have hcompY : ∀ Y ∈ components Y₀, IsConn Y ∧ Y ⊆ Z₀ := fun Y hY ↦
    ⟨isConn_of_mem_components hY, (subset_of_mem_components hY).trans hY₀Z₀⟩
  -- the cubes outside `Y₀`, by components
  have hout : ∑ C ∈ components Z₀, (#(C \ Y₀) : ℝ) = #(Z₀ \ Y₀) := by
    have := sum_components_sum_filter_subset Z₀ (Z₀ \ Y₀) (fun c ↦ {c})
      (fun c _ ↦ isConn_singleton c) (fun c hc ↦ singleton_subset_iff.2 (mem_sdiff.1 hc).1)
      fun _ ↦ (1 : ℝ)
    simp only [sum_const, nsmul_eq_mul, mul_one, singleton_subset_iff] at this
    rw [← this]
    refine sum_congr rfl fun C hC ↦ ?_
    congr 2
    ext c
    simp only [mem_sdiff, mem_filter]
    exact ⟨fun h ↦ ⟨⟨subset_of_mem_components hC h.1, h.2⟩, h.1⟩,
      fun h ↦ ⟨h.2, h.1.2⟩⟩
  calc ∑ C ∈ components Z₀, g.linSize C
      ≤ ∑ C ∈ components Z₀,
          (∑ Y ∈ components Y₀ with Y ⊆ C, g.linSize Y + 18 * #(C \ Y₀)) :=
        sum_le_sum fun C hC ↦ linSize_le_sum_components_filter_subset hY₀Z₀ hC
    _ = ∑ Y ∈ components Y₀, g.linSize Y + 18 * #(Z₀ \ Y₀) := by
        have := sum_components_sum_filter_subset Z₀ (components Y₀) (fun Y ↦ Y)
          (fun Y hY ↦ (hcompY Y hY).1) (fun Y hY ↦ (hcompY Y hY).2) fun Y ↦ g.linSize Y
        beta_reduce at this
        rw [sum_add_distrib, ← mul_sum, hout, this]
    _ ≤ ∑ Y ∈ components Y₀,
          (∑ y ∈ 𝒟 with A y ⊆ Y, g.linSize (A y) + 3 * #{y ∈ 𝒟 | A y ⊆ Y}) +
          18 * #(Z₀ \ Y₀) :=
        add_le_add (sum_le_sum fun Y hY ↦ linSize_le_sum_filter_subset 𝒟 A hA hY) le_rfl
    _ = ∑ y ∈ 𝒟, g.linSize (A y) + 3 * #𝒟 + 18 * #(Z₀ \ Y₀) := by
        have hAY : ∀ y ∈ 𝒟, A y ⊆ Y₀ := fun y hy ↦ subset_biUnion_of_mem A hy
        have hcard := sum_components_sum_filter_subset Y₀ 𝒟 A hA hAY fun _ ↦ (1 : ℝ)
        simp only [sum_const, nsmul_eq_mul, mul_one] at hcard
        rw [sum_add_distrib, ← mul_sum, hcard,
          sum_components_sum_filter_subset Y₀ 𝒟 A hA hAY fun y ↦ g.linSize (A y)]

/-- `(1 + 324 l / L) / L ≤ 1/2` and `162 l / L ≤ 10` for `l = 3` and `L ≥ 49`: the linear size of
`Z'_3` (Core, the proof of `lem:activity-sum`). -/
theorem linSize_cover_enlargeIter_three_le (h : g.side ∣ G.side) (hL : 49 ≤ G.side / g.side)
    {Z : Finset g.Idx} (hZ : IsConn Z) :
    G.linSize (cover g G (enlargeIter 3 Z)) ≤ g.linSize Z / 2 + 10 := by
  have h3 := linSize_cover_enlargeIter_le h (l := 3) (by omega) hZ
  set L : ℝ := ((G.side / g.side : ℕ) : ℝ)
  have hL' : (49 : ℝ) ≤ L := by simp only [L]; exact_mod_cast hL
  have hL0 : 0 < L := by linarith
  have hd := linSize_nonneg (g := g) Z
  have hc : 1 + 324 * ((3 : ℕ) : ℝ) / L ≤ L / 2 := by
    rw [← sub_nonneg]
    have : L / 2 - (1 + 324 * ((3 : ℕ) : ℝ) / L) = (L * L - 2 * L - 1944) / (2 * L) := by
      field_simp
      push_cast
      ring
    rw [this]
    exact div_nonneg (by nlinarith) (by positivity)
  have h1 : (1 + 324 * ((3 : ℕ) : ℝ) / L) * g.linSize Z ≤ L / 2 * g.linSize Z :=
    mul_le_mul_of_nonneg_right hc hd
  have h2 : L * G.linSize (cover g G (enlargeIter 3 Z)) ≤ L * (g.linSize Z / 2 + 10) := by
    push_cast at h3 h1 ⊢
    nlinarith
  exact le_of_mul_le_mul_left h2 hL0

/-- **The linear size of a polymer around `Z'₀`** (Core, the proof of `lem:activity-sum`, "The
linear size of `Z`", before the counts): for nested grids of the ratio `L ≥ 49`, a connected union
`Z` of cubes of the coarser grid `G` (a polymer of `π_{n+1}`) and a union `Z₀` of cubes of `g`
(`π_n`) with `Z'₀ ⊆ Z`, and connected sets `A y ⊆ Z₀`, `y ∈ 𝒟`, with the union `Y₀`,
`d_G(Z) ≤ ½ ∑_{y ∈ 𝒟} d_g(A y) + 3/2 #𝒟 + 9 #(Z₀ \ Y₀) + 10 m + 3 (m - 1) + 3 #σ`, where `m` is
the number
of the components of `Z₀` and `σ` the set of the cubes of `Z \ Z'₀`.  With the counts
`eq:activity-sum-counts` it gives `eq:activity-sum-geometry`
(`FluctuationGeometry.IsGridGeometry.linSize_le_of_activityCentre_subset`). -/
theorem linSize_le_sum_linSize_add_of_activityCentre_subset (h : g.side ∣ G.side)
    (hL : 49 ≤ G.side / g.side) {Z : Finset G.Idx} (hZ : IsConn Z) {Z₀ : Finset g.Idx}
    (hZ₀Z : activityCentre g G Z₀ ⊆ Z) {ι : Type*} (𝒟 : Finset ι) (A : ι → Finset g.Idx)
    (hA : ∀ y ∈ 𝒟, IsConn (A y)) (hAZ₀ : ∀ y ∈ 𝒟, A y ⊆ Z₀) :
    G.linSize Z ≤ 1 / 2 * ∑ y ∈ 𝒟, g.linSize (A y) + 3 / 2 * #𝒟 + 9 * #(Z₀ \ 𝒟.biUnion A) +
      10 * #(components Z₀) + 3 * ((#(components Z₀) : ℝ) - 1) +
      3 * #(Z \ activityCentre g G Z₀) := by
  classical
  set 𝒞 := components Z₀
  set Zc : Finset g.Idx → Finset G.Idx := fun C ↦ cover g G (enlargeIter 3 C)
  -- `Z'₀` is the union of the sets `(Z^c)'_3`
  have hcentre : activityCentre g G Z₀ = 𝒞.biUnion Zc := by
    conv_lhs => rw [← biUnion_components Z₀]
    exact activityCentre_biUnion g G 𝒞 id
  have hZcZ : ∀ C ∈ 𝒞, Zc C ⊆ Z := fun C hC ↦
    (cover_mono (enlargeIter_mono (subset_of_mem_components hC) 3)).trans hZ₀Z
  -- `lem:contracted-geometry`(iv) for `Z` and the sets `(Z^c)'_3`
  have h4 := linSizeRel_le_sum_linSizeRel_of_subset 𝒞 hZ Zc
    (fun C hC ↦ (isConn_of_mem_components hC).cover_enlargeIter h 3) hZcZ
    (fun _ ↦ ∅) fun _ _ ↦ empty_subset _
  have hbU : (𝒞.biUnion fun _ ↦ (∅ : Finset G.Idx)) = ∅ :=
    eq_empty_of_forall_notMem fun _ hQ ↦ by simp at hQ
  rw [hbU, ← hcentre] at h4
  change G.linSize Z ≤ ∑ C ∈ 𝒞, G.linSize (Zc C) + _ + _ at h4
  -- `lem:contracted-geometry`(iii) for `l = 3`
  have h3 : ∑ C ∈ 𝒞, G.linSize (Zc C) ≤ 1 / 2 * ∑ C ∈ 𝒞, g.linSize C + 10 * #𝒞 := by
    calc ∑ C ∈ 𝒞, G.linSize (Zc C) ≤ ∑ C ∈ 𝒞, (1 / 2 * g.linSize C + 10) :=
          sum_le_sum fun C hC ↦ by
            have := linSize_cover_enlargeIter_three_le h hL (isConn_of_mem_components hC)
            linarith
      _ = 1 / 2 * ∑ C ∈ 𝒞, g.linSize C + 10 * #𝒞 := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
          ring
  have hcomp := sum_linSize_components_le 𝒟 A hA hAZ₀
  linarith

end CubeGrid

/-! ### The cube geometry of the data on a grid -/

namespace FluctuationGeometry

open Cubes

variable {T ι 𝔊 : Type*}

section Counts

variable [Fintype 𝔊]

/-- **The first count of `eq:activity-sum-counts`**: a cube of `Z₀(𝐃, P)` outside `Y₀(𝐃)`
contains an end of a bond of `P`, so that `#(Z₀ \ Y₀) ≤ ∑_{b ∈ P} #(cubes of b)`. -/
theorem card_pairUnion_sdiff_baseUnion_le {Q : Type*} [DecidableEq Q]
    (K : FluctuationGeometry T ι 𝔊 Q) (𝒟 : Finset ι) (P : Finset T) :
    #(K.pairUnion 𝒟 P \ K.baseUnion 𝒟) ≤ ∑ b ∈ P, #(K.endCubes b) := by
  refine (card_le_card fun c hc ↦ ?_).trans card_biUnion_le
  obtain ⟨hc, hc'⟩ := mem_sdiff.1 hc
  exact (mem_union.1 hc).resolve_left hc'

/-- **The second count of `eq:activity-sum-counts`**: every component of `Z₀(𝐃, P)` contains a
component of a domain of `𝐃`, of `D^#` or of the cubes of a bond of `P`, different components
different ones. -/
theorem card_components_pairUnion_le {m : ℕ} (K : FluctuationGeometry T ι 𝔊 (Fin 4 → ZMod m))
    (𝒟 : Finset ι) (P : Finset T) :
    #(components (K.pairUnion 𝒟 P)) ≤ ∑ y ∈ 𝒟, #(components (K.domainCubes y)) +
      #(components (K.markedUnion univ)) + ∑ b ∈ P, #(components (K.endCubes b)) := by
  refine (card_components_union_le _ _).trans (add_le_add ?_ (card_components_biUnion_le _ _))
  exact (card_components_union_le _ _).trans
    (add_le_add (card_components_biUnion_le _ _) le_rfl)

end Counts

variable {n : ℕ} [NeZero n]

/-- **A cube geometry on a grid** (Core, `def:fluctuation-data`, `def:localisation`(iv); the
setting of `lem:activity-sum`): over the cubes of a grid `g` (the Core's `π_n`), the domains are
connected unions of cubes (domains of `𝐃_n`), each counted once, whose sizes are at least their
linear sizes `d_n(Y)`, and every bond has at most two cubes, those of its two ends (a site lies in
exactly one cube, in the Core's geometry as in the model: no site lies on the boundary of a cube).
The geometry of a step has it (`Scales.isGridGeometry_stepGeometry`); `eq:domain-sum` follows
(`IsGridGeometry.isDomainSummable`). -/
structure IsGridGeometry (g : CubeGrid n) (K : FluctuationGeometry T ι 𝔊 g.Idx) : Prop where
  /-- The domains are connected unions of cubes. -/
  isConn_domainCubes : ∀ y, IsConn (K.domainCubes y)
  /-- The size of a domain is at least its linear size. -/
  linSize_domainCubes_le : ∀ y, g.linSize (K.domainCubes y) ≤ K.size y
  /-- A bond has at most two cubes, those of its ends. -/
  card_endCubes_le : ∀ b, #(K.endCubes b) ≤ 2
  /-- Distinct indices are distinct domains: `𝐃_n` is a set of domains. -/
  injective_domainCubes : Function.Injective K.domainCubes

namespace IsGridGeometry

variable {g : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} (hK : IsGridGeometry g K)
include hK

/-- The sizes of the domains of a geometry on a grid are nonnegative. -/
theorem size_nonneg (y : ι) : 0 ≤ K.size y :=
  (CubeGrid.linSize_nonneg _).trans (hK.linSize_domainCubes_le y)

/-- The domain geometry of a geometry on a grid has nonnegative sizes. -/
theorem nonnegSize [Fintype T] : K.toDomainGeometry.NonnegSize :=
  hK.size_nonneg

/-- The domains of a geometry on a grid are nonempty. -/
theorem domainCubes_nonempty (y : ι) : (K.domainCubes y).Nonempty :=
  (hK.isConn_domainCubes y).nonempty

/-- **`eq:domain-sum` for a geometry on a grid** (Core, `lem:cube-count`): for `κ ≥ κ_c` and every
cube `q`, the sum of `e^{-κ d(Y)}` over the domains `Y ∋ q` is at most `c_dom`.  The domains are
distinct domains of the grid, with sizes at least their linear sizes, so the sum is at most that
of `CubeGrid.sum_exp_neg_linSize_le_D7`. -/
theorem isDomainSummable [Fintype ι] {κ : ℝ} (hκ : kappaC ≤ κ) :
    K.IsDomainSummable κ PolymerGrid.D7 := by
  classical
  intro q
  have hκ0 : 0 ≤ κ := kappaC_pos.le.trans hκ
  calc ∑ y with q ∈ K.domainCubes y, Real.exp (-(κ * K.size y))
      ≤ ∑ y with q ∈ K.domainCubes y, Real.exp (-(κ * g.linSize (K.domainCubes y))) :=
        sum_le_sum fun y _ ↦ Real.exp_le_exp.2 <| neg_le_neg <|
          mul_le_mul_of_nonneg_left (hK.linSize_domainCubes_le y) hκ0
    _ = ∑ X ∈ (univ.filter fun y ↦ q ∈ K.domainCubes y).image K.domainCubes,
          Real.exp (-(κ * g.linSize X)) := by
        rw [sum_image fun _ _ _ _ h ↦ hK.injective_domainCubes h]
    _ ≤ ∑ X ∈ Cubes.domains g.num with q ∈ X, Real.exp (-(κ * g.linSize X)) :=
        sum_le_sum_of_subset_of_nonneg (fun X hX ↦ by
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hX
          exact mem_filter.2 ⟨Cubes.mem_domains.2 (hK.isConn_domainCubes y),
            (mem_filter.1 hy).2⟩) fun _ _ _ ↦ (Real.exp_pos _).le
    _ ≤ PolymerGrid.D7 := g.sum_exp_neg_linSize_le_D7 hκ q

variable [Fintype 𝔊]

/-- **`#(Z₀ \ Y₀) ≤ 2 #P`** on a grid (Core, `eq:activity-sum-counts`, which counts crudely `32` in
the place of `2`). -/
theorem card_pairUnion_sdiff_baseUnion_le (𝒟 : Finset ι) (P : Finset T) :
    #(K.pairUnion 𝒟 P \ K.baseUnion 𝒟) ≤ 2 * #P :=
  (K.card_pairUnion_sdiff_baseUnion_le 𝒟 P).trans <| by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun b _ ↦ hK.card_endCubes_le b

/-- **The components of `Z₀(𝐃, P)` are at most `#𝐃 + m_# + 2 #P`**, `m_#` the number of the
components of `D^#` (Core, `eq:activity-sum-counts`, where `D^# = ∅`). -/
theorem card_components_pairUnion_le (𝒟 : Finset ι) (P : Finset T) :
    #(components (K.pairUnion 𝒟 P)) ≤ #𝒟 + #(components (K.markedUnion univ)) + 2 * #P := by
  refine (K.card_components_pairUnion_le 𝒟 P).trans (add_le_add (add_le_add ?_ le_rfl) ?_)
  · rw [card_eq_sum_ones]
    exact sum_le_sum fun y _ ↦ (card_components_of_isConn (hK.isConn_domainCubes y)).le
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun b _ ↦ (card_components_le_card _).trans (hK.card_endCubes_le b)

/-- **The cubes of `Z₀(𝐃, P)` on a grid**, without marked factors (Core, the proof of
`lem:activity-sum`, "The sum"): `#(Z₀) ≤ Σ_{Y ∈ 𝐃} #(Y) + #(Z₀ \ Y₀) ≤ 2⁹ Σ_{Y ∈ 𝐃}(1 + d_n(Y)) +
2 #P`, by `lem:cube-count` and `eq:activity-sum-counts` (the Core: `32 #P`). -/
theorem card_pairUnion_le [IsEmpty 𝔊] (𝒟 : Finset ι) (B : Finset T) :
    (#(K.pairUnion 𝒟 B) : ℝ) ≤ 2 ^ 9 * ∑ y ∈ 𝒟, (1 + K.size y) + 2 * #B := by
  classical
  have hbase : K.baseUnion 𝒟 = 𝒟.biUnion K.domainCubes := by
    simp [baseUnion, univ_eq_empty]
  have h₁ : (#(K.pairUnion 𝒟 B) : ℝ) ≤
      #(K.pairUnion 𝒟 B \ K.baseUnion 𝒟) + #(K.baseUnion 𝒟) := by
    exact_mod_cast card_le_card_sdiff_add_card
  have h₂ : (#(K.pairUnion 𝒟 B \ K.baseUnion 𝒟) : ℝ) ≤ 2 * #B := by
    exact_mod_cast hK.card_pairUnion_sdiff_baseUnion_le 𝒟 B
  have h₃ : (#(K.baseUnion 𝒟) : ℝ) ≤ ∑ y ∈ 𝒟, (#(K.domainCubes y) : ℝ) := by
    rw [hbase]
    exact_mod_cast card_biUnion_le
  have h₄ : ∑ y ∈ 𝒟, (#(K.domainCubes y) : ℝ) ≤ 2 ^ 9 * ∑ y ∈ 𝒟, (1 + K.size y) := by
    rw [mul_sum]
    exact sum_le_sum fun y _ ↦ (CubeGrid.card_le_two_pow_nine_mul g (hK.isConn_domainCubes y)).trans
      (by gcongr; exact hK.linSize_domainCubes_le y)
  linarith

/-- **`eq:activity-sum-geometry`** (Core, the proof of `lem:activity-sum`): for data without
marked factors on a grid `g` (the Core's `π_n`), nested in a grid `G` (`π_{n+1}`) of the ratio
`L ≥ 49`, a polymer `Z` of `G` (a connected union of its cubes) and a pair `(𝐃, P)` with
`Z'₀ ⊆ Z`, `Z₀ = Z₀(𝐃, P)`,
`d_{n+1}(Z) ≤ ½ ∑_{Y ∈ 𝐃} d_n(Y) + 15 #𝐃 + 314 #P + 3 #σ`, `σ` the set of the cubes of
`Z \ Z'₀`.  On a grid the proof gives `29/2` and `44` in the place of `15` and `314`
(`CubeGrid.linSize_le_sum_linSize_add_of_activityCentre_subset` and the counts). -/
theorem linSize_le_of_activityCentre_subset [IsEmpty 𝔊] {G : CubeGrid n} (h : g.side ∣ G.side)
    (hL : 49 ≤ G.side / g.side) {Z : Finset G.Idx} (hZ : IsConn Z) (𝒟 : Finset ι) (P : Finset T)
    (hZ₀Z : CubeGrid.activityCentre g G (K.pairUnion 𝒟 P) ⊆ Z) :
    G.linSize Z ≤ 1 / 2 * ∑ y ∈ 𝒟, K.size y + 15 * #𝒟 + 314 * #P +
      3 * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 P)) := by
  classical
  have hbase : K.baseUnion 𝒟 = 𝒟.biUnion K.domainCubes := by
    simp [baseUnion, univ_eq_empty]
  have hgeom := CubeGrid.linSize_le_sum_linSize_add_of_activityCentre_subset h hL hZ hZ₀Z 𝒟
    K.domainCubes
    (fun y _ ↦ hK.isConn_domainCubes y)
    (fun y hy ↦ (domainCubes_subset_baseUnion hy).trans (baseUnion_subset_pairUnion 𝒟 P))
  rw [← hbase] at hgeom
  have hcount₁ : (#(K.pairUnion 𝒟 P \ K.baseUnion 𝒟) : ℝ) ≤ 2 * #P := by
    exact_mod_cast hK.card_pairUnion_sdiff_baseUnion_le 𝒟 P
  have hcount₂ : (#(components (K.pairUnion 𝒟 P)) : ℝ) ≤ #𝒟 + 2 * #P := by
    have := hK.card_components_pairUnion_le 𝒟 P
    rw [univ_eq_empty, markedUnion_empty, components_empty, card_empty, add_zero] at this
    exact_mod_cast this
  have hsize : ∑ y ∈ 𝒟, g.linSize (K.domainCubes y) ≤ ∑ y ∈ 𝒟, K.size y :=
    sum_le_sum fun y _ ↦ hK.linSize_domainCubes_le y
  have h𝒟 : (0 : ℝ) ≤ #𝒟 := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ #P := Nat.cast_nonneg _
  linarith

end IsGridGeometry

end FluctuationGeometry

/-! ### The geometry of a step -/

namespace Scales

variable {S : Scales} {j : ℕ} {hj : j ≤ S.k} {g : CubeGrid S.size}
  {B₀ : Finset (Fin 4 × Site (S.cellNum j))} {ι 𝔊 : Type*} {domainCubes : ι → Finset g.Idx}
  {size : ι → ℝ} {markedCubes : 𝔊 → Finset g.Idx}

/-- **A bond has at most two cubes**, the cubes of its two ends. -/
theorem card_endCubes_fluctuationGeometry_le (b : B₀) :
    #((S.fluctuationGeometry j hj g B₀ domainCubes size markedCubes).endCubes b) ≤ 2 := by
  refine (card_le_card (t := {g.cubeOf ((S.cells j hj).centre b.1.2),
    g.cubeOf ((S.cells j hj).centre (b.1.2 + unit _ b.1.1))}) fun c hc ↦ ?_).trans card_le_two
  rcases mem_endCubes_fluctuationGeometry.1 hc with rfl | rfl <;> simp

/-- **The geometry of a grid is a cube geometry on the grid** when its domains are connected,
distinct, and their sizes are at least their linear sizes. -/
theorem isGridGeometry_fluctuationGeometry (hY : ∀ y, Cubes.IsConn (domainCubes y))
    (hsize : ∀ y, g.linSize (domainCubes y) ≤ size y) (hinj : Function.Injective domainCubes) :
    FluctuationGeometry.IsGridGeometry g
      (S.fluctuationGeometry j hj g B₀ domainCubes size markedCubes) :=
  ⟨hY, hsize, card_endCubes_fluctuationGeometry_le, hinj⟩

variable (S j hj g B₀ markedCubes) in
/-- **The geometry of a step is a cube geometry on its grid** (Core, `lem:activity-sum`): its
domains are the domains `𝐃` of the grid, with their linear sizes. -/
theorem isGridGeometry_stepGeometry :
    FluctuationGeometry.IsGridGeometry g (S.stepGeometry j hj g B₀ markedCubes) := by
  rw [stepGeometry_eq_fluctuationGeometry]
  exact isGridGeometry_fluctuationGeometry (fun Y ↦ Cubes.mem_domains.1 Y.2) (fun _ ↦ le_rfl)
    Subtype.val_injective

end Scales

end CoreLean.WilsonLoop
