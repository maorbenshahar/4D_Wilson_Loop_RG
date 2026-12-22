import CoreLean.WilsonLoop.Core.FreeData
import CoreLean.WilsonLoop.Core.ReducedRegions
import CoreLean.WilsonLoop.Core.SequenceSupport

/-!
# The box of a small and old component is a region of `prop:free-data`

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:r-operation`)
integrates the field of a small and old component `X` in its box `Λ_X = W_{n₀}^{∼4}`
(`def:reduced-regions`) about the background `V^r_Λ` of `def:box-background`, the element of the
critical orbit of `prop:free-data` for `Z = X`, `Λ = Λ_X` which equals `1` on the tree `G_r`.
This file proves that `(X, Λ_X)` is a pair of regions of `prop:free-data`
(`CubeSystem.IsFreeDataRegion`), the first step of the proof of `prop:box-general`(i), and what
that proof reads off such a pair: the points of `T^{(n)}` in the box form a box which does not
wrap around the torus, with at most `100 M` points on a side, and `thm:minimiser` holds on the
minimal sequence of `Z`.

## Main statements

* `Label.IsSmallOld.treatedBox_nonempty`: `Λ_X ≠ ∅`, by a downward induction on `Z_j ∩ X` along
  `Z_{j+1} ∩ X = W_j^{∼10}` (`def:treated-components`(iii)).
* `Label.IsSmallOld.isFreeDataRegion`: `(X, Λ_X)` is a pair of regions of `prop:free-data`.
* `CubeSystem.IsFreeDataRegion.exists_pointsIn_eq_box_le`,
  `CubeSystem.IsFreeDataRegion.exists_pointsIn_eq_box`: the points of `T^{(n)}` in the box `Λ` of
  such a pair form a box shorter than the torus `T^{(n)}`, with at most `100 M` points on a side
  (`Λ` lies in a cube of side `100 M a_n`).
* `MinimiserConstants.exists_support_freeSeq`,
  `MinimiserConstants.IsMinimalOrbit.minimalOrbit_freeSeq`: a union `Z` of cubes of `π_n` is a
  support of its minimal sequence of the order `n` (the remark after `def:minimal-sequence`), so
  that `thm:minimiser` holds on it at numbers at which it holds.

## Implementation notes

* The geometric lemmas on boxes of cubes (`Cubes.IsBox.exists_eq_box_of_forall_ne`,
  `CubeGrid.exists_refine_box_eq`, …) belong with `Core/CubeLayers.lean`; they are here because
  that file is imported by most of the tree.
* The statements which need the background of the box or the setting of a history
  (`CubeTestParams.HasFreeCriticalOrbit.hasBoxBackground_of_isFreeDataRegion`, the measurability
  of `ν_X`) are in `Core/TreatedBoxRegion.lean`.

## References

* Core, `def:treated-components`, `def:reduced-regions`, `lem:reduced-regions`, `prop:free-data`,
  `def:box-background`, `prop:box-general`, `def:minimal-sequence`, `thm:minimiser`.
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### Boxes of cubes -/

namespace Cubes

variable {m : ℕ} [NeZero m]

/-- **A set in a short box misses a hyperplane in each direction.** -/
theorem InShortBox.exists_forall_ne {X : Finset (Fin 4 → ZMod m)} (h : InShortBox X) (μ : Fin 4) :
    ∃ w : ZMod m, ∀ x ∈ X, x μ ≠ w := by
  obtain ⟨c, l, hl, hX⟩ := h
  have hcard : (arc (c μ) (l μ)).card < (univ : Finset (ZMod m)).card := by
    rw [card_arc, card_univ, ZMod.card]
    exact (min_le_left _ _).trans_lt (hl μ)
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card hcard
  exact ⟨w, fun x hx hxw ↦ hw (hxw ▸ mem_box.1 (hX hx) μ)⟩

/-- **A box which misses a hyperplane in each direction has sides shorter than the torus**: it is
`box c l` with `l μ < m` for all `μ`. -/
theorem IsBox.exists_eq_box_of_forall_ne {X : Finset (Fin 4 → ZMod m)} (hX : IsBox X)
    (h : ∀ μ, ∃ w : ZMod m, ∀ x ∈ X, x μ ≠ w) :
    ∃ c l, (∀ μ, l μ < m) ∧ X = box c l := by
  obtain ⟨c, l, rfl⟩ := hX
  rcases (box c l).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · refine ⟨c, 0, fun _ ↦ Nat.pos_of_ne_zero (NeZero.ne m), he.trans ?_⟩
    ext x
    simp [arc_zero]
  refine ⟨c, fun μ ↦ min (l μ) m, fun μ ↦ ?_, by simp only [box, arc_min]⟩
  obtain ⟨w, hw⟩ := h μ
  have hsub : arc (c μ) (l μ) ⊆ univ.erase w := fun v hv ↦ by
    refine mem_erase.2 ⟨fun hvw ↦ hw (Function.update y μ v) (mem_box.2 fun ν ↦ ?_) ?_, mem_univ _⟩
    · rcases eq_or_ne ν μ with rfl | hν
      · simpa using hv
      · simpa [Function.update_of_ne hν] using mem_box.1 hy ν
    · simpa using hvw
  have := card_le_card hsub
  rw [card_arc, card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at this
  have := Nat.pos_of_ne_zero (NeZero.ne m)
  change min (l μ) m < m
  omega

end Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n}

/-- **A union of cubes has a site with each coordinate of each of its cubes**: if the cube `y` of
`Y` has the coordinate `y μ = blockIdx v`, then a site of `y` has the coordinate `v`. -/
theorem exists_mem_unionSites_apply_eq {Y : Finset g.Idx} {y : g.Idx} (hy : y ∈ Y) {μ : Fin 4}
    {v : ZMod n} (hv : blockIdx g.side g.num v = y μ) : ∃ x ∈ g.unionSites Y, x μ = v := by
  refine ⟨Function.update (g.centre y) μ v, mem_unionSites.2 ?_, by simp⟩
  convert hy using 1
  funext ν
  rcases eq_or_ne ν μ with rfl | hν
  · simpa [cubeOf] using hv
  · change blockIdx _ _ _ = _
    rw [Function.update_of_ne hν]
    exact congrFun (g.cubeOf_centre y) ν

/-- **The cubes of a finer grid in a box of cubes form a box**, whose sides are longer by the
ratio of the sides of the cubes. -/
theorem exists_refine_box_eq {G : CubeGrid n} (h : g.side ∣ G.side) (b : G.Idx) (t : Fin 4 → ℕ) :
    ∃ a, refine g G (Cubes.box b t) = Cubes.box a fun μ ↦ G.side / g.side * t μ := by
  choose a hal using fun μ ↦
    exists_arc_blockIdx_mem_arc_iff (div_side_mul_num h) (odd_div_side h) (b μ) (t μ)
  refine ⟨a, ?_⟩
  ext c
  simp only [mem_refine, Cubes.mem_box, parent]
  exact forall_congr' fun μ ↦ hal μ (c μ)

end CubeGrid

/-! ### The box of a region of `prop:free-data` -/

namespace CubeSystem.IsFreeDataRegion

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}

/-- **The points of `T^{(n)}` in the box of a region of `prop:free-data` form a box shorter than
the torus `T^{(n)}`, with at most `100 M` points on a side**: `Λ` is a box of cubes of `π_n`, whose
points of `T^{(n)}` form a box; it lies in `Z`, which does not wrap around the torus, and in a
cube of side `100 M a_n`, which has `100` cubes of `π_n`, of `M` points of `T^{(n)}`, on a side.
This is the form in which the tree `G_r` of the box is built (`gaugeTreeForest`) and in which
`lem:box-gauges`(i) bounds a field by its plaquettes (Core, the proof of `prop:box-general`(i),
with `ℓ = 100 M`). -/
theorem exists_pointsIn_eq_box_le (h : C.IsFreeDataRegion n hn Z Λ) :
    ∃ (x₀ : Site (C.cellNum n)) (ℓv : Fin 4 → ℕ), (∀ μ, ℓv μ < C.cellNum n) ∧
      (∀ μ, ℓv μ ≤ 100 * C.M) ∧ (C.cells n hn).pointsIn Λ = Cubes.box x₀ ℓv := by
  set π := C.pi n hn
  have hU : π.unionSites (π.inner Λ) = Λ := h.isUnion_box.unionSites_inner
  have hY : Cubes.IsBox (π.inner Λ) :=
    CubeGrid.isBox_of_isBox_unionSites (by rw [hU]; exact h.isBox_box)
  obtain ⟨b, t, ht, hb⟩ := hY.exists_eq_box_of_forall_ne fun μ ↦ by
    obtain ⟨v, hv⟩ := (h.inShortBox.mono h.subset).exists_forall_ne μ
    refine ⟨blockIdx π.side π.num v, fun y hy hyv ↦ ?_⟩
    obtain ⟨x, hx, hxv⟩ := CubeGrid.exists_mem_unionSites_apply_eq hy hyv.symm
    exact hv x (hU ▸ hx) hxv
  have hd := C.cells_side_dvd_pi hn
  obtain ⟨a, ha⟩ := CubeGrid.exists_refine_box_eq hd b t
  have hratio : π.side / (C.cells n hn).side = C.M := by
    rw [C.pi_side hn, Scales.cells_side, Nat.mul_div_cancel _ (pow_pos C.L_pos n)]
  -- the box has at most `100` cubes of `π_n` on a side
  have ht100 : ∀ μ, t μ ≤ 100 := fun μ ↦ by
    obtain ⟨c, hc⟩ := h.subset_box
    obtain ⟨a', ha'⟩ := CubeGrid.exists_unionSites_box_eq (g := π) b t
    rw [← hU, hb, ha'] at hc
    have hne : (Cubes.box a' fun μ ↦ π.side * t μ).Nonempty := by
      rw [← ha', ← hb, hU]
      exact h.nonempty
    have hcard := card_le_card (Cubes.arc_subset_of_box_subset hne hc μ)
    rw [Cubes.card_arc, Cubes.card_arc] at hcard
    have hlt : π.side * t μ < C.size :=
      (Nat.mul_lt_mul_of_pos_left (ht μ) π.side_pos).trans_eq π.side_mul_num
    rw [min_eq_left hlt.le, ← C.pi_side hn] at hcard
    have := hcard.trans (min_le_left _ _)
    rw [mul_comm 100] at this
    exact Nat.le_of_mul_le_mul_left this π.side_pos
  refine ⟨a, fun μ ↦ π.side / (C.cells n hn).side * t μ, fun μ ↦ ?_, fun μ ↦ ?_, ?_⟩
  · have hpos : 0 < π.side / (C.cells n hn).side :=
      Nat.div_pos (Nat.le_of_dvd π.side_pos hd) (C.cells n hn).side_pos
    calc π.side / (C.cells n hn).side * t μ < π.side / (C.cells n hn).side * π.num :=
          Nat.mul_lt_mul_of_pos_left (ht μ) hpos
      _ = C.cellNum n := CubeGrid.div_side_mul_num hd
  · calc π.side / (C.cells n hn).side * t μ = C.M * t μ := by rw [hratio]
      _ ≤ C.M * 100 := Nat.mul_le_mul_left _ (ht100 μ)
      _ = 100 * C.M := mul_comm _ _
  · rw [← hU, CubeGrid.pointsIn_unionSites hd, hb, ha]
    rfl

/-- **The points of `T^{(n)}` in the box of a region of `prop:free-data` form a box shorter than
the torus `T^{(n)}`** (`exists_pointsIn_eq_box_le`). -/
theorem exists_pointsIn_eq_box (h : C.IsFreeDataRegion n hn Z Λ) :
    ∃ (x₀ : Site (C.cellNum n)) (ℓv : Fin 4 → ℕ), (∀ μ, ℓv μ < C.cellNum n) ∧
      (C.cells n hn).pointsIn Λ = Cubes.box x₀ ℓv :=
  let ⟨x₀, ℓv, hℓ, _, hbox⟩ := h.exists_pointsIn_eq_box_le
  ⟨x₀, ℓv, hℓ, hbox⟩

end CubeSystem.IsFreeDataRegion

/-! ### The box of a small and old component -/

namespace Label.IsSmallOld

open Cubes CubeGrid

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-- The order of a label with a small and old component is at least `1`. -/
theorem one_le : 1 ≤ n := by
  have := hX.oldOrder_lt
  omega

/-- **`Z_j ∩ X` is nonempty for `h ≤ j ≤ n`**: `X ≠ ∅`, and `Z_{j+1} ∩ X = W_j^{∼10}`
(`def:treated-components`(iii)) is empty if `Z_j ∩ X` is, `W_j` being the cubes which meet
`Z_j ∩ X`. -/
theorem inter_Z_nonempty {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j ≤ n) :
    (ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X).Nonempty := by
  obtain ⟨d, hd⟩ : ∃ d, n - j = d := ⟨_, rfl⟩
  induction d generalizing j with
  | zero =>
    obtain rfl : j = n := by omega
    rw [inter_eq_right.2 hX.unionSites_subset_Z, unionSites_nonempty]
    exact (isConn_of_mem_largeComponents hX.mem_largeComponents).nonempty
  | succ d ih =>
    have hj1 : j < n := by omega
    have hne := ih (j := j + 1) (by omega) hj1 (by omega)
    rw [hX.Z_inter j hj hj1, oldNbhd_of_lt hj1, unionSites_nonempty] at hne
    obtain ⟨c, hc⟩ := hne
    obtain ⟨c', hc', -⟩ := mem_enlargeIter.1 hc
    rw [← unionSites_largeCubes_inter_refine hjn, unionSites_nonempty, ← meet_nonempty_iff]
    exact ⟨c', hc'⟩

/-- **The box `Λ_X` is nonempty**: it contains `Z_{n₀} ∩ X`, which is nonempty
(`inter_Z_nonempty`). -/
theorem treatedBox_nonempty : (ℓ.treatedBox P X).Nonempty := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  exact (hX.inter_Z_nonempty h1.le (by omega)).mono (inter_Z_subset_oldNbhd (by omega) 4)

/-- **`(X, Λ_X)` is a pair of regions of `prop:free-data`** (Core, `def:box-background`, which
applies `prop:free-data` with `Z = X` and `Λ = Λ_X`): `X` is a product of intervals in a cube of
side `100 M R_n a_n` which is a union of cubes of `𝗋_n` (`def:treated-components`(i), (ii) at
`j = n`), and does not wrap around the torus (our reading of (i), `IsSmallOld.inShortBox`,
ledger #481, tentative), and `Λ_X` is a
nonempty product of intervals which is a union of cubes of `π_n` in a cube of side `100 M a_n`, at
the distance `10 M R_n a_n ≥ M a_n` from the complement of `X` (`lem:reduced-regions`). -/
theorem isFreeDataRegion :
    C.IsFreeDataRegion n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X) where
  isBox := by
    simpa [inter_eq_right.2 hX.unionSites_subset_Z] using
      hX.isBox_inter n hX.oldOrder_lt.le le_rfl
  isUnion := hX.isUnion_r
  inCube := hX.inCube
  inShortBox := hX.inShortBox
  isBox_box := hX.isBox_treatedBox
  nonempty := hX.treatedBox_nonempty
  isUnion_box := hX.isUnion_treatedBox
  subset_box := by
    obtain ⟨_, c, hc⟩ := hX.inCube_treatedBox
    obtain ⟨a, ha⟩ := exists_unionSites_box_eq c fun _ ↦ 100
    refine ⟨a, hc.trans_eq (ha.trans ?_)⟩
    rw [CubeSystem.r_side, hX.M_mul_R_mul_pow_baseOrder_succ_eq, mul_comm]
  subset := hX.treatedBox_subset_unionSites
  distGE := hX.distGE_treatedBox_compl.mono
    (by
      have : 1 ≤ C.R n := Nat.one_le_pow _ _ C.L_pos
      nlinarith [Nat.zero_le (C.M * C.L ^ n)]) Subset.rfl Subset.rfl

end Label.IsSmallOld

/-! ### `thm:minimiser` on the minimal sequence of a union of cubes of `π_n` -/

namespace MinimiserConstants

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **A union of cubes of `π_n` is a support of its minimal sequence of the order `n`** (Core, the
remark after `def:minimal-sequence`), which fits the numbers `K` of `thm:minimiser`, for a block
size `M_c` with `R₂ M₁ ≤ M_c ≤ M₂`: `Z` is a union of cubes of `π^{M₁}_0` and of `π^{M_c}_1`,
since `M ≥ L² M_c`. -/
theorem exists_support_freeSeq (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) {C : CubeSystem} (hL : C.L = L) {eMc : ℕ} (heMc : eMc ≤ C.mT)
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) {n : ℕ} (hn : n ≤ C.k)
    {Z : Finset (Site C.size)} (hZ : (C.pi n hn).IsUnion Z) :
    K.Fits ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z) ∧
      ∃ (heM₁ : K.eM₁ ≤ C.mT + C.k)
        (W : ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).Support K.eM₁ heM₁ K.R₂),
        W.sites = Z := by
  have hK : K.Fits ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z) :=
    fits_of_le hL heMc hMc (by norm_num) le_rfl _
  subst hL
  have he : K.eM₁ ≤ eMc := K.eM₁_le_of_mul_le hMc
  have := C.eM₂_add_two_le
  have := C.eM_le_mT
  have hgn : C.eM + n ≤ C.mT + C.k := by omega
  have hP : (K.cubeTestParams hr hG C eMc heMc).eMc = eMc := rfl
  exact ⟨hK, by omega,
    minimalSeqSupport (hZ.of_dvd (Scales.grid_side_dvd _ hgn (by omega))) (hg := by omega)
      (fun _ ↦ hZ.of_dvd (Scales.grid_side_dvd _ hgn (by omega))) (pow_pos C.L_pos _) hMc, rfl⟩

/-- **`thm:minimiser` holds on the minimal sequence of a union of cubes of `π_n`**, with the
support `Z` (Core, the proof of `prop:box-general`(i): "by `thm:minimiser`(i) on the support
`X`"), at numbers `K` at which `thm:minimiser` holds, for a block size `M_c` with
`R₂ M₁ ≤ M_c ≤ M₂` (`exists_support_freeSeq`). -/
theorem IsMinimalOrbit.minimalOrbit_freeSeq (h : K.IsMinimalOrbit hr hG) {C : CubeSystem}
    (hL : C.L = L) {eMc : ℕ} (heMc : eMc ≤ C.mT) (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc)
    (hM₂ : eMc ≤ C.eM₂) {n : ℕ} (hn : n ≤ C.k) {Z : Finset (Site C.size)}
    (hZ : (C.pi n hn).IsUnion Z) :
    MinimalOrbit hr ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z) Z hG K.a₀v K.a₁v
      K.B₃ := by
  obtain ⟨hK, heM₁, W, hW⟩ := K.exists_support_freeSeq hr hG hL heMc hMc hM₂ hn hZ
  have H := h.minimalOrbit hK W
  rwa [hW] at H

end MinimiserConstants

end WilsonLoop

end CoreLean
