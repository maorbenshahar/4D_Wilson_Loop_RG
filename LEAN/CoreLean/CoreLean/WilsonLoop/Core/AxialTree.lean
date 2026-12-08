import CoreLean.CubeGauge
import CoreLean.WilsonLoop.Core.Filling
import CoreLean.WilsonLoop.Core.RegularFields

/-!
# The tree of `lem:axial-poincare` of a set of sites, and the gauge of a box

The tree of a box `P = {x₀ + m | 0 ≤ m_μ < ℓ_μ}` of the lattice consists, for every point
`x ∈ P`, of the path from `x₀` to `x` which changes the coordinates in the order `3, 2, 1, 0`
(Core, `lem:axial-poincare`, `lem:cube-gauge`): the bonds of the direction `0`, those of the
direction `1` with `m₀ = 0`, and so on.  It is defined here for every finite set `Q` of sites, as
the positive bonds `(y, y + e_ν)` with both ends in `Q` such that `y - e_μ ∉ Q` for `μ < ν`; on a
box which does not wrap around the torus it is upstream's `CoreLean.IsTree`
(`mem_axialTree_box_iff`).  A gauge field which equals `1` on the tree of a box and has small
plaquettes in the box is close to `1` on the bonds of the box (Core, `lem:box-gauges`(i), upstream's
`CoreLean.cube_gauge_tree`).

## Main definitions

* `CoreLean.WilsonLoop.axialTree Q`: the tree of `lem:axial-poincare` of a set `Q` of sites.
* `CoreLean.WilsonLoop.axialRoot Q`: the bond `(y - e_0, y)` at the root `y` of the tree
  (Core, `def:box-background`(ii)).

## Main statements

* `CoreLean.WilsonLoop.pt_mem_box_iff`, `CoreLean.WilsonLoop.exists_pt_eq_of_mem_box`: the points
  of a box which does not wrap are the points `pt x₀ m` with `m` in the box.
* `CoreLean.WilsonLoop.mem_axialTree_box_iff`: on such a box `axialTree` is upstream's tree
  `CoreLean.IsTree`.
* `CoreLean.WilsonLoop.GField.hs_sub_one_le_of_eq_one_on_axialTree`,
  `GField.norm_sub_one_le_of_eq_one_on_axialTree`: `lem:box-gauges`(i).

## References

* Core, `lem:axial-poincare`, `lem:cube-gauge`, `lem:box-gauges`, `def:box-background`.
-/

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean

namespace WilsonLoop

variable {m : ℕ} [NeZero m]

/-! ### The tree and its root -/

/-- **The tree of `lem:axial-poincare`** of a set `Q` of sites (Core): the positive bonds
`(y, y + e_ν)` with both ends in `Q` such that `y - e_μ ∉ Q` for `μ < ν`.  For a box with the
corner `x₀` these are the bonds of the paths from `x₀` which change the coordinates in the order
`3, 2, 1, 0` (`mem_axialTree_box_iff`). -/
def axialTree (Q : Finset (Site m)) : Finset (Fin 4 × Site m) :=
  univ.filter fun b ↦ b.2 ∈ Q ∧ b.2 + unit m b.1 ∈ Q ∧ ∀ μ < b.1, b.2 - unit m μ ∉ Q

/-- **The bond at the root of the tree** (Core, `def:box-background`(ii)): the positive bond
`(y - e_0, y)` for the points `y ∈ Q` with `y - e_μ ∉ Q` for all `μ`; for a box, `y` is its
corner `x₀`. -/
def axialRoot (Q : Finset (Site m)) : Finset (Fin 4 × Site m) :=
  univ.filter fun b ↦ b.1 = 0 ∧ b.2 + unit m 0 ∈ Q ∧ ∀ μ, b.2 + unit m 0 - unit m μ ∉ Q

/-- The bonds of the tree have both ends in `Q`, and `y - e_μ ∉ Q` for `μ` below the direction. -/
theorem mem_axialTree {Q : Finset (Site m)} {b : Fin 4 × Site m} :
    b ∈ axialTree Q ↔ b.2 ∈ Q ∧ b.2 + unit m b.1 ∈ Q ∧ ∀ μ < b.1, b.2 - unit m μ ∉ Q := by
  simp [axialTree]

/-- The root bond is `(y - e_0, y)` with `y ∈ Q` and `y - e_μ ∉ Q` for all `μ`. -/
theorem mem_axialRoot {Q : Finset (Site m)} {b : Fin 4 × Site m} :
    b ∈ axialRoot Q ↔ b.1 = 0 ∧ b.2 + unit m 0 ∈ Q ∧ ∀ μ, b.2 + unit m 0 - unit m μ ∉ Q := by
  simp [axialRoot]

/-- The bonds of the tree have both ends in the set. -/
theorem axialTree_subset_bondsIn (Q : Finset (Site m)) : axialTree Q ⊆ bondsIn Q := fun _ hb ↦
  mem_bondsIn.2 ⟨(mem_axialTree.1 hb).1, (mem_axialTree.1 hb).2.1⟩

/-! ### The tree of a box which does not wrap around the torus -/

/-- A point `pt x₀ m'` with `m'_μ < m` lies in the box `{x₀ + t | 0 ≤ t_μ < ℓ_μ}` exactly when
`m'` is in the box. -/
theorem pt_mem_box_iff {x₀ : Site m} {ℓv m' : Fin 4 → ℕ} (hm' : ∀ μ, m' μ < m) :
    pt x₀ m' ∈ Cubes.box x₀ ℓv ↔ InBox ℓv m' := by
  simp only [Cubes.mem_box, Cubes.mem_arc, pt, add_sub_cancel_left, ZMod.val_natCast,
    Nat.mod_eq_of_lt (hm' _)]
  rfl

/-- Every point of the box `{x₀ + t | 0 ≤ t_μ < ℓ_μ}` is `pt x₀ m'` with `m'` in the box. -/
theorem exists_pt_eq_of_mem_box {x₀ y : Site m} {ℓv : Fin 4 → ℕ} (hy : y ∈ Cubes.box x₀ ℓv) :
    ∃ m', InBox ℓv m' ∧ (∀ μ, m' μ < m) ∧ y = pt x₀ m' := by
  refine ⟨fun μ ↦ (y μ - x₀ μ).val, fun μ ↦ Cubes.mem_arc.1 (Cubes.mem_box.1 hy μ),
    fun μ ↦ ZMod.val_lt _, funext fun μ ↦ ?_⟩
  simp [pt]

/-- In a box with sides shorter than the torus, the point `x₀ + m' - e_μ` of a point `x₀ + m'` of
the box lies in the box exactly when `m'_μ > 0`. -/
theorem pt_sub_unit_mem_box_iff {x₀ : Site m} {ℓv m' : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m)
    (hm : InBox ℓv m') (μ : Fin 4) : pt x₀ m' - unit m μ ∈ Cubes.box x₀ ℓv ↔ 0 < m' μ := by
  have hm' : ∀ κ, m' κ < m := fun κ ↦ (hm κ).trans (hℓ κ)
  have hcoord : ∀ κ, (pt x₀ m' - unit m μ) κ - x₀ κ =
      (m' κ : ZMod m) - if κ = μ then 1 else 0 := fun κ ↦ by
    by_cases h : κ = μ
    · subst h
      simp only [unit, Pi.sub_apply, pt, Pi.single_eq_same, ↓reduceIte]
      ring
    · simp [pt, unit, h]
  simp only [Cubes.mem_box, Cubes.mem_arc, hcoord]
  rcases Nat.eq_zero_or_pos (m' μ) with h0 | hpos
  · simp only [h0, lt_self_iff_false, iff_false, not_forall]
    refine ⟨μ, ?_⟩
    have h1 : ((0 : ℕ) : ZMod m) - 1 = ((m - 1 : ℕ) : ZMod m) := by
      rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self, Nat.cast_zero, Nat.cast_one]
    simp only [h0, ↓reduceIte]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos m) one_pos)]
    have := hℓ μ
    omega
  · simp only [hpos, iff_true]
    intro κ
    by_cases h : κ = μ
    · subst h
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero hpos.ne'
      have h1 := hm' κ
      have h2 := hm κ
      simp only [↓reduceIte]
      rw [hk, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · simpa [h, ZMod.val_natCast, Nat.mod_eq_of_lt (hm' κ)] using hm κ

/-- Upstream's tree `CoreLean.IsTree`: the bond `(x₀ + m', x₀ + m' + e_ν)` belongs to it exactly
when `m'_μ = 0` for `μ < ν`. -/
theorem isTree_iff {m' : Fin 4 → ℕ} {ν : Fin 4} : IsTree m' ν ↔ ∀ μ < ν, m' μ = 0 := by
  fin_cases ν <;> simp [IsTree, Fin.forall_fin_succ, Fin.lt_def]

/-- In a box with sides shorter than the torus, the point `x₀ + m' + e_μ` of a point `x₀ + m'` of
the box lies in the box exactly when `m'_μ + 1 < ℓ_μ`. -/
theorem pt_add_unit_mem_box_iff {x₀ : Site m} {ℓv m' : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m)
    (hm : InBox ℓv m') (μ : Fin 4) : pt x₀ m' + unit m μ ∈ Cubes.box x₀ ℓv ↔ m' μ + 1 < ℓv μ := by
  have hμ : m' μ + 1 < m ∨ m' μ + 1 = m := by have := hm μ; have := hℓ μ; omega
  rw [pt_add_unit, pt_mem_box_iff fun κ ↦ ?_]
  · refine ⟨fun h ↦ by simpa using h μ, fun h κ ↦ ?_⟩
    by_cases hκ : κ = μ
    · subst hκ; simpa using h
    · simpa [Function.update_of_ne hκ] using hm κ
  · by_cases hκ : κ = μ
    · subst hκ; simp only [Function.update_self]; have := hm κ; have := hℓ κ; omega
    · simpa [Function.update_of_ne hκ] using (hm κ).trans (hℓ κ)

/-- **The tree of a box is upstream's tree** (Core, `lem:axial-poincare`, `lem:cube-gauge`): in a
box with sides shorter than the torus, the bond `(x₀ + m', x₀ + m' + e_ν)` belongs to the tree
exactly when `m'` and `m' + e_ν` are in the box and `m'_μ = 0` for `μ < ν` (`CoreLean.IsTree`). -/
theorem mem_axialTree_box_iff {x₀ : Site m} {ℓv m' : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m)
    (hm' : ∀ μ, m' μ < m) {ν : Fin 4} :
    (ν, pt x₀ m') ∈ axialTree (Cubes.box x₀ ℓv) ↔
      InBox ℓv m' ∧ m' ν + 1 < ℓv ν ∧ IsTree m' ν := by
  have hupd : ∀ {k : ℕ}, k < m → ∀ κ, Function.update m' ν k κ < m := fun hk κ ↦ by
    by_cases h : κ = ν
    · subst h; simpa using hk
    · simpa [Function.update_of_ne h] using hm' κ
  have hinbox : ∀ {k : ℕ}, InBox ℓv m' → k < ℓv ν → InBox ℓv (Function.update m' ν k) :=
    fun hb hk κ ↦ by
      by_cases h : κ = ν
      · subst h; simpa using hk
      · simpa [Function.update_of_ne h] using hb κ
  rw [mem_axialTree, isTree_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hb := (pt_mem_box_iff hm').1 h1
    have hν : m' ν + 1 < m := by have := hb ν; have := hℓ ν; omega
    rw [pt_add_unit, pt_mem_box_iff (hupd hν)] at h2
    refine ⟨hb, by simpa using h2 ν, fun μ hμ ↦ ?_⟩
    by_contra h
    exact h3 μ hμ ((pt_sub_unit_mem_box_iff hℓ hb μ).2 (Nat.pos_of_ne_zero h))
  · rintro ⟨hb, hν, ht⟩
    have hν' : m' ν + 1 < m := hν.trans (hℓ ν)
    refine ⟨(pt_mem_box_iff hm').2 hb, ?_, fun μ hμ h ↦ ?_⟩
    · rw [pt_add_unit, pt_mem_box_iff (hupd hν')]
      exact hinbox hb hν
    · have := (pt_sub_unit_mem_box_iff hℓ hb μ).1 h
      rw [ht μ hμ] at this
      exact lt_irrefl _ this

/-! ### The gauge of a box -/

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

private theorem GField.sub_one_le_of_eq_one_on_axialTree {V : GField G m} {x₀ : Site m}
    {ℓv : Fin 4 → ℕ} {ℓ : ℕ} (hℓm : ∀ μ, ℓv μ < m) (hℓ : ∀ μ, ℓv μ ≤ ℓ) {ε : ℝ} (hε : 0 ≤ ε)
    (hplaq : ∀ p ∈ plaquettesIn (Cubes.box x₀ ℓv), (plaqDev V p : ℝ) ≤ ε)
    (htree : ∀ b ∈ axialTree (Cubes.box x₀ ℓv), V b.1 b.2 = 1) {b : Fin 4 × Site m}
    (hb : b ∈ bondsIn (Cubes.box x₀ ℓv)) :
    hs ((((V b.1 b.2 : G.carrier) : GLN) : Mat) - 1) ≤ 3 * ℓ * ε ∧
      ‖(((V b.1 b.2 : G.carrier) : GLN) : Mat) - 1‖ ≤ 3 * Real.sqrt N * ℓ * ε := by
  have hlt : ∀ {m'}, InBox ℓv m' → ∀ κ, m' κ < m := fun hm κ ↦ (hm κ).trans (hℓm κ)
  obtain ⟨ν, y⟩ := b
  obtain ⟨hb1, hb2⟩ := mem_bondsIn.1 hb
  dsimp only at hb1 hb2 ⊢
  obtain ⟨m', hm, -, rfl⟩ := exists_pt_eq_of_mem_box hb1
  have hν : m' ν + 1 < ℓv ν := (pt_add_unit_mem_box_iff hℓm hm ν).1 hb2
  have hB : BoxData V.toConfig x₀ ℓv ε := by
    refine ⟨fun _ _ _ _ ↦ G.unitary _ (Subtype.prop _), fun m'' μ ν' hμν hm'' h1 h2 ↦ ?_⟩
    have hμ := (pt_add_unit_mem_box_iff (x₀ := x₀) hℓm hm'' μ).2 h1
    have hν' := (pt_add_unit_mem_box_iff (x₀ := x₀) hℓm hm'' ν').2 h2
    have hupd : InBox ℓv (Function.update m'' μ (m'' μ + 1)) := fun κ ↦ by
      by_cases h : κ = μ
      · subst h; simpa using h1
      · simpa [Function.update_of_ne h] using hm'' κ
    have hμν' : pt x₀ m'' + unit m μ + unit m ν' ∈ Cubes.box x₀ ℓv := by
      rw [pt_add_unit]
      refine (pt_add_unit_mem_box_iff hℓm hupd ν').2 ?_
      rwa [Function.update_of_ne hμν.ne']
    have hc : plaqCorners (pt x₀ m'') μ ν' ⊆ Cubes.box x₀ ℓv := by
      intro z hz
      simp only [plaqCorners, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h | h <;> rw [h]
      exacts [(pt_mem_box_iff (hlt hm'')).2 hm'', hμ, hν', hμν']
    exact hplaq (pt x₀ m'', μ, ν') (mem_plaquettesIn.2 ⟨hμν, hc⟩)
  have htree' : ∀ m'' ν', InBox ℓv m'' → m'' ν' + 1 < ℓv ν' → IsTree m'' ν' →
      V.toConfig ν' (pt x₀ m'') = 1 := fun m'' ν' hm'' h1 ht ↦ by
    have := htree _ ((mem_axialTree_box_iff hℓm (hlt hm'')).2 ⟨hm'', h1, ht⟩)
    simp [GField.toConfig_apply, this]
  exact cube_gauge_tree hℓ hε hB htree' hm hν

/-- **`lem:box-gauges`(i)** (Core): on a box `P = {x₀ + t | 0 ≤ t_μ < ℓ_μ}` with sides shorter
than the torus and at most `ℓ` points on a side, a gauge field which equals `1` on the tree of
`lem:axial-poincare` and whose plaquettes in `P` are at most `ε` satisfies `|V(b) - 1| ≤ 3ℓε` on
the bonds `b` with both ends in `P`.  The Core's proof: "This is `lem:cube-gauge`(i) for the
lattice `T^{(n)}`", which is upstream's `CoreLean.cube_gauge_tree`. -/
theorem GField.hs_sub_one_le_of_eq_one_on_axialTree {V : GField G m} {x₀ : Site m}
    {ℓv : Fin 4 → ℕ} {ℓ : ℕ} (hℓm : ∀ μ, ℓv μ < m) (hℓ : ∀ μ, ℓv μ ≤ ℓ) {ε : ℝ} (hε : 0 ≤ ε)
    (hplaq : ∀ p ∈ plaquettesIn (Cubes.box x₀ ℓv), (plaqDev V p : ℝ) ≤ ε)
    (htree : ∀ b ∈ axialTree (Cubes.box x₀ ℓv), V b.1 b.2 = 1) {b : Fin 4 × Site m}
    (hb : b ∈ bondsIn (Cubes.box x₀ ℓv)) :
    hs ((((V b.1 b.2 : G.carrier) : GLN) : Mat) - 1) ≤ 3 * ℓ * ε :=
  (sub_one_le_of_eq_one_on_axialTree hℓm hℓ hε hplaq htree hb).1

/-- **`lem:box-gauges`(i)** (Core), in the operator norm: under the hypotheses of
`GField.hs_sub_one_le_of_eq_one_on_axialTree`, `‖V(b) - 1‖ ≤ 3√N ℓε` on the bonds `b` with both
ends in the box. -/
theorem GField.norm_sub_one_le_of_eq_one_on_axialTree {V : GField G m} {x₀ : Site m}
    {ℓv : Fin 4 → ℕ} {ℓ : ℕ} (hℓm : ∀ μ, ℓv μ < m) (hℓ : ∀ μ, ℓv μ ≤ ℓ) {ε : ℝ} (hε : 0 ≤ ε)
    (hplaq : ∀ p ∈ plaquettesIn (Cubes.box x₀ ℓv), (plaqDev V p : ℝ) ≤ ε)
    (htree : ∀ b ∈ axialTree (Cubes.box x₀ ℓv), V b.1 b.2 = 1) {b : Fin 4 × Site m}
    (hb : b ∈ bondsIn (Cubes.box x₀ ℓv)) :
    ‖(((V b.1 b.2 : G.carrier) : GLN) : Mat) - 1‖ ≤ 3 * Real.sqrt N * ℓ * ε :=
  (sub_one_le_of_eq_one_on_axialTree hℓm hℓ hε hplaq htree hb).2

end WilsonLoop

end CoreLean
