module

public import CoreLean.WilsonLoop.Core.ActivitySumGeometry
public import CoreLean.WilsonLoop.Core.AxialSmallnessBetween
public import CoreLean.WilsonLoop.Core.MeanTransport

/-!
# A field on the two blocks of a coarse bond, with small plaquettes and small transports

Core `lem:block-bond-comparison` (`Continuum Limit Drafts/BALABAN_CORE.tex`) compares two fields
`V`, `V̂` on the two blocks `B¹(c)` of a bond `c` of `T^{(n+1)}` which have the same average on `c`.
Its proof bounds each field separately, "A bond": if the plaquettes of `V` in `B¹(c)` are at most
`η` in the operator norm and its transports `V_𝔱(y, x)` from the centres `y` of the two blocks
are within `η'` of `1`, then on every bond `b` of `B¹(c)`

`‖V(b) - R‖ ≤ 2η'' + 180 L² η = 2η' + 564 L² η`,   `η'' = η' + 192 L² η`,

where `R = 1` if both ends of `b` lie in one block and `R = M(V)(c)` if `b` runs from the block of
`c₋` to that of `c₊` (`R` depends on `V` only through `M(V)(c)`).  The comparison of the two fields
is then the triangle inequality (`exists_norm_mul_inv_sub_one_le_of_stepAverage_eq`,
`Core/LargeFieldFactors.lean`).

This file states the two cases of that bound, with a number `η₀ > 0` which depends only on the
group and the radius `r_G` of its logarithm, and proves the geometry of the bonds of `B¹(c)`.

## Main statements

* `CoreLean.WilsonLoop.Scales.parent_add_unit_eq_or_of_mem_bondPts`: a bond of `T^{(n)}` with both
  ends in `B¹(c)` lies in one block or runs from the block of `c₋` to that of `c₊` along `c`.
* `CoreLean.WilsonLoop.Scales.exists_mem_plaquettesIn_bondPts`: `B¹(c)` contains a plaquette.
* `CoreLean.WilsonLoop.exists_norm_sub_one_le_of_parent_eq`: "A bond" in one block,
  `‖V(b) - 1‖ ≤ 2η' + 564 L² η`.
* `CoreLean.WilsonLoop.exists_norm_sub_stepAverage_le_of_parent_eq`: "A bond" between the
  blocks, `‖V(b) - M(V)(c)‖ ≤ 2η' + 564 L² η`.

## Implementation notes

* **The two cases are stated, not proved.**  The `CoreLean` and `WilsonLoop` estimates of this
  kind (`lem:axial-smallness`: `RetainedAxialSmallness.retained_axial_smallness`,
  `exists_norm_sub_one_le_of_transport_eq_one`,
  `exists_norm_sub_stepAverage_le_of_transport_eq_one`) bound the plaquettes in the
  Hilbert–Schmidt norm and lose a factor `√N`, and their smallness constants depend on `L`
  (through `RelativeAverage.avgM_eq_avgB` and the index types of the averages of
  `MeanTransports.GaugeGroup'.avg_path_factor`).  The Core's bound has neither: its constants are
  numbers and its `η₀` depends on `G` only.  The lattice estimates underneath
  (`LatticeKappa.axial_one_block_lattice`, `LatticeKappa.axial_between_lattice`) are in the operator
  norm with constants `59 L²` uniform in `L`, so the two cases follow from them by the gauge
  transformation by the transports once the smallness constant of the chart average is chosen
  uniformly in the index types.
* The fields are gauge fields on the torus `T^{(n)}`, read on `B¹(c)` (`Scales.bondPts`), and the
  rules are the Core's `ax` and `m` (`TransportRule.eq_ax_or_eq_mean_iff`).

## References

* Core, `lem:block-bond-comparison` and its proof, `def:transports`, `def:average`,
  `lem:group-mean`, `lem:axial-poincare`, `lem:axial-smallness`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Finset LatticePaths

namespace WilsonLoop

open CubeGrid

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The bonds of the two blocks of a coarse bond -/

/-- **The steps between the two points of a pair**: on a torus with at least three points on a
side, if `y` and `y + e_μ` both lie in `{z, z + e_ρ}`, then `y = z` and `μ = ρ`. -/
theorem eq_and_eq_of_add_unit_mem_pair {m : ℕ} [NeZero m] (hm : 3 ≤ m) {y z : Site m}
    {μ ρ : Fin 4} (hy : y = z ∨ y = z + unit m ρ)
    (hy' : y + unit m μ = z ∨ y + unit m μ = z + unit m ρ) : y = z ∧ μ = ρ := by
  have : Fact (1 < m) := ⟨by omega⟩
  rcases hy with rfl | rfl <;> rcases hy' with h | h
  · exact absurd h (add_unit_ne (by omega) _ _)
  · refine ⟨rfl, by_contra fun hne ↦ ?_⟩
    have hμ := congrFun (add_left_cancel h) μ
    simp only [unit, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hμ
    exact one_ne_zero hμ
  · exfalso
    have hρ := congrFun (add_eq_left.1 ((add_assoc _ _ _).symm.trans h)) ρ
    by_cases hne : μ = ρ
    · rw [hne] at hρ
      simp only [unit, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, one_add_one_eq_two]
        at hρ
      have h2 : ((2 : ℕ) : ZMod m) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd
        have := Nat.le_of_dvd (by norm_num) hd
        omega
      exact h2 (by exact_mod_cast hρ)
    · simp only [unit, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply,
        Pi.single_eq_of_ne (Ne.symm hne), add_zero] at hρ
      exact one_ne_zero hρ
  · exact absurd h (add_unit_ne (by omega) _ _)

namespace Scales

variable {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **The bonds of the two blocks of a coarse bond** (Core, `def:bonds`, `B¹_c`): a bond
`(x, x + e_μ)` of `T^{(n)}` with both ends in `B¹(c)`, `c = (ρ, c₋)` a bond of `T^{(n+1)}`, has
both ends in one block of order one, or runs from the block of `c₋` to that of `c₊ = c₋ + e_ρ`
in the direction `μ = ρ`: a step `e_μ` moves the parent by `0` or `e_μ`
(`CubeGrid.parent_add_unit`), and `T^{(n+1)}` has at least three points on a side
(`eq_and_eq_of_add_unit_mem_pair`). -/
theorem parent_add_unit_eq_or_of_mem_bondPts {c : Fin 4 × Site (S.cellNum (n + 1))}
    {μ : Fin 4} {x : Site (S.cellNum n)} (hx : x ∈ S.bondPts hn c)
    (hx' : x + unit _ μ ∈ S.bondPts hn c) :
    parent (S.cells n (by omega)) (S.cells (n + 1) hn) (x + unit _ μ) =
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) x ∨
      μ = c.1 ∧ parent (S.cells n (by omega)) (S.cells (n + 1) hn) x = c.2 ∧
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) (x + unit _ μ) =
          c.2 + unit _ c.1 := by
  have hdvd := S.cells_side_dvd_cells (Nat.le_of_succ_le hn) hn n.le_succ
  rcases CubeGrid.parent_add_unit hdvd x μ with h | h
  · exact .inl h
  have h' : (show Site (S.cellNum (n + 1)) from
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) (x + unit _ μ)) =
      (show Site (S.cellNum (n + 1)) from
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) x) + unit (S.cellNum (n + 1)) μ := h
  have hx₂ := (mem_bondPts.1 hx').imp h'.symm.trans h'.symm.trans
  obtain ⟨h1, rfl⟩ := eq_and_eq_of_add_unit_mem_pair (S.three_le_cellNum_succ hn)
    (mem_bondPts.1 hx) hx₂
  exact .inr ⟨rfl, h1, h'.trans (congrArg (· + unit (S.cellNum (n + 1)) c.1) h1)⟩

/-- **The two blocks of a coarse bond contain a plaquette**: the plaquette `p_{01}` at the centre
of the block of `c₋`, whose corners lie within the distance `1 ≤ (L - 1)/2` of the centre. -/
theorem exists_mem_plaquettesIn_bondPts (c : Fin 4 × Site (S.cellNum (n + 1))) :
    ∃ p, p ∈ plaquettesIn (S.bondPts hn c) := by
  set z := S.centreChild n hn c.2
  have hz : S.blockCentre n hn z = z := S.blockCentre_centreChild hn c.2
  have hL : 1 ≤ (S.L - 1) / 2 := by have := S.three_le_L; omega
  have hmem : ∀ m : Fin 4 → ℤ, (∀ σ, (m σ).natAbs ≤ 1) → ofs z m ∈ S.bondPts hn c :=
    fun m hm ↦ mem_bondPts.2 (.inl ((congrArg _ (congrArg (ofs · m) hz.symm)).trans
      ((S.parent_ofs_blockCentre hn fun σ ↦ (hm σ).trans hL).trans
        (S.parent_centreChild hn c.2))))
  have e : ∀ (w : Fin 4 → ℤ) (σ : Fin 4), ofs z (w + Pi.single σ 1) = ofs z w + unit _ σ :=
    fun w σ ↦ RegularAverages.ofs1 z w σ
  refine ⟨(z, 0, 1), mem_plaquettesIn.2 ⟨Fin.zero_lt_one, fun w hw ↦ ?_⟩⟩
  simp only [plaqCorners, mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · simpa only [ofs_zero] using hmem 0 (by simp)
  · have := hmem (0 + Pi.single 0 1) fun τ ↦ by fin_cases τ <;> simp
    rwa [e, ofs_zero] at this
  · have := hmem (0 + Pi.single 1 1) fun τ ↦ by fin_cases τ <;> simp
    rwa [e, ofs_zero] at this
  · have := hmem (0 + Pi.single 0 1 + Pi.single 1 1) fun τ ↦ by fin_cases τ <;> simp
    rwa [e, e, ofs_zero] at this

end Scales

/-! ### A field with small plaquettes and small transports -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)

/-- **A bond in one block** (Core, the proof of `lem:block-bond-comparison`, "A bond", with
`y = y'`): there is a number `η₀ > 0`, depending only on the group and on the radius `r_G` of its
logarithm, with the following property.  Let `𝔱` be one of the Core's rules `ax`, `m`, `c` a bond
of `T^{(n+1)}`, and `V` a gauge field on `T^{(n)}` whose plaquettes in `B¹(c)` are at most `η` in
the operator norm and whose transports from the centres of the two blocks to their points are
within `η'` of `1`.  If `1200 L² η ≤ η₀`, then `‖V(b) - 1‖ ≤ 2η' + 564 L² η` on the bonds `b` of
`B¹(c)` with both ends in one block: the Core's `2η'' + 180 L² η` with `η'' = η' + 192 L² η`
(its bound for both kinds of bonds; for a bond in one block the proof gives `2η'' + 36 L² η`). -/
theorem exists_norm_sub_one_le_of_parent_eq (hG : G.LieInput) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (S : Scales) (𝔱 : TransportRule G S),
      (𝔱 = TransportRule.ax G S ∨ 𝔱 = TransportRule.mean S hr hG) →
      ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (c : Fin 4 × Site (S.cellNum (n + 1)))
        (V : GField G (S.cellNum n)) (η η' : ℝ), 1200 * (S.L : ℝ) ^ 2 * η ≤ η₀ →
      (∀ p ∈ plaquettesIn (S.bondPts hn c),
        ‖((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ η) →
      (∀ z ∈ S.bondPts hn c, ‖(((𝔱.transport n hn V z : G.carrier) : GLN) : Mat) - 1‖ ≤ η') →
      ∀ (μ : Fin 4) (x : Site (S.cellNum n)), x ∈ S.bondPts hn c →
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) (x + unit _ μ) =
          parent (S.cells n (by omega)) (S.cells (n + 1) hn) x →
        ‖(((V μ x : G.carrier) : GLN) : Mat) - 1‖ ≤ 2 * η' + 564 * S.L ^ 2 * η := by
  sorry

/-- **A bond between the two blocks** (Core, the proof of `lem:block-bond-comparison`, "A bond",
with `y = c₋`, `y' = c₊`): there is a number `η₀ > 0`, depending only on the group and on the
radius `r_G` of its logarithm, with the following property.  Let `𝔱` be one of the Core's rules
`ax`, `m`, `c = (ρ, c₋)` a bond of `T^{(n+1)}`, and `V` a gauge field on `T^{(n)}` whose
plaquettes in `B¹(c)` are at most `η` in the operator norm and whose transports from the centres
of the two blocks to their points are within `η'` of `1`.  If `1200 L² η ≤ η₀`, then
`‖V(b) - M(V)(c)‖ ≤ 2η' + 564 L² η` on the bonds `b = (x, x + e_ρ)` from the block of `c₋` to
that of `c₊`: the Core's `2η'' + 180 L² η` with `η'' = η' + 192 L² η`. -/
theorem exists_norm_sub_stepAverage_le_of_parent_eq (hG : G.LieInput) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (S : Scales) (𝔱 : TransportRule G S),
      (𝔱 = TransportRule.ax G S ∨ 𝔱 = TransportRule.mean S hr hG) →
      ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (c : Fin 4 × Site (S.cellNum (n + 1)))
        (V : GField G (S.cellNum n)) (η η' : ℝ), 1200 * (S.L : ℝ) ^ 2 * η ≤ η₀ →
      (∀ p ∈ plaquettesIn (S.bondPts hn c),
        ‖((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ η) →
      (∀ z ∈ S.bondPts hn c, ‖(((𝔱.transport n hn V z : G.carrier) : GLN) : Mat) - 1‖ ≤ η') →
      ∀ x : Site (S.cellNum n),
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) x = c.2 →
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) (x + unit _ c.1) =
          c.2 + unit _ c.1 →
        ‖(((V c.1 x : G.carrier) : GLN) : Mat) -
          (((stepAverage S hr n hn V c.1 c.2 : G.carrier) : GLN) : Mat)‖ ≤
          2 * η' + 564 * S.L ^ 2 * η := by
  sorry

end WilsonLoop

end CoreLean
