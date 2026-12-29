module

public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.Core.CellSumBounds
public import CoreLean.WilsonLoop.Core.LabelTerms
public import CoreLean.WilsonLoop.Core.TreatedCoupling

/-!
# The crude bound of a cell term, and the cells far from the cutoff

## Main definitions

* `TermAction.HasSmallPlaquettesAt`: the condition (E1) near a base point.

## Main statements

* `TermAction.norm_termAt_cell_le`: `|T_□| ≤ C E₀ M⁴` at every pair of the domains of its terms.
* `TermAction.termAt_cell_eq_zero`: `T_□ = 0` for a cell of a layer `i(□) ≤ j - 2`.
* `Label.norm_sum_baseDomains_le`: `eq:domain-sum` for any part of the domains of a base point.
* `Label.Separated.mem_innerΛ_of_dinf_le`: `Λ_j^{∼-1}` contains the cubes near a cell of a layer
  `i(□) ≥ j + 2`, so that `φ_j = 1` on the supports of the functions `h_z` of the cell.

## Implementation notes

The crude bound needs no condition on the layer. The families enter through the bound
`def:regular-terms`(iii) only.

## References

Core `prop:lower-scale-chain` ("The cell terms"), `def:lower-cells`, `def:regular-terms`(iii),
`eq:domain-sum`, and the condition (E1) of the pairs.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid RetainedSmallField

variable {N : ℕ} {C : CubeSystem} {n j : ℕ} {ℓ : Label C n} {hj : j ≤ C.k}
  {Q : (C.pi j hj).Idx} {z : (C.cells j hj).Idx} {x : Site C.size}

/-- A base point of a cell lies within two sides of its centre. -/
theorem CubeSystem.dinf_centre_le_of_mem_pointsIn
    (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites Q)) :
    dinf ((C.cells j hj).centre z) ((C.pi j hj).centre Q) ≤ 2 * (C.pi j hj).side := by
  have := mem_siteBox.1 (sites_subset_siteBox Q (mem_pointsIn.1 hz))
  omega

/-- The support of `h_z`, for a base point `z` of the cell, lies within two sides of its centre. -/
theorem CubeSystem.dinf_centre_le_of_hat_ne_zero
    (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites Q)) (hx : (C.cells j hj).hat z x ≠ 0) :
    dinf x ((C.pi j hj).centre Q) ≤ 2 * (C.pi j hj).side := by
  have h₁ := dinf_lt_of_hat_ne_zero hx
  have h₂ := mem_siteBox.1 (sites_subset_siteBox Q (mem_pointsIn.1 hz))
  have h₃ := dinf_triangle x ((C.cells j hj).centre z) ((C.pi j hj).centre Q)
  have h₄ := Nat.le_of_dvd (C.pi j hj).side_pos (CubeSystem.cells_side_dvd_pi hj)
  omega

/-- **Core `eq:domain-sum` at a base point `z`**, for any part of the domains `z ∈ X ⊆ Λ_j` with
the linear sizes at least `D`. -/
theorem Label.norm_sum_baseDomains_le (ℓ : Label C n) {κ E₀ D : ℝ} (hκ : kappaC ≤ κ) (hE₀ : 0 ≤ E₀)
    {s : Finset (Finset (C.pi j hj).Idx)} (hs : s ⊆ ℓ.baseDomains hj z)
    (hd : ∀ X ∈ s, D ≤ (C.pi j hj).linSize X) {R : Finset (C.pi j hj).Idx → ℂ}
    (hR : ∀ X ∈ s, X ∈ Cubes.domains (C.pi j hj).num →
      z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X) →
        ‖R X‖ ≤ E₀ * Real.exp (-κ * (C.pi j hj).linSize X)) :
    ‖∑ X ∈ s, R X‖ ≤ E₀ * Real.exp (-((κ - kappaC) * D)) * PolymerGrid.D7 := by
  have hm : ∀ X ∈ s, X ∈ Cubes.domains (C.pi j hj).num ∧
      z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X) := fun X hX ↦
    ⟨(mem_filter.1 (hs hX)).1, (mem_filter.1 (hs hX)).2.1⟩
  exact norm_sum_domains_le hκ hE₀ ((C.pi j hj).cubeOf ((C.cells j hj).centre z))
    (fun X hX ↦ ⟨Cubes.mem_domains.1 (hm X hX).1, mem_unionSites.1 (mem_pointsIn.1 (hm X hX).2)⟩)
    hd R fun X hX ↦ hR X hX (hm X hX).1 (hm X hX).2

namespace Label.Separated

/-- **`Λ_j^{∼-1}` contains the sites near a cell of a layer `i(□) ≥ j + 2`** (Core, the text after
`def:lower-cells`, and "The cell terms" of `prop:lower-scale-chain`). -/
theorem mem_innerΛ_of_dinf_le (hs : ℓ.Separated) (hj₁ : 1 ≤ j) (hQ : j + 2 ≤ ℓ.cellLayer hj Q)
    (hx : dinf x ((C.pi j hj).centre Q) ≤ 2 * (C.pi j hj).side) : x ∈ ℓ.innerΛ j hj := by
  have hn : ℓ.cellLayer hj Q ≤ n := ℓ.topLayer_le _
  refine hs.Ω_succ_subset_innerΛ hj₁ (by omega) ?_
  refine (ℓ.sep (j + 1) (by omega) (by omega)).mem_of_dinf_le (Nat.succ_pos _)
    (ℓ.toDomainSeq.Ω_anti hQ centre_mem_Ω_cellLayer) (hx.trans ?_)
  have := Nat.le_mul_of_pos_right (C.M * C.L ^ j) C.L_pos
  rw [CubeSystem.pi_side, show 27 * C.M * C.L ^ (j + 1) = 27 * (C.M * C.L ^ j * C.L) by ring]
  omega

/-- `Λ_j` is far from the cells of the layers `i(□) ≤ j - 2`: `Λ_{j-1}` contains the sites within
`8 M R_j a_j` of `Ω_j` (Core, the paragraphs after `def:label`). -/
theorem notMem_Λ_of_dinf_le (hs : ℓ.Separated) (hjn : j ≤ n) (hQ : ℓ.cellLayer hj Q + 2 ≤ j)
    (hx : dinf x ((C.pi j hj).centre Q) ≤ 2 * (C.pi j hj).side) : x ∉ ℓ.Λ j := by
  intro hΛ
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hc : (C.pi (i + 1) hj).centre Q ∈ ℓ.Z i := mem_compl.2 fun h ↦
    centre_notMem_Ω (show ℓ.cellLayer hj Q < i by omega) (ℓ.Λ_subset_Ω i h)
  have h := hs i (by omega) (by omega) x (ℓ.Λ_subset_Ω _ hΛ) _ hc
  have hR : 1 ≤ C.R (i + 1) := Nat.one_le_pow _ _ C.L_pos
  have hp := (C.pi (i + 1) hj).side_pos
  rw [CubeSystem.pi_side] at hx hp
  have := Nat.le_mul_of_pos_right (C.M * C.L ^ (i + 1)) hR
  have he : 8 * C.M * C.R (i + 1) * C.L ^ (i + 1) =
    8 * (C.M * C.L ^ (i + 1) * C.R (i + 1)) := by ring
  omega

end Label.Separated

namespace TermAction

variable {P : Type*} {T : TermAction N C P} {D : DensityCouplings N C} {G : GaugeGroup N}
  {a : ℂ} {hG : G.LieInput} {A : TermArgument N C.size P}

/-- **The cell terms of the layers `i(□) ≤ j - 2` vanish**: `φ_j` is zero outside `Λ_j`, which is
far from these cells (Core `prop:lower-scale-chain`, "The cell terms", where the sum runs over the
layers `i ≥ j - 1` only). -/
theorem termAt_cell_eq_zero (hs : ℓ.Separated) (hjn : j ≤ n)
    (hφ : ∀ x ∉ ℓ.Λ j, T.cutoff j x = 0) (hQ : ℓ.cellLayer hj Q + 2 ≤ j) :
    T.termAt D ℓ a hG (.cell j hj Q) A = 0 := by
  refine sum_eq_zero fun z hz ↦ ?_
  have hw : T.cutoff j * (C.cells j hj).hat z = 0 := by
    funext x
    by_cases hx : (C.cells j hj).hat z x = 0
    · exact mul_eq_zero_of_right _ hx
    · exact mul_eq_zero_of_left (hφ x (hs.notMem_Λ_of_dinf_le hjn hQ
        (CubeSystem.dinf_centre_le_of_hat_ne_zero hz hx))) _
  have hz' : (C.cells j hj).centre z ∉ ℓ.innerΛ j hj := fun h ↦
    hs.notMem_Λ_of_dinf_le hjn hQ (CubeSystem.dinf_centre_le_of_mem_pointsIn hz)
      (shrinkSites_subset _ _ h)
  rw [ite_eq_right hz', hw]
  simp [weightedAction, plaquetteAction]

/-- **The bound (E1) of the plaquettes near a base point `z`** of the scale `j`, in the unit `a_j`:
they are within `ε (a_0 / a_j)²` of the identity at the sites of the support of `φ_j h_z`, which
are those that the counterterm of `z` reads (Core `prop:lower-scale-chain`). -/
def HasSmallPlaquettesAt (T : TermAction N C P) (z : (C.cells j hj).Idx) (ε : ℝ)
    (A : TermArgument N C.size P) : Prop :=
  ∀ x, (T.cutoff j * (C.cells j hj).hat z) x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
    ‖(plaq A.config μ ν x).val - 1‖ ≤ ε / ((C.cells j hj).side : ℝ) ^ 2

variable [NeZero N] {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)}

/-- **The crude bound `|T_□| ≤ C E₀ M⁴`** (Core `prop:lower-scale-chain`, "The cell terms"), with
`C = 2 c_dom + 24 C_β`, at every argument in the domains of the terms of the cell. The last
hypothesis is the bound (E1) of the plaquettes in the unit `a_j`, and `|β_j| ≤ C_β E₀` is
`eq:reference-coefficient` (`DensityConstants.IsRefCoeff.abs_le`). -/
theorem norm_termAt_cell_le {E₀ κ Cβ : ℝ} (hκ : kappaC ≤ κ) (hE₀ : 0 ≤ E₀)
    (hE : ∀ X ∈ Cubes.domains (C.pi j hj).num,
      ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X), ∀ q ∈ 𝔘 j hj X,
        ‖D.E j hj X q z‖ ≤ E₀ * Real.exp (-κ * (C.pi j hj).linSize X))
    (h₁ : ∀ X, PairOn.trivial ∈ 𝔘 j hj X) (hβ : |D.β j| ≤ Cβ * E₀)
    (hφ : ∀ x, |T.cutoff j x| ≤ 1) (hA : T.IsTermDefinedAt ℓ 𝔘 𝔓 (.cell j hj Q) A)
    (hU : ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites Q),
      T.HasSmallPlaquettesAt z (1 / 2) A) :
    ‖T.termAt D ℓ a hG (.cell j hj Q) A‖ ≤
      (2 * PolymerGrid.D7 + 24 * Cβ) * E₀ * (C.M : ℝ) ^ 4 := by
  have hD := PolymerGrid.D7_pos
  have hreg (z : (C.cells j hj).Idx)
      (q : (X : Finset (C.pi j hj).Idx) → PairOn N ((C.pi j hj).unionSites X))
      (hq : ∀ X ∈ ℓ.nearDomains hj Q z, q X ∈ 𝔘 j hj X) :
      ‖∑ X ∈ ℓ.nearDomains hj Q z, D.E j hj X (q X) z‖ ≤ E₀ * PolymerGrid.D7 := by
    have h := ℓ.norm_sum_baseDomains_le (D := 0) hκ hE₀
      (show ℓ.nearDomains hj Q z ⊆ ℓ.baseDomains hj z from filter_subset _ _)
      (fun X _ ↦ (C.pi j hj).linSize_nonneg X) fun X hX hX' hz ↦ hE X hX' z hz _ (hq X hX)
    simpa using h
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((2 * PolymerGrid.D7 + 24 * Cβ) * E₀)
    fun z hz ↦ ?_).trans_eq ?_)
  · have hact : ‖(D.β j : ℂ) * weightedAction (T.cutoff j * (C.cells j hj).hat z) A.config‖ ≤
        24 * Cβ * E₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul hβ (norm_weightedAction_mul_hat_le hφ le_rfl (hU z hz))
        (norm_nonneg _) ((abs_nonneg _).trans hβ)).trans_eq ?_
      ring
    refine (norm_sub_le _ _).trans ((add_le_add ?_ hact).trans_eq
      (show 2 * (E₀ * PolymerGrid.D7) + _ = _ by ring))
    split_ifs with h
    · rw [sum_sub_distrib, two_mul]
      refine (norm_sub_le _ _).trans (add_le_add (hreg z _ (hA z hz h)) (hreg z _ fun X _ ↦ ?_))
      rw [PairOn.ofCurrent_one]
      exact h₁ X
    · rw [norm_zero]
      positivity
  · rw [CubeSystem.card_pointsIn_pi, nsmul_eq_mul, Nat.cast_pow, mul_comm]

end TermAction

end CoreLean.WilsonLoop

end
