module

public import CoreLean.WilsonLoop.Core.LowerCells
public import CoreLean.WilsonLoop.Core.RegularValueCells
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Comparison
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The sum of the cell terms in the lower-scale chain estimate

A cube `Δ` of `π_n` contains many cells of every scale `j < n`. The bounds of their terms are
summable over the scales, by the gain `(a_j / a_i)^(4 + β')` of a deep cell and since only three
scales per layer remain without a gain.

## Main definitions

* `Label.CellTermBound`: the hypotheses on a bound of the term of one cell.
* `cellTermConst`: the resulting coefficient per point of a layer, up to the factor `M⁻⁴`.

## Main statements

* `Label.card_cells_layer_mul`: the number of the cells of `π_j` with the centre in a layer `i ≥ j`.
* `Label.card_cells_layer_mul_le`: the bound of this number for all `i, j ≤ n`.
* `Label.sum_layerCount_sites`: a cube of `π_n` in the layer `n` has `M⁴` points of the layers.
* `Label.CellTermBound.sum_cells_le`: the sum over the cells and the scales.

## Implementation notes

A cell of a scale `j > i` need not lie in one layer, and the number of the cells of a scale `j`
with the centre in the layer `i` need not decrease in `j`. So the cells of the layers `i ≤ j - 2`
must be excluded. Their terms vanish, as the support of `φ_j` is far from them.

## References

Core `prop:lower-scale-chain` ("The cell terms"), `def:lower-cells`, and "The cells" of the proof
of `thm:inductive`(iii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid

/-- The coefficient per point of the layer `i` from the cells of the scale `j`, up to the factor
`M⁻⁴` (Core `prop:lower-scale-chain`, "The cell terms"). -/
def cellTermWeight (L : ℕ) (A B β' : ℝ) (i j : ℕ) : ℝ :=
  if j + 2 ≤ i then A * ((L : ℝ) ^ (-β')) ^ (i - j)
  else if i + 2 ≤ j then 0 else B * ((L : ℝ) ^ (i - j)) ^ 4

/-- The bound of the sum of `cellTermWeight` over the scales `j` (Core `prop:lower-scale-chain`,
"The cell terms"): the geometric series of the deep cells, and the scales `j = i - 1`, `i`,
`i + 1`. -/
def cellTermConst (L : ℕ) (A B β' : ℝ) : ℝ :=
  A * (1 - (L : ℝ) ^ (-β'))⁻¹ + B * ((L : ℝ) ^ 4 + 2)

section Weight

variable {L : ℕ} {A B β' : ℝ}

theorem cellTermConst_nonneg (hL : 1 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B) (hβ : 0 ≤ β') :
    0 ≤ cellTermConst L A B β' := by
  have hr : (L : ℝ) ^ (-β') ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hL) (neg_nonpos.2 hβ)
  have := inv_nonneg.2 (sub_nonneg.2 hr)
  unfold cellTermConst
  positivity

theorem cellTermWeight_nonneg (hA : 0 ≤ A) (hB : 0 ≤ B) (i j : ℕ) :
    0 ≤ cellTermWeight L A B β' i j := by
  unfold cellTermWeight
  split_ifs <;> positivity

private theorem sum_ite_val_eq_le {n : ℕ} (J : Finset (Fin n)) (c : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    ∑ j ∈ J, (if (j : ℕ) = c then v else 0) ≤ v := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_of_le_one_left hv (Nat.cast_le_one.2 (card_le_one.2 fun x hx y hy ↦ Fin.ext ?_))
  rw [(mem_filter.1 hx).2, (mem_filter.1 hy).2]

/-- **The sum over the scales** (Core `prop:lower-scale-chain`, "The cell terms"). It is uniform in
the layer and in the number of the scales. -/
theorem sum_cellTermWeight_le (hL : 2 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B) (hβ : 0 < β') {n : ℕ}
    (J : Finset (Fin n)) (i : ℕ) :
    ∑ j ∈ J, cellTermWeight L A B β' i j ≤ cellTermConst L A B β' := by
  have hL₁ : 1 < (L : ℝ) := by exact_mod_cast hL
  set r := (L : ℝ) ^ (-β')
  have hr : 0 ≤ r := by positivity
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL₁ (neg_lt_zero.2 hβ)
  have hgeom : ∑ j ∈ J, (if (j : ℕ) ≤ i then r ^ (i - j) else 0) ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr hr₁]
    refine sum_le_tsum_of_le_comp (fun j : Fin n ↦ i - j) (fun _ ↦ by positivity) (fun j ↦ ?_)
      (fun j hj j' hj' he ↦ ?_) (summable_geometric_of_lt_one hr hr₁) J
    · split_ifs
      · exact le_rfl
      · positivity
    · have h : (j : ℕ) ≤ i := by by_contra h; simp [h] at hj
      have h' : (j' : ℕ) ≤ i := by by_contra h; simp [h] at hj'
      dsimp only at he
      exact Fin.ext (by omega)
  have hw (j : ℕ) : cellTermWeight L A B β' i j ≤ A * (if j ≤ i then r ^ (i - j) else 0) +
      B * ((if j = i - 1 then (L : ℝ) ^ 4 else 0) + ((if j = i then 1 else 0) +
        if j = i + 1 then 1 else 0)) := by
    have h₁ : 0 ≤ A * (if j ≤ i then r ^ (i - j) else 0) := by split_ifs <;> positivity
    have h₂ : (0 : ℝ) ≤ if j = i - 1 then (L : ℝ) ^ 4 else 0 := by split_ifs <;> positivity
    have h₃ : (0 : ℝ) ≤ if j = i then 1 else 0 := by split_ifs <;> positivity
    have h₄ : (0 : ℝ) ≤ if j = i + 1 then 1 else 0 := by split_ifs <;> positivity
    by_cases hji : j + 2 ≤ i
    · rw [cellTermWeight, ite_eq_left hji, ite_eq_left (show j ≤ i by omega)]
      exact le_add_of_nonneg_right (by positivity)
    by_cases hij : i + 2 ≤ j
    · rw [cellTermWeight, ite_eq_right hji, ite_eq_left hij]
      positivity
    · rw [cellTermWeight, ite_eq_right hji, ite_eq_right hij]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hB) (le_add_of_nonneg_left h₁)
      rcases (by omega : j + 1 = i ∨ j = i ∨ j = i + 1) with h | h | h
      · rw [show i - j = 1 by omega, pow_one, ite_eq_left (show j = i - 1 by omega)]
        linarith
      · rw [show i - j = 0 by omega, pow_zero, one_pow, ite_eq_left h]
        linarith
      · rw [show i - j = 0 by omega, pow_zero, one_pow, ite_eq_left h]
        linarith
  refine (sum_le_sum fun (j : Fin n) _ ↦ hw j).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib]
  refine add_le_add (mul_le_mul_of_nonneg_left hgeom hA) (mul_le_mul_of_nonneg_left ?_ hB)
  linarith [sum_ite_val_eq_le J (i - 1) (show 0 ≤ (L : ℝ) ^ 4 by positivity),
    sum_ite_val_eq_le J i zero_le_one, sum_ite_val_eq_le J (i + 1) zero_le_one]

end Weight

namespace Label

variable {C : CubeSystem} {n i j : ℕ} {ℓ : Label C n} {hj : j ≤ C.k} {Ω : Finset (Site C.size)}

/-! ### The number of the cells of a layer -/

/-- **The number of the cells of `π_j` in a layer `i ≥ j`** of a union of cubes of `π_n`, as
`#cells · M⁴ = #(Γ_i ∩ Ω) (a_i / a_j)⁴` (Core `prop:lower-scale-chain`, "The cell terms"). -/
theorem card_cells_layer_mul (hΩ : (C.pi n ℓ.ord_le).IsUnion Ω) (hji : j ≤ i) (hi : i ≤ n) :
    #{Q ∈ (C.pi j hj).inner Ω | ℓ.cellLayer hj Q = i} * C.M ^ 4 =
      ℓ.toDomainSeq.layerCount (hi.trans ℓ.ord_le) Ω * (C.L ^ (i - j)) ^ 4 := by
  have hu := ℓ.isUnion_layerOf hi (hΩ.of_dvd (CubeSystem.pi_side_dvd_pi_of_le hi ℓ.ord_le))
  have huj := hu.of_dvd (CubeSystem.pi_side_dvd_pi_of_le hji (hi.trans ℓ.ord_le))
  have hΩj := hΩ.of_dvd (CubeSystem.pi_side_dvd_pi_of_le (hji.trans hi) ℓ.ord_le)
  rw [← card_inner_layerOf_mul (hj := hj) hi hu hji]
  congr 2
  ext Q
  rw [mem_filter, mem_inner, mem_inner, cellLayer_eq_iff, ← huj.centre_mem_iff,
    ← hΩj.centre_mem_iff, ℓ.layerOf_eq hi, mem_inter]

/-- **The number of the cells of `π_j` with the centre in the layer `i`**, for all `i, j ≤ n`
(Core `prop:lower-scale-chain`, "The cell terms"). For `i < j` the cube of `π_i` about the centre
of the cell lies in the layer, so that every cell contains `M⁴` of its points. -/
theorem card_cells_layer_mul_le (hΩ : (C.pi n ℓ.ord_le).IsUnion Ω) (hjn : j ≤ n) (hi : i ≤ n) :
    #{Q ∈ (C.pi j hj).inner Ω | ℓ.cellLayer hj Q = i} * C.M ^ 4 ≤
      ℓ.toDomainSeq.layerCount (hi.trans ℓ.ord_le) Ω * (C.L ^ (i - j)) ^ 4 := by
  rcases le_total j i with hji | hij
  · exact (card_cells_layer_mul hΩ hji hi).le
  have hik := hi.trans ℓ.ord_le
  have hu := ℓ.isUnion_layerOf hi (hΩ.of_dvd (CubeSystem.pi_side_dvd_pi_of_le hi ℓ.ord_le))
  have hΩj := hΩ.of_dvd (CubeSystem.pi_side_dvd_pi_of_le hjn ℓ.ord_le)
  have hc := card_inner_layerOf_mul (hj := hik) hi hu le_rfl
  rw [Nat.sub_self] at hc
  rw [Nat.sub_eq_zero_of_le hij, ← hc]
  refine Nat.mul_le_mul_right _ (card_le_card_of_injOn
    (fun Q ↦ (C.pi i hik).cubeOf ((C.pi j hj).centre Q)) (fun Q hQ ↦ ?_) fun Q _ Q' _ he ↦ ?_)
  · obtain ⟨hQ, hl⟩ := mem_filter.1 hQ
    refine mem_inner.2 (hu _ ?_)
    rw [ℓ.layerOf_eq hi, mem_inter]
    exact ⟨hΩj.centre_mem_iff Q |>.2 (mem_inner.1 hQ), cellLayer_eq_iff.1 hl⟩
  · have h := (isUnion_sites Q).of_dvd (CubeSystem.pi_side_dvd_pi_of_le hij hj) _
      (centre_mem_sites Q) (mem_sites.2 he.symm)
    rw [mem_sites, cubeOf_centre] at h
    exact h.symm

/-- **In a cube `Δ` of `π_n` in the layer `n` the points of the layers are the `M⁴` points of
`Γ_n`** (the last sentence of Core `prop:lower-scale-chain`). -/
theorem sum_layerCount_sites {Δ : (C.pi n ℓ.ord_le).Idx}
    (hΔ : (C.pi n ℓ.ord_le).sites Δ ⊆ ℓ.Ω n) :
    ∑ i : Fin (n + 1), ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
      ((C.pi n ℓ.ord_le).sites Δ) = C.M ^ 4 := by
  have h (i : ℕ) (hi : i ≤ n) := card_cells_layer_mul (ℓ := ℓ) (hj := hi.trans ℓ.ord_le)
    (isUnion_sites Δ) le_rfl hi
  simp only [Nat.sub_self, pow_zero, one_pow, mul_one] at h
  rw [Fin.sum_univ_castSucc, sum_eq_zero fun i _ ↦ ?_, zero_add]
  · refine (h n le_rfl).symm.trans ?_
    rw [show ({Q ∈ (C.pi n ℓ.ord_le).inner ((C.pi n ℓ.ord_le).sites Δ) |
      ℓ.cellLayer ℓ.ord_le Q = n} : Finset _) = {Δ} from ?_, card_singleton, one_mul]
    ext Q
    rw [mem_filter, mem_inner, mem_singleton]
    constructor
    · rintro ⟨hQ, -⟩
      have := mem_sites.1 (hQ (centre_mem_sites Q))
      rwa [cubeOf_centre] at this
    · rintro rfl
      exact ⟨Subset.rfl, le_antisymm (ℓ.topLayer_le _)
        (ℓ.le_topLayer le_rfl (by simpa using hΔ (centre_mem_sites Q)))⟩
  · refine (h i i.isLt.le).symm.trans ?_
    rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun Q hQ hl ↦ ?_), zero_mul]
    exact (mem_sdiff.1 (cellLayer_eq_iff.1 hl)).2
      (ℓ.toDomainSeq.Ω_anti i.isLt (hΔ (mem_inner.1 hQ (centre_mem_sites Q))))

/-! ### The sum of the cell terms -/

/-- **The hypotheses on a bound `T` of the term of a cell** in Core `prop:lower-scale-chain`. With
the layer `i = i(□)`, a deep cell has the bound `A (a_j / a_i)^(4 + β')` of `lem:cell-smooth`, so
`A = C'_D(β') E₀ M⁸`, and the cells of the layers `i ≤ j + 1` have the crude bound `B = C E₀ M⁴`.
The term vanishes if `i ≤ j - 2` (`TermAction.termAt_cell_eq_zero`). -/
structure CellTermBound (ℓ : Label C n) (hj : j ≤ C.k) (A B β' : ℝ) (Q : (C.pi j hj).Idx)
    (T : ℝ) : Prop where
  deep : j + 2 ≤ ℓ.cellLayer hj Q →
    T ≤ A * ((C.L : ℝ) ^ (ℓ.cellLayer hj Q - j))⁻¹ ^ (4 + β')
  crude : ℓ.cellLayer hj Q < j + 2 → T ≤ B
  far : ℓ.cellLayer hj Q + 2 ≤ j → T ≤ 0

namespace CellTermBound

variable {A B β' : ℝ}

/-- One cell of the layer `i`, before cancelling the number of the cells. -/
theorem le_weight {Q : (C.pi j hj).Idx} {T : ℝ} (h : ℓ.CellTermBound hj A B β' Q T)
    (hQ : ℓ.cellLayer hj Q = i) :
    T * ((C.L : ℝ) ^ (i - j)) ^ 4 ≤ cellTermWeight C.L A B β' i j := by
  have hL : 0 < (C.L : ℝ) := by exact_mod_cast C.L_pos
  unfold cellTermWeight
  split_ifs with hji hij
  · have hd := h.deep (hQ ▸ hji)
    rw [hQ] at hd
    refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq ?_
    rw [Real.rpow_add (by positivity), Real.rpow_ofNat, Real.inv_rpow (by positivity),
      ← Real.rpow_natCast_mul hL.le, mul_comm _ β', Real.rpow_mul_natCast hL.le,
      Real.rpow_neg hL.le, inv_pow (_ ^ β')]
    field_simp
  · exact mul_nonpos_of_nonpos_of_nonneg (h.far (hQ ▸ hij)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (h.crude (hQ ▸ not_le.1 hji)) (by positivity)

/-- **One scale of the cell terms** (Core `prop:lower-scale-chain`, "The cell terms"). -/
theorem sum_inner_le {T : (C.pi j hj).Idx → ℝ} (hΩ : (C.pi n ℓ.ord_le).IsUnion Ω) (hjn : j ≤ n)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ Q ∈ (C.pi j hj).inner Ω, ℓ.CellTermBound hj A B β' Q (T Q)) :
    ∑ Q ∈ (C.pi j hj).inner Ω, T Q ≤ ∑ i : Fin (n + 1), cellTermWeight C.L A B β' i j *
      ((C.M : ℝ) ^ 4)⁻¹ * ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) Ω := by
  have hL : 0 < (C.L : ℝ) := by exact_mod_cast C.L_pos
  have hM : 0 < (C.M : ℝ) := by exact_mod_cast Nat.pow_pos C.L_pos
  let σ (Q : (C.pi j hj).Idx) : Fin (n + 1) :=
    ⟨ℓ.cellLayer hj Q, Nat.lt_succ_of_le (ℓ.topLayer_le _)⟩
  rw [← sum_fiberwise _ σ]
  refine sum_le_sum fun i _ ↦ ?_
  have hc := ℓ.card_cells_layer_mul_le (hj := hj) hΩ hjn (Nat.lt_succ_iff.1 i.2)
  have hc' : (#{Q ∈ (C.pi j hj).inner Ω | σ Q = i} : ℝ) * (C.M : ℝ) ^ 4 ≤
      ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) Ω *
        ((C.L : ℝ) ^ (i.val - j)) ^ 4 := by
    simp only [σ, Fin.ext_iff]
    exact_mod_cast hc
  have hw := cellTermWeight_nonneg (L := C.L) (β' := β') hA hB i j
  refine (sum_le_card_nsmul _ _
    (cellTermWeight C.L A B β' i j * (((C.L : ℝ) ^ (i.val - j)) ^ 4)⁻¹) fun Q hQ ↦ ?_).trans ?_
  · obtain ⟨hQ, hi⟩ := mem_filter.1 hQ
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (h Q hQ).le_weight (Fin.ext_iff.1 hi)
  · rw [nsmul_eq_mul]
    have hc'' := (le_div_iff₀ (by positivity : 0 < (C.M : ℝ) ^ 4)).2 hc'
    refine (mul_le_mul_of_nonneg_right hc'' (by positivity)).trans_eq ?_
    field_simp

/-- **The cell terms of Core `eq:lower-scale-chain`**. The coefficient is
`M⁻⁴ (A ∑_m L^(-β' m) + B (L⁴ + 2))`, for any set of scales below `n` and any union `Ω` of cubes
of `π_n`, in particular for one cube. -/
theorem sum_cells_le (hΩ : (C.pi n ℓ.ord_le).IsUnion Ω) (hA : 0 ≤ A) (hB : 0 ≤ B) (hβ : 0 < β')
    (J : Finset (Fin n)) {T : (j : Fin n) → (C.pi j (j.isLt.le.trans ℓ.ord_le)).Idx → ℝ}
    (h : ∀ j ∈ J, ∀ Q ∈ (C.pi j (j.isLt.le.trans ℓ.ord_le)).inner Ω,
      ℓ.CellTermBound (j.isLt.le.trans ℓ.ord_le) A B β' Q (T j Q)) :
    ∑ j ∈ J, ∑ Q ∈ (C.pi j (j.isLt.le.trans ℓ.ord_le)).inner Ω, T j Q ≤
      cellTermConst C.L A B β' * ((C.M : ℝ) ^ 4)⁻¹ *
        ∑ i : Fin (n + 1), (ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
          Ω : ℝ) := by
  refine (sum_le_sum fun j hj ↦ sum_inner_le hΩ j.isLt.le hA hB (h j hj)).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← sum_mul, ← sum_mul]
  gcongr
  exact sum_cellTermWeight_le ((by norm_num : 2 ≤ 3).trans C.three_le_L) hA hB hβ J i

end CellTermBound

end Label

end CoreLean.WilsonLoop

end
