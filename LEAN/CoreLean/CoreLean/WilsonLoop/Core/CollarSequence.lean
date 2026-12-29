module

public import CoreLean.WilsonLoop.Core.CubeNeighbourhood
public import CoreLean.WilsonLoop.Core.Sequence

/-!
# The part of a sequence of domains around a set

Let `T` be a union of cubes of the side `M a_n` in the last domain `Ω_n` of a sequence.  The parts
of the domains `Ω_j` within the distances `(R + 1) M (a_j + ⋯ + a_{n-1})` of `T` form a sequence of
domains with the same block size and separation, whose first domain lies within `M a_n` of `T` if
`R + 1 < L`.  So a statement on fields which are regular on a set `W ⊇ Ω₁`, such as `lem:box-gauge`
of the Core, can be used for a field which is regular within `M a_n` of `T` only.

The minimal sequence of `def:minimal-sequence` does not serve: it is formed with whole cubes at each
order, and its domain of the order `n` lies too deep for blocks of the size `M`.

## Main definitions

* `collarDepth`: the distance `(R + 1) M (a_j + ⋯ + a_{n-1})`, in units of `a₀`.
* `DomainSeq.collarSeq`: the sequence around `T`.

## Main statements

* `DomainSeq.collarSeq_Ω_one_subset`: the first domain lies within `M a_n` of `T`.
* `DomainSeq.subset_collarSeq_Ω`: `T` lies in its last domain.

## References

* Core, `lem:local-reference`(ii), `def:sequence`, `eq:separation`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

variable {S : Scales} {e R n : ℕ} {he : e ≤ S.mT}

/-- The distance `(R + 1) M (a_j + ⋯ + a_{n-1})` in units of `a₀`, with `M = L^e`. -/
def collarDepth (S : Scales) (e R n j : ℕ) : ℕ := (R + 1) * S.L ^ e * ∑ i ∈ Ico j n, S.L ^ i

theorem collarDepth_eq_add {j : ℕ} (hj : j < n) :
    collarDepth S e R n j = (R + 1) * S.L ^ e * S.L ^ j + collarDepth S e R n (j + 1) := by
  rw [collarDepth, sum_eq_sum_Ico_succ_bot hj, mul_add, collarDepth]

/-- The sum of the distances is at most `M a_n` if `R + 1 < L`. -/
theorem collarDepth_le (hR : R + 1 < S.L) (j : ℕ) : collarDepth S e R n j ≤ S.L ^ e * S.L ^ n := by
  have h : (R + 1) * ∑ i ∈ Ico j n, S.L ^ i ≤ S.L ^ n := by
    have h₁ := Nat.geomSum_eq (m := S.L) (by have := S.one_lt_L; omega) n
    calc (R + 1) * ∑ i ∈ Ico j n, S.L ^ i ≤ (S.L - 1) * ∑ i ∈ range n, S.L ^ i :=
          Nat.mul_le_mul (by omega) (sum_le_sum_of_subset fun i hi ↦
            mem_range.2 (mem_Ico.1 hi).2)
      _ = S.L ^ n - 1 := by
          rw [h₁, Nat.mul_div_cancel' (by simpa using Nat.sub_dvd_pow_sub_pow S.L 1 n)]
      _ ≤ S.L ^ n := Nat.sub_le _ _
  calc collarDepth S e R n j = S.L ^ e * ((R + 1) * ∑ i ∈ Ico j n, S.L ^ i) := by
        rw [collarDepth]
        ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

namespace DomainSeq

/-- **The part of a sequence around a set `T`**, a union of cubes of the side `M a_n`: the parts of
the domains `Ω_j`, `1 ≤ j ≤ n`, within `(R + 1) M (a_j + ⋯ + a_{n-1})` of `T`, for a sequence of the
order `n`. -/
def collarSeq (D : DomainSeq S e he R) (hn : n ≤ S.k) (hD : D.Ω (n + 1) = ∅)
    (T : Finset (Site S.size)) (hT : (S.grid (e + n) (by omega)).IsUnion T) :
    DomainSeq S e he R where
  Ω j := if j = 0 then univ else D.Ω j ∩ siteNbhd T (collarDepth S e R n j)
  Ω_zero := ite_eq_left rfl
  Ω_succ_subset j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right hj.ne']
    refine inter_subset_inter (D.Ω_succ_subset j) (siteNbhd_mono Subset.rfl ?_)
    exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (Ico_subset_Ico_left (Nat.le_succ j)))
  Ω_eq_empty j hj := by
    rw [ite_eq_right (by omega), D.Ω_eq_empty j hj, empty_inter]
  isUnion j hj := by
    split_ifs with h
    · exact fun _ _ _ _ ↦ mem_univ _
    rcases lt_or_ge n j with hnj | hnj
    · have : D.Ω j = ∅ := subset_empty.1 (hD ▸ D.Ω_anti hnj)
      rw [this, empty_inter]
      exact fun _ h ↦ absurd h (notMem_empty _)
    refine (D.isUnion j hj).inter ?_
    have hdvd : S.L ^ (e + j) ∣ collarDepth S e R n j := by
      rw [collarDepth, pow_add, mul_assoc]
      refine Dvd.dvd.mul_left (Nat.mul_dvd_mul_left _ (dvd_sum fun i hi ↦ ?_)) _
      exact pow_dvd_pow _ (mem_Ico.1 hi).1
    obtain ⟨k, hk⟩ := hdvd
    rw [hk]
    exact CubeGrid.IsUnion.siteNbhd (g := S.grid (e + j) (by omega))
      (hT.of_dvd (S.grid_side_dvd _ _ (by omega))) k
  sep j hj hjk x hx y hy := by
    rw [ite_eq_right (Nat.succ_ne_zero _)] at hy
    rw [ite_eq_right (by omega), mem_compl, mem_inter, not_and_or] at hx
    obtain ⟨hy₁, hy₂⟩ := mem_inter.1 hy
    rcases hx with hx | hx
    · exact D.sep j hj hjk x (mem_compl.2 hx) y hy₁
    have hjn : j < n := by
      by_contra! h
      exact notMem_empty y (hD ▸ D.Ω_anti (by omega) hy₁)
    obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 hy₂
    by_contra! h
    refine hx (mem_siteNbhd.2 ⟨z, hz, ?_⟩)
    rw [collarDepth_eq_add hjn, add_mul, add_mul, one_mul]
    have h₁ := dinf_triangle x y z
    have h₂ : 0 < S.L ^ e * S.L ^ j := Nat.mul_pos (pow_pos S.L_pos _) (pow_pos S.L_pos _)
    omega

variable (D : DomainSeq S e he R) {hn : n ≤ S.k} {hD : D.Ω (n + 1) = ∅} {T : Finset (Site S.size)}
  {hT : (S.grid (e + n) (by omega)).IsUnion T}

/-- The domains of the sequence around `T` lie in those of the sequence. -/
theorem collarSeq_Ω_subset (j : ℕ) : (D.collarSeq hn hD T hT).Ω j ⊆ D.Ω j := by
  change (if j = 0 then univ else _) ⊆ _
  split_ifs with h
  · rw [h, D.Ω_zero]
  · exact inter_subset_left

/-- The first domain of the sequence around `T` lies within `M a_n` of `T`, for `R + 1 < L`. -/
theorem collarSeq_Ω_one_subset (hR : R + 1 < S.L) :
    (D.collarSeq hn hD T hT).Ω 1 ⊆ siteNbhd T (S.L ^ e * S.L ^ n) :=
  inter_subset_right.trans (siteNbhd_mono Subset.rfl (collarDepth_le hR 1))

/-- The set `T` lies in the domain of the order `n` of the sequence around it. -/
theorem subset_collarSeq_Ω (h : T ⊆ D.Ω n) : T ⊆ (D.collarSeq hn hD T hT).Ω n := by
  change _ ⊆ if n = 0 then univ else _
  split_ifs
  · exact subset_univ _
  · exact subset_inter h (subset_siteNbhd _ _)

end DomainSeq

end CoreLean.WilsonLoop

end
