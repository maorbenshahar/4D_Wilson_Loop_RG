module

public import CoreLean.WilsonLoop.Geometry
public import CoreLean.WilsonLoop.Core.LinfDiam
import CoreLean.NearPartition
import CoreLean.WilsonLoop.Proof.Lift

/-!
# Sites and oriented bonds of the line and the bent path

## Main definitions

In [WL] `sec:coefficients`, traversal `b : ℤ` of the bent path starts at `bentSite n v w b`
and follows `bentBond n v w b`. Taking `w = v` gives the line through the origin.

## Main results

* `max_natAbs_le_dinf_bentSite` separates the two arms up to half a period.
* `nonneg_iff_of_dinfDiam_lt` puts the traversals starting in a short set on the same arm.
* `bentBond_eq_of_dinfDiam_lt` identifies their oriented bonds on the path and the line.

## Implementation notes

The paths are projected to the torus. For each pair of indices we give an explicit size
of torus on which the coordinate distances used in [WL] `lem:corner-isolation` are preserved.
The bond comparison in `lem:coefficients`(ii) uses only the starting site of each bond.

## References

[WL] `eq:bent-path`, `sec:coefficients`, `lem:coefficients`(ii), `lem:locality`(i).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open Blocks

/-- The site of the bent path at index `b`, with corner at the origin ([WL] `sec:coefficients`). -/
def bentSite (n : ℕ) (v w : Fin 4 × Bool) (b : ℤ) : Site n :=
  fun i ↦ ((b * orientVec (if b < 0 then v else w) i : ℤ) : ZMod n)

/-- Traversal `b` of the bent path, oriented towards the corner for `b < 0` and away from it
for `0 ≤ b` ([WL] `sec:coefficients`). -/
def bentBond (n : ℕ) (v w : Fin 4 × Bool) (b : ℤ) : Bond n :=
  ⟨bentSite n v w b, (if b < 0 then v else w).1, (if b < 0 then v else w).2⟩

/-- Identical orientations give the line `ℓ_v` of [WL] `sec:coefficients`. -/
theorem bentSite_self (n : ℕ) (v : Fin 4 × Bool) (b : ℤ) :
    bentSite n v v b = b • (fun i ↦ (orientVec v i : ZMod n)) := by
  funext i
  simp [bentSite, zsmul_eq_mul]

@[simp] theorem bentSite_zero (n : ℕ) (v w : Fin 4 × Bool) : bentSite n v w 0 = 0 := by
  funext i
  simp [bentSite]

/-- The incoming arm agrees with `ℓ_v` up to and including the corner ([WL] `eq:bent-path`). -/
theorem bentSite_of_nonpos {n : ℕ} {v w : Fin 4 × Bool} {b : ℤ} (hb : b ≤ 0) :
    bentSite n v w b = bentSite n v v b := by
  rcases hb.eq_or_lt with rfl | h
  · simp
  · funext i
    simp [bentSite, h]

/-- The outgoing arm agrees with `ℓ_w` from the corner onwards ([WL] `eq:bent-path`). -/
theorem bentSite_of_nonneg {n : ℕ} {v w : Fin 4 × Bool} {b : ℤ} (hb : 0 ≤ b) :
    bentSite n v w b = bentSite n w w b := by
  funext i
  simp [bentSite, not_lt.mpr hb]

@[simp] theorem bentBond_site (n : ℕ) (v w : Fin 4 × Bool) (b : ℤ) :
    (bentBond n v w b).site = bentSite n v w b := rfl

@[simp] theorem bentBond_orient (n : ℕ) (v w : Fin 4 × Bool) (b : ℤ) :
    (bentBond n v w b).orient = if b < 0 then v else w := rfl

/-- Each traversal is the corresponding oriented bond of its line ([WL] `sec:coefficients`). -/
theorem bentBond_eq_line (n : ℕ) (v w : Fin 4 × Bool) (b : ℤ) :
    bentBond n v w b = if b < 0 then bentBond n v v b else bentBond n w w b := by
  by_cases h : b < 0
  · simp [bentBond, h, bentSite_of_nonpos h.le]
  · simp [bentBond, h, bentSite_of_nonneg (v := v) (le_of_not_gt h)]

/-- Consecutive sites are joined by the stated bond, including the incoming traversal `-1`
whose final site is the corner ([WL] `sec:coefficients`). -/
@[simp] theorem bentBond_plus (n : ℕ) (v w : Fin 4 × Bool) (b : ℤ) :
    (bentBond n v w b).plus = bentSite n v w (b + 1) := by
  have line (u : Fin 4 × Bool) : (bentBond n u u b).plus = bentSite n u u (b + 1) := by
    funext i
    simp [Bond.plus_apply, bentSite_self, add_smul]
  rw [bentBond_eq_line]
  split
  · exact (line v).trans (bentSite_of_nonpos (by omega)).symm
  · exact (line w).trans (bentSite_of_nonneg (by omega)).symm

section

variable {n : ℕ} [NeZero n] {v w : Fin 4 × Bool} {b b' : ℤ}

private theorem cd_mul_orientVec (v : Fin 4 × Bool) {t : ℤ} (ht : 2 * t.natAbs ≤ n) :
    cd ((t * orientVec v v.1 : ℤ) : ZMod n) = t.natAbs := by
  have h : cd (t : ZMod n) = t.natAbs := by
    rcases le_total 0 t with h | h
    · simpa only [Int.natAbs_of_nonneg h] using cd_natCast_le ht
    · simpa only [Int.ofNat_natAbs_of_nonpos h, Int.cast_neg, cd_neg] using cd_natCast_le ht
  rcases Loop.orientVec_apply_self v with hv | hv <;> simp [hv, cd_neg, h]

/-- On the line of [WL] `sec:coefficients`, differences of at most half a period give the
periodic distance. -/
theorem dinf_bentSite_self (v : Fin 4 × Bool) (hn : 2 * (b' - b).natAbs ≤ n) :
    dinf (bentSite n v v b') (bentSite n v v b) = (b' - b).natAbs := by
  have h : cd (bentSite n v v b' v.1 - bentSite n v v b v.1) = (b' - b).natAbs := by
    simpa only [bentSite, ite_self, sub_mul, Int.cast_sub] using cd_mul_orientVec v hn
  refine le_antisymm (dinf_le_iff.mpr fun i ↦ ?_) (h.ge.trans (cd_le_dinf _ _ _))
  by_cases hi : i = v.1
  · rw [hi, h]
  · simp [bentSite, orientVec_apply_ne v hi, cd_zero]

/-- For perpendicular lines the distance is the larger distance to the origin, as in the
coordinate argument of [WL] `lem:corner-isolation`. Each index may reach half a period. -/
theorem dinf_bentSite_of_ne (hvw : v.1 ≠ w.1) (hn' : 2 * b'.natAbs ≤ n)
    (hn : 2 * b.natAbs ≤ n) :
    dinf (bentSite n v v b') (bentSite n w w b) = max b'.natAbs b.natAbs := by
  have axis (u z : Fin 4 × Bool) (h : u.1 ≠ z.1) {s : ℤ} (hs : 2 * s.natAbs ≤ n) (t : ℤ) :
      cd (bentSite n u u s u.1 - bentSite n z z t u.1) = s.natAbs := by
    simpa only [bentSite, ite_self, orientVec_apply_ne z h, mul_zero, Int.cast_zero, sub_zero]
      using cd_mul_orientVec u hs
  have hv := axis v w hvw hn' b
  have hw := axis w v hvw.symm hn b'
  rw [cd_sub_comm] at hw
  refine le_antisymm (dinf_le_iff.mpr fun i ↦ ?_)
    (max_le (hv.ge.trans (cd_le_dinf _ _ _)) (hw.ge.trans (cd_le_dinf _ _ _)))
  by_cases hi : i = v.1
  · rw [hi, hv]
    exact le_max_left _ _
  by_cases hj : i = w.1
  · rw [hj, hw]
    exact le_max_right _ _
  simp [bentSite, orientVec_apply_ne v hi, orientVec_apply_ne w hj, cd_zero]

end

/-- Across the corner the distance dominates both distances to the origin when the total
length is at most half a period ([WL] `lem:coefficients`(ii)). This also covers the line. -/
theorem max_natAbs_le_dinf_bentSite {n : ℕ} [NeZero n] {v w : Fin 4 × Bool}
    (hvw : v.1 ≠ w.1 ∨ v = w) {b b' : ℤ} (hb' : b' < 0) (hb : 0 ≤ b)
    (hn : 2 * (b'.natAbs + b.natAbs) ≤ n) :
    max b'.natAbs b.natAbs ≤ dinf (bentSite n v w b') (bentSite n v w b) := by
  rw [bentSite_of_nonpos hb'.le, bentSite_of_nonneg hb]
  rcases hvw with h | rfl
  · exact (dinf_bentSite_of_ne h (by omega) (by omega)).ge
  · rw [dinf_bentSite_self v (by omega)]
    omega

/-- In the indicated range a set at `b` of diameter less than `|b|` sees only the same arm
of the bent path or line ([WL] `lem:coefficients`(ii)). -/
theorem nonneg_iff_of_dinfDiam_lt {n : ℕ} [NeZero n] {v w : Fin 4 × Bool}
    (hvw : v.1 ≠ w.1 ∨ v = w) {S : Finset (Site n)} {b b' : ℤ}
    (hb : bentSite n v w b ∈ S) (hb' : bentSite n v w b' ∈ S)
    (hS : dinfDiam S < b.natAbs) (hn : 2 * (b'.natAbs + b.natAbs) ≤ n) :
    0 ≤ b' ↔ 0 ≤ b := by
  constructor
  · intro h
    by_contra! h'
    have hd := max_natAbs_le_dinf_bentSite (n := n) hvw h' h (by rwa [add_comm])
    exact hS.not_ge ((le_max_left _ _).trans (hd.trans (dinf_le_dinfDiam hb hb')))
  · intro h
    by_contra! h'
    have hd := max_natAbs_le_dinf_bentSite hvw h' h hn
    exact hS.not_ge ((le_max_right _ _).trans (hd.trans (dinf_le_dinfDiam hb' hb)))

/-- The bond comparison of [WL] `lem:coefficients`(ii) for `lem:locality`(i). In the indicated
range, if traversal `b'` starts in the short set on either path, the oriented bonds agree.
In particular this applies when both ends lie in the set. -/
theorem bentBond_eq_of_dinfDiam_lt {n : ℕ} [NeZero n] {v w : Fin 4 × Bool}
    (hvw : v.1 ≠ w.1 ∨ v = w) {S : Finset (Site n)} {b b' : ℤ}
    (hb : bentSite n v w b ∈ S)
    (hb' : bentSite n v w b' ∈ S ∨
      (if b < 0 then bentSite n v v b' else bentSite n w w b') ∈ S)
    (hS : dinfDiam S < b.natAbs) (hn : 2 * (b'.natAbs + b.natAbs) ≤ n) :
    bentBond n v w b' = if b < 0 then bentBond n v v b' else bentBond n w w b' := by
  have h : 0 ≤ b' ↔ 0 ≤ b := by
    rcases hb' with h | h
    · exact nonneg_iff_of_dinfDiam_lt hvw hb h hS hn
    split at h
    · rename_i hneg
      rw [bentSite_of_nonpos hneg.le] at hb
      exact nonneg_iff_of_dinfDiam_lt (.inr rfl) hb h hS hn
    · rename_i hpos
      rw [bentSite_of_nonneg (le_of_not_gt hpos)] at hb
      exact nonneg_iff_of_dinfDiam_lt (.inr rfl) hb h hS hn
  rw [bentBond_eq_line n v w b']
  simp only [← not_le, h]

end CoreLean.WilsonLoop
