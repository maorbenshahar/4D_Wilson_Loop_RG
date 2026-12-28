module

public import CoreLean.WilsonLoop.Core.CubeSystemSeqDom
public import CoreLean.WilsonLoop.Core.CubeUnion
public import CoreLean.WilsonLoop.Core.FinerCubes
public import CoreLean.WilsonLoop.Core.LinearSizeBounds
public import CoreLean.WilsonLoop.Core.ScalesDilation

/-!
# The box of a finer term — Core `def:trivial-coordinates`

## Main definitions

`CubeSystem.trivialBox` is the union of the parents of the cubes of the domain.
`CubeSystem.finerDiameter` is the number δ_X of Core `lem:finer-sum`.

## Main statements

`CubeSystem.exists_boxGeom_trivialBox` gives the chart and the chains of bonds for
Core `prop:finer-second-order` under the diameter cutoff of `prop:lower-scale-chain`.

## Implementation notes

Use `boxGeom_gset` at scale `j + 1` and express the length in units of scale `j`.
Only the fine sites of the two descriptions of the cover have to agree.

## References

Core `def:trivial-coordinates`, `lem:cube-count`, `lem:finer-sum`, `prop:lower-scale-chain`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedSmallField WalkFamilies CubeGrid

/-- Change the unit of length in the box hypotheses of Core `prop:finer-second-order`.
Only the set of fine sites and the bound in fine lattice units enter. -/
theorem BoxGeom.of_le {S : SeqDom} {X Y : Set (Tor (ellT S.L S.mT))} {j k : ℕ}
    {δ ε : ℝ} {x₀ : Site (SequenceAverages.N0 S)} {crd : Site (SequenceAverages.N0 S) → Fin 4 → ℤ}
    (h : BoxGeom S X j δ x₀ crd) (he : fineSet S X = fineSet S Y) (hε : 1 ≤ ε)
    (hle : δ * (S.L : ℝ) ^ j ≤ ε * (S.L : ℝ) ^ k) :
    BoxGeom S Y k ε x₀ crd := by
  refine ⟨hε, ?_, ?_, ?_⟩
  · rw [← he]
    exact ⟨h.chart.zero, h.chart.step, fun x hx ↦ (h.chart.bound x hx).trans hle⟩
  · rw [← he]
    exact h.base
  · rw [← he]
    intro ν x hx
    obtain ⟨γ, hγ, hend, hin, hlen⟩ := h.chain ν x hx
    exact ⟨γ, hγ, hend, hin, hlen.trans hle⟩

namespace CubeSystem

variable {C : CubeSystem} {j i : ℕ} {hj : j ≤ C.k}

/-- The fine lattice of a union of cubes, Core `def:grids`, in the two conventions. -/
theorem fineSet_gset_eq_toTorus (X : Finset (C.pi j hj).Idx) :
    fineSet C.seqDom (gset C.seqDom j X) =
      fineSet C.seqDom (C.toTorus ((C.pi j hj).unionSites X)) := by
  refine (fineSet_gset (S := C.seqDom) hj X).trans ?_
  rw [C.fineSet_toTorus]
  ext y
  obtain ⟨x, rfl⟩ : ∃ x : Site C.size, x.cast C.size_eq_N0 = y :=
    ⟨y.cast C.size_eq_N0.symm, Site.cast_cast_symm _ y⟩
  rw [Site.cast_mem_image_cast]
  change (stepGrid C.seqDom hj).cubeOf (x.cast C.size_eq_N0) ∈ X ↔ x ∈ _
  have he : (stepGrid C.seqDom hj).cubeOf (x.cast C.size_eq_N0) = (C.pi j hj).cubeOf x :=
    cubeOf_cast (g := C.pi j hj) (g' := stepGrid C.seqDom hj) C.size_eq_N0 rfl rfl x
  rw [he]
  exact (mem_unionSites (g := C.pi j hj)).symm

/-- The set `Z` of Core `def:trivial-coordinates`, including every parent cube in full. -/
def trivialBox (hj' : j + 1 ≤ C.k) (X : Finset (C.pi j hj).Idx) : Finset (Site C.size) :=
  (C.pi (j + 1) hj').unionSites (cover (C.pi j hj) (C.pi (j + 1) hj') X)

theorem unionSites_subset_trivialBox (hj' : j + 1 ≤ C.k) (X : Finset (C.pi j hj).Idx) :
    (C.pi j hj).unionSites X ⊆ C.trivialBox hj' X :=
  unionSites_subset_cover (pi_side_dvd_pi_of_le (Nat.le_succ j) hj') X

/-- The length allowance δ_X of Core `lem:finer-sum`, in units of `a_j`. -/
def finerDiameter (X : Finset (C.pi j hj).Idx) : ℝ :=
  5 * 2 ^ 9 * C.L * C.M * (1 + (C.pi j hj).linSize X)

theorem one_le_finerDiameter (X : Finset (C.pi j hj).Idx) : 1 ≤ C.finerDiameter X := by
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hM : (1 : ℝ) ≤ C.M := by
    rw [M, Nat.cast_pow]
    exact one_le_pow₀ hL
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hL) hM)
    (le_add_of_nonneg_right (linSize_nonneg X))

/-- **Core `prop:lower-scale-chain`, the second family.** For δ_X ≤ L^(i−j) the cover
of `def:trivial-coordinates` fits in a chart, with all four chains of parallel bonds
bounded by δ_X in units of `a_j`. The cutoff is `c_□ = 1` in `lem:finer-sum`. -/
theorem exists_boxGeom_trivialBox (hji : j < i) (hi : i ≤ C.k)
    {X : Finset (C.pi j hj).Idx} (hX : Cubes.IsConn X)
    (hδ : C.finerDiameter X ≤ (C.L : ℝ) ^ (i - j)) :
    ∃ x₀ crd, BoxGeom C.seqDom (C.toTorus (C.trivialBox (le_trans hji hi) X)) j
      (C.finerDiameter X) x₀ crd := by
  have hj' : j + 1 ≤ C.k := le_trans hji hi
  let W := cover (C.pi j hj) (C.pi (j + 1) hj') X
  have hW : Cubes.IsConn W := CubeGrid.IsConn.cover (pi_side_dvd_pi_of_le (Nat.le_succ j) hj') hX
  obtain ⟨b, hb⟩ := hW.nonempty
  have hcard : (#W : ℝ) + 2 ≤ 5 * 2 ^ 9 * (1 + (C.pi j hj).linSize X) := by
    have h : (#W : ℝ) ≤ #X := by exact_mod_cast (show #W ≤ #X from card_image_le)
    linarith only [h, card_le_two_pow_nine_mul _ hX, linSize_nonneg (g := C.pi j hj) X]
  have hlen : (C.L : ℝ) ^ C.eM * (#W + 2) * (C.L : ℝ) ^ (j + 1) ≤
      C.finerDiameter X * (C.L : ℝ) ^ j := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard
      (by positivity)) (by positivity)).trans_eq ?_
    rw [finerDiameter, M, Nat.cast_pow, pow_succ]
    ring
  have hfit : 2 * ((stepGrid C.seqDom hj').side * (#W + 2)) < SequenceAverages.N0 C.seqDom := by
    have hd := hlen.trans (mul_le_mul_of_nonneg_right hδ (by positivity))
    rw [← pow_add, Nat.sub_add_cancel hji.le] at hd
    have h : (stepGrid C.seqDom hj').side * (#W + 2) ≤ C.L ^ i := by
      change C.L ^ (C.eM + (j + 1)) * (#W + 2) ≤ _
      rw [pow_add]
      rw [mul_right_comm] at hd
      exact_mod_cast hd
    refine lt_of_lt_of_eq ?_ C.size_eq_N0
    exact lt_of_le_of_lt (Nat.mul_le_mul (by norm_num) h) (C.four_mul_pow_lt_size hi)
  have hs : 3 ≤ (stepGrid C.seqDom hj').side :=
    C.three_le_L.trans (Nat.le_self_pow (by omega : C.eM + (j + 1) ≠ 0) C.L)
  exact ⟨_, _, (boxGeom_gset (S := C.seqDom) hj' hs hW hb hfit).of_le
    (fineSet_gset_eq_toTorus W) (one_le_finerDiameter X) hlen⟩

end CubeSystem

end CoreLean.WilsonLoop

end
