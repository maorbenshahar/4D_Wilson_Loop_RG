module

import CoreLean.WilsonLoop.Core.CellsOn
public import CoreLean.WilsonLoop.Proof.YoungLayerMesh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Taylor terms in the gap between two minima

## Main statements

* `Label.sum_site_mesh_eq` converts a sum over fine sites into the weighted layer
  count `Label.layerMeshSum` of Supplement `eq:two-minima`.
* `Label.abs_re_action_sub_le_of_taylor` sums the quadratic term and the integral
  remainder in the first bound of `eq:two-minima`, assuming the Taylor identity
  after stationarity and the two pointwise estimates.

## Implementation notes

In Supplement `prop:two-minima`, both configurations live on the lattice of run A.
The second is the gauge-aligned average of the minimiser of run B. The first bound
uses `b = 2(β₀ - β)` and gives the gap hypothesis of
`StoppingTerms.ComponentHistory.abs_action_sub_le_of_young` for `prop:two-run-stopping`.

Each site contributes once to the sum. The fourth power of the spacing ratio
cancels the number of fine sites in a cell. The estimate of the remainder applies
to the entire site sum at each point of the segment, so the sum stays inside the
integral and no integrability assumption is needed.

## References

Core `eq:layers`, `def:minimal`. Supplement `eq:core-minimiser-distance`,
`prop:two-minima`, `eq:two-minima`, `prop:two-run-stopping`.
-/

@[expose] public section

open Finset MeasureTheory

namespace CoreLean.WilsonLoop.Label

variable {C : CubeSystem} {n : ℕ}

/-- The site count at the start of the proof of Supplement `prop:two-minima`,
as an equality for any real exponent. Each point of the layer `Γ_j` of Core
`eq:layers` accounts for `(L^j)^4` sites of the fine lattice. -/
theorem sum_site_mesh_eq (d : Label C n) (b : ℝ) :
    (∑ y : Site C.size,
      (C.spacing 0 / C.spacing (d.toDomainSeq.toDomSeq.sc y)) ^ (4 + b)) =
      d.layerMeshSum b := by
  let j : Site C.size → Fin (C.k + 1) := fun x ↦
    ⟨_, Nat.lt_succ_of_le (d.toDomainSeq.toDomSeq.sc_le x)⟩
  unfold layerMeshSum
  refine (sum_fiberwise' univ j (fun i ↦
    (C.spacing 0 / C.spacing i) ^ (4 + b))).symm.trans ?_
  refine sum_congr rfl fun i _ ↦ ?_
  have hi := Nat.le_of_lt_succ i.isLt
  -- The fibre consists of all fine sites in the cells of Γᵢ.
  have hset : univ.filter (fun x ↦ j x = i) =
      (C.cells i hi).unionSites (d.toDomainSeq.layer i hi) := by
    ext x
    rw [d.toDomainSeq.unionSites_layer, d.toDomainSeq.mem_sdiff_iff_eq_sc,
      mem_filter, and_iff_right (mem_univ _), Fin.ext_iff, eq_comm]
  -- The fourth power of this identity cancels the cell volume.
  have hdiv : (C.L : ℝ) ^ i.val * (C.spacing 0 / C.spacing i) = 1 := by
    rw [← mul_div_assoc, ← C.spacing_eq_pow_mul, div_self (C.spacing_pos i).ne']
  have hpos := div_pos (C.spacing_pos 0) (C.spacing_pos i)
  rw [sum_const, nsmul_eq_mul, hset, CubeGrid.card_unionSites, C.cells_side,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, add_comm (4 : ℝ),
    ← Nat.cast_ofNat (R := ℝ) (n := 4), Real.rpow_add_natCast hpos.ne',
    mul_mul_mul_comm, ← mul_pow, hdiv, one_pow, mul_one]

/-- Summation for the first bound of Supplement `eq:two-minima`. The identity
`ht` is assumed here (expected from the Taylor expansion in `prop:two-minima`
after the linear term vanishes by Core `def:minimal`(i)). The bounds `hq` and
`hr` are also assumed here (expected from `eq:core-minimiser-distance` and the
operator estimates in `prop:two-minima`). In that application `Q` includes the
half-Hessian correction and `R` is the signed pairing at each site after
covariant summation by parts. -/
theorem abs_re_action_sub_le_of_taylor (d : Label C n) {N : ℕ} [NeZero N]
    (U V : Config N C.size) (Q : Site C.size → ℝ) (R : ℝ → Site C.size → ℝ)
    {b B E : ℝ}
    (ht : (action V).re - (action U).re =
      (∑ y, Q y) + ∫ t in (0 : ℝ)..1, ∑ y, R t y)
    (hq : ∀ y, |Q y| ≤ B *
      (C.spacing 0 / C.spacing (d.toDomainSeq.toDomSeq.sc y)) ^ (4 + b))
    (hr : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, |R t y| ≤ E *
      (C.spacing 0 / C.spacing (d.toDomainSeq.toDomSeq.sc y)) ^ (4 + b)) :
    |(action V).re - (action U).re| ≤ (B + E) * d.layerMeshSum b := by
  have hsum {f : Site C.size → ℝ} {A : ℝ}
      (hf : ∀ y, |f y| ≤ A *
        (C.spacing 0 / C.spacing (d.toDomainSeq.toDomSeq.sc y)) ^ (4 + b)) :
      |∑ y, f y| ≤ A * d.layerMeshSum b := by
    refine (abs_sum_le_sum_abs f univ).trans ?_
    rw [← d.sum_site_mesh_eq, mul_sum]
    exact sum_le_sum fun y _ ↦ hf y
  rw [ht, add_mul]
  refine (abs_add_le _ _).trans (add_le_add (hsum hq) ?_)
  have hR : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖∑ y, R t y‖ ≤ E * d.layerMeshSum b := by
    rw [Set.uIoc_of_le zero_le_one]
    intro t ht'
    rw [Real.norm_eq_abs]
    exact hsum (hr t (Set.Ioc_subset_Icc_self ht'))
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hR

end CoreLean.WilsonLoop.Label
