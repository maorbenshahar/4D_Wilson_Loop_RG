module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The volume of a ball of an inner product space

Mathlib has the volume of a ball of a finite-dimensional inner product space in terms of the Gamma
function.  For bounds which do not depend on the dimension it is simpler to compare the ball with a
cube in orthonormal coordinates.

## Main statements

* `InnerProductSpace.volume_ball_le` bounds the volume by the product of the side lengths `2r`.
* `InnerProductSpace.volume_ball_le_one`: the volume of a ball of a radius of at most `1/2` is at
  most one, in every dimension.

## Implementation notes

A Mathlib candidate, for `Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean`.
-/

@[expose] public section

open MeasureTheory

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A ball lies in the cube of side `2r` in orthonormal coordinates. This also holds for
nonpositive radii and in dimension zero. -/
theorem volume_ball_le (x : E) (r : ℝ) :
    volume (Metric.ball x r) ≤ ENNReal.ofReal (2 * r) ^ Module.finrank ℝ E := by
  have hb := (stdOrthonormalBasis ℝ E).measurePreserving_measurableEquiv
  set b := stdOrthonormalBasis ℝ E
  have hsub : Metric.ball x r ⊆ b.measurableEquiv ⁻¹'
      (WithLp.ofLp ⁻¹' Set.univ.pi fun i ↦ Set.Icc (b.repr x i - r) (b.repr x i + r)) := by
    intro y hy i _
    have h : |b.repr y i - b.repr x i| < r := by
      refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hy)
      rw [← b.repr.norm_map, map_sub]
      exact PiLp.norm_apply_le (b.repr y - b.repr x) i
    have h := abs_lt.1 h
    change b.repr y i ∈ _
    constructor <;> linarith
  have hs : MeasurableSet
      (Set.univ.pi fun i ↦ Set.Icc (b.repr x i - r) (b.repr x i + r)) :=
    .univ_pi fun _ ↦ measurableSet_Icc
  refine (measure_mono hsub).trans ?_
  rw [hb.measure_preimage_equiv, (PiLp.volume_preserving_ofLp _).measure_preimage
    hs.nullMeasurableSet, volume_pi_pi]
  have hlen (a : ℝ) : a + r - (a - r) = 2 * r := by ring
  simp only [Real.volume_Icc, hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    le_refl]

/-- A ball of radius at most `1/2` has volume at most one in every dimension. -/
theorem volume_ball_le_one (x : E) {r : ℝ} (hr : r ≤ 1 / 2) :
    volume (Metric.ball x r) ≤ 1 :=
  (volume_ball_le x r).trans (pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 (by linarith)))

end InnerProductSpace
