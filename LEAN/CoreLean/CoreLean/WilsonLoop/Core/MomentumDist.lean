import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.CubicLattice

/-!
# The distance of a momentum to the lattice `2π ℤ^d` of the periods

The symbols of the one-loop analysis of the Balaban supplement are `2π`-periodic functions of the
momenta `q ∈ ℝ^d`, singular on the lattice `2π ℤ^d`, and their singularities are measured by the
distance `d(q)` from `q` to `2π ℤ^d`: a singular factor of degree `s` has norm at most
`C d(q)^{-s}`.

## Main definitions

* `CoreLean.WilsonLoop.momentumDist q`: the distance `d(q)` from `q` to the lattice
  `2π ℤ^ι = EuclideanSpace.cubicLattice ι π`, in the Euclidean norm.

## Main statements

* `CoreLean.WilsonLoop.momentumDist_of_mem_cube`: `d(q) = |q|` on the Brillouin zone
  `[-π, π]^ι = EuclideanSpace.cube ι π`.
* `CoreLean.WilsonLoop.momentumDist_add_of_mem`, `CoreLean.WilsonLoop.momentumDist_neg`: `d` is
  periodic and even; `CoreLean.WilsonLoop.lipschitzWith_momentumDist`: it is `1`-Lipschitz,
  `CoreLean.WilsonLoop.momentumDist_sub_norm_le`: `d(q) - |p| ≤ d(q + p)`.
* `CoreLean.WilsonLoop.momentumDist_pos_iff`: `d(q) > 0` iff `q ∉ 2π ℤ^ι`;
  `CoreLean.WilsonLoop.momentumDist_le`: `d(q) ≤ π √d`.
* `CoreLean.WilsonLoop.setIntegral_cube_comp_momentumDist_add`: for every function `φ`,
  `∫_{[-π, π]^ι} φ(d(q + p)) dq = ∫_{[-π, π]^ι} φ(|q|) dq`, with the corresponding statements for
  the integrability (`integrableOn_cube_comp_momentumDist_add_iff`) and for the points with
  `d(q + p) > 0` (`ae_restrict_cube_momentumDist_add_pos`).

## References

* Balaban supplement, "Bloch norms" before `lem:second-order-vanishing`: "`d(q)` is the distance
  from `q` to `2π ℤ⁴`"; proof of `lem:one-loop-lipschitz`: "on `[-π, π]⁴`, `d(q) = |q|`", and
  "by periodicity the integral of `d(q + p)^{-s}` over a set on which `d(q + p) < ϱ` is at most
  the same".
-/

open Set Metric MeasureTheory EuclideanSpace
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι]

/-- **The distance `d(q)` from the momentum `q` to the lattice `2π ℤ^ι`** of the periods, in the
Euclidean norm (Balaban supplement, "Bloch norms" before `lem:second-order-vanishing`). -/
def momentumDist (q : EuclideanSpace ℝ ι) : ℝ :=
  infDist q (cubicLattice ι π : Set (EuclideanSpace ℝ ι))

theorem momentumDist_nonneg (q : EuclideanSpace ℝ ι) : 0 ≤ momentumDist q := infDist_nonneg

/-- `d` is periodic under the lattice `2π ℤ^ι`. -/
theorem momentumDist_add_of_mem {g : EuclideanSpace ℝ ι} (hg : g ∈ cubicLattice ι π)
    (q : EuclideanSpace ℝ ι) : momentumDist (g + q) = momentumDist q :=
  (cubicLattice ι π).infDist_add_left_of_mem hg q

/-- **On the Brillouin zone `[-π, π]^ι` the distance to the lattice is the norm**, `d(q) = |q|`
(Balaban supplement, proof of `lem:one-loop-lipschitz`). -/
theorem momentumDist_of_mem_cube {q : EuclideanSpace ℝ ι} (hq : q ∈ cube ι π) :
    momentumDist q = ‖q‖ :=
  infDist_cubicLattice_of_mem_cube hq

/-- `d(q) ≤ |q|`, since `0` is a point of the lattice. -/
theorem momentumDist_le_norm (q : EuclideanSpace ℝ ι) : momentumDist q ≤ ‖q‖ := by
  simpa [momentumDist] using infDist_le_dist_of_mem (x := q) (zero_mem (cubicLattice ι π))

@[simp]
theorem momentumDist_zero : momentumDist (0 : EuclideanSpace ℝ ι) = 0 :=
  le_antisymm ((momentumDist_le_norm 0).trans_eq norm_zero) (momentumDist_nonneg 0)

/-- `d` is even: `d(-q) = d(q)`. -/
@[simp]
theorem momentumDist_neg (q : EuclideanSpace ℝ ι) : momentumDist (-q) = momentumDist q := by
  have himage : Neg.neg '' (cubicLattice ι π : Set (EuclideanSpace ℝ ι)) = cubicLattice ι π := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ neg_mem hy, fun hx ↦ ⟨-x, neg_mem hx, neg_neg x⟩⟩
  have h := infDist_image (isometry_neg (G := EuclideanSpace ℝ ι)) (x := q)
    (t := (cubicLattice ι π : Set (EuclideanSpace ℝ ι)))
  rwa [himage] at h

/-- `d(q) > 0` iff `q` is not a point of the lattice `2π ℤ^ι`. -/
theorem momentumDist_pos_iff {q : EuclideanSpace ℝ ι} :
    0 < momentumDist q ↔ q ∉ cubicLattice ι π :=
  (isClosed_cubicLattice.notMem_iff_infDist_pos ⟨0, zero_mem _⟩).symm

/-- `d(q) ≤ π √d`: every momentum lies within `π √d` of the lattice `2π ℤ^ι`. -/
theorem momentumDist_le (q : EuclideanSpace ℝ ι) :
    momentumDist q ≤ π * √(Fintype.card ι) :=
  infDist_cubicLattice_le Real.pi_pos q

/-- **`d` is `1`-Lipschitz.** -/
theorem lipschitzWith_momentumDist : LipschitzWith 1 (momentumDist (ι := ι)) :=
  lipschitz_infDist_pt _

/-- `d(q) - |p| ≤ d(q + p)`, as `d` is `1`-Lipschitz. -/
theorem momentumDist_sub_norm_le (q p : EuclideanSpace ℝ ι) :
    momentumDist q - ‖p‖ ≤ momentumDist (q + p) := by
  have h := lipschitzWith_momentumDist.dist_le_mul q (q + p)
  rw [NNReal.coe_one, one_mul, dist_self_add_right, Real.dist_eq] at h
  linarith [le_abs_self (momentumDist q - momentumDist (q + p))]

theorem continuous_momentumDist : Continuous (momentumDist (ι := ι)) :=
  lipschitzWith_momentumDist.continuous

/-- **Integrals over the Brillouin zone of functions of `d(q + p)`**: for every function `φ`,
`∫_{[-π, π]^ι} φ(d(q + p)) dq = ∫_{[-π, π]^ι} φ(|q|) dq`, by the periodicity of `d` and
`d(q) = |q|` on the Brillouin zone (Balaban supplement, proof of `lem:one-loop-lipschitz`). -/
theorem setIntegral_cube_comp_momentumDist_add {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (φ : ℝ → F) (p : EuclideanSpace ℝ ι) :
    ∫ q in cube ι π, φ (momentumDist (q + p)) = ∫ q in cube ι π, φ ‖q‖ := by
  rw [setIntegral_cube_comp_add Real.pi_pos (f := fun q ↦ φ (momentumDist q))
    (fun g hg q ↦ by rw [momentumDist_add_of_mem hg]) p]
  exact setIntegral_congr_fun measurableSet_cube fun q hq ↦ by
    rw [momentumDist_of_mem_cube hq]

/-- `q ↦ φ(d(q + p))` is integrable on the Brillouin zone iff `q ↦ φ(|q|)` is. -/
theorem integrableOn_cube_comp_momentumDist_add_iff {F : Type*} [NormedAddCommGroup F]
    (φ : ℝ → F) (p : EuclideanSpace ℝ ι) :
    IntegrableOn (fun q ↦ φ (momentumDist (q + p))) (cube ι π) ↔
      IntegrableOn (fun q : EuclideanSpace ℝ ι ↦ φ ‖q‖) (cube ι π) := by
  rw [integrableOn_cube_comp_add_iff Real.pi_pos (f := fun q ↦ φ (momentumDist q))
    (fun g hg q ↦ by rw [momentumDist_add_of_mem hg]) p]
  exact integrableOn_congr_fun (fun q hq ↦ by rw [momentumDist_of_mem_cube hq])
    measurableSet_cube

/-- For almost every `q` of the Brillouin zone, `q + p` is not a point of the lattice:
`d(q + p) > 0`. -/
theorem ae_restrict_cube_momentumDist_add_pos [Nonempty ι] (p : EuclideanSpace ℝ ι) :
    ∀ᵐ q ∂volume.restrict (cube ι π), 0 < momentumDist (q + p) := by
  rw [ae_restrict_cube_comp_add_iff Real.pi_pos (P := fun q ↦ 0 < momentumDist q)
    (isOpen_lt continuous_const continuous_momentumDist).measurableSet
    (fun g hg q ↦ by rw [momentumDist_add_of_mem hg]) p]
  filter_upwards [ae_restrict_mem measurableSet_cube,
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (0 : EuclideanSpace ℝ ι)))]
    with q hq hq₀
  rw [momentumDist_of_mem_cube hq]
  exact norm_pos_iff.2 hq₀

end CoreLean.WilsonLoop
