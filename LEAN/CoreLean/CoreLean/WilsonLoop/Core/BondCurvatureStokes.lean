import CoreLean.RetainedUnitForm
import CoreLean.WilsonLoop.Core.BondCurvature

/-!
# Stokes' theorem on rectangles of the lattice

Summing the curvatures of the plaquettes of a rectangle gives the circulation around
its boundary. In Core `lem:averaged-plaquettes` the rectangle is a square whose side
is the block size.

## Main statements

* `sum_bondCurvature_rectangle` is Stokes' theorem for values in an additive commutative
  group in any lattice dimension.
* `bondCurvature_eq_circG` identifies the curvature on positive bonds with the circulation
  of a four-dimensional form.
* `RetainedUnit.sum_circG_rectangle` states the theorem in the orientation of `circG`.

## Implementation notes

Summing each forward difference in `bondCurvature` along its coordinate gives the two
opposite sides of the rectangle. This uses only addition and subtraction. The norm in the
four-dimensional specialization comes from the definition of `RetainedUnit.circG`.

## References

* Core `lem:averaged-plaquettes`.
-/

open Finset

namespace CoreLean.WilsonLoop

/-- **Stokes' theorem on a rectangle** (Core `lem:averaged-plaquettes`). Summing the
curvature leaves the differences of the sums on opposite sides. The sides may wrap
around the torus, and either length may vanish. -/
theorem sum_bondCurvature_rectangle {d n : ℕ} {M : Type*} [AddCommGroup M]
    (A : Fin d × (Fin d → ZMod n) → M) (μ ν : Fin d) (z : Fin d → ZMod n) (l k : ℕ) :
    ∑ a ∈ range l, ∑ b ∈ range k,
      bondCurvature A μ ν (z + a • Pi.single μ 1 + b • Pi.single ν 1) =
      ((∑ b ∈ range k, A (ν, z + l • Pi.single μ 1 + b • Pi.single ν 1)) -
        ∑ b ∈ range k, A (ν, z + b • Pi.single ν 1)) -
      ((∑ a ∈ range l, A (μ, z + k • Pi.single ν 1 + a • Pi.single μ 1)) -
        ∑ a ∈ range l, A (μ, z + a • Pi.single μ 1)) := by
  have diff (F : (Fin d → ZMod n) → M) (u v : Fin d → ZMod n) (p q : ℕ) :
      ∑ i ∈ range p, ∑ j ∈ range q, (F (z + i • u + j • v + v) - F (z + i • u + j • v)) =
        (∑ i ∈ range p, F (z + q • v + i • u)) - ∑ i ∈ range p, F (z + i • u) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have step (j : ℕ) : z + i • u + j • v + v = z + i • u + (j + 1) • v := by
      rw [succ_nsmul, add_assoc]
    simp only [step]
    rw [sum_range_sub (fun j ↦ F (z + i • u + j • v)), zero_smul, add_zero, add_right_comm z]
  simp only [bondCurvature_apply]
  conv_lhs =>
    arg 2
    ext
    rw [sum_sub_distrib]
  rw [sum_sub_distrib, sum_comm]
  congr 1
  · have swap (a b : ℕ) : z + a • Pi.single μ 1 + b • Pi.single ν 1 =
        z + b • Pi.single ν 1 + a • Pi.single μ 1 := add_right_comm _ _ _
    conv_lhs => simp only [swap]
    exact diff (fun x ↦ A (ν, x)) (Pi.single ν 1) (Pi.single μ 1) k l
  · exact diff (fun x ↦ A (μ, x)) (Pi.single μ 1) (Pi.single ν 1) l k

open RetainedUnit

variable {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]

/-- The forward differences on positive bonds give the circulation around the
plaquette in the order `μ, ν, -μ, -ν`. Currying the bond field gives the argument
order of `RetainedUnit.circG`. -/
theorem bondCurvature_eq_circG (A : Fin 4 × Site n → E) (μ ν : Fin 4) (x : Site n) :
    bondCurvature A μ ν x = circG (Function.curry A) μ ν x := by
  simp only [bondCurvature, circG, Function.curry, unit]
  abel

/-- Stokes' theorem in the boundary orientation of `circG`. The norm is required by
`circG` itself. The underlying identity is `sum_bondCurvature_rectangle`. -/
theorem _root_.CoreLean.RetainedUnit.sum_circG_rectangle
    (B : Fin 4 → Site n → E) (μ ν : Fin 4) (z : Site n) (l k : ℕ) :
    ∑ a ∈ range l, ∑ b ∈ range k, circG B μ ν (z + a • unit n μ + b • unit n ν) =
      (∑ a ∈ range l, B μ (z + a • unit n μ)) +
      (∑ b ∈ range k, B ν (z + l • unit n μ + b • unit n ν)) -
      (∑ a ∈ range l, B μ (z + k • unit n ν + a • unit n μ)) -
      ∑ b ∈ range k, B ν (z + b • unit n ν) := by
  have h := sum_bondCurvature_rectangle (Function.uncurry B) μ ν z l k
  simp only [bondCurvature_eq_circG, Function.curry_uncurry, Function.uncurry_apply_pair] at h
  unfold unit
  rw [h]
  abel

end CoreLean.WilsonLoop
