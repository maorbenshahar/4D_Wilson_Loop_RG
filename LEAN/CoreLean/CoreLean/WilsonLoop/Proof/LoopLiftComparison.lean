module

public import CoreLean.WilsonLoop.Proof.SmallLoops

/-!
# Loops with one lift on tori of different periods

Two loops, on tori `(ℤ / n ℤ)⁴` and `(ℤ / m ℤ)⁴` of possibly different periods, whose bonds have
the same orientations in the same order and whose lifts start at the same site of `ℤ⁴` have the
same lift.  The lengths of [WL] `def:torus-lengths` which are read on the lift then agree.  The
separation is read on the unfolding, which consists of all translates of the lift by the periods
and so depends on the torus; for loops of small diameter it is the separation of the lift, by
[WL] `prop:loops-on-torus`(vii), and agrees too.

No relation between `n` and `m` is assumed.

## Main results

* `CoreLean.WilsonLoop.Loop.liftSite_eq_of_orients_eq`,
  `CoreLean.WilsonLoop.Loop.point_eq_of_orients_eq`: the lifts agree.
* `CoreLean.WilsonLoop.Loop.liftDiam_eq_of_orients_eq`: the diameters of the lifts agree.
* `CoreLean.WilsonLoop.Loop.shortestSegment_eq_of_orients_eq`: `s(C) = s(D)`; here only the
  orientations matter.
* `CoreLean.WilsonLoop.Loop.separation_eq_of_orients_eq`: `δ(C) = δ(D)`, for loops of small
  diameter.

## References

[WL] `def:loop-ensemble`, `def:torus-lengths`, `prop:loops-on-torus`(vii).
-/

public section

namespace CoreLean

namespace WilsonLoop

namespace Loop

variable {n m : ℕ} {C : Loop n} {D : Loop m}

/-! ### Quantities which depend only on the orientations -/

/-- The perimeter depends only on the orientations of the bonds. -/
theorem perimeter_eq_of_orients_eq (ho : C.orients = D.orients) : C.perimeter = D.perimeter := by
  rw [← C.length_orients, ← D.length_orients, ho]

/-- The cyclic sequence `v_i` of orientations depends only on the list of the orientations. -/
theorem orientAt_eq_of_orients_eq (ho : C.orients = D.orients) : C.orientAt = D.orientAt := by
  funext i
  rw [orientAt, orientAt, ho, perimeter_eq_of_orients_eq ho]

/-- The indices of the corners depend only on the orientations of the bonds. -/
theorem isCornerAt_eq_of_orients_eq (ho : C.orients = D.orients) :
    C.IsCornerAt = D.IsCornerAt := by
  funext i
  rw [IsCornerAt, IsCornerAt, orientAt_eq_of_orients_eq ho]

/-- The index intervals of the segments depend only on the orientations of the bonds. -/
theorem isSegment_eq_of_orients_eq (ho : C.orients = D.orients) : C.IsSegment = D.IsSegment := by
  funext i j
  rw [IsSegment, IsSegment, isCornerAt_eq_of_orients_eq ho]

/-- The shortest segment `s(C)` of [WL] `def:torus-lengths` depends only on the orientations of
the bonds. -/
theorem shortestSegment_eq_of_orients_eq (ho : C.orients = D.orients) :
    C.shortestSegment = D.shortestSegment := by
  rw [shortestSegment, shortestSegment, segmentLengths, segmentLengths,
    isSegment_eq_of_orients_eq ho, isCornerAt_eq_of_orients_eq ho, perimeter_eq_of_orients_eq ho]

/-! ### The lift -/

/-- Two loops with the same orientations whose lifts start at the same site of `ℤ⁴` have the same
lifted sites, whatever the periods of their tori. -/
theorem liftSite_eq_of_orients_eq (hb : C.liftSite 0 = D.liftSite 0)
    (ho : C.orients = D.orients) : C.liftSite = D.liftSite := by
  funext i
  induction i with
  | zero => exact hb
  | succ i ih => rw [C.liftSite_succ, D.liftSite_succ, ih, orientAt_eq_of_orients_eq ho]

/-- Two loops with the same orientations whose lifts start at the same site of `ℤ⁴` have the same
lift to `ℝ⁴`, parametrised by arc length. -/
theorem point_eq_of_orients_eq (hb : C.liftSite 0 = D.liftSite 0) (ho : C.orients = D.orients) :
    C.point = D.point := by
  funext t μ
  rw [point, point, liftSite_eq_of_orients_eq hb ho, orientAt_eq_of_orients_eq ho]

/-- The diameter of the lift, which enters [WL] `def:loop-ensemble`(ii), depends only on the
initial site of the lift and on the orientations of the bonds. -/
theorem liftDiam_eq_of_orients_eq (hb : C.liftSite 0 = D.liftSite 0)
    (ho : C.orients = D.orients) : C.liftDiam = D.liftDiam := by
  rw [liftDiam, liftDiam, point_eq_of_orients_eq hb ho, perimeter_eq_of_orients_eq ho]

/-! ### The separation -/

/-- The untranslated segments of the unfolding do not depend on the period of the torus. -/
theorem segSet_zero_eq_of_orients_eq (hb : C.liftSite 0 = D.liftSite 0)
    (ho : C.orients = D.orients) (i j : ℕ) : C.segSet i j 0 = D.segSet i j 0 := by
  simp only [segSet, periodShift_zero, point_eq_of_orients_eq hb ho]

/-- The separation `δ(C₀)` of the lift ([WL] `def:lengths`) depends only on the initial site of the
lift and on the orientations of the bonds. -/
theorem liftSeparation_eq_of_orients_eq (hb : C.liftSite 0 = D.liftSite 0)
    (ho : C.orients = D.orients) : C.liftSeparation = D.liftSeparation := by
  have hS : C.liftSegments = D.liftSegments := by
    simp only [liftSegments, isSegment_eq_of_orients_eq ho, segSet_zero_eq_of_orients_eq hb ho]
  have hc : C.liftCorners = D.liftCorners := by
    simp only [liftCorners, isCornerAt_eq_of_orients_eq ho, point_eq_of_orients_eq hb ho]
  rw [liftSeparation, liftSeparation, liftSeparationDists, liftSeparationDists, hS, hc]

/-- The separation `δ(C)` of [WL] `def:torus-lengths` of two loops of small diameter with the same
lift, on tori of possibly different periods, is the same: by [WL] `prop:loops-on-torus`(vii) it is
the separation of the lift. -/
theorem separation_eq_of_orients_eq [NeZero n] [NeZero m] (hC : C.SmallDiameter)
    (hD : D.SmallDiameter) (hb : C.liftSite 0 = D.liftSite 0) (ho : C.orients = D.orients) :
    C.separation = D.separation := by
  rw [C.separation_eq_liftSeparation hC, D.separation_eq_liftSeparation hD,
    liftSeparation_eq_of_orients_eq hb ho]

end Loop

end WilsonLoop

end CoreLean
