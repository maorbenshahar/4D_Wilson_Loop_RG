import CoreLean.WilsonLoop.Core.UnitAverageNearTrivial

/-!
# The radius of the coordinates of the fluctuation

The coordinates of the fluctuation (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:fluctuation-coordinates`) are defined for `g ‖A(b)‖ ≤ a₈`, with a number `a₈` for which
`(2 + 4 L³ C_ul) a₈ ≤ a₇`.  This file fixes the largest such number, for the radius `a₇`
(`unitFixedRadius`) and the constant `C_ul` (`unitConst`) of `lem:unit-average-bond`.

## Main definitions

* `fluctCoordRadius`: the radius `a₈ = a₇/(2 + 4 L³ C_ul)`.

## Main statements

* `mul_fluctCoordRadius_le`: it satisfies the hypothesis of `thm:fluctuation-coordinates`.

## References

* Core `thm:fluctuation-coordinates`, `lem:unit-average-bond`.
-/

noncomputable section

namespace CoreLean.WilsonLoop

variable (r : ℝ) (L : ℕ)

/-- **The radius `a₈` of the coordinates of the fluctuation** (Core,
`thm:fluctuation-coordinates`): `a₇/(2 + 4 L³ C_ul)`, the largest radius with
`(2 + 4 L³ C_ul) a₈ ≤ a₇`, the hypothesis on `a₈` of the coordinates
(`Core/FluctuationCoordinates.lean`), for the radius `a₇` (`unitFixedRadius`) and the constant
`C_ul` (`unitConst`) of `lem:unit-average-bond`. -/
def fluctCoordRadius : ℝ :=
  unitFixedRadius r L / (2 + 4 * L ^ 3 * unitConst r L)

variable {r L}

theorem fluctCoordRadius_pos (hr : 0 < r) (hL : 0 < L) : 0 < fluctCoordRadius r L :=
  div_pos (unitFixedRadius_pos hr hL) (by have := unitConst_pos hr hL; positivity)

/-- `(2 + 4 L³ C_ul) a₈ ≤ a₇`, the hypothesis of `thm:fluctuation-coordinates`. -/
theorem mul_fluctCoordRadius_le (hr : 0 < r) (hL : 0 < L) :
    (2 + 4 * L ^ 3 * unitConst r L) * fluctCoordRadius r L ≤ unitFixedRadius r L :=
  (mul_div_cancel₀ _ (by have := unitConst_pos hr hL; positivity)).le

theorem fluctCoordRadius_le_unitFixedRadius (hr : 0 < r) (hL : 0 < L) :
    fluctCoordRadius r L ≤ unitFixedRadius r L :=
  (le_mul_of_one_le_left (fluctCoordRadius_pos hr hL).le
    (by have := unitConst_pos hr hL; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) L) 3,
      mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) L) 3) this.le])).trans
    (mul_fluctCoordRadius_le hr hL)

/-- `a₈` is at most the radius `r` of the logarithm. -/
theorem fluctCoordRadius_le (hr : 0 < r) (hL : 0 < L) : fluctCoordRadius r L ≤ r := by
  have hu := unitRadius_pos hr hL
  have hL₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  calc fluctCoordRadius r L
      ≤ unitFixedRadius r L := fluctCoordRadius_le_unitFixedRadius hr hL
    _ ≤ unitRadius r L / 2 := unitFixedRadius_le_unitRadius_div_two hr hL
    _ ≤ unitRadius r L := half_le_self hu.le
    _ ≤ r / (64 * L) := unitRadius_le hL
    _ ≤ r := div_le_self hr.le (by linarith)

end CoreLean.WilsonLoop
