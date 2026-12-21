import CoreLean.WilsonLoop.Core.Scales

/-!
# The sides of the grids of a scale

The grids `𝗋_j`, `𝗌_j` and `𝗆_j` of a scale `j` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:parameters`) have the sides `M R_j a_j`, `L M₂ R_j a_j` and `M₂ R_j a_j` in the units of the
fine spacing (`CubeSystem.r_side`, `CubeSystem.s_side`, `CubeSystem.m_side`).  This file compares
them, for the margins of the steps: `L` cubes of `𝗌_j` fit in the side of a cube of `𝗋_j`, as
`M ≥ L² M₂`, and `M₂ R_j a_j` exceeds the blocks of the size `M_c ≤ M₂` of the scale `j`.

## Main statements

* `CoreLean.WilsonLoop.CubeSystem.s_side_eq_mul_m_side`: `s = L m`.
* `CoreLean.WilsonLoop.CubeSystem.mul_s_side_le_r_side`: `L s ≤ M R_j a_j`.
* `CoreLean.WilsonLoop.CubeSystem.mul_pow_mul_pow_le_m_side`: `c M_c a_j ≤ m` for `M_c ≤ M₂`
  and `c ≤ R_j`.
* `CoreLean.WilsonLoop.CubeSystem.margin_add_s_side_add_m_side_le_r_side`: the margin of a step,
  `(2 M₂ R_j + 21 M_c + 3) a_j + (s - 1)/2 + 2 m ≤ M R_j a_j`.

## References

* Core, `def:parameters`, the proof of `prop:boundary-change`(i).
-/

namespace CoreLean

namespace WilsonLoop

namespace CubeSystem

variable (C : CubeSystem) {j : ℕ}

/-- The side of the cubes of `𝗌_j` is `L` times that of the cubes of `𝗆_j`
(Core, `def:parameters`(ii)). -/
theorem s_side_eq_mul_m_side (hj : j ≤ C.k) : (C.s j hj).side = C.L * (C.m j hj).side := by
  rw [C.s_side, C.m_side]; ring

/-- **`L` cubes of `𝗌_j` fit in the side of a cube of `𝗋_j`**: `L · L M₂ R_j a_j ≤ M R_j a_j`, as
`M ≥ L² M₂` (Core, `def:parameters`). -/
theorem mul_s_side_le_r_side (hj : j ≤ C.k) : C.L * (C.s j hj).side ≤ (C.r j hj).side := by
  rw [C.r_side, C.s_side, CubeSystem.M, CubeSystem.M₂]
  have h : C.L * C.L * C.L ^ C.eM₂ ≤ C.L ^ C.eM := by
    rw [← pow_two, ← pow_add]
    exact Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
  calc C.L * (C.L * C.L ^ C.eM₂ * C.R j * C.L ^ j)
      = C.L * C.L * C.L ^ C.eM₂ * (C.R j * C.L ^ j) := by ring
    _ ≤ C.L ^ C.eM * (C.R j * C.L ^ j) := Nat.mul_le_mul_right _ h
    _ = C.L ^ C.eM * C.R j * C.L ^ j := by ring

/-- **`c M_c a_j ≤ M₂ R_j a_j`** for `M_c = L^e ≤ M₂` and `c ≤ R_j`: the side of the cubes of
`𝗆_j` against the blocks of the size `M_c` of the scale `j`. -/
theorem mul_pow_mul_pow_le_m_side (hj : j ≤ C.k) {e c : ℕ} (he : e ≤ C.eM₂) (hc : c ≤ C.R j) :
    c * (C.L ^ e * C.L ^ j) ≤ (C.m j hj).side := by
  rw [C.m_side, CubeSystem.M₂]
  calc c * (C.L ^ e * C.L ^ j) = C.L ^ e * c * C.L ^ j := by ring
    _ ≤ C.L ^ C.eM₂ * C.R j * C.L ^ j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right C.L_pos he) hc)

/-- **The margin of a step** (Core, the proof of `prop:boundary-change`(i), `def:parameters`):
for `M_c = L^e ≤ M₂` and `R_j ≥ 50`,
`(2 M₂ R_j + 21 M_c + 3) a_j + (s - 1)/2 + 2 m ≤ M R_j a_j`, for the sides `s` of `𝗌_j` and `m`
of `𝗆_j`: `m = M₂ R_j a_j ≥ 50 M_c a_j`, `s = L m`, `M R_j a_j ≥ L s` and `L ≥ 3`.  The Core's
form is `(L² - 2) M₂ R_{n+1} - 20 M_c - 3 ≥ 2 M₂ R_{n+1}`. -/
theorem margin_add_s_side_add_m_side_le_r_side (hj : j ≤ C.k) {e : ℕ} (he : e ≤ C.eM₂)
    (hR : 50 ≤ C.R j) :
    2 * C.M₂ * C.R j * C.L ^ j + 21 * C.L ^ e * C.L ^ j + 3 * C.L ^ j +
        ((C.s j hj).side - 1) / 2 + 2 * (C.m j hj).side ≤ (C.r j hj).side := by
  have h3 := C.three_le_L
  have hm := C.m_side hj
  have hs := C.s_side_eq_mul_m_side hj
  have hr := C.mul_s_side_le_r_side hj
  have hq := C.mul_pow_mul_pow_le_m_side hj he hR
  have ha : C.L ^ j ≤ C.L ^ e * C.L ^ j := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  have h3s : 3 * (C.s j hj).side ≤ C.L * (C.s j hj).side := Nat.mul_le_mul_right _ h3
  have h3m : 3 * (C.m j hj).side ≤ C.L * (C.m j hj).side := Nat.mul_le_mul_right _ h3
  have e₁ : 2 * C.M₂ * C.R j * C.L ^ j = 2 * (C.m j hj).side := by rw [hm]; ring
  have e₂ : 21 * C.L ^ e * C.L ^ j = 21 * (C.L ^ e * C.L ^ j) := Nat.mul_assoc ..
  omega

end CubeSystem

end WilsonLoop

end CoreLean
