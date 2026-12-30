module

public import CoreLean.WilsonLoop.Core.BoxFrames

/-!
# The constant of the frame of a box

A gauge of a box with the bounds of Core `eq:box-gauge` for a constant has them for every larger
constant.

## Main statements

* `IsBoxFrame.mono_const`: the monotonicity in the constant.

## References

* Core `eq:box-gauge`, `lem:box-gauge`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- A frame with a constant is one with every larger constant. -/
theorem IsBoxFrame.mono_const {S : Scales} {n : ℕ} {β t t' : ℝ} {Λ : Finset (Site S.size)}
    {U : Config N S.size} {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N S.size}
    (h : IsBoxFrame S G n β t Λ U v A) (ht : t ≤ t') : IsBoxFrame S G n β t' Λ U v A where
  gauge_mem := h.gauge_mem
  form_mem := h.form_mem
  gauge_eq := h.gauge_eq
  norm_le b hb := (h.norm_le b hb).trans ht
  unitNorm_le x hx := (h.unitNorm_le x hx).trans ht
  gradIncrement_le x z γ hx hz hγ hd := (h.gradIncrement_le x z γ hx hz hγ hd).trans
    (mul_le_mul_of_nonneg_right ht (by positivity))

end CoreLean.WilsonLoop
