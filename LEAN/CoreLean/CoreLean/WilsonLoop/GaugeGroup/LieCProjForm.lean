import CoreLean.RelativeAverageG
import CoreLean.WilsonLoop.GaugeGroup.LieL2
import CoreLean.WilsonLoop.Lattice.ConfigHol

/-!
# The projection onto `𝔤^c` on the forms

The orthogonal projection `π` onto the complexified Lie algebra `𝔤^c` (`piProj`, Core
`def:current`(i), where the curvature is `a⁻² π Im U(∂p)`) acts on the `1`-forms value by value
(`piForm1L`).  It commutes with the differences at the trivial configuration (`Ds2_one_piProj`),
and the orthogonal projection onto `𝔤 ⊆ 𝔤^c` factors through it (`LieSpace.proj_piProj`,
`LieSpace.projForm1L2_piForm1L`): both are orthogonal for the real scalar product `Re tr X^* Y`.

## Main definitions

* `CoreLean.WilsonLoop.piForm1L hG`: `π` on the `1`-forms, a continuous complex linear map.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.proj_piProj`: the projection onto `𝔤` factors through `π`;
  `LieSpace.projForm1L2_piForm1L`: the same on the `1`-forms.
* `CoreLean.WilsonLoop.Ds2_one_piProj`: `D^*_1` commutes with `π`.

## References

* Core `def:current`, `def:differences`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open RelativeAverage

variable {N n : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

/-- **The projection `π` onto `𝔤^c` on the `1`-forms**, value by value (`piProj`, `piL`). -/
def piForm1L : Form1 N n →L[ℂ] Form1 N n :=
  ContinuousLinearMap.piMap fun _ ↦ ContinuousLinearMap.piMap fun _ ↦ piL hG

@[simp]
theorem piForm1L_apply (B : Form1 N n) (μ : Fin 4) (x : Site n) :
    piForm1L hG B μ x = piProj hG (B μ x) :=
  rfl

/-- **`D^*_1` commutes with `π`** (Core `def:differences`): at the trivial configuration the
backward differences are plain differences, and `π` is linear. -/
theorem Ds2_one_piProj (a : ℂ) (F : Form2 N n) :
    Ds2 a 1 (fun μ ν x ↦ piProj hG (F μ ν x)) = piForm1L hG (Ds2 a 1 F) := by
  have hπ : ∀ X, piProj hG X = piL hG X := fun _ ↦ rfl
  funext μ x
  simp only [piForm1L_apply, hπ, Ds2, map_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · simp [Dbw, Config.val_one]
  · simp

end WilsonLoop

namespace GaugeGroup.LieSpace

variable [NeZero N]

/-- **The projection onto `𝔤` factors through `π`**: `𝔤 ⊆ 𝔤^c`, and both projections are
orthogonal for the real scalar product `Re tr X^* Y` (`proj_orth`). -/
theorem proj_piProj (X : Mat) : proj hG (piProj hG X) = proj hG X := by
  refine ext_inner_left ℝ fun Z ↦ ?_
  rw [inner_proj, inner_proj]
  have h := proj_orth hG X (lie_subset_lieC (val_mem Z))
  rw [mul_sub, ntr_sub, sub_eq_zero] at h
  simp only [traceForm, LinearMap.mk₂_apply, h]

/-- **The projection onto `𝔤` of the `1`-forms factors through `π`** (`proj_piProj`). -/
@[simp]
theorem projForm1L2_piForm1L (B : Form1 N n) :
    projForm1L2 hG n (WilsonLoop.piForm1L hG B) = projForm1L2 hG n B :=
  WithLp.ofLp_injective 2 <| funext fun c ↦ proj_piProj hG (B c.1 c.2)

end GaugeGroup.LieSpace

end CoreLean
