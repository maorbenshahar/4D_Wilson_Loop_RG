module

public import CoreLean.WilsonLoop.Proof.BoxHaarShell
public import Mathlib.Logic.Function.DependsOn
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.MarginalLe

/-!
# The logarithmic shell of the box with translations fixed by the unmarked bonds

In the proof of Supplement `eq:excess-tests` one conditions on the exterior field and the
tree bonds of the box, and the nontree translations preserve Haar measure. The gauge at the
ends of a nontree bond is then a function of the bonds outside the marked set. Here the
product Haar measure is over all the bonds, the left and right translations read only the
bonds outside a finite set `S`, and the shell is marked at a bond of `S`.

## Main statement

* `GaugeGroup.LieSpace.lintegral_haar_le_of_dependsOn_log_shell` bounds the lower integral of
  the weight by the one-bond shell bound times the number of bonds of `S`.

## Implementation notes

The marginal over `S` (`MeasureTheory.lmarginal`) at fixed values of the other bonds is the
integral of `lintegral_haar_le_of_exists_log_mem_shell`, with fixed translations. Its bound is
uniform in the other bonds, whose product law has total mass one. Only the weight has to be
measurable, for Tonelli's theorem; the translations need not be.

## References

* Supplement, the proof of `eq:excess-tests`, for `prop:two-run-density-operation` and
  `prop:two-run-stopping`.
* Core, `lem:logarithm`, `lem:haar-density`, `lem:reduced-regions` and `def:box-fluctuation`.
-/

public section

open Function MeasureTheory Module
open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup.LieSpace

open WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput)
  {ι : Type*} [Fintype ι]

local notation "mat[" g "]" => (((g : G.carrier) :
  (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)

/-- **The box shell with translations fixed by the unmarked bonds** (Supplement, the proof of
`eq:excess-tests`). Let the left and right translations `u` and `v` depend only on the bonds
outside `S`. Suppose that wherever the measurable weight `w` is nonzero it is at most one and
some translated bond of `S` is in the logarithm ball with logarithm norm in `[δ, δ + η]`. Then
its integral over the product Haar measure on all the bonds costs at most the one-bond bound
per bond of `S`. The shell condition is assumed here (expected from the sharp test displacement
in the proof of `eq:excess-tests`), and so is the dependence of the translations (expected from
the tree gauge of Core `def:box-fluctuation`). -/
theorem lintegral_haar_le_of_dependsOn_log_shell (S : Finset ι)
    (u v : (ι → G.carrier) → ι → G.carrier) (r δ η a : ℝ) (w : (ι → G.carrier) → ℝ≥0∞)
    (hr : G.IsLogRadius r) (hδ : 0 < δ) (hη : 0 ≤ η) (hle : δ + η ≤ a) (ha : a < Real.log 2)
    (hw : Measurable w) (hu : DependsOn u (S : Set ι)ᶜ) (hv : DependsOn v (S : Set ι)ᶜ)
    (hshell : ∀ z, w z ≠ 0 → w z ≤ 1 ∧ ∃ i ∈ S, ‖mat[u z i * z i * v z i] - 1‖ ≤ r ∧
      ‖LogM mat[u z i * z i * v z i]‖ ∈ Set.Icc δ (δ + η)) :
    ∫⁻ z, w z ∂(Measure.pi fun _ ↦ haar G) ≤
      ENNReal.ofReal ((S.card : ℝ) * haarDensitySup hG a *
        (finrank ℝ (LieSpace hG) : ℝ) * (η / δ) * volume.real (opClosedBall hG a)) := by
  classical
  refine lintegral_le_of_lmarginal_le_const S hw fun x ↦ ?_
  have hx (y : S → G.carrier) : ∀ i ∈ (S : Set ι)ᶜ, updateFinset x S y i = x i :=
    fun i hi ↦ dite_eq_right hi
  rw [← Fintype.card_coe S]
  refine lintegral_haar_le_of_exists_log_mem_shell hG r δ η a (fun i : S ↦ u x i)
    (fun i : S ↦ v x i) hr hδ hη hle ha (fun y ↦ w (updateFinset x S y)) fun y hy ↦ ?_
  obtain ⟨hle_one, i, hi, hmem⟩ := hshell _ hy
  have hyi : updateFinset x S y i = y ⟨i, hi⟩ := dite_eq_left hi
  rw [hu (hx y), hv (hx y), hyi] at hmem
  exact ⟨hle_one, ⟨i, hi⟩, hmem⟩

end CoreLean.GaugeGroup.LieSpace
