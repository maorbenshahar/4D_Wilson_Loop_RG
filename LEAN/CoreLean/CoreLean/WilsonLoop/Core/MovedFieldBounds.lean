module

public import CoreLean.WilsonLoop.Core.MovedFamilyConstants

/-!
# The image of the moved forms under the first average

In the proof of Supplement `lem:moved-families` the form `A''` of the moved pairs of run B is
mapped by the first average to `Y'' = Y_U(A'')`, and the moved pairs of run A are formed with the
inverse product field `𝐀^P` with `e^{ia₀𝐀^P}e^{ia₀Y'} = e^{ia₀Y''}`.

## Main statements

* `fieldBounds_firstMovedField_sub`: the three numbers of `Y_U(A' + Z) - Y_U(A')`, from
  Supplement `lem:regular-averages`(ii) and (iii).
* `exists_movedForm_eq`: the inverse product field `𝐀^P`, with its three numbers at most twice
  those of `Y'' - Y'`.

## References

Supplement `lem:moved-families`, `lem:product-field`, `lem:regular-averages`,
`eq:moved-average-field`. Core `lem:logarithm`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace WilsonLoop

/-- **`Y_U(A' + Z) - Y_U(A')`** has the three numbers at most `6Cρ + ` the remainder bound
(Supplement `lem:moved-families`, the image under `P`, from `lem:regular-averages`(ii) and (iii);
the part `6Cρ` uses `α_r ≤ c_ra ≤ 1 ≤ C_ra` from `RegularAverageConstants`). -/
theorem fieldBounds_firstMovedField_sub [NeZero N] {C c : ℝ} {A : SeqDom} (s : A.IsLocalShift)
    (hR : RegularAverageConstants G A.L C c) {j : ℕ} {X : Set (Tor (ellT A.L A.mT))}
    {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ}
    (hset : IsRegularAverageSetting G s j X U αr) (hαrc : αr ≤ c) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    {A' Z : Form1 N (SequenceAverages.N0 s.fine)} {σ ρ : ℝ}
    (hA' : sp A.L A.k j * sup1On s.fine (plusDomain A X) A' +
      sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X) U A' ≤ σ)
    (hZ : FieldBounds s.fine (plusDomain A X) (j + 1) U β (2 * ρ) Z)
    (hsmall : 2 * σ + 4 * ρ ≤ c) :
    FieldBounds A X j (s.twoRunAverage U) β
      (6 * C * ρ + C * (a0 A / sp A.L A.k j) ^ (1 - β) * (2 * σ + 4 * ρ) * (4 * ρ))
      (firstMovedField U (aC s.fine) (A' + Z) - firstMovedField U (aC s.fine) A') := sorry

/-- **The inverse product field** `𝐀^P` with `e^{ia₀𝐀^P}e^{ia₀Y'} = e^{ia₀Y''}` on the bonds of
`X` (Supplement `lem:product-field` and Core `lem:logarithm`(i)), with the numbers of `𝐀^P` at
most twice those of `Y'' - Y'`. -/
theorem exists_movedForm_eq [NeZero N] (hG : G.LieInput) {S : SeqDom}
    {X : Set (Tor (ellT S.L S.mT))}
    {j : ℕ} (hj₀ : 1 ≤ j) (hj : j ≤ S.k) {V : Config N (SequenceAverages.N0 S)}
    (hV : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, V μ x ∈ G.carrier) {β σ ϱ : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) {Y' Y'' : Form1 N (SequenceAverages.N0 S)}
    (hY'm : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, Y' μ x ∈ G.lieC)
    (hY''m : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, Y'' μ x ∈ G.lieC)
    (hY'1 : sp S.L S.k j * sup1On S X Y' ≤ σ) (hY'2 : sp S.L S.k j ^ 2 * supGradOn S X V Y' ≤ σ)
    (hσ : 416 * σ ≤ 1) (hϱ : ϱ ≤ 1 / 16)
    (hd : FieldBounds S X j V β ϱ (Y'' - Y')) :
    ∃ AP : Form1 N (SequenceAverages.N0 S), (∀ μ x, AP μ x ∈ G.lieC) ∧
      (∀ μ x, x ∉ bondsOf (fineSet S X) μ → AP μ x = 0) ∧
      (∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, RetainedSmallField.movedForm S AP Y' μ x = Y'' μ x) ∧
      FieldBounds S X j V β (2 * ϱ) AP := sorry

end WilsonLoop

end CoreLean
