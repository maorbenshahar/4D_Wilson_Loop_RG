module

public import CoreLean.WilsonLoop.Core.MovedFamilyConstants

/-!
# The forms of the pull-back of a regular family

The pull-back `Π` of Supplement `eq:pull-back` maps the forms `(K, ψ, p)` of run B on `X⁺` to the
forms `(Q^{(2)}_1K, Q'_1ψ, 𝓛(U)ᵀp)` of run A on `X`. By Supplement `lem:regular-averages`(i) the
five numbers grow at most by the factor `2C`.

## Main statements

* `divergenceFormsOn_pullForms`: `Π` maps forms of size `γ` on `X⁺` to forms of size `2Cγ` on
  `X`.

## References

Supplement `lem:regular-averages`(i), `eq:pull-back`, `def:regular-families`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

/-- **`Π` maps forms of size `γ` on `X⁺` to forms of size `2Cγ` on `X`** (Supplement
`lem:regular-averages`(i) read on `DivergenceFormsOn`). -/
theorem divergenceFormsOn_pullForms [NeZero N] {C c : ℝ} (hC : 1 ≤ C)
    {A : SeqDom} (s : A.IsLocalShift) (hR : RegularAverageSourceBounds G A.L C c)
    (hRl : RegularAverageLiftBounds G A.L C c) (hG : G.LieInput) {j : ℕ} (hj : 1 ≤ j)
    (hjk : j ≤ A.k) {X : Set (Tor (ellT A.L A.mT))}
    (hX : IsLocDomain A j X) {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ}
    (hU : ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X)) μ, U μ x ∈ G.carrier)
    (hplaq : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet s.fine (plusDomain A X)) μ ν x →
      hs ((CoreLean.plaq U μ ν x : Mat) - 1) ≤
        αr * (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2)
    (hαr : 0 ≤ αr) (hαrc : αr ≤ c) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) {γ : ℝ}
    {J : Form1 N (SequenceAverages.N0 s.fine)} {K : Form2 N (SequenceAverages.N0 s.fine)}
    {ψ : Form0 N (SequenceAverages.N0 s.fine)} {p : Form1 N (SequenceAverages.N0 s.fine)}
    (hD : DivergenceFormsOn s.fine hG β (plusDomain A X) U (j + 1) γ J K ψ p) :
    DivergenceFormsOn A hG β X (s.twoRunAverage U) j (2 * C * γ)
      (Ds2 (aC A) (s.twoRunAverage U) (firstQ2 U K) + D0 (aC A) (s.twoRunAverage U) (firstQp U ψ) +
        s.torusLiftT U p)
      (firstQ2 U K) (firstQp U ψ) (s.torusLiftT U p) := sorry

end WilsonLoop

end CoreLean
