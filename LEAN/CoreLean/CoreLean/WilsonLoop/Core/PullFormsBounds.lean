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

namespace WilsonLoop

/-- **`Π` maps forms of size `γ` on `X⁺` to forms of size `2Cγ` on `X`** (Supplement
`lem:regular-averages`(i) read on `DivergenceFormsOn`; its proof uses `α_r ≤ c_ra ≤ 1 ≤ C_ra`
from `RegularAverageConstants`). -/
theorem divergenceFormsOn_pullForms [NeZero N] {C c : ℝ} {A : SeqDom} (s : A.IsLocalShift)
    (hR : RegularAverageConstants G A.L C c) (hG : G.LieInput) {j : ℕ}
    {X : Set (Tor (ellT A.L A.mT))} {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ}
    (hset : IsRegularAverageSetting G s j X U αr) (hαrc : αr ≤ c) {β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) 1) {γ : ℝ}
    {J : Form1 N (SequenceAverages.N0 s.fine)} {K : Form2 N (SequenceAverages.N0 s.fine)}
    {ψ : Form0 N (SequenceAverages.N0 s.fine)} {p : Form1 N (SequenceAverages.N0 s.fine)}
    (hD : DivergenceFormsOn s.fine hG β (plusDomain A X) U (j + 1) γ J K ψ p) :
    DivergenceFormsOn A hG β X (s.twoRunAverage U) j (2 * C * γ)
      (Ds2 (aC A) (s.twoRunAverage U) (firstQ2 U K) + D0 (aC A) (s.twoRunAverage U) (firstQp U ψ) +
        s.torusLiftT U p)
      (firstQ2 U K) (firstQp U ψ) (s.torusLiftT U p) := sorry

end WilsonLoop

end CoreLean
