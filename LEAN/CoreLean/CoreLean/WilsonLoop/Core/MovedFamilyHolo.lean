module

public import CoreLean.WilsonLoop.Core.MovedFamilies

/-!
# Holomorphy and real points of the moved forms

The moved forms `𝔰^m` of Supplement `eq:moved-forms` of a holomorphic family of bases, moved by a
holomorphic family of forms, are holomorphic in the parameter where they are read, and real at
the real points.

## Main statements

* `formsAnalyticAt_curvatureMove`: holomorphy in `ϑ`.
* `formsReal_curvatureMove`: the moved forms of a real base by a real form are real.

## References

Supplement `lem:moved-families` (the first step), `eq:moved-forms`, `def:regular-families`.
Core `lem:logarithm`(ii).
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

/-- The moved forms of a holomorphic family by a holomorphic family of forms are holomorphic in
`ϑ` where they are read (Supplement `lem:moved-families`, the first step). -/
theorem formsAnalyticAt_curvatureMove [NeZero N] (hG : G.LieInput) {S : SeqDom}
    {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {U : Config N (SequenceAverages.N0 S)}
    {F : ℂ → BaseForms N S} {B : ℂ → Form1 N (SequenceAverages.N0 S)} {z : ℂ}
    (hF : FormsAnalyticAt (S := S) X (fun ϑ ↦ (F ϑ).withoutBase) z)
    (hB : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, AnalyticAt ℂ (fun w ↦ B w μ x) z)
    (hBs : sp S.L S.k j * sup1On S X (B z) ≤ 1 / 32)
    (hFs : sp S.L S.k j * sup1On S X (F z).A ≤ 1 / 32) :
    FormsAnalyticAt (S := S) X (fun ϑ ↦ ((F ϑ).curvatureMove hG U (B ϑ)).withoutBase) z := sorry

/-- At a real point the moved forms are real (Core `lem:logarithm`(ii) for `A''`; curvatures and
currents of gauge fields for the other forms). -/
theorem formsReal_curvatureMove [NeZero N] (hG : G.LieInput) {S : SeqDom}
    {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {U : Config N (SequenceAverages.N0 S)}
    (hU : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, U μ x ∈ G.carrier) {F : BaseForms N S}
    {B : Form1 N (SequenceAverages.N0 S)} (hF : FormsReal (S := S) G X F.withoutBase)
    (hB : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, B μ x ∈ G.lie)
    (hBs : sp S.L S.k j * sup1On S X B ≤ 1 / 32)
    (hFs : sp S.L S.k j * sup1On S X F.A ≤ 1 / 32) :
    FormsReal (S := S) G X (F.curvatureMove hG U B).withoutBase := sorry

end WilsonLoop

end CoreLean
