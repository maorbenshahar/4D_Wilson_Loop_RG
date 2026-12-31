module

public import CoreLean.LR5
public import CoreLean.WilsonLoop.Core.MovedFamilies
import CoreLean.WilsonLoop.Core.CurvatureIncrement

/-!
# The forms of the moved pairs

The forms `𝔰^m` of Supplement `eq:moved-forms` differ from the forms `𝔰` of the base by the
increment of the Core step "the second entry" (`K' = D_V B` and the current `p'`) and by the
nonlinear curvature increment `(Θ, 0, -D*_UΘ)`. Their difference has the five numbers at most
`C'₂₂ρ`, with `C'₂₂ = C₂₂ + 2⁹√N` (`movedFormsConstant`).

## Main statements

* `BaseForms.hasCurvatureMoveBound_of_pairConditions`: the five numbers of `𝔰^m - 𝔰` are at
  most `C'₂₂ρ` when the base satisfies the conditions (i)–(iii) with the second entry `0`.

## References

Supplement `lem:moved-families`, `eq:moved-forms`. Core `prop:space-stability` (the second
entry), `def:pair-space`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace WilsonLoop

/-- **The five numbers of `𝔰^m - 𝔰` are at most `C'₂₂ρ`** (Supplement `lem:moved-families`,
second step), from the conditions (i)–(iii) of the base with the second entry `0`, for the
exponent `Q.βd` (apply it to `Q.withExponent β_b` for the real points). -/
theorem BaseForms.hasCurvatureMoveBound_of_pairConditions [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {S : SeqDom} (hG : G.LieInput) {Q : PairSetting hG S} {j : ℕ}
    (hjk : j ≤ S.k) {Y : Set (Tor (ellT S.L S.mT))} {α₀ α₁ : ℝ} (F : BaseForms N S)
    (U : Config N (SequenceAverages.N0 S))
    (hq : PairConditions Q j Y α₀ α₁ 0 (restrictPair S Y (F.cfg U) 0)
      (restrictSupport S (fineSet S Y) U) (restrictForm S Y F.A))
    (hsm : Real.sqrt N * α₀ ≤ 1 / 512) (hα₁ : 512 * α₁ ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρs : 512 * Real.sqrt N * ρ ≤ 1) (B : Form1 N (SequenceAverages.N0 S))
    (hBm : ∀ μ, ∀ x ∈ bondsOf (fineSet S Y) μ, B μ x ∈ G.lieC)
    (hB : FieldBounds S Y j U Q.βd ρ B) :
    F.HasCurvatureMoveBound hG Y j U Q.βd ρ B := by
  -- The nonlinear part `(Θ, 0, -D*_UΘ)` of the increment.
  have _ := @curvatureIncrement_bound
  sorry

end WilsonLoop

end CoreLean
