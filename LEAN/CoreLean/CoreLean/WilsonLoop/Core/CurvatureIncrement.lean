module

public import CoreLean.LR5
public import CoreLean.WilsonLoop.Core.MovedFamilies

/-!
# The nonlinear curvature increment of a moved base

For a base `V` and a form `B`, the curvature of the moved base `e^{ia₀B}V` differs from that of
`V` by the linear term `D_V B` and the nonlinear increment
`Θ = F(e^{ia₀B}V) - F(V) - D_V B`. In the proof of Supplement `lem:moved-families` the forms
`(Θ, 0, -D*_U Θ)` enter the second entry of the moved pairs; their five numbers are of the order
of `√N ρ` for the fields `B` of size `ρ`.

## Main statements

* `curvatureIncrement_bound`: the five numbers of `(Θ, 0, -D*_U Θ)` are at most `2⁹√N ρ`.

## References

Supplement `lem:moved-families` (the five numbers of `(Θ, 0, -D*_UΘ)`).
Core `eq:curvature-product`, `def:pair-space`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

/-- **The nonlinear curvature increment** `Θ = F(e^{ia₀B}V) - F(V) - D_V B` of Supplement
`lem:moved-families`, with its five numbers (`(Θ, 0, -D*_U Θ)`) at most `2⁹√N ρ`, for every
exponent `β`. -/
theorem curvatureIncrement_bound [NeZero N] {S : SeqDom} (hG : G.LieInput) {Q : PairSetting hG S}
    {j : ℕ} (hjk : j ≤ S.k) {Y : Set (Tor (ellT S.L S.mT))} {α₀ α₁ : ℝ}
    {q : RetainedSmallField.PairOn (N := N) S Y} {U : SupportedConfig S (fineSet S Y) N}
    {A' : XBonds S Y → Mat} (hq : PairConditions Q j Y α₀ α₁ 0 q U A')
    (hsm : Real.sqrt N * α₀ ≤ 1 / 512) (hα₁ : 4 * α₁ ≤ 1)
    {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : ρ ≤ 1)
    (B : Form1 N (SequenceAverages.N0 S))
    (hBm : ∀ μ, ∀ x ∈ bondsOf (fineSet S Y) μ, B μ x ∈ G.lieC)
    (hB : FieldBounds S Y j (supportedConfigValue S (fineSet S Y) U) β ρ B) :
    DivergenceFormsOn S hG β Y (supportedConfigValue S (fineSet S Y) U) j
      (2 ^ 9 * Real.sqrt N * ρ) 0
      (curv (aC S) hG (expMul (aC S) B (pairConfig S q)) - curv (aC S) hG (pairConfig S q) -
          D1 (aC S) (pairConfig S q) B) 0
      (-Ds2 (aC S) (supportedConfigValue S (fineSet S Y) U)
        (curv (aC S) hG (expMul (aC S) B (pairConfig S q)) - curv (aC S) hG (pairConfig S q) -
          D1 (aC S) (pairConfig S q) B)) := sorry

end WilsonLoop

end CoreLean
