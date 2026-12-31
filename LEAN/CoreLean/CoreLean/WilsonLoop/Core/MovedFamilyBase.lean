module

public import CoreLean.LR5
public import CoreLean.WilsonLoop.Core.MovedFamilies

/-!
# The base of a regular family on `X'⁺`

In the proof of Supplement `lem:moved-families`, the moved pairs at the scale `j` on `X' ⊆ X`
are formed on `X'⁺` from the base `V = e^{ia₋₁A'}U` of a regular family of the scale `n + 1 > j`
on `X`. The Core estimates of `prop:space-stability` ask the base to satisfy the conditions
(i)–(iii) of Core `def:pair-space` with the second entry `0`.

## Main statements

* `IsLocalShift.pairBox_of_plusDomain`: a box of grid cubes whose image lies in `X⁺` lies in `X`.
* `IsLocalShift.IsRegularFamily.pairConditions_plusDomain`: the base on `X'⁺` satisfies the
  conditions (i)–(iii) at the scale `j` with the second entry `0`.

## Implementation notes

The scale `j` of run A is the scale index `j + 1` of run B (`s.fine`).

## References

Supplement `lem:moved-families`, `def:regular-families`. Core `def:pair-space`,
`lem:restriction`, `cor:moved-plaquette`.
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

namespace Lattices.SeqDom.IsLocalShift

variable [NeZero N] {hG : G.LieInput} {A : SeqDom} {s : A.IsLocalShift}
  {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
  {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)}

/-- A box of cubes of the grid of the scale `j + 1` of run B whose image lies in `X⁺` lies in
`X`, for a domain `X` of the scale `j ≥ 1` of run A and `L ≥ 28` (the collar `6a₀` is thinner
than a cube, of side at least `a_j ≥ 28a₀`). For `j = 0` and small `L^{m_M}` a cube next to `X`
can lie in `X⁺`. -/
theorem pairBox_of_plusDomain (s : A.IsLocalShift) {j : ℕ} (hj : 1 ≤ j) (hL : 28 ≤ A.L)
    {X : Set (Tor (ellT A.L A.mT))} (hX : IsLocDomain A j X) {B : RetainedGauge.CoverGridBox}
    (hB : PairBox s.fine (plusDomain A X) (j + 1) B) : PairBox s.fine X (j + 1) B := sorry

/-- **The base of a regular family on `X'⁺`** satisfies the conditions (i)–(iii) of
`def:pair-space` at the scale `j` with the second entry `0` (Supplement `lem:moved-families`,
the base of the moved pairs). -/
theorem IsRegularFamily.pairConditions_plusDomain {n j : ℕ} {X X' : Set (Tor (ellT A.L A.mT))}
    {α₀' α₁' αr α₀X α₁X : ℝ} {U : Config N (SequenceAverages.N0 s.fine)}
    {F : ℂ → BaseForms N s.fine} (h : s.IsRegularFamily QA QB Lt (n + 1) X α₀' α₁' αr U F)
    (hX : IsLocDomain A (n + 1) X) (hX' : IsLocDomain A j X') (hXX : X' ⊆ X) (hj₁ : 1 ≤ j)
    (hj : j ≤ n) (hn : n + 1 ≤ A.k) (hL : 28 ≤ A.L)
    (h₀ : 3 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₀' ≤ α₀X)
    (h₀' : (sp A.L A.k j / sp A.L A.k (n + 1)) ^ 2 * αr +
      10 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₁' ≤ α₀X)
    (h₁ : sp A.L A.k j / sp A.L A.k (n + 1) * α₁' ≤ α₁X)
    (hsm : Real.sqrt N * α₀X ≤ 1 / 512) (hα₁ : 512 * α₁X ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 4) :
    PairConditions QB (j + 1) (plusDomain A X') α₀X α₁X 0
      (restrictPair s.fine (plusDomain A X') ((F z).cfg U) 0)
      (restrictSupport s.fine (fineSet s.fine (plusDomain A X')) U)
      (restrictForm s.fine (plusDomain A X') (F z).A) := sorry

end Lattices.SeqDom.IsLocalShift

end CoreLean
