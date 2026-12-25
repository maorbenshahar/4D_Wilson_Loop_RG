module

public import CoreLean.WilsonLoop.Core.DeviationTestSetting

/-!
# The bounds on the blocks of `𝒪` — the proof of `lem:deviation-test-action`, "The coordinates"

In the setting of `lem:deviation-test-action` (`HistoryTests.DeviationTestSetting`,
`Core/DeviationTestSetting.lean`), every bond of `𝖻(𝒪)` lies in the two blocks `B¹(c')` of a bond
`c' ∈ 𝖼(𝒪)`, on which the fields `V_n` and `V^{(n)} = M^n(Ũ)` satisfy the hypotheses of
`lem:block-bond-comparison`.

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.DeviationTestSetting.blockBounds`.

## References

* Core, the proof of `lem:deviation-test-action`, `lem:block-bond-comparison`.
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace HistoryTests

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {Q : LocalisedBackgroundConstants} {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx}
  {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}
  {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} {V' : Data G C.toScales}
  {U' : SupportField G (univ : Finset (Site C.size))}
  {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27}

namespace DeviationTestSetting

variable (hS : H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U')
include hS

/-- **The bounds of `lem:block-bond-comparison` on the blocks of `𝒪`** (Core, the proof of
`lem:deviation-test-action`, "The coordinates"): every bond of `𝖻(𝒪)` lies in the two blocks
`B¹(c')` of a bond `c' ∈ 𝖼(𝒪)`, on which `M(V_n)(c') = M(V^{(n)})(c')`, the plaquettes of `V_n`
and of `V^{(n)}` are at most `η = 2 √N B₃ ε''` in the operator norm (by the plaquettes of `U` and of
`Ũ`, `thm:minimiser`(i) at `K`, the data of `𝒮` regular with `ε''` by `lem:two-minimisers`(i), and
`prop:regular-averages`(ii)), and their transports from the centres of the blocks are within `ε_n`
of `id` (by `χ_Ax ≠ 0` in `𝒪 ⊆ 𝖯¹ \ Ω_{n+1}`, and by `V^{(n)} = V_n` on the blocks outside `𝒪`).
The explicit conditions of `eq:deviation-a-star` on `a` make `lem:two-minimisers`(i) apply and
the minimal configuration `Ũ` of `𝒮` exist. -/
theorem blockBounds (ha : DeviationExplicitConstants K Q a) (h𝒮 : IsDeviationSeq K D 𝒮 c) :
    ∀ b ∈ C.bondsMeeting n hk.le (deviationDomain hk c), ∃ c' : Fin 4 × Site (C.cellNum (n + 1)),
      b.2 ∈ C.bondPts hk c' ∧ b.2 + unit _ b.1 ∈ C.bondPts hk c' ∧
      stepAverage C.toScales hr n hk Vn c'.1 c'.2 =
        stepAverage C.toScales hr n hk
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) c'.1 c'.2 ∧
      (∀ p ∈ plaquettesIn (C.bondPts hk c'),
        ‖((plaq Vn.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤
        2 * Real.sqrt N * K.B₃ * deviationEps L K.B₃ a) ∧
      (∀ p ∈ plaquettesIn (C.bondPts hk c'),
        ‖((plaq (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)).toConfig p.2.1 p.2.2
          p.1 : GLN) : Mat) - 1‖ ≤ 2 * Real.sqrt N * K.B₃ * deviationEps L K.B₃ a) ∧
      (∀ z ∈ C.bondPts hk c', ‖(((H.𝔱.transport n hk Vn z : G.carrier) : GLN) : Mat) - 1‖ ≤
        (H.ε n).toReal) ∧
      (∀ z ∈ C.bondPts hk c', ‖(((H.𝔱.transport n hk
        (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) z : G.carrier) : GLN) : Mat) -
          1‖ ≤ (H.ε n).toReal) := by
  sorry

end DeviationTestSetting

end HistoryTests

end WilsonLoop

end CoreLean
