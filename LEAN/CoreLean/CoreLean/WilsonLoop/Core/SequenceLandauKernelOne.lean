import CoreLean.WilsonLoop.Core.SequenceLandauFormOne

/-!
# The common kernel of the terms of `Δ_𝖺(1)` of a sequence

The three terms of `Δ_𝖺(1) = 𝐇(1) + DRD^* + Q^*𝖺Q` (Core `def:operators`(iv)) are nonnegative on
`(A^*, A)` (`SequenceOperators.pairForm1_star_DeltaA_one`); here their common kernel on the
compressed `1`-forms is shown to be trivial, for every sequence of domains: a `1`-form `A` with
`D_1A = 0`, `Q(1)A = 0` and `R(1)D^*A = 0` vanishes.

## Main statements

* `CoreLean.SequenceOperators.eq_zero_of_D1_Qseq_Rs_eq_zero`: the common kernel is trivial.

## References

* Core `def:operators`(iv), `thm:landau-operators`(iv).
* Supplement `S-prop:current-terms`(c), `S-lem:coercive-step`.
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

open Lattices SequenceIndex CompressedInverse ConcretePairing

namespace SequenceOperators

variable [NeZero N] (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
  {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {aa : ℝ}

/-- **The terms of `Δ_𝖺(1)` have no common kernel on the compressed `1`-forms** (Supplement
`S-prop:current-terms`(c), `S-lem:coercive-step`; Core `thm:landau-operators`(iv)), for every
sequence, a logarithm with `log 1 = 0`, when `G'(1)` and the inverse of `Q'G'(1)²Q'^*` exist:
`D_1A = 0`, `Q(1)A = 0` and `R(1)D^*A = 0` force `A = 0`.

The proof: `D_1A = 0` gives `A = D_1λ + h` with a constant `h` (the cohomology of the torus);
`Q(1)A = 0` makes the block averages `Q'_jλ` of the level `j` change by the slope of `h` along the
bonds of `T^{(j)}` outside `Ω_{j+1}` (by induction on `j`: the layer bonds at the level `j`, and
the others through the blocks of the level `j - 1`), so that `h = 0` (at the top level `k` these are
all the bonds of the torus `T^{(k)}`), and then, by a downward induction, `Q'_jλ` is a constant `c`
on `T^{(j)} \ Ω_{j+1}`: `Q'λ = c` on `𝐁`; then `μ = λ - c` has `Q'μ = 0`, so that
`R(1)Δμ = Δμ` (`R` fixes the image of `ker Q'` under `Δ = D^*D`), and `R(1)D^*A = Δμ = 0` gives
`D_1λ = 0`.  **Sorried.** -/
theorem eq_zero_of_D1_Qseq_Rs_eq_zero (hlog : log 1 = 0)
    (hK : IsUnit (ckern (piF0 hG Set.univ) (DeltaP S inN log 1 aa)))
    (hKM : IsUnit (ckern (piFun hG (BPt S)) (Mop (Gp S hG inN log 1 aa Set.univ)
      (Qpseq S inN log 1) (QpseqStar S inN log 1)))) {A : Form1 N (SequenceAverages.N0 S)}
    (hA : piF1 hG Set.univ A = A) (hD : D1 ((SequenceAverages.a0 S : ℝ) : ℂ) 1 A = 0)
    (hQ : SequenceAverages.Qseq S inN log 1 A = 0)
    (hR : Rs S hG inN log 1 aa Set.univ (Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) 1 A) = 0) :
    A = 0 := by
  sorry

end SequenceOperators

end CoreLean
