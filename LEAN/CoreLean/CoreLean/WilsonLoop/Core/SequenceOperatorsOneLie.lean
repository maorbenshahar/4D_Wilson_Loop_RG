import CoreLean.WilsonLoop.Core.SequenceBondAverageOne
import CoreLean.WilsonLoop.GaugeGroup.PreservesLie

/-!
# The operators of a sequence at the trivial configuration preserve the `𝔤`-valued functions

At the trivial configuration `U = 1` the averages `Q'(1)`, `Q(1)` and the differences `D(1)`,
`D^*(1)` of a sequence (Core `def:operators`) act on the values only through real coefficients:
they commute with the pointwise real linear maps (`Qpseq_one_map`, `Qseq_one_map`, `D0L_one_map`,
`Ds1L_one_map`).  So they preserve the `𝔤`-valued functions
(`GaugeGroup.preservesLie_of_comp_comm`), the `1`-forms being read through the currying
`Fin 4 → Site n → M_N(ℂ) ≃ (Fin 4 × Site n → M_N(ℂ))`.  This is the hypothesis under which the
compressed inverses of the operators built from them are the inverses of their real compressions
(`GaugeGroup.LieSpace.compressL2_cinv_piFun`, `GaugeGroup.PreservesLie.cinv_piFun`).

## Main statements

* `SequenceOperators.preservesLie_Qpseq_one`, `SequenceAverages.preservesLie_Qseq_one`: the
  averages `Q'(1)` of the `0`-forms and `Q(1)` of the `1`-forms preserve `𝔤`.
* `SequenceOperators.preservesLie_D0L_one`, `SequenceOperators.preservesLie_Ds1L_one`: the
  differences `D(1)` and `D^*(1)` at a real spacing preserve `𝔤`.

## References

* Core `def:operators`, `def:landau-operators`.
-/

noncomputable section

namespace CoreLean

open Lattices SequenceIndex GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

include hG

namespace SequenceOperators

variable (S : SeqDom) {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- **`Q'(1)` preserves the `𝔤`-valued `0`-forms** (`Qpseq_one_map`). -/
theorem preservesLie_Qpseq_one (hlog : log 1 = 0) : PreservesLie G (Qpseq S inN log 1) :=
  preservesLie_of_comp_comm hG fun f l ↦ Qpseq_one_map S hlog f l

variable {n : ℕ}

/-- **`D(1)` preserves the `𝔤`-valued forms** at a real spacing (`D0L_one_map`), the `1`-forms
read through the currying. -/
theorem preservesLie_D0L_one (a : ℝ) :
    PreservesLie G fun l : Site n → Matrix (Fin N) (Fin N) ℂ ↦
      Function.uncurry (D0L (a : ℂ) 1 l) :=
  preservesLie_of_comp_comm hG fun f l ↦ by
    change Function.uncurry (D0L (a : ℂ) 1 fun x ↦ f (l x)) = _
    rw [D0L_one_map]
    rfl

/-- **`D^*(1)` preserves the `𝔤`-valued forms** at a real spacing (`Ds1L_one_map`), the `1`-forms
read through the currying. -/
theorem preservesLie_Ds1L_one (a : ℝ) :
    PreservesLie G fun A : Fin 4 × Site n → Matrix (Fin N) (Fin N) ℂ ↦
      Ds1L (a : ℂ) 1 (Function.curry A) :=
  preservesLie_of_comp_comm hG fun f A ↦ by
    change Ds1L (a : ℂ) 1 (fun μ x ↦ f (A (μ, x))) = _
    rw [Ds1L_one_map]
    rfl

end SequenceOperators

namespace SequenceAverages

variable (S : SeqDom) {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- **`Q(1)` preserves the `𝔤`-valued `1`-forms** (`Qseq_one_map`), read through the currying. -/
theorem preservesLie_Qseq_one (hlog : log 1 = 0) :
    PreservesLie G fun A : Fin 4 × Site (N0 S) → Matrix (Fin N) (Fin N) ℂ ↦
      Qseq S inN log 1 (Function.curry A) :=
  preservesLie_of_comp_comm hG fun f A ↦ by
    change Qseq S inN log 1 (fun μ x ↦ f (A (μ, x))) = _
    rw [Qseq_one_map S hlog]
    rfl

end SequenceAverages

end CoreLean
