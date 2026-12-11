import CoreLean.WilsonLoop.Core.LoopWord
import CoreLean.WilsonLoop.GaugeGroup.Representation
import CoreLean.WilsonLoop.GaugeGroup.TraceOpNorm

/-!
# The words of the loops at the data of [WL]: normalised traces and unitary transports

The words of `Core/LoopWord.lean` at the data of [WL] Section `sec:dressed-loops`(c): on the loop
`c`, carrying the irreducible unitary representation `π_c`, the operators are matrices on the
space of `π_c` with the operator norm, the functional is the normalised trace `tr = (dim π_c)⁻¹ Tr`
(`CoreLean.ntrL`), and the transports along the arcs between the insertions are the matrices
`π_c(g)` of group elements, in [WL] the parallel transports `π_c(U(J))` of the gauge field along
the arcs `J` (`CoreLean.WilsonLoop.GField.hol`).  The normalised traces have norm at most one and
the transports norm one (`CoreLean.norm_ntrL_le_one`, `CoreLean.WilsonLoop.Irrep.norm_toHom`),
so [WL] `lem:word-norm` holds at this data (`CoreLean.WilsonLoop.norm_familyLoopsWord_irrep_le`,
`CoreLean.WilsonLoop.Ensemble.norm_familyLoopsWord_hol_le`).  Without insertions, with the
transport around each whole loop, the word is the observable `W_𝒞 = Π_i χ_i(U(C_i))` of the
ensemble ([WL] `sec:dressed-loops`(c), `w(∅) = Π_i f^{(i)}`;
`CoreLean.WilsonLoop.Ensemble.familyLoopsWord_empty_eq_observable`).

## Main statements

* `CoreLean.WilsonLoop.norm_familyLoopsWord_irrep_le`: [WL] `lem:word-norm` for normalised traces
  and transports `π_c(g_{c,j})`.
* `CoreLean.WilsonLoop.Ensemble.norm_familyLoopsWord_hol_le`: the same for the loops of an
  ensemble and the transports `π_c(V(γ_{c,j}))` of a gauge field along paths `γ_{c,j}`.
* `CoreLean.WilsonLoop.Ensemble.familyLoopsWord_empty_eq_observable`: the word of the empty family
  is the observable of the ensemble.

## Implementation notes

* The arcs are any paths `γ_{c,j} : List (Bond m)`; the statements do not need them to be the arcs
  of the loop `C_c` between the insertions, for which there is no Lean object yet.
* The loops of an ensemble are indexed by `Fin E.loops.length`.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `def:loop-ensemble`(iii), `eq:ensemble-observable`,
  Section `sec:dressed-loops`(c), `eq:projective-norm` and `lem:word-norm`.
-/

open Finset PiTensorProduct

open scoped TensorProduct Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {α : Type*}

section Irrep

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {k : κ → ℕ}

/-- **[WL] `lem:word-norm` at normalised traces and unitary transports**: for the loops `c` with
irreducible unitary representations `π_c`, the normalised traces on their spaces and the
transports `π_c(g_{c,j})`, the word of a family is bounded by the product of the projective norms
(`eq:projective-norm`, with the operator norms of the factors) of its insertions,
`|w(𝔅)| ≤ Π_{W ∈ 𝔅} ‖Y_W‖`. -/
theorem norm_familyLoopsWord_irrep_le (π : κ → Irrep G) (g : ∀ c, Fin (k c + 1) → G.carrier)
    {b : α → Finset (Σ c, Fin (k c))} {𝔐 : Finset α}
    (Y : ∀ a : 𝔐, ⨂[ℂ] p : b a, Matrix (Fin (π p.1.1).dim) (Fin (π p.1.1).dim) ℂ) :
    ‖familyLoopsWord (fun _ ↦ ntrL)
        (fun c j ↦ ((π c).toHom (g c j) : Matrix (Fin (π c).dim) (Fin (π c).dim) ℂ)) b 𝔐 Y‖ ≤
      ∏ a, ‖Y a‖ :=
  norm_familyLoopsWord_apply_le_of_norm_le_one (fun _ ↦ norm_ntrL_le_one)
    (fun c _ ↦ ((π c).norm_toHom _).le) Y

end Irrep

namespace Ensemble

variable {n m : ℕ} (E : Ensemble n G)

/-- **[WL] `lem:word-norm` for the loops of an ensemble**: with `k c` insertions on the loop `c`
and the transports `π_c(V(γ_{c,j}))` of a gauge field `V` along any paths `γ_{c,j}` (in [WL] the
arcs of `C_c` between the insertions), the word of a family is bounded by the product of the
projective norms of its insertions. -/
theorem norm_familyLoopsWord_hol_le (V : GField G m) {k : Fin E.loops.length → ℕ}
    (γ : ∀ c, Fin (k c + 1) → List (Bond m)) {b : α → Finset (Σ c, Fin (k c))} {𝔐 : Finset α}
    (Y : ∀ a : 𝔐, ⨂[ℂ] p : b a,
      Matrix (Fin E.loops[p.1.1].2.dim) (Fin E.loops[p.1.1].2.dim) ℂ) :
    ‖familyLoopsWord (fun _ ↦ ntrL) (fun c j ↦ (E.loops[c].2.toHom (V.hol (γ c j)) :
        Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ)) b 𝔐 Y‖ ≤ ∏ a, ‖Y a‖ :=
  norm_familyLoopsWord_irrep_le (κ := Fin E.loops.length) (k := k) (fun c ↦ E.loops[c].2)
    (fun c j ↦ V.hol (γ c j)) (b := b) (𝔐 := 𝔐) Y

/-- **The word of the empty family is the observable** ([WL] `sec:dressed-loops`(c),
`w(∅) = Π_i f^{(i)}` with the leading words `f^{(i)} = χ_i(U(C_i))`, and
`eq:ensemble-observable`): without insertions, with the transport around each whole loop, the
word is `W_𝒞(U) = Π_i χ_i(U(C_i))`. -/
theorem familyLoopsWord_empty_eq_observable (r : ℕ) (V : GField G (r * n))
    (b : α → Finset (Σ _ : Fin E.loops.length, Fin 0))
    (Y : ∀ a : (∅ : Finset α), ⨂[ℂ] p : b a,
      Matrix (Fin E.loops[p.1.1].2.dim) (Fin E.loops[p.1.1].2.dim) ℂ) :
    familyLoopsWord (n := fun _ ↦ 0) (fun _ ↦ ntrL) (fun c _ ↦ (E.loops[c].2.toHom
        (E.loops[c].1.hol r V) : Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ))
      b ∅ Y = E.observable r V := by
  rw [familyLoopsWord_empty, observable, ← Fin.prod_univ_fun_getElem]
  simp [ntrL_apply, Irrep.character]

end Ensemble

end CoreLean.WilsonLoop
