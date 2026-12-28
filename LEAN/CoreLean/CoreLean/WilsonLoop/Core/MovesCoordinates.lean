module

public import CoreLean.WilsonLoop.Core.EvaluationPairs
public import CoreLean.WilsonLoop.Core.FinerGauge

/-!
# Moves in the coordinates at the trivial pair

## Main definitions and statements

* `Quint.IsPair` identifies the pair of a quintuple on a domain.
* `Quint.IsPair.move` gives the coordinates after one move, with arbitrary divergence term.

## Implementation notes

We use `RetainedSmallField.PairOn` and `RetainedSmallField.movedPair` on a `SeqDom`.
In the finite-set convention the corresponding operations are `WilsonLoop.PairOn` and
`PairOn.move`. In either convention the configuration agrees on all bonds of the domain
and the second entry is compared only at interior bonds. This allows arbitrary extensions
of the fields outside the domain.

## References

Core `def:trivial-coordinates`, `lem:trivial-coordinates`(iv), `eq:moved-pair-current`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))}

/-- The pair of a quintuple in `eq:trivial-coordinates`, on the bonds and the interior
bonds respectively. -/
structure Quint.IsPair (hG : G.LieInput) (P : Quint N (SequenceAverages.N0 S))
    (q : RetainedSmallField.PairOn (N := N) S X) : Prop where
  cfg : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, pairConfig S q ν x = P.cfg (aC S) ν x
  second : ∀ μ x, IsInteriorBond S (fineSet S X) μ x →
    formValue S X q.2 μ x = P.second (aC S) hG μ x

variable {hG : G.LieInput} {P : Quint N (SequenceAverages.N0 S)}
  {q : RetainedSmallField.PairOn (N := N) S X}

/-- **One move in the coordinates** (Core `lem:trivial-coordinates`(iv)). The current
increments telescope by `eq:moved-pair-current`. Only the change of the covariant
difference acting on the new function enters the last coordinate. -/
theorem Quint.IsPair.move [NeZero N] (h : P.IsPair hG q)
    {A A' : Form1 N (SequenceAverages.N0 S)}
    (he : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν,
      expU ((Complex.I * aC S) • A' ν x) =
        expU ((Complex.I * aC S) • A ν x) * expU ((Complex.I * aC S) • P.A ν x))
    (ψ : Form0 N (SequenceAverages.N0 S)) :
    Quint.IsPair hG
      { P with
        A := A'
        ψ := P.ψ + ψ
        p := P.p + (D0 (aC S) (P.cfg (aC S)) ψ - D0 (aC S) (P.base (aC S)) ψ) }
      (movedPair S hG q A ψ) := by
  have hcfg : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν,
      expMul (aC S) A (pairConfig S q) ν x =
        expMul (aC S) A' (P.base (aC S)) ν x := by
    intro ν x hx
    rw [expMul, h.cfg ν x hx, Quint.cfg, expMul, expMul, he ν x hx, mul_assoc]
  constructor
  · intro ν x hx
    refine (configValue_on S _ hx).trans ?_
    change MovedPlaquette.move (pairConfig S q) A (a0 S) ν x =
      expMul (aC S) A' (P.base (aC S)) ν x
    rw [MovedPlaquette.move, ← mul_smul]
    exact hcfg ν x hx
  · intro μ x hx
    refine (formValue_on S _ hx.1).trans ?_
    change movedSecond S hG (pairConfig S q) (formValue S X q.2) A ψ μ x = _
    have hd : D0 (aC S) (pairConfig S q) ψ μ x = D0 (aC S) (P.cfg (aC S)) ψ μ x := by
      simp only [D0, Dfw, h.cfg μ x hx.1]
    rw [WilsonLoop.movedSecond_eq, h.second μ x hx, current_congr_interior hG hcfg hx,
      current_congr_interior hG h.cfg hx, hd]
    simp only [Quint.second, Quint.cfg, Quint.base, Pi.add_apply, Pi.sub_apply,
      RetainedSmallField.D0_add]
    abel

end CoreLean.WilsonLoop

end
