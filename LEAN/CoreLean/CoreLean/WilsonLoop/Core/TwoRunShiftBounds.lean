module

public import CoreLean.WilsonLoop.Core.TwoRunShiftedArgument
import CoreLean.WilsonLoop.Core.ParameterFieldDecay

/-!
# The shift and the corrected rows of two runs in the lattice norms

The shift `e_T(A')` of Supplement `eq:shifted-argument` and the corrected rows
`ν = ν^B - Q^A r₁(T^B(A'))` of Supplement `lem:two-run-linearising` are bounded by the data
`ν^B = 𝖣^B(A')`, the remainder `r₁(T^B(A'))` and its average `Q^A r₁(T^B(A'))`.

## Main statements

* `WalkLocal.retainedTripleSetLayerNorm_sub_le`: the triangle inequality of `‖·‖_{∞,(-1)}`.
* `TwoRunStep.layerNorm_rowsA_le`: reading rows of run B in run A does not increase the norm.
* `TwoRunStep.HasCloseOperators.normA_shiftError_le`: the bound of `e_T(A')` in `‖·‖_{1,β}`.
* `TwoRunStep.layerNorm_shiftedLinearise_le`: the bound of `ν` in `‖·‖_{∞,(-1)}`.

## Implementation notes

The bounds are linear in the norms of `ν^B`, `r₁(T^B(A'))` and `Q^A r₁(T^B(A'))`.  The source bounds
these three in terms of `A'` and obtains the quadratic bound of `e_T(A')`; that is not done here.

## References

* Supplement `lem:two-run-linearising`, `eq:shifted-argument`, `eq:two-run-linearising`,
  `lem:two-run-parameter-operators`, `lem:moved-average`.
* Core `def:operator-triple`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices

variable {N : ℕ} [NeZero N] {S : SeqDom}

/-- The norm `‖·‖_{∞,(-1)}` of a difference is at most the sum of the norms. -/
theorem retainedTripleSetLayerNorm_sub_le (Z : Set (Tor (ellT S.L S.mT))) (w : Bp S → ℝ)
    (hw : ∀ y, 0 ≤ w y) (η η' : retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ) :
    retainedTripleSetLayerNorm Z w (η - η') ≤
      retainedTripleSetLayerNorm Z w η + retainedTripleSetLayerNorm Z w η' := by
  have h := retainedTripleSetLayerNorm_add_le' Z w hw η ((-1 : ℂ) • η')
  rwa [retainedTripleSetLayerNorm_smul, norm_neg, norm_one, one_mul, neg_one_smul,
    ← sub_eq_add_neg] at h

end CoreLean.WalkLocal

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "lg" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

variable (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
  (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)
  (A' : Form1 N (SequenceAverages.N0 T.shift.fine))

/-- **Rows of run B read in run A** (`rowsA`) have at most the same norm `‖·‖_{∞,(-1)}`
(Supplement `lem:two-run-linearising`): the common layers have the same spacing, and the rows are
extended by zero.  No condition on the centre or the parameters is needed. -/
theorem layerNorm_rowsA_le (η : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat) :
    retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1) (T.rowsA Yc σ η) ≤
      retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1) η := by
  have h₀ := retainedTripleSetLayerNorm_nonneg (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) η
  refine ParameterFamilies.layerNorm_rowsOf_le _ h₀ fun c _ ↦ ?_
  rw [IsLocalShift.rowMap, extRows]
  split_ifs with hc
  · have h := (retainedTripleSetLayerNorm_le (S := T.shift.fine) _ _ η h₀).1 le_rfl ⟨_, hc⟩
    have hac : (T.shift.layerBond T.E_eq c).ac = c.ac := T.A.sp_shift c.1.1
    simpa [retainedAverageLayerWeight, hac] using h
  · simpa using h₀

/-- **The bound of the shift** `e_T(A') = -(Q₁H^B(s) - H^A(s))ν^B + (1 - H^A(s)Q^A) r₁(T^B(A'))`
(Supplement `lem:two-run-linearising`, `eq:shifted-argument`), in the norm `‖·‖_{1,β}` of run A: if
the operators of the two runs are within `δ` and `Q^A r₁(T^B(A'))` has values in `𝔤ᶜ` at the rows
of `Z(σ)`, then
`‖e_T(A')‖ ≤ δ ‖ν^B‖ + (‖r₁(T^B(A'))‖ + B_s ‖Q^A r₁(T^B(A'))‖)`.

The closeness is assumed here; `exists_hasCloseOperators` gives it with `δ = C ε_n` (Supplement
`lem:two-run-parameter-operators`).  The values in `𝔤ᶜ` are assumed here (expected from
`lem:moved-average` and the linearising equation of run B).  The bound of `H^A(s)` is (T1) of Core
`def:operator-triple`, with the weight `1`. -/
theorem HasCloseOperators.normA_shiftError_le {T : TwoRunStep hG ν}
    {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
    {s : Tor (ellT T.A.L T.A.mT) → ℂ} {δ : ℝ} (h : T.HasCloseOperators Yc σ s δ)
    (hs : T.IsParameter Yc σ s) (A' : Form1 N (SequenceAverages.N0 T.shift.fine))
    (hQ : ∀ c, rowsOf (T.zA Yc σ) (Qseq T.A (fun _ ↦ True) lg T.quadA.U
      (T.firstRemainderB Yc σ s A')) c ∈ G.lieC) :
    T.normA (T.shiftError Yc σ s A') ≤
      δ * retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1)
          (T.famB.linearise Yc σ s T.quadB A') +
        (T.normA (T.firstRemainderB Yc σ s A') +
          ν.Bs * retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
            (rowsOf (T.zA Yc σ) (Qseq T.A (fun _ ↦ True) lg T.quadA.U
              (T.firstRemainderB Yc σ s A')))) := by
  have hadd (X X' : Form1 N (SequenceAverages.N0 T.A)) :
      T.normA (X + X') ≤ T.normA X + T.normA X' :=
    retainedTripleResponseNorm_add_le _ _ (fun _ ↦ one_pos) _ _ _
  have hneg (X : Form1 N (SequenceAverages.N0 T.A)) : T.normA (-X) = T.normA X :=
    retainedTripleResponseNorm_neg _ _ _ _
  have hT1 := ((T.tripleA Yc σ s hs ν.β (Or.inl rfl)).bounds.lift _
    (retainedLinearisingWeight_one _ ν.θ_pos.le) _ hQ).1
  rw [shiftError, sub_eq_add_neg (T.firstRemainderB Yc σ s A')]
  refine (hadd _ _).trans (add_le_add ((hneg _).trans_le (h.lift _)) ((hadd _ _).trans ?_))
  exact add_le_add le_rfl ((hneg _).trans_le hT1)

/-- **The bound of the corrected rows** `ν = ν^B - Q^A r₁(T^B(A'))` (`shiftedLinearise`; Supplement
`lem:two-run-linearising`, `eq:two-run-linearising`): `‖ν‖ ≤ ‖ν^B‖ + ‖Q^A r₁(T^B(A'))‖` in the norms
`‖·‖_{∞,(-1)}` of the two runs, for every argument, centre and parameters. -/
theorem layerNorm_shiftedLinearise_le :
    retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1) (T.shiftedLinearise Yc σ s A') ≤
      retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1)
          (T.famB.linearise Yc σ s T.quadB A') +
        retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
          (rowsOf (T.zA Yc σ) (Qseq T.A (fun _ ↦ True) lg T.quadA.U
            (T.firstRemainderB Yc σ s A'))) :=
  (retainedTripleSetLayerNorm_sub_le (S := T.A) _ _ (fun _ ↦ zero_le_one) _ _).trans
    (add_le_add (T.layerNorm_rowsA_le Yc σ _) le_rfl)

end CoreLean.WilsonLoop.TwoRunStep
