module

public import CoreLean.WilsonLoop.Core.NestedDirichletLifts

/-!
# Green operators and quadratic forms on nested wide Dirichlet domains

## Main statement

* `RetainedVariational.retainedSupportedTripleOperators_eq_of_subset` compares the projected
  Green operators on arbitrary sources and the three precisions of `lem:nested-dirichlet`(ii).
  It also supplies `RetainedNestedDirichletOperatorsAt`, including the physical transpose
  identities of (i), for use with the Dirichlet fixed-point equation.

## Implementation notes

The supported triple takes a source in the range of the fine projection. Use
`retainedTripleCompress` to feed it an arbitrary ambient form. The three linear maps giving
the quadratic forms are ambient maps *before* the outer Dirichlet compressions. Their equality
implies the pairing identities on the smaller space. Their compressed inverses can differ.

## References

* Core, `lem:nested-dirichlet`(i)–(ii), `def:landau-operators`, `def:second-operators`,
  `def:operator-triple`.
-/

@[expose] public section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators BlockFormDirichlet
  SFBounds PairConcrete CompressedInverse WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {Ω Ω' : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {J : Form1 N (SequenceAverages.N0 S)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)
local notation "Δ[" D "]" => DeltaAD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' D) (aC_ne S)
local notation "π[" D "]" => dirichletDeltaPi S hG (retainedFunctionalData D U J)
local notation "op[" D "]" => RetainedVariational.retainedSupportedTripleOperators hG D U J
local notation "read[" D "]" => RetainedVariational.retainedSupportedSelectedRead (N := N) D

namespace RetainedVariational

/-- The Green operator of the selected triple on the larger domain reads only the bonds
of the smaller domain. The precision maps agree even before pairing against supported
forms (Core, `lem:nested-dirichlet`(ii)). As in (i), `2L ≤ RM` is the part of (S1) used
to put the positive-scale rows in the smaller domain. -/
theorem retainedSupportedTripleOperators_eq_of_subset
    (hsub : Ω ⊆ Ω') (hw : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (h : RetainedNestedDirichletPairData hG Ω U J)
    (h' : RetainedNestedDirichletPairData hG Ω' U J) :
    RetainedNestedDirichletOperatorsAt hG Ω Ω' U J ∧
    (∀ μ : LBond S → Mat, RetainedDirichletLayerSupport Ω μ →
      (op[Ω'].H (read[Ω'] μ)).val = (op[Ω].H (read[Ω] μ)).val ∧
      (op[Ω'].H₀ (read[Ω'] μ)).val = (op[Ω].H₀ (read[Ω] μ)).val) ∧
    (∀ f : Forms, (op[Ω'].green (retainedTripleCompress hG Ω' f)).val =
      (op[Ω].green (retainedTripleCompress hG Ω (retainedDirichletBondCut Ω f))).val) ∧
    Δ[Ω'] = Δ[Ω] ∧ π[Ω'] = π[Ω] ∧
    retainedTripleSetQuadraticOperator hG Ω' U J op[Ω'] =
      retainedTripleSetQuadraticOperator hG Ω U J op[Ω] := by
  have hOps := retained_nested_dirichlet_operators hG hsub hw hRM U J h h'
  obtain ⟨hΔ, hπ⟩ := retained_nested_first_precisions hG hsub hw U J h h'
  refine ⟨hOps, ?_, ?_, hΔ.symm, hπ.symm, ?_⟩
  · intro μ hμ
    obtain ⟨e, e₀, -⟩ := retainedSupportedTripleOperators_lifts_eq_of_subset hsub hw hRM h h' hμ
    exact ⟨e, e₀⟩
  · intro f
    rw [retained_supported_triple_green, retained_supported_triple_green]
    exact hOps.2.2.1 f
  · rw [retained_supported_triple_quadratic, retained_supported_triple_quadratic]
    exact (retained_nested_second_precision hG hw hRM U J (fun μ hμ ↦ (hOps.1 μ hμ).1)).symm

end RetainedVariational

end

end CoreLean
