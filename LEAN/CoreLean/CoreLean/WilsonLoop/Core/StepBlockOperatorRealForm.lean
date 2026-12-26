module

public import CoreLean.WilsonLoop.Core.CompressedDrazinReal
public import CoreLean.WilsonLoop.Core.FullSeqBlockFormOne
public import CoreLean.WilsonLoop.Core.StepForm

/-!
# The block operator of an operator with a real form, on a full sequence

Supplement `S-prop:current-terms`(b) writes the first term of the form of a step at the current `0`
with the operator `G₁(U, 0) = (h + D R D^* + 𝖺 Q^*Q)⁻¹` (`PairConcrete.Data.stepG1`), the compressed
inverse of an operator which preserves `𝔤` at a configuration with values in `G`, though not the
operator `G_1` of the pair at the current `J(U) ≠ 0`.  This file computes
`(Q T^♯ Q^*)⁻¹ - 𝖺` (`PairConcrete.blockOperatorOf`) for the compressed inverse `T^♯` of any
operator `T` of the `1`-forms of the torus with an invertible real form `T_ℝ`: on a full sequence of
the order `p`, where the steps of the levels preserve `𝔤` and `π Q^*` does, it is
`(Q̃ T_ℝ⁻¹ Q̃ᵀ)⁻¹ - 𝖺 a_p^{-2}` read on the bonds of the layers, with the composite
`Q̃ = Q̃_{p-1}(U) ⋯ Q̃_0(U)` of the steps.  At `U = 1` and the current `0` this is
`Lattices.SeqDom.IsFull.compressL2_blockOperator_one`, with `T = Δ_𝖺`.

## Main statements

* `GaugeGroup.LieSpace.compressL2_piFun_comp`: `π` drops out of a real compression.
* `Lattices.SeqDom.IsFull.preservesLie_Qseq`: `Q(U)` preserves `𝔤` where its steps do.
* `PairConcrete.Qseq_comp_cdrazin_comp_QseqStar`: `Q T^♯ Q^*` through the currying of the forms.
* `Lattices.SeqDom.IsFull.compressL2_blockOperatorOf_cdrazin`:
  **`(Q T^♯ Q^*)⁻¹ - 𝖺 = (Q̃ T_ℝ⁻¹ Q̃ᵀ)⁻¹ - 𝖺 a_p^{-2}`**.

## References

* Core `def:landau-operators`(iv), `eq:unit-form`; Supplement `S-prop:current-terms`(b),
  `S-eq:g-one-inverse`, `S-lem:top-representation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages SequenceOperators CompressedInverse GaugeGroup
  GaugeGroup.LieSpace MultiscaleAverages PairConcrete WilsonLoop
open scoped Ring

variable {N : ℕ}

namespace GaugeGroup.LieSpace

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {ι κ : Type*}

/-- **`π` drops out of a real compression**: the projection onto `𝔤` factors through `π`
(`proj_piProj`). -/
theorem compressL2_piFun_comp (T : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
    (κ → Matrix (Fin N) (Fin N) ℂ)) :
    compressL2 hG ((piFun hG κ ∘ₗ T).restrictScalars ℝ) = compressL2 hG (T.restrictScalars ℝ) :=
  LinearMap.ext fun f ↦ by
    simp only [compressL2_apply, LinearMap.restrictScalars_apply, LinearMap.comp_apply, projL2,
      LinearMap.compLeft]
    congr 1
    funext k
    exact proj_piProj _

end GaugeGroup.LieSpace

namespace Lattices.SeqDom.IsFull

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {p : ℕ} (h : S.IsFull p)

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms of the fine lattice. -/
local notation "curryF" => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
  (Site (SequenceAverages.N0 S))

include h in
omit [NeZero N] in
/-- **`Q(U)` preserves `𝔤` where its steps do**: on a full sequence of the order `p`, `Q(U)` is the
composite `Q_p(U)` of the steps read on the bonds of the layers (`Qseq_eq`, `Qcomp_mem_lie`). -/
theorem preservesLie_Qseq {inN log} {U : Config N (SequenceAverages.N0 S)}
    (hQ : StepsPreserveLie G (hS S) S.mT S.k inN log U p) :
    PreservesLie G (Qseq S inN log U ∘ₗ (curryF).toLinearMap) :=
  preservesLie_iff.2 fun A hA c ↦ by
    rw [LinearMap.comp_apply, h.Qseq_eq]
    exact Qcomp_mem_lie _ _ _ _ _ _ hQ (fun μ x ↦ hA (μ, x)) _ _

end Lattices.SeqDom.IsFull

namespace PairConcrete

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} (d : Data S N)

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms of the fine lattice. -/
local notation "curryF" => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
  (Site (SequenceAverages.N0 S))

omit [NeZero N] in
/-- **`Q T^♯ Q^*` through the currying of the forms**: on the torus the compressed inverse `T^♯` of
an operator `T` of the `1`-forms for `π_D` is that of `T` read on the functions on the bonds for `π`
(`piF1_univ_eq_conj`, `CompressedInverse.cdrazin_conj`). -/
theorem Qseq_comp_cdrazin_comp_QseqStar (T : Module.End ℂ (Form1 N (SequenceAverages.N0 S))) :
    Qseq S d.inN d.log d.U ∘ₗ cdrazin (piF1 hG Set.univ) T ∘ₗ QseqStar S d.inN d.log d.U =
      (Qseq S d.inN d.log d.U ∘ₗ (curryF).toLinearMap) ∘ₗ
        cdrazin (piFun hG (Fin 4 × Site (SequenceAverages.N0 S)))
          ((curryF).symm.conj T) ∘ₗ
        ((curryF).symm.toLinearMap ∘ₗ QseqStar S d.inN d.log d.U) := by
  have hT : T = (curryF).conj
      ((curryF).symm.conj T) := by
    ext
    simp
  conv_lhs => rw [piF1_univ_eq_conj, hT, cdrazin_conj]
  ext
  simp only [LinearMap.comp_apply, LinearEquiv.conj_apply_apply, LinearEquiv.coe_coe]

end PairConcrete

namespace Lattices.SeqDom.IsFull

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {p : ℕ} (h : S.IsFull p)
  {d : PairConcrete.Data S N}

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms of the fine lattice. -/
local notation "curryF" => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
  (Site (SequenceAverages.N0 S))

include h

/-- **`(Q T^♯ Q^*)⁻¹ - 𝖺 = (Q̃ T_ℝ⁻¹ Q̃ᵀ)⁻¹ - 𝖺 a_p^{-2}`** (Core `def:landau-operators`(iv),
`eq:unit-form`; Supplement `S-prop:current-terms`(b)): on a full sequence of the order `p`, for the
compressed inverse `T^♯` of an operator `T` of the `1`-forms of the torus with the invertible real
form `T_ℝ`, where the steps `Q̃_i(U)` of the levels preserve `𝔤`, `π Q^*` does and
`Q̃ T_ℝ⁻¹ Q̃ᵀ` is invertible, read on the bonds of the layers (`lbondL2`), with the composite
`Q̃ = Q̃_{p-1}(U) ⋯ Q̃_0(U)`: `Q = L^{-2p} Q̃` and `(π Q^*)_ℝ = L^{2p} Q̃ᵀ`
(`compressL2_Qseq_eq_seqComp`, `compressL2_QseqStar_eq`), and the compressed inverses have the
inverse real forms (`GaugeGroup.LieSpace.compressL2_cdrazin_piFun_comp_cdrazin_comp`). -/
theorem compressL2_blockOperatorOf_cdrazin {T : Module.End ℂ (Form1 N (SequenceAverages.N0 S))}
    {Tr : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)))}
    (hT : ∀ f, piFun hG _ ((curryF).symm.conj T (valL2 hG _ f)) =
      valL2 hG _ (Tr f))
    (hu : IsUnit Tr) (hQ : StepsPreserveLie G (hS S) S.mT S.k d.inN d.log d.U p)
    (hQs : PreservesLie G (piFun hG _ ∘ₗ (curryF).symm.toLinearMap ∘ₗ
      QseqStar S d.inN d.log d.U))
    (hu' : IsUnit
      (Tr.averageCovariance (seqComp (levelStep hG (hS S) S.mT S.k d.inN d.log d.U) p))) :
    compressL2 hG ((blockOperatorOf hG S d (cdrazin (piF1 hG Set.univ) T)).restrictScalars ℝ) =
      (h.lbondL2 hG).symm.toLinearEquiv.conj
        (Tr.blockFormInverse (seqComp (levelStep hG (hS S) S.mT S.k d.inN d.log d.U) p) -
          (d.aa / sp S.L S.k p ^ 2) • LinearMap.id) := by
  set Qt := seqComp (levelStep hG (hS S) S.mT S.k d.inN d.log d.U) p
  have hQs' : compressL2 hG ((piFun hG _ ∘ₗ (curryF).symm.toLinearMap ∘ₗ
      QseqStar S d.inN d.log d.U).restrictScalars ℝ) =
      ((S.L : ℝ) ^ (2 * p)) • (Qt.adjoint ∘ₗ (h.lbondL2 hG).toLinearEquiv.toLinearMap) := by
    rw [compressL2_piFun_comp, h.compressL2_QseqStar_eq hG, h.bondAverageL2_eq_seqComp hG hQ]
  have hE : compressL2 hG ((Qseq S d.inN d.log d.U ∘ₗ
      (curryF).toLinearMap).restrictScalars ℝ) ∘ₗ Tr⁻¹ʳ ∘ₗ
      compressL2 hG ((piFun hG _ ∘ₗ (curryF).symm.toLinearMap ∘ₗ
        QseqStar S d.inN d.log d.U).restrictScalars ℝ) =
      (h.lbondL2 hG).symm.toLinearEquiv.conj (Tr.averageCovariance Qt) := by
    rw [hQs', h.compressL2_Qseq_eq_seqComp hG hQ, LinearMap.averageCovariance]
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
      mul_inv_cancel₀ (L_pow_ne_zero S _), one_smul]
    rfl
  have hu'' := hE ▸ hu'.map ((h.lbondL2 hG).symm.toLinearEquiv.conjRingEquiv)
  rw [blockOperatorOf, show (cdrazin (piFun hG (LBond S)) (Qseq S d.inN d.log d.U ∘ₗ
      cdrazin (piF1 hG Set.univ) T ∘ₗ QseqStar S d.inN d.log d.U) -
        constraintMul S d).restrictScalars ℝ =
      (cdrazin (piFun hG (LBond S)) (Qseq S d.inN d.log d.U ∘ₗ
        cdrazin (piF1 hG Set.univ) T ∘ₗ QseqStar S d.inN d.log d.U)).restrictScalars ℝ -
        (constraintMul S d).restrictScalars ℝ from rfl,
    compressL2_sub, h.compressL2_constraintMul hG, Qseq_comp_cdrazin_comp_QseqStar,
    compressL2_cdrazin_piFun_comp_cdrazin_comp hG hT hu (h.preservesLie_Qseq hQ) hQs hu'', hE,
    LinearEquiv.ringInverse_conj, map_sub, map_smul, LinearEquiv.conj_id]
  rfl

end Lattices.SeqDom.IsFull

end CoreLean
