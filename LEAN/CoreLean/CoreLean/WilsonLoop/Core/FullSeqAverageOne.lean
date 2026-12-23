import CoreLean.WilsonLoop.Core.FullSeqLayers
import CoreLean.WilsonLoop.Core.LevelAverageComposite
import CoreLean.WilsonLoop.Core.LevelGaugeAverageComposite
import CoreLean.WilsonLoop.Core.SequenceOperatorsOneLie
import CoreLean.WilsonLoop.GaugeGroup.LieComplexify
import CoreLean.WilsonLoop.GaugeGroup.LieL2Pairing
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.PiLpCongrLeft

/-!
# The averages of a full sequence at `U = 1` are the composites of the steps of the levels

On a full sequence of the order `p` (`Lattices.SeqDom.IsFull`, the old sequence of the step `p`
on the torus) the average `Q` of the `1`-forms is the composite average `Q_p(U)`, read on the
bonds of `T^{(p)}` (`IsFull.Qseq_eq`).  At `U = 1`, for a logarithm with `log 1 = 0`, the
composite `Q̃_{p-1}(1) ⋯ Q̃_0(1)` of the steps of the levels (`levelStep`, normalised by `L²`) is
the compression of `L^{2p} Q_p(1)` (`seqComp_levelStep`).  So the real compression of `Q(1)` to
the `𝔤`-valued `ℓ²` functions is `L^{-2p}` times the composite of the steps of the levels, read on
the bonds of the layers (`IsFull.compressL2_Qseq_one`), and that of its transpose `Q(1)^*` for the
weighted pairings of Core `def:landau-operators`(ii) is `(a_p / a_0)⁴` times the adjoint
(`IsFull.compressL2_QseqStar_one`).  In the same way the average `Q'(1)` of the `0`-forms is
`L^{-2p}` times the composite `P̃_{p-1}(1) ⋯ P̃_0(1)` of the coarse gauge averages of the levels
(`levelGaugeAverage`), read on the points of the layers, and its transpose is `(a_p / a_0)⁴` times
its adjoint.

The weighted transpose identities hold at every configuration, by projection
in the real trace pairing (`compressL2_restrictScalars_eq_smul_adjoint`).

## Main definitions

* `PairConcrete.layerAverageL2` compresses the bond average of the old sequence.

* `Lattices.SeqDom.IsFull.lbondL2`, `Lattices.SeqDom.IsFull.bptL2`: the `𝔤`-valued `ℓ²` functions
  on the bonds and the points of the layers of a full sequence of the order `p` as those on the
  bonds and the sites of `T^{(p)}`.

## Main statements

* `IsFull.compressL2_QseqStar` and `IsFull.compressL2_QpseqStar` give the two transposes
  at arbitrary fields. `IsFull.piF1_QseqStar_valL2` reads the first on projected forms.

* `Lattices.SeqDom.IsFull.compressL2_Qseq_one`: **`Q(1) = L^{-2p} Q̃_{p-1}(1) ⋯ Q̃_0(1)`** on the
  `𝔤`-valued `ℓ²` functions.
* `Lattices.SeqDom.IsFull.compressL2_QseqStar_one`: **`Q(1)^* = (a_p / a_0)⁴ Q(1)ᵀ`**.
* `Lattices.SeqDom.IsFull.compressL2_Qpseq_one`: **`Q'(1) = L^{-2p} P̃_{p-1}(1) ⋯ P̃_0(1)`** on the
  `𝔤`-valued `ℓ²` functions.
* `Lattices.SeqDom.IsFull.compressL2_QpseqStar_one`: **`Q'(1)^* = (a_p / a_0)⁴ Q'(1)ᵀ`**.
* `GaugeGroup.LieSpace.compressL2_restrictScalars_funLeft_comp`: the compression commutes with the
  reindexings.

## References

* Core `def:operators`(i), (iii), `eq:composite-linear-part`, `eq:block-average`,
  `def:landau-operators`(ii);
  Supplement `S-sec:symbols` ("The operators").
-/

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages MultiscaleAverages GaugeGroup LieSpace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput) {ι κ κ' : Type*}

/-- **The compression commutes with the reindexings**: reading the values of `T` along an
equivalence `e : κ' ≃ κ` (`LinearMap.funLeft`) reads the values of the compression along `e`
(`LinearIsometryEquiv.piLpCongrLeft`). -/
theorem compressL2_restrictScalars_funLeft_comp [Fintype κ] [Fintype κ'] (e : κ' ≃ κ)
    (T : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (κ → Matrix (Fin N) (Fin N) ℂ)) :
    compressL2 hG ((LinearMap.funLeft ℂ Mat e ∘ₗ T).restrictScalars ℝ) =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ (LieSpace hG) e).symm.toLinearEquiv.toLinearMap ∘ₗ
        compressL2 hG (T.restrictScalars ℝ) :=
  LinearMap.ext fun f ↦ WithLp.ofLp_injective 2 <| funext fun c ↦ by
    simp only [LinearMap.comp_apply, compressL2_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.ofLp_piLpCongrLeft_symm_apply,
      ofLp_projL2_apply]
    rfl

end GaugeGroup.LieSpace

/-- The real compression of the old-sequence average `Q` (Core `def:operators`(i)).
This is the compression in `Lattices.SeqDom.IsFull.compressL2_Qseq_one`, with the
fine input read as a form by currying. The weight enters the transpose. -/
def PairConcrete.layerAverageL2 {G : GaugeGroup N} (S : Lattices.SeqDom) (hG : G.LieInput)
    (d : PairConcrete.Data S N) :
    LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)) →ₗ[ℝ] LieSpace.L2 hG (LBond S) :=
  compressL2 hG ((Qseq S d.inN d.log d.U ∘ₗ
    (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
      (Site (SequenceAverages.N0 S))).toLinearMap).restrictScalars ℝ)

/-- **`a_p / a_0 = L^p`**: the spacing of `T^{(p)}` in the units of the fine lattice. -/
theorem SequenceAverages.sp_div_a0 (S : Lattices.SeqDom) (p : ℕ) :
    sp S.L S.k p / a0 S = (S.L : ℝ) ^ p := by
  rw [show sp S.L S.k p = (S.L : ℝ) ^ p * a0 S by simp [sp, a0], mul_div_assoc,
    div_self (a0_pos S).ne', mul_one]

namespace Lattices.SeqDom.IsFull

variable {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {p : ℕ} [NeZero N] (h : S.IsFull p)

omit [NeZero N] in
/-- **The `𝔤`-valued `ℓ²` functions on the bonds of the layers of a full sequence of the order
`p` are those on the bonds of `T^{(p)}`** (`lbondEquiv`), a linear isometry. -/
abbrev lbondL2 :
    LieSpace.L2 hG (LBond S) ≃ₗᵢ[ℝ] LieSpace.L2 hG (Fin 4 × Site (nn (hS S) S.mT S.k p)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ (LieSpace hG) h.lbondEquiv

omit [NeZero N] in
/-- **The `𝔤`-valued `ℓ²` functions on the points of the layers of a full sequence of the order
`p` are those on the sites of `T^{(p)}`** (`bptEquiv`), a linear isometry. -/
abbrev bptL2 : LieSpace.L2 hG (BPt S) ≃ₗᵢ[ℝ] LieSpace.L2 hG (Site (nn (hS S) S.mT S.k p)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ (LieSpace hG) h.bptEquiv

variable {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

omit [NeZero N] in
include h in
/-- **The average `Q(1)` of a full sequence of the order `p` is `L^{-2p}` times the composite of
the steps of the levels** (Core `def:operators`(i), `eq:composite-linear-part`): on the `𝔤`-valued
`ℓ²` functions, for a logarithm with `log 1 = 0`, the real compression of `Q(1)` (the `1`-forms read
through the currying) is `L^{-2p} Q̃_{p-1}(1) ⋯ Q̃_0(1)` read on the bonds of the layers
(`lbondL2`): `Q = Q_p(1)` (`Qseq_eq`) and `Q̃_{p-1}(1) ⋯ Q̃_0(1)` is the compression of
`L^{2p} Q_p(1)` (`seqComp_levelStep`), the steps at `M^i(1) = 1` preserving `𝔤`. -/
theorem compressL2_Qseq_one (hlog : log 1 = 0) :
    compressL2 hG ((Qseq S inN log 1 ∘ₗ
        (LinearEquiv.curry ℂ Mat (Fin 4)
          (Site (SequenceAverages.N0 S))).toLinearMap).restrictScalars ℝ) =
      ((S.L : ℝ) ^ (2 * p))⁻¹ •
        ((h.lbondL2 hG).symm.toLinearEquiv.toLinearMap ∘ₗ
          seqComp (levelStep hG (hS S) S.mT S.k inN log 1) p) := by
  rw [seqComp_levelStep hG _ _ _ _ _ _ fun i _ B hB μ y ↦ by
    rw [Mpow_one hlog]
    exact Qstep_one_mem_lie hG hB μ y, h.Qseq_eq, LinearMap.comp_assoc,
    compressL2_restrictScalars_funLeft_comp, ← L_eq, ← Nat.cast_pow, ← Nat.cast_pow,
    ← Complex.ofReal_natCast, compressForm1L2_restrictScalars_ofReal_smul, LinearMap.comp_smul,
    smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ S.Lpos.ne')), one_smul]
  rfl

omit [NeZero N] in
include h in
/-- **The average `Q'(1)` of the `0`-forms of a full sequence of the order `p` is `L^{-2p}` times
the composite of the coarse gauge averages of the levels** (Core `def:operators`(iii),
`eq:block-average`): on the `𝔤`-valued `ℓ²` functions, for a logarithm with `log 1 = 0`, the real
compression of `Q'(1)` is `L^{-2p} P̃_{p-1}(1) ⋯ P̃_0(1)` read on the points of the layers
(`bptL2`): `Q' = Q'_p(1)` (`Qpseq_eq`) and `P̃_{p-1}(1) ⋯ P̃_0(1)` is the compression of
`L^{2p} Q'_p(1)` (`seqComp_levelGaugeAverage_one`), the transports of `M^i(1) = 1` being `1`. -/
theorem compressL2_Qpseq_one (hlog : log 1 = 0) :
    compressL2 hG ((SequenceOperators.Qpseq S inN log 1).restrictScalars ℝ) =
      ((S.L : ℝ) ^ (2 * p))⁻¹ •
        ((h.bptL2 hG).symm.toLinearEquiv.toLinearMap ∘ₗ
          seqComp (levelGaugeAverage hG (hS S) S.mT S.k inN log 1) p) := by
  rw [seqComp_levelGaugeAverage_one hG _ _ _ _ _ hlog, h.Qpseq_eq,
    compressL2_restrictScalars_funLeft_comp, ← L_eq, ← Nat.cast_pow, ← Nat.cast_pow,
    ← Complex.ofReal_natCast, compressL2_restrictScalars_ofReal_smul, LinearMap.comp_smul,
    smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ S.Lpos.ne')), one_smul]

omit [NeZero N] in
include h in
/-- The weighted transpose of the bond average is the adjoint of its compression
times the ratio of volume elements (Core `def:landau-operators`(ii)). -/
theorem compressL2_QseqStar (U : Config N (SequenceAverages.N0 S)) :
    compressL2 hG (((LinearEquiv.curry ℂ Mat (Fin 4)
        (Site (SequenceAverages.N0 S))).symm.toLinearMap ∘ₗ
          QseqStar S inN log U).restrictScalars ℝ) =
      (sp S.L S.k p / a0 S) ^ 4 •
        (compressL2 hG ((Qseq S inN log U ∘ₗ (LinearEquiv.curry ℂ Mat (Fin 4)
          (Site (SequenceAverages.N0 S))).toLinearMap).restrictScalars ℝ)).adjoint := by
  rw [div_pow]
  refine compressL2_restrictScalars_eq_smul_adjoint hG
    (pow_pos (a0_pos S) 4).ne' fun g A ↦ ?_
  have e := QseqStar_spec S inN log U g (Function.curry A)
  rw [ConcretePairing.pairForm1_eq_wpair_uncurry, pairLB, CriticalConcrete.pairF,
    show (fun c : LBond S ↦ ((c.ac ^ 4 : ℝ) : ℂ)) = fun _ ↦ ((sp S.L S.k p ^ 4 : ℝ) : ℂ) from
      funext fun c ↦ by rw [h.ac_eq]] at e
  push_cast at e ⊢
  exact e

omit [NeZero N] in
include h in
/-- The weighted transpose of the bond average at the trivial configuration. -/
theorem compressL2_QseqStar_one :
    compressL2 hG (((LinearEquiv.curry ℂ Mat (Fin 4)
        (Site (SequenceAverages.N0 S))).symm.toLinearMap ∘ₗ
          QseqStar S inN log 1).restrictScalars ℝ) =
      (sp S.L S.k p / a0 S) ^ 4 •
        (compressL2 hG ((Qseq S inN log 1 ∘ₗ (LinearEquiv.curry ℂ Mat (Fin 4)
          (Site (SequenceAverages.N0 S))).toLinearMap).restrictScalars ℝ)).adjoint :=
  h.compressL2_QseqStar hG 1

omit [NeZero N] in
include h in
/-- The weighted transpose of the site average is the adjoint of its compression
times the ratio of volume elements (Core `def:landau-operators`(ii)). -/
theorem compressL2_QpseqStar (U : Config N (SequenceAverages.N0 S)) :
    compressL2 hG ((SequenceOperators.QpseqStar S inN log U).restrictScalars ℝ) =
      (sp S.L S.k p / a0 S) ^ 4 •
        (compressL2 hG ((SequenceOperators.Qpseq S inN log U).restrictScalars ℝ)).adjoint := by
  rw [div_pow]
  refine compressL2_restrictScalars_eq_smul_adjoint hG
    (pow_pos (a0_pos S) 4).ne' fun g l ↦ ?_
  have e := SequenceOperators.QpseqStar_spec S inN log U g l
  rw [SequenceOperators.pairForm0, pairB, CriticalConcrete.pairF,
    show (fun y : BPt S ↦ ((y.ay ^ 4 : ℝ) : ℂ)) = fun _ ↦ ((sp S.L S.k p ^ 4 : ℝ) : ℂ) from
      funext fun y ↦ by rw [h.ay_eq]] at e
  push_cast at e ⊢
  exact e

omit [NeZero N] in
include h in
/-- The weighted transpose of the site average at the trivial configuration. -/
theorem compressL2_QpseqStar_one :
    compressL2 hG ((SequenceOperators.QpseqStar S inN log 1).restrictScalars ℝ) =
      (sp S.L S.k p / a0 S) ^ 4 •
        (compressL2 hG ((SequenceOperators.Qpseq S inN log 1).restrictScalars ℝ)).adjoint :=
  h.compressL2_QpseqStar hG 1

open SequenceOperators in
include h in
/-- The projected transpose of the average on a full sequence (Core
`def:landau-operators`(ii)). The weight is the ratio of the volume elements.
Only the projection of `Q^*` needs to be real. -/
theorem piF1_QseqStar_valL2 {d : PairConcrete.Data S N} (f : LieSpace.L2 hG (LBond S))
    (hr : ∀ μ x, piF1 hG Set.univ (QseqStar S d.inN d.log d.U (valL2 hG _ f)) μ x ∈ G.lie) :
    piF1 hG Set.univ (QseqStar S d.inN d.log d.U (valL2 hG _ f)) =
      valForm1L2 hG _ (((S.L : ℝ) ^ p) ^ 4 • (PairConcrete.layerAverageL2 S hG d).adjoint f) := by
  let A := QseqStar S d.inN d.log d.U (valL2 hG _ f)
  have he : projForm1L2 hG _ (piF1 hG Set.univ A) = projForm1L2 hG _ A := by
    rw [piF1_univ_eq_conj]
    exact WithLp.ofLp_injective 2 <| funext fun c ↦ proj_piProj (A c.1 c.2)
  have ht := LinearMap.congr_fun (h.compressL2_QseqStar (inN := d.inN) (log := d.log) hG d.U) f
  rw [sp_div_a0] at ht
  exact (valForm1L2_projForm1L2_of_mem (hG := hG) hr).symm.trans (congrArg _ (he.trans ht))

end Lattices.SeqDom.IsFull

end CoreLean
